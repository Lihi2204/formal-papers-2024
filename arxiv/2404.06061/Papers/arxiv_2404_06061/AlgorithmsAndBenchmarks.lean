module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Zhang, Yiyi Luo, "A preconditioned
   iteration method for solving saddle point problems", arXiv:2404.06061,
   https://arxiv.org/abs/2404.06061. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TridiagonalPosDef
public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2404_06061.Algorithms

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# PSLR Algorithms, Stokes Systems, and Saddle-Point Benchmarks

This module re-exports `Papers.«arxiv-2404.06061».Algorithms` (Algorithms 1–3, PSLR-preconditioned
GMRES convergence, and Section 3.2 complexity analysis) and formalizes the Stokes discretization
(Example 2), the `256 × 256` financial arbitrage benchmark (Example 1), and Table 5 truncation
monotonicity (`m = 0..5`) from Juan Zhang and Yiyi Luo, *"A preconditioned iteration method for
solving saddle point problems"* (`arXiv:2404.06061`), under standard Lean axioms.

## Main declarations

- **Stokes saddle-point systems (Example 2)**:
  `stokesGalerkinVelBlock`, `stokesGalerkinVelBlock_def`, `isSymm_stokesGalerkinVelBlock`,
  `posDef_stokesGalerkinVelBlock`, `posDef_stokesGalerkinVelBlock_of_neg_shift`, `stokesFDVel`,
  `stokesFDVel_def`, `posDef_dirichletTridiag`, `posDef_stokesFDVel`,
  `exists_stokesFDVel_neg_shift_not_posDef_fin_two`, `stokesSaddleNeg_wellPosed`,
  `stokesSaddleNeg_iff_isSaddlePoint`, `stokesPosSignMatrix`, `stokesPosSignMatrix_def`,
  `isUnit_stokesPosSignMatrix_iff`, and `exists_stokesPosSignMatrix_singular_fin_two`.
- **Example 1 (`256 × 256` benchmark) & Table 5 (`m = 0..5`) monotonicity**:
  `ex1ATA`, `ex1ATA_def`, `ex1ATA_eq_bandedToeplitz`, `ex1ATA_rowDomMargin_ge_two`,
  `ex1ATA_posDef`, `ex1ATA_inv_norm_le`, `ex1B`, `ex1B_def`, `ex1B_mul_mul_transpose`,
  `ex1_cholesky_root`, `ex1_pslr_benchmark`, `ex1_order_256_benchmark`,
  `pslr_error_bound_antitone`, and `exists_table5_strict_decay_fin_two`.

## Source correspondence

Corresponds to `main.tex` Section 4:
- Section 4.1, Example 1 (lines 575–658): `ex1ATA`, `ex1B`, `ex1_pslr_benchmark`,
  `ex1_order_256_benchmark`.
- Section 4.2.3, Table 5 truncation monotonicity (lines 742–781): `pslr_error_bound_antitone`,
  `exists_table5_strict_decay_fin_two`.
- Section 4.2, Example 2 Stokes discretization (lines 660–781): `stokesGalerkinVelBlock`,
  `stokesFDVel`, `stokesSaddleNeg_wellPosed`, `stokesSaddleNeg_iff_isSaddlePoint`,
  `stokesPosSignMatrix`, `exists_stokesFDVel_neg_shift_not_posDef_fin_two`,
  `exists_stokesPosSignMatrix_singular_fin_two`. (Note: when `\xi < 0` with `|\xi|` at or above
  `\nu \lambda_{\min}`, `\xi u - \nu \Delta u` fails positive definiteness, and the `(2,2)` block
  `+C` at line 669 yields an invertible block matrix iff `C - B (A^T A)^{-1} B^T` is invertible,
  unlike `-C` in `negSaddleMatrix`. Empirical MATLAB timings and iteration counts in Tables
  `tab1`–`tab8`, `tab20`, and `tab21` depend on external test matrices and hardware runs and are
  outside the formal scope.)
-/

@[expose] public section

namespace Papers.arxiv_2404_06061

noncomputable section

open scoped Matrix

/-! ### 5. Stokes Saddle-Point Discretization (Example 2) -/

section StokesDiscretization

section GalerkinStokes

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Galerkin finite-element velocity block `ν • K_{a, Φ} + ξ • M_{ι, Φ}` for the Stokes/Oseen
problem `ξ u - ν Δ u + ∇ p = f`. -/
def stokesGalerkinVelBlock {n : ℕ} (ν ξ : ℝ) (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ι : V →ₗ[ℝ] H) (Φ : Fin n → V) : Matrix (Fin n) (Fin n) ℝ :=
  ν • Matrix.galerkinStiffness a Φ + ξ • Matrix.gramMass ι Φ

/-- Definitional equation for `stokesGalerkinVelBlock`. -/
theorem stokesGalerkinVelBlock_def {n : ℕ} (ν ξ : ℝ) (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ι : V →ₗ[ℝ] H) (Φ : Fin n → V) :
    stokesGalerkinVelBlock ν ξ a ι Φ =
      ν • Matrix.galerkinStiffness a Φ + ξ • Matrix.gramMass ι Φ := rfl

/-- Symmetry of the Galerkin Stokes velocity block when `a` is symmetric. -/
theorem isSymm_stokesGalerkinVelBlock {n : ℕ} (ν ξ : ℝ) {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hsym : ∀ u v : V, a u v = a v u) (ι : V →ₗ[ℝ] H) (Φ : Fin n → V) :
    (stokesGalerkinVelBlock ν ξ a ι Φ).IsSymm :=
  (Matrix.isSymm_galerkinStiffness Φ hsym).smul ν |>.add
    ((Matrix.isSymm_gramMass ι Φ).smul ξ)

/-- Positive definiteness of the Galerkin Stokes velocity block for `ν > 0` and `ξ ≥ 0` when `a`
is coercive and symmetric on linearly independent shape functions `Φ`. -/
theorem posDef_stokesGalerkinVelBlock {n : ℕ} {ν ξ : ℝ} (hν : 0 < ν) (hξ : 0 ≤ ξ)
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hsym : ∀ u v : V, a u v = a v u)
    (ι : V →ₗ[ℝ] H) (Φ : Fin n → V)
    (hcoerc : ∀ c : Fin n → ℝ, c ≠ 0 → 0 < a (∑ j, c j • Φ j) (∑ i, c i • Φ i)) :
    (stokesGalerkinVelBlock ν ξ a ι Φ).PosDef := by
  have hK : (Matrix.galerkinStiffness a Φ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_galerkinStiffness Φ hsym)) fun c hc ↦ ?_
    rw [star_trivial, Matrix.dotProduct_mulVec_galerkinStiffness]
    exact hcoerc c hc
  have hM : (Matrix.gramMass ι Φ).PosSemidef := Matrix.posSemidef_gramMass ι Φ
  exact (hK.smul hν).add_posSemidef (hM.smul hξ)

/-- Positive definiteness of the shifted Galerkin Stokes velocity block for negative `ξ` bounded
below by `-ν * α / β` where `α` is the coercivity constant of `K_{a, Φ}` and `β` is the upper
Rayleigh bound of `M_{ι, Φ}`. -/
theorem posDef_stokesGalerkinVelBlock_of_neg_shift {n : ℕ} {ν ξ α β : ℝ}
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hsym : ∀ u v : V, a u v = a v u) (ι : V →ₗ[ℝ] H) (Φ : Fin n → V)
    (hcoerc : ∀ c : Fin n → ℝ, α * dotProduct c c ≤ a (∑ j, c j • Φ j) (∑ i, c i • Φ i))
    (hmass : ∀ c : Fin n → ℝ, ‖ι (∑ i, c i • Φ i)‖ ^ 2 ≤ β * dotProduct c c)
    (hξ_nonpos : ξ ≤ 0) (hgap : 0 < ν * α + ξ * β) (hν : 0 ≤ ν) :
    (stokesGalerkinVelBlock ν ξ a ι Φ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_stokesGalerkinVelBlock ν ξ hsym ι Φ)) fun c hc ↦ ?_
  rw [star_trivial, stokesGalerkinVelBlock_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, Matrix.dotProduct_mulVec_galerkinStiffness,
    Matrix.dotProduct_mulVec_gramMass_self]
  have hcc : 0 < dotProduct c c := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := c)).mpr hc
  have h1 : ν * (α * dotProduct c c) ≤ ν * a (∑ j, c j • Φ j) (∑ i, c i • Φ i) :=
    mul_le_mul_of_nonneg_left (hcoerc c) hν
  have h2 : ξ * (β * dotProduct c c) ≤ ξ * ‖ι (∑ i, c i • Φ i)‖ ^ 2 :=
    mul_le_mul_of_nonpos_left (hmass c) hξ_nonpos
  nlinarith

end GalerkinStokes

section FiniteDifferenceStokes

/-- 1D finite-difference Dirichlet Laplacian `symTridiag n (fun _ ↦ 2) (fun _ ↦ -1)` scaled by
`ν > 0` plus shift `ξ • 1`. -/
def stokesFDVel (n : ℕ) (ν ξ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ν • Matrix.symTridiag n (fun _ ↦ 2) (fun _ ↦ -1) + ξ • 1

/-- Definitional equation for `stokesFDVel`. -/
theorem stokesFDVel_def (n : ℕ) (ν ξ : ℝ) :
    stokesFDVel n ν ξ = ν • Matrix.symTridiag n (fun _ ↦ 2) (fun _ ↦ -1) + ξ • 1 := rfl

/-- Positive definiteness of the 1D finite-difference Dirichlet Laplacian `symTridiag n 2 (-1)`
for every `1 ≤ n` via the Anđelić–da Fonseca criterion (`4 * cos^2(π/(n+1)) < 4`). -/
theorem posDef_dirichletTridiag {n : ℕ} (hn : 1 ≤ n) :
    (Matrix.symTridiag n (fun _ ↦ (2 : ℝ)) (fun _ ↦ (-1 : ℝ))).PosDef := by
  refine Matrix.posDef_symTridiag_of_four_mul_sq_mul_cos_sq_lt hn (fun _ ↦ by norm_num) ?_
  intro hn2 k
  set θ : ℝ := Real.pi / ((n : ℝ) + 1)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi / 2 := by
    have h2 : (2 : ℝ) < (n : ℝ) + 1 := by
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two h2
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ hθ_pos
  have hcos_sq : Real.cos θ ^ 2 < 1 := by nlinarith
  nlinarith

/-- Positive definiteness of `stokesFDVel n ν ξ` for all `1 ≤ n`, `ν > 0`, and `ξ ≥ 0`. -/
theorem posDef_stokesFDVel {n : ℕ} (hn : 1 ≤ n) {ν ξ : ℝ} (hν : 0 < ν) (hξ : 0 ≤ ξ) :
    (stokesFDVel n ν ξ).PosDef :=
  ((posDef_dirichletTridiag hn).smul hν).add_posSemidef (Matrix.PosSemidef.one.smul hξ)

/-- Concrete `Fin 2` counterexample showing that when `ξ ≤ 0` is negative with `|ξ|` at or above
`ν * λ_min` (`ν = 1`, `ξ = -1`), `stokesFDVel 2 ν ξ` fails to be positive definite. -/
theorem exists_stokesFDVel_neg_shift_not_posDef_fin_two :
    (0 : ℝ) < 1 ∧ (-1 : ℝ) ≤ 0 ∧ ¬ (stokesFDVel 2 1 (-1)).PosDef := by
  refine ⟨zero_lt_one, by norm_num, fun hpd ↦ ?_⟩
  have hv : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  have hpos := hpd.dotProduct_mulVec_pos hv
  simp only [stokesFDVel_def, star_trivial, one_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at hpos
  have hsum : ![1, 1] ⬝ᵥ (Matrix.symTridiag 2 (fun _ ↦ (2 : ℝ)) (fun _ ↦ (-1 : ℝ)) *ᵥ ![1, 1]) =
      2 := by
    rw [Matrix.symTridiag_quadraticForm_eq_sum]
    simp [Fin.sum_univ_two]
  have h11 : (![1, 1] : Fin 2 → ℝ) ⬝ᵥ ![1, 1] = 2 := by
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  rw [hsum, h11] at hpos
  linarith

end FiniteDifferenceStokes

section StokesSaddleSystems

/-- Stabilized Stokes saddle-point well-posedness (`negSaddleMatrix A B C = stabilizedSaddleMatrix
(Aᵀ * A) B C`): whenever `Aᵀ * A` and `C` are positive definite (without requiring `B` to have
full row rank), `negSchurComplement A B C` is positive definite, `negSaddleMatrix A B C` is
invertible and uniquely solvable, and its solution is the unique global saddle point of
`SaddlePoint.stabilizedLagrangian`. -/
theorem stokesSaddleNeg_wellPosed {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix p n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hATA : (Aᵀ * A).PosDef) (hC : C.PosDef) (b_u : n → ℝ) (b_p : m → ℝ) :
    negSaddleMatrix A B C = Matrix.stabilizedSaddleMatrix (Aᵀ * A) B C ∧
      (negSchurComplement A B C).PosDef ∧
      IsUnit (negSaddleMatrix A B C) ∧
      (∃! z : n ⊕ m → ℝ, negSaddleMatrix A B C *ᵥ z = Sum.elim b_u b_p) := by
  have hEq : negSaddleMatrix A B C = Matrix.stabilizedSaddleMatrix (Aᵀ * A) B C := by
    rw [negSaddleMatrix_def, Matrix.stabilizedSaddleMatrix_def]
  have hS : (negSchurComplement A B C).PosDef := by
    have h1 : Matrix.stabilizedSchur (Aᵀ * A) B C = negSchurComplement A B C := by
      rw [Matrix.stabilizedSchur_def, negSchurComplement_def, add_comm]
    rw [← h1]
    exact (hATA.posDef_stabilizedSchur_iff hC.posSemidef).mpr fun q _ hCq ↦
      hC.mulVec_injective (by simpa only [Matrix.mulVec_zero] using hCq)
  have hker : ∀ q : m → ℝ, Bᵀ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0 := fun q _ hCq ↦
    hC.mulVec_injective (by simpa only [Matrix.mulVec_zero] using hCq)
  have hunit : IsUnit (negSaddleMatrix A B C) := by
    rw [hEq]
    exact Matrix.isUnit_stabilizedSaddleMatrix_of_posDef hATA hC.posSemidef hker
  have hex : ∃! z : n ⊕ m → ℝ, negSaddleMatrix A B C *ᵥ z = Sum.elim b_u b_p := by
    rw [hEq]
    exact Matrix.existsUnique_stabilizedSaddleMatrix_mulVec_of_posDef hATA hC.posSemidef hker
      b_u b_p
  exact ⟨hEq, hS, hunit, hex⟩

/-- Variational Lagrangian equivalence for the stabilized Stokes system: `(u, p_sol)` solves
`negSaddleMatrix A B C *ᵥ Sum.elim u p_sol = Sum.elim b_u b_p` iff `(u, p_sol)` is the unique
global saddle point of `SaddlePoint.stabilizedLagrangian`. -/
theorem stokesSaddleNeg_iff_isSaddlePoint {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    {A : Matrix p n ℝ} {B : Matrix m n ℝ}
    {C : Matrix m m ℝ} (hATA : (Aᵀ * A).PosDef) (hC : C.PosDef) (b_u : n → ℝ) (b_p : m → ℝ)
    (u : n → ℝ) (p_sol : m → ℝ) :
    let a : (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦
          { toFun := fun y ↦ y ⬝ᵥ ((Aᵀ * A) *ᵥ x)
            map_add' := fun y z ↦ add_dotProduct y z _
            map_smul' := fun r y ↦ by simp [smul_dotProduct] }
        map_add' := fun x z ↦ by
          ext y; simp [Matrix.mulVec_add, dotProduct_add]
        map_smul' := fun r x ↦ by
          ext y; simp [Matrix.mulVec_smul, dotProduct_smul] }
    let b : (m → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun q ↦
          { toFun := fun v ↦ v ⬝ᵥ (Bᵀ *ᵥ q)
            map_add' := fun v w ↦ add_dotProduct v w _
            map_smul' := fun r v ↦ by simp [smul_dotProduct] }
        map_add' := fun q r ↦ by
          ext v; simp [Matrix.mulVec_add, dotProduct_add]
        map_smul' := fun c q ↦ by
          ext v; simp [Matrix.mulVec_smul, dotProduct_smul] }
    let s : (m → ℝ) →ₗ[ℝ] (m → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun q ↦
          { toFun := fun r ↦ r ⬝ᵥ (C *ᵥ q)
            map_add' := fun r t ↦ add_dotProduct r t _
            map_smul' := fun c r ↦ by simp [smul_dotProduct] }
        map_add' := fun q t ↦ by
          ext r; simp [Matrix.mulVec_add, dotProduct_add]
        map_smul' := fun c q ↦ by
          ext r; simp [Matrix.mulVec_smul, dotProduct_smul] }
    let f : (n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v ⬝ᵥ b_u
        map_add' := fun v w ↦ add_dotProduct v w _
        map_smul' := fun r v ↦ by simp [smul_dotProduct] }
    let g : (m → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun q ↦ q ⬝ᵥ b_p
        map_add' := fun q r ↦ add_dotProduct q r _
        map_smul' := fun c q ↦ by simp [smul_dotProduct] }
    negSaddleMatrix A B C *ᵥ Sum.elim u p_sol = Sum.elim b_u b_p ↔
      ∀ (v : n → ℝ) (q : m → ℝ),
        SaddlePoint.stabilizedLagrangian a b s f g u q ≤
            SaddlePoint.stabilizedLagrangian a b s f g u p_sol ∧
          SaddlePoint.stabilizedLagrangian a b s f g u p_sol ≤
            SaddlePoint.stabilizedLagrangian a b s f g v p_sol := by
  classical
  intro a b s f g
  have ha_symm : ∀ x y : n → ℝ, a x y = a y x := fun x y ↦ by
    dsimp only [a, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dotProduct_comm, hATA.isHermitian.isSymm.dotProduct_mulVec_comm]
    exact dotProduct_comm _ _
  have ha_psd : ∀ v : n → ℝ, 0 ≤ a v v := fun v ↦ by
    simpa only [a, LinearMap.coe_mk, AddHom.coe_mk, star_trivial] using
      hATA.posSemidef.dotProduct_mulVec_nonneg v
  have hs_symm : ∀ q r : m → ℝ, s q r = s r q := fun q r ↦ by
    dsimp only [s, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dotProduct_comm, hC.isHermitian.isSymm.dotProduct_mulVec_comm]
    exact dotProduct_comm _ _
  have hs_psd : ∀ q : m → ℝ, 0 ≤ s q q := fun q ↦ by
    simpa only [s, LinearMap.coe_mk, AddHom.coe_mk, star_trivial] using
      hC.posSemidef.dotProduct_mulVec_nonneg q
  rw [SaddlePoint.isSaddlePoint_stabilizedLagrangian_iff ha_symm ha_psd hs_symm hs_psd]
  have heq : negSaddleMatrix A B C *ᵥ Sum.elim u p_sol = Sum.elim b_u b_p ↔
      (Aᵀ * A) *ᵥ u + Bᵀ *ᵥ p_sol = b_u ∧ B *ᵥ u - C *ᵥ p_sol = b_p := by
    rw [show negSaddleMatrix A B C = Matrix.stabilizedSaddleMatrix (Aᵀ * A) B C from by
        rw [negSaddleMatrix_def, Matrix.stabilizedSaddleMatrix_def],
      Matrix.stabilizedSaddleMatrix_mulVec_sumElim]
    constructor
    · intro h
      exact ⟨by ext i; simpa using congrFun h (Sum.inl i),
        by ext j; simpa using congrFun h (Sum.inr j)⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
  rw [heq]
  have h1_iff : (Aᵀ * A) *ᵥ u + Bᵀ *ᵥ p_sol = b_u ↔ ∀ v : n → ℝ, a u v + b p_sol v = f v := by
    constructor
    · intro h v
      have hv := congrArg (v ⬝ᵥ ·) h
      simpa only [a, b, f, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_add] using hv
    · intro h
      ext i
      simpa only [a, b, f, LinearMap.coe_mk, AddHom.coe_mk, single_one_dotProduct,
        Pi.add_apply] using h (Pi.single i 1)
  have h2_iff : B *ᵥ u - C *ᵥ p_sol = b_p ↔ ∀ q : m → ℝ, b q u - s p_sol q = g q := by
    have hbq : ∀ q : m → ℝ, b q u = q ⬝ᵥ (B *ᵥ u) := fun q ↦ by
      dsimp only [b, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_comm]
    have hsq : ∀ q : m → ℝ, s p_sol q = q ⬝ᵥ (C *ᵥ p_sol) := fun _ ↦ rfl
    constructor
    · intro h q
      have hq := congrArg (q ⬝ᵥ ·) h
      rw [dotProduct_sub] at hq
      simpa only [hbq, hsq, g, LinearMap.coe_mk, AddHom.coe_mk] using hq
    · intro h
      ext j
      have hj := h (Pi.single j 1)
      rw [hbq, hsq] at hj
      simpa only [g, LinearMap.coe_mk, AddHom.coe_mk, single_one_dotProduct,
        Pi.sub_apply] using hj
  exact and_congr h1_iff h2_iff

/-- Plus-sign block saddle matrix `fromBlocks (Aᵀ * A) Bᵀ B C`. -/
def stokesPosSignMatrix {p m n : Type*} [Fintype p]
    (A : Matrix p n ℝ) (B : Matrix m n ℝ) (C : Matrix m m ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (Aᵀ * A) Bᵀ B C

/-- Definitional equation for `stokesPosSignMatrix`. -/
theorem stokesPosSignMatrix_def {p m n : Type*} [Fintype p]
    (A : Matrix p n ℝ) (B : Matrix m n ℝ) (C : Matrix m m ℝ) :
    stokesPosSignMatrix A B C = Matrix.fromBlocks (Aᵀ * A) Bᵀ B C := rfl

/-- When `IsUnit (Aᵀ * A)`, `stokesPosSignMatrix A B C` is invertible iff
`C - B * (Aᵀ * A)⁻¹ * Bᵀ` is invertible. -/
theorem isUnit_stokesPosSignMatrix_iff {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix p n ℝ} (B : Matrix m n ℝ) (C : Matrix m m ℝ)
    (hATA : IsUnit (Aᵀ * A)) :
    IsUnit (stokesPosSignMatrix A B C) ↔ IsUnit (C - B * (Aᵀ * A)⁻¹ * Bᵀ) := by
  have heq : stokesPosSignMatrix A B C = Matrix.stabilizedSaddleMatrix (Aᵀ * A) B (-C) := by
    rw [stokesPosSignMatrix_def, Matrix.stabilizedSaddleMatrix_def, neg_neg]
  have hschur : Matrix.stabilizedSchur (Aᵀ * A) B (-C) = -(C - B * (Aᵀ * A)⁻¹ * Bᵀ) := by
    rw [Matrix.stabilizedSchur_def]; abel
  rw [heq, Matrix.isUnit_stabilizedSaddleMatrix_iff B (-C) hATA, hschur]
  exact ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsUnit.neg⟩

/-- Concrete `Fin 2` witness showing that `(Aᵀ * A).PosDef` and `C.PosDef` do not guarantee
invertibility of the `+C` block matrix `stokesPosSignMatrix A B C` (`det = 0` at `A = B = C = 1`),
contrasting `+C` with `-C` (`negSaddleMatrix`). -/
theorem exists_stokesPosSignMatrix_singular_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    (Aᵀ * A).PosDef ∧ C.PosDef ∧
      ¬ IsUnit (stokesPosSignMatrix A B C) ∧ IsUnit (negSaddleMatrix A B C) := by
  intro A B C
  have hATA : (Aᵀ * A).PosDef := by simpa [A] using Matrix.PosDef.one
  have hC : C.PosDef := by simpa [C] using Matrix.PosDef.one
  have hnot : ¬ IsUnit (stokesPosSignMatrix A B C) := by
    rw [isUnit_stokesPosSignMatrix_iff B C hATA.isUnit]
    simp [A, B, C]
  have hunit : IsUnit (negSaddleMatrix A B C) := (stokesSaddleNeg_wellPosed hATA hC 0 0).2.2.1
  exact ⟨hATA, hC, hnot, hunit⟩

end StokesSaddleSystems

end StokesDiscretization

/-! ### 6. Example 1 (`256 × 256` Benchmark) and Table 5 Monotonicity (`m = 0..5`) -/

section Benchmarks

/-- Tridiagonal symmetric `(1, 4, 1)` matrix `symTridiag d (fun _ ↦ 4) (fun _ ↦ 1)` modeling
`Aᵀ * A` in the financial arbitrage saddle-point benchmark (`d = 128`). -/
def ex1ATA (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.symTridiag d (fun _ ↦ 4) (fun _ ↦ 1)

/-- Definitional equation for `ex1ATA`. -/
theorem ex1ATA_def (d : ℕ) :
    ex1ATA d = Matrix.symTridiag d (fun _ ↦ 4) (fun _ ↦ 1) := rfl

/-- Toeplitz identification `ex1ATA d = Matrix.bandedToeplitz d 1 (fun _ ↦ 1) 4 (fun _ ↦ 1)`. -/
theorem ex1ATA_eq_bandedToeplitz (d : ℕ) :
    ex1ATA d = Matrix.bandedToeplitz d 1 (fun _ ↦ 1) 4 (fun _ ↦ 1) := by
  ext i j
  by_cases h0 : i = j
  · subst h0; simp [ex1ATA_def]
  · by_cases h1 : i.1 + 1 = j.1
    · have hsub1 : i.1 < j.1 := by omega
      have hsub2 : j.1 - i.1 ≤ 1 := by omega
      rw [Matrix.bandedToeplitz_apply_upper _ _ _ hsub1 hsub2]
      have hsym := Matrix.symTridiag_succ (fun _ : Fin d ↦ (4 : ℝ))
        (fun _ : Fin (d - 1) ↦ (1 : ℝ)) ⟨i.1, by omega⟩
      have hj_eq : (⟨i.1 + 1, by omega⟩ : Fin d) = j := Fin.ext h1
      rw [hj_eq] at hsym
      have hi_eq : (⟨i.1, by omega⟩ : Fin d) = i := rfl
      rw [hi_eq] at hsym
      rw [ex1ATA_def, hsym]
    · by_cases h2 : j.1 + 1 = i.1
      · have hsub1 : j.1 < i.1 := by omega
        have hsub2 : i.1 - j.1 ≤ 1 := by omega
        rw [Matrix.bandedToeplitz_apply_lower _ _ _ hsub1 hsub2]
        have hsym := Matrix.symTridiag_pred (fun _ : Fin d ↦ (4 : ℝ))
          (fun _ : Fin (d - 1) ↦ (1 : ℝ)) ⟨j.1, by omega⟩
        have hi_eq : (⟨j.1 + 1, by omega⟩ : Fin d) = i := Fin.ext h2
        rw [hi_eq] at hsym
        have hj_eq : (⟨j.1, by omega⟩ : Fin d) = j := rfl
        rw [hj_eq] at hsym
        rw [ex1ATA_def, hsym]
      · have hdist : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := by
          have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h0
          omega
        rw [ex1ATA_def, Matrix.symTridiag_eq_zero_of_dist_gt_one _ _ h0 h1 h2,
          Matrix.bandedToeplitz_apply_of_dist_gt _ _ _ hdist]

/-- Off-diagonal row sum of `ex1ATA d` is at most `2` at every row `i : Fin d`, so every row
dominance margin satisfies `2 ≤ (ex1ATA d).rowDomMargin i` (`IsStrictlyRowDiagDominant`). -/
theorem ex1ATA_rowDomMargin_ge_two (d : ℕ) :
    (∀ i : Fin d, (ex1ATA d).offDiagRowSum i ≤ 2) ∧
      (∀ i : Fin d, (2 : ℝ) ≤ (ex1ATA d).rowDomMargin i) ∧
      (ex1ATA d).IsStrictlyRowDiagDominant := by
  have hoff : ∀ i : Fin d, (ex1ATA d).offDiagRowSum i ≤ 2 := fun i ↦ by
    rw [Matrix.offDiagRowSum_def]
    have hterm : ∀ j ∈ Finset.univ.erase i,
        ‖ex1ATA d i j‖ ≤ (if i.1 + 1 = j.1 then (1 : ℝ) else 0) +
          (if j.1 + 1 = i.1 then (1 : ℝ) else 0) := fun j hj ↦ by
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      by_cases h1 : i.1 + 1 = j.1
      · have h2 : j.1 + 1 ≠ i.1 := by omega
        have hsym := Matrix.symTridiag_succ (fun _ : Fin d ↦ (4 : ℝ))
          (fun _ : Fin (d - 1) ↦ (1 : ℝ)) ⟨i.1, by omega⟩
        have hj_eq : (⟨i.1 + 1, by omega⟩ : Fin d) = j := Fin.ext h1
        rw [hj_eq] at hsym
        have hi_eq : (⟨i.1, by omega⟩ : Fin d) = i := rfl
        rw [hi_eq] at hsym
        rw [ex1ATA_def, hsym]
        simp [h1, h2]
      · by_cases h2 : j.1 + 1 = i.1
        · have hsym := Matrix.symTridiag_pred (fun _ : Fin d ↦ (4 : ℝ))
            (fun _ : Fin (d - 1) ↦ (1 : ℝ)) ⟨j.1, by omega⟩
          have hi_eq : (⟨j.1 + 1, by omega⟩ : Fin d) = i := Fin.ext h2
          rw [hi_eq] at hsym
          have hj_eq : (⟨j.1, by omega⟩ : Fin d) = j := rfl
          rw [hj_eq] at hsym
          rw [ex1ATA_def, hsym]
          simp [h1, h2]
        · rw [ex1ATA_def, Matrix.symTridiag_eq_zero_of_dist_gt_one _ _ hne h1 h2]
          simp [h1, h2]
    have hle1 : ∑ j ∈ Finset.univ.erase i, (if i.1 + 1 = j.1 then (1 : ℝ) else 0) ≤ 1 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ ↦ by split_ifs <;> norm_num)).trans ?_
      by_cases hi : i.1 + 1 < d
      · rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
        · simp
        · intro j _ hne
          have hval : i.1 + 1 ≠ j.1 := fun h ↦ hne (Fin.ext h.symm)
          simp [hval]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · refine le_of_eq_of_le (Finset.sum_eq_zero fun j _ ↦ ?_) zero_le_one
        have hval : i.1 + 1 ≠ j.1 := by omega
        simp [hval]
    have hle2 : ∑ j ∈ Finset.univ.erase i, (if j.1 + 1 = i.1 then (1 : ℝ) else 0) ≤ 1 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ ↦ by split_ifs <;> norm_num)).trans ?_
      by_cases hi : 0 < i.1
      · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
        · simp [show i.1 - 1 + 1 = i.1 by omega]
        · intro j _ hne
          have hval : j.1 + 1 ≠ i.1 := fun h ↦ hne (Fin.ext (by dsimp; omega))
          simp [hval]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · refine le_of_eq_of_le (Finset.sum_eq_zero fun j _ ↦ ?_) zero_le_one
        have hval : j.1 + 1 ≠ i.1 := by omega
        simp [hval]
    calc
      ∑ j ∈ Finset.univ.erase i, ‖ex1ATA d i j‖
          ≤ ∑ j ∈ Finset.univ.erase i,
              ((if i.1 + 1 = j.1 then (1 : ℝ) else 0) +
                (if j.1 + 1 = i.1 then (1 : ℝ) else 0)) := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.univ.erase i, if i.1 + 1 = j.1 then (1 : ℝ) else 0) +
            (∑ j ∈ Finset.univ.erase i, if j.1 + 1 = i.1 then (1 : ℝ) else 0) :=
          Finset.sum_add_distrib
      _ ≤ 1 + 1 := add_le_add hle1 hle2
      _ = 2 := by norm_num
  have hmargin : ∀ i : Fin d, (2 : ℝ) ≤ (ex1ATA d).rowDomMargin i := fun i ↦ by
    have hi := hoff i
    rw [Matrix.rowDomMargin_def, ex1ATA_def, Matrix.symTridiag_apply_self]
    rw [ex1ATA_def] at hi
    have h4 : ‖(4 : ℝ)‖ = 4 := by norm_num
    linarith
  exact ⟨hoff, hmargin, Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin two_pos hmargin⟩

/-- `ex1ATA d` is positive definite and invertible for every `d : ℕ`. -/
theorem ex1ATA_posDef (d : ℕ) : (ex1ATA d).PosDef ∧ IsUnit (ex1ATA d) := by
  have hH : (ex1ATA d).IsHermitian := Matrix.isHermitian_symTridiag d _ _
  have hdiag : ∀ i : Fin d, 0 ≤ RCLike.re (ex1ATA d i i) := fun i ↦ by
    simp [ex1ATA_def]
  have hpd := hH.posDef_of_isStrictlyRowDiagDominant hdiag (ex1ATA_rowDomMargin_ge_two d).2.2
  exact ⟨hpd, hpd.isUnit⟩

open scoped Matrix.Norms.Operator in
/-- Varah `ℓ_∞` inverse bound for `ex1ATA d`: `‖(ex1ATA d)⁻¹ *ᵥ y‖ ≤ (1 / 2) * ‖y‖` for all
`y : Fin d → ℝ`, and hence `‖(ex1ATA d)⁻¹‖ ≤ 1 / 2`. -/
theorem ex1ATA_inv_norm_le (d : ℕ) :
    (∀ y : Fin d → ℝ, ‖(ex1ATA d)⁻¹ *ᵥ y‖ ≤ (1 / 2 : ℝ) * ‖y‖) ∧
      ‖(ex1ATA d)⁻¹‖ ≤ (1 / 2 : ℝ) := by
  have hvec : ∀ y : Fin d → ℝ, ‖(ex1ATA d)⁻¹ *ᵥ y‖ ≤ (1 / 2 : ℝ) * ‖y‖ := fun y ↦ by
    simpa only [one_div] using
      Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin two_pos
        (ex1ATA_rowDomMargin_ge_two d).2.1 y
  refine ⟨hvec, ?_⟩
  rw [Matrix.linfty_opNorm_eq_opNorm]
  exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hvec

/-- Off-diagonal saddle block `B` (`(Bᵀ) = Matrix.single (d - 1) 0 1`, i.e., `B = Matrix.single
0 (d - 1) 1`) for the financial arbitrage benchmark (`d ≥ 1`). -/
def ex1B (d : ℕ) (hd : 1 ≤ d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.single ⟨0, hd⟩ ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ 1

/-- Definitional equation for `ex1B`. -/
theorem ex1B_def (d : ℕ) (hd : 1 ≤ d) :
    ex1B d hd = Matrix.single ⟨0, hd⟩ ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ 1 := rfl

/-- Exact rank-1 outer product `ex1B d hd * K * (ex1B d hd)ᵀ = Matrix.single 0 0 (K (d-1) (d-1))`
for any `K : Matrix (Fin d) (Fin d) ℝ`. -/
theorem ex1B_mul_mul_transpose {d : ℕ} (hd : 1 ≤ d) (K : Matrix (Fin d) (Fin d) ℝ) :
    ex1B d hd * K * (ex1B d hd)ᵀ =
      Matrix.single ⟨0, hd⟩ ⟨0, hd⟩ (K ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
        ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let j₀ : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.single_apply]
  have hleft : ∀ r : Fin d, (ex1B d hd * K) i r = if i₀ = i then K j₀ r else 0 := fun r ↦ by
    rw [Matrix.mul_apply]
    simp only [ex1B_def, Matrix.single_apply]
    rw [Finset.sum_eq_single j₀]
    · by_cases hi : i₀ = i <;> simp [i₀, j₀, hi]
    · intro s _ hs
      split_ifs with h
      · exact absurd h.2.symm hs
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsum : (∑ r : Fin d, (ex1B d hd * K) i r * (ex1B d hd)ᵀ r j) =
      (ex1B d hd * K) i j₀ * (ex1B d hd) j j₀ := by
    rw [Finset.sum_eq_single j₀]
    · simp [Matrix.transpose_apply]
    · intro r _ hr
      simp only [Matrix.transpose_apply, ex1B_def, Matrix.single_apply]
      split_ifs with h
      · exact absurd h.2.symm hr
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum, hleft j₀]
  simp only [ex1B_def, Matrix.single_apply]
  by_cases hi : i₀ = i <;> by_cases hj : i₀ = j <;> simp [i₀, j₀, hi, hj]

/-- Existence of a real square factor `A_ex1 : Matrix (Fin d) (Fin d) ℝ` satisfying
`A_ex1ᵀ * A_ex1 = ex1ATA d` (obtained via `TauCeti.cholesky`). -/
theorem ex1_cholesky_root (d : ℕ) :
    ∃ A_ex1 : Matrix (Fin d) (Fin d) ℝ, A_ex1ᵀ * A_ex1 = ex1ATA d := by
  obtain ⟨L, -, -, hLLt, -, -⟩ := exists_cholesky_factor_inv_eq (ex1ATA_posDef d).1
  exact ⟨Lᵀ, by simpa only [Matrix.transpose_transpose] using hLLt⟩

open scoped Matrix.Norms.Operator in
/-- Uniform benchmark theorem for the generalized Example 1 system of size `2 * d` (`1 ≤ d`,
`C = 1`, `B = ex1B d hd`, `A_ex1ᵀ * A_ex1 = ex1ATA d`):
- `A_ex1ᵀ * A_ex1` is positive definite and invertible;
- `‖schurIterMatrix A_ex1 B 1‖ ≤ 1 / 2 < 1`;
- `negSchurComplement A_ex1 B 1` is positive definite and `posSaddleMatrix A_ex1 B 1` is a unit;
- for every `k : ℕ`, `pslrError M 1 k` is captured exactly at rank `1`, so `pslrApply` solves the
  saddle-point system exactly;
- at `k = 5`, the Neumann truncation error satisfies `‖S⁻¹ - pslrApproxSum M 1 5‖ ≤ 1 / 32`. -/
theorem ex1_pslr_benchmark {d : ℕ} (hd : 1 ≤ d) (A_ex1 : Matrix (Fin d) (Fin d) ℝ)
    (hA : A_ex1ᵀ * A_ex1 = ex1ATA d) (k : ℕ) :
    let B := ex1B d hd
    let C : Matrix (Fin d) (Fin d) ℝ := 1
    let M := schurIterMatrix A_ex1 B C
    let i₀ : Fin d := ⟨0, hd⟩
    let j₀ : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
    let V : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = i₀ then 1 else 0
    let α : ℝ := (ex1ATA d)⁻¹ j₀ j₀
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-α) ^ (k + 1)]]
    (A_ex1ᵀ * A_ex1).PosDef ∧ IsUnit (A_ex1ᵀ * A_ex1) ∧
      ‖M‖ ≤ 1 / 2 ∧ ‖M‖ < 1 ∧
      (negSchurComplement A_ex1 B C).PosDef ∧ IsUnit (posSaddleMatrix A_ex1 B C) ∧
      0 ≤ α ∧ α ≤ 1 / 2 ∧
      Vᵀ * V = 1 ∧ IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) - H) ∧
      pslrError M C k = V * H * Vᵀ ∧
      pslrApproxSchurInv A_ex1 B C k V H = (negSchurComplement A_ex1 B C)⁻¹ ∧
      (∀ f g : Fin d → ℝ,
        pslrApply A_ex1 B C k V H f g = (posSaddleMatrix A_ex1 B C)⁻¹ *ᵥ Sum.elim f g) ∧
      ‖(negSchurComplement A_ex1 B C)⁻¹ - pslrApproxSum M C 5‖ ≤ (1 / 32 : ℝ) := by
  intro B C M i₀ j₀ V α H
  have hATA_pd : (A_ex1ᵀ * A_ex1).PosDef := hA ▸ (ex1ATA_posDef d).1
  have hATA_u : IsUnit (A_ex1ᵀ * A_ex1) := hATA_pd.isUnit
  have hα_nn : 0 ≤ α := by
    have hinv_pd : (ex1ATA d)⁻¹.PosDef := (ex1ATA_posDef d).1.inv
    exact (hinv_pd.diag_pos (i := j₀)).le
  have hα_le : α ≤ 1 / 2 := by
    have hnorm := Matrix.norm_apply_le_linfty_opNorm (ex1ATA d)⁻¹ j₀ j₀
    have hle : ‖(ex1ATA d)⁻¹‖ ≤ 1 / 2 := (ex1ATA_inv_norm_le d).2
    have hα_abs : |α| ≤ 1 / 2 := by
      rw [← Real.norm_eq_abs]
      exact hnorm.trans hle
    exact (le_abs_self α).trans hα_abs
  have hM_eq : M = Matrix.single i₀ i₀ (-α) := by
    rw [show M = schurIterMatrix A_ex1 B C from rfl, schurIterMatrix_def,
      show C = (1 : Matrix (Fin d) (Fin d) ℝ) from rfl, inv_one, Matrix.neg_mul, Matrix.one_mul,
      Matrix.neg_mul, hA]
    have hm := ex1B_mul_mul_transpose hd (ex1ATA d)⁻¹
    rw [Matrix.neg_mul, Matrix.mul_assoc]
    change -(B * ((ex1ATA d)⁻¹ * Bᵀ)) = Matrix.single i₀ i₀ (-α)
    rw [← Matrix.mul_assoc, hm]
    ext i j
    simp only [Matrix.neg_apply, Matrix.single_apply, α, i₀, j₀]
    split_ifs <;> simp
  have hM_norm : ‖M‖ ≤ 1 / 2 := by
    rw [hM_eq, Matrix.linfty_opNorm_def,
      show (1 / 2 : ℝ) = ((1 / 2 : NNReal) : ℝ) by norm_num, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    simp only [coe_nnNorm]
    by_cases hi : i = i₀
    · rw [Finset.sum_eq_single i₀]
      · simp only [hi, Matrix.single_apply_same, norm_neg, Real.norm_eq_abs, abs_of_nonneg hα_nn]
        exact hα_le
      · intro j _ hj
        simp only [Matrix.single_apply]
        split_ifs with h
        · exact absurd h.2.symm hj
        · simp
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)) (by norm_num)
      simp only [Matrix.single_apply]
      split_ifs with h
      · exact absurd h.1.symm hi
      · simp
  have hM_lt : ‖M‖ < 1 := lt_of_le_of_lt hM_norm (by norm_num)
  have hS_pd : (negSchurComplement A_ex1 B C).PosDef := by
    rw [negSchurComplement_def, hA]
    have hB_psd : (B * (ex1ATA d)⁻¹ * Bᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (ex1ATA_posDef d).1.inv.posSemidef.mul_mul_conjTranspose_same B
    exact (Matrix.PosDef.one (R := ℝ)).add_posSemidef hB_psd
  have hSad_u : IsUnit (posSaddleMatrix A_ex1 B C) :=
    (isUnit_posSaddleMatrix_iff B C hATA_u).mpr hS_pd.isUnit
  have hV : Vᵀ * V = 1 := by
    ext r s
    fin_cases r; fin_cases s
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i₀]
    · simp [V]
    · intro i _ hi
      simp [V, hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hH_det : ((1 : Matrix (Fin 1) (Fin 1) ℝ) - H).det = 1 - (-α) ^ (k + 1) := by
    rw [Matrix.det_unique]
    simp [H]
  have hpow_lt : |(-α) ^ (k + 1)| < 1 := by
    rw [abs_pow, abs_neg, abs_of_nonneg hα_nn]
    exact pow_lt_one₀ hα_nn (by linarith) (Nat.succ_ne_zero k)
  have hH_u : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) - H) := by
    rw [Matrix.isUnit_iff_isUnit_det, hH_det, isUnit_iff_ne_zero]
    linarith [(le_abs_self ((-α) ^ (k + 1))).trans_lt hpow_lt]
  have hsingle_pow : ∀ m : ℕ, M ^ (m + 1) = Matrix.single i₀ i₀ ((-α) ^ (m + 1)) := fun m ↦ by
    induction m with
    | zero => simpa using hM_eq
    | succ m ih =>
      rw [pow_succ, ih, hM_eq]
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
      · simp only [Matrix.single_apply]
        by_cases hi : i = i₀
        · subst hi
          by_cases hj : j = i₀
          · subst hj; simp [pow_succ]
          · simp [Ne.symm hj]
        · simp [Ne.symm hi]
      · intro r _ hr
        simp only [Matrix.single_apply]
        by_cases hr' : i₀ = r
        · exact absurd hr'.symm hr
        · simp [hr']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hE : pslrError M C k = V * H * Vᵀ := by
    rw [pslrError_def, show C = (1 : Matrix (Fin d) (Fin d) ℝ) from rfl, inv_one, Matrix.one_mul,
      Matrix.mul_one, hsingle_pow k]
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · by_cases hi : i = i₀ <;> by_cases hj : j = i₀
        · simp [V, H, hi, hj]
        · simp [V, H, hi, hj, eq_comm]
        · simp [V, H, hi, hj, eq_comm]
        · simp [V, H, hi, hj, eq_comm]
      · intro r _ hr; exact absurd (Fin.eq_zero r) hr
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro r _ hr; exact absurd (Fin.eq_zero r) hr
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hZ : IsUnit (1 - pslrError M C k) := by
    rw [hE]
    exact (isUnit_one_sub_mul_mul_transpose_iff H hV).mpr hH_u
  have hSinv := (negSchurComplement_inv_eq_pslrApproxSum_mul B isUnit_one hZ).2
  have happrox : pslrApproxSchurInv A_ex1 B C k V H = (negSchurComplement A_ex1 B C)⁻¹ := by
    rw [pslrApproxSchurInv_def, hSinv, hE]
  have h5 := (operatorNorm_pslr_convergence_and_error_bound (A := A_ex1) (B := B) isUnit_one
    hM_lt 5).2.2.2
  have hCinv_norm : ‖(1 : Matrix (Fin d) (Fin d) ℝ)⁻¹‖ ≤ 1 := by
    rw [inv_one, Matrix.linfty_opNorm_def]
    have hsup : (Finset.univ.sup fun i : Fin d ↦
        ∑ j : Fin d, ‖(1 : Matrix (Fin d) (Fin d) ℝ) i j‖₊) ≤ 1 := by
      refine Finset.sup_le fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    exact_mod_cast hsup
  have h5_bound : ‖M‖ ^ (5 + 1) * ‖(1 : Matrix (Fin d) (Fin d) ℝ)⁻¹‖ / (1 - ‖M‖) ≤ 1 / 32 := by
    have hnum : ‖M‖ ^ (5 + 1) * ‖(1 : Matrix (Fin d) (Fin d) ℝ)⁻¹‖ ≤ (1 / 2 : ℝ) ^ 6 * 1 := by
      gcongr
    have hden : (1 / 2 : ℝ) ≤ 1 - ‖M‖ := by linarith
    have hdiv : ‖M‖ ^ (5 + 1) * ‖(1 : Matrix (Fin d) (Fin d) ℝ)⁻¹‖ / (1 - ‖M‖) ≤
        ((1 / 2 : ℝ) ^ 6 * 1) / (1 / 2 : ℝ) :=
      div_le_div₀ (by positivity) hnum (by norm_num) hden
    linarith [hdiv]
  refine ⟨hATA_pd, hATA_u, hM_norm, hM_lt, hS_pd, hSad_u, hα_nn, hα_le, hV, hH_u, hE,
    happrox, fun f g ↦ (pslrApply_eq_inv_mulVec_of_err_eq hATA_u isUnit_one hE hV hH_u f g).2.2.1,
    h5.trans h5_bound⟩

open scoped Matrix.Norms.Operator in
/-- Specialization of Example 1 to the full `256 × 256` system (`d = 128`,
`Fintype.card (Fin 128 ⊕ Fin 128) = 256`) with `k = 5` power-series terms and rank `r_k = 1`. -/
theorem ex1_order_256_benchmark :
    Fintype.card (Fin 128 ⊕ Fin 128) = 256 ∧
      ∃ A_ex1 : Matrix (Fin 128) (Fin 128) ℝ,
        A_ex1ᵀ * A_ex1 = ex1ATA 128 ∧
        ‖schurIterMatrix A_ex1 (ex1B 128 (by decide)) 1‖ ≤ 1 / 2 ∧
        (negSchurComplement A_ex1 (ex1B 128 (by decide)) 1).PosDef ∧
        IsUnit (posSaddleMatrix A_ex1 (ex1B 128 (by decide)) 1) ∧
        ‖(negSchurComplement A_ex1 (ex1B 128 (by decide)) 1)⁻¹ -
          pslrApproxSum (schurIterMatrix A_ex1 (ex1B 128 (by decide)) 1) 1 5‖ ≤ (1 / 32 : ℝ) := by
  obtain ⟨A_ex1, hA⟩ := ex1_cholesky_root 128
  obtain ⟨_, _, hM, _, hS, hSad, _, _, _, _, _, _, _, h5⟩ :=
    ex1_pslr_benchmark (by decide : 1 ≤ 128) A_ex1 hA 5
  exact ⟨by simp [Fintype.card_sum], A_ex1, hA, hM, hS, hSad, h5⟩

/-- Monotonicity of the geometric truncation error bound `r ^ (m + 1) * c / (1 - r)` in the
expansion order `m` (`0 ≤ r < 1`, `0 ≤ c`). -/
theorem pslr_error_bound_antitone {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : 0 ≤ c)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    r ^ (m₂ + 1) * c / (1 - r) ≤ r ^ (m₁ + 1) * c / (1 - r) := by
  have hpow : r ^ (m₂ + 1) ≤ r ^ (m₁ + 1) :=
    pow_le_pow_of_le_one hr0 hr1.le (Nat.add_le_add_right hm 1)
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hc) hden.le

open scoped Matrix.Norms.Operator in
/-- Concrete `Fin 2` witness illustrating Table 5 truncation monotonicity across `m = 0..5`:
for `A = B = 1` and `C = 2 • 1`, `schurIterMatrix A B C = -(1 / 2) • 1`, so both `‖pslrError‖`
and `‖S⁻¹ - pslrApproxSum‖` decrease strictly across `m = 0, 1, 2, 3, 4, 5`. -/
theorem exists_table5_strict_decay_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := schurIterMatrix A B C
    let S : Matrix (Fin 2) (Fin 2) ℝ := negSchurComplement A B C
    (∀ m : ℕ, ‖pslrError M C m‖ = (1 / 2 : ℝ) ^ (m + 1)) ∧
      (∀ m : ℕ, ‖S⁻¹ - pslrApproxSum M C m‖ = (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) ∧
      (∀ m : ℕ, m < 5 →
        ‖pslrError M C (m + 1)‖ < ‖pslrError M C m‖ ∧
        ‖S⁻¹ - pslrApproxSum M C (m + 1)‖ < ‖S⁻¹ - pslrApproxSum M C m‖) := by
  intro A B C M S
  have hC_u : IsUnit C := isUnit_iff_exists_inv.mpr ⟨(1 / 2 : ℝ) • 1, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C]⟩
  have hCinv : C⁻¹ = (1 / 2 : ℝ) • 1 := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hM : M = (-(1 / 2 : ℝ)) • 1 := by
    rw [show M = schurIterMatrix A B C from rfl, schurIterMatrix_def, hCinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  have hS : S = (3 : ℝ) • 1 := by
    rw [show S = negSchurComplement A B C from rfl, negSchurComplement_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, C] <;> norm_num
  have hS_u : IsUnit S := isUnit_iff_exists_inv.mpr ⟨(1 / 3 : ℝ) • 1, by
    rw [hS]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have hSinv : S⁻¹ = (1 / 3 : ℝ) • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [hS]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hMpow : ∀ k : ℕ, M ^ k = ((-(1 / 2 : ℝ)) ^ k) • 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, pow_succ]
  have hnorm_smul_one : ∀ c : ℝ, ‖c • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = |c| := fun c ↦ by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.linfty_opNorm_diagonal, Pi.norm_def]
    have hsup : (Finset.univ.sup fun _ : Fin 2 ↦ ‖c‖₊) = ‖c‖₊ := by
      refine le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
        (Finset.le_sup (f := fun _ : Fin 2 ↦ ‖c‖₊) (Finset.mem_univ (0 : Fin 2)))
    simpa [Real.norm_eq_abs] using congrArg NNReal.toReal hsup
  have herr_norm : ∀ m : ℕ, ‖pslrError M C m‖ = (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
    rw [pslrError_def, hMpow (m + 1), hCinv, show C * ((-(1 / 2 : ℝ)) ^ (m + 1) • (1 : Matrix
        (Fin 2) (Fin 2) ℝ)) * ((1 / 2 : ℝ) • 1) = ((-(1 / 2 : ℝ)) ^ (m + 1)) • 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two]]
    rw [hnorm_smul_one, abs_pow, abs_neg, abs_of_pos (by norm_num)]
  have hdiff_norm : ∀ m : ℕ, ‖S⁻¹ - pslrApproxSum M C m‖ = (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) :=
    fun m ↦ by
      have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS_u
      have hmul : S * (S⁻¹ - pslrApproxSum M C m) = pslrError M C m := by
        rw [Matrix.mul_sub, Matrix.mul_nonsing_inv _ hSdet,
          one_sub_negSchurComplement_mul_pslrApproxSum B hC_u m]
      have hsub : S⁻¹ - pslrApproxSum M C m = S⁻¹ * pslrError M C m := by
        rw [← hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mul]
      have hEm : pslrError M C m = ((-(1 / 2 : ℝ)) ^ (m + 1)) • 1 := by
        rw [pslrError_def, hMpow (m + 1), hCinv]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hsub, hSinv, hEm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
        hnorm_smul_one, abs_mul, abs_of_pos (by norm_num), abs_pow, abs_neg,
        abs_of_pos (by norm_num)]
  refine ⟨herr_norm, hdiff_norm, fun m _ ↦ ⟨?_, ?_⟩⟩
  · rw [herr_norm, herr_norm]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
    rw [pow_succ]; linarith
  · rw [hdiff_norm, hdiff_norm]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
    rw [pow_succ]; linarith

end Benchmarks

end

end Papers.arxiv_2404_06061
