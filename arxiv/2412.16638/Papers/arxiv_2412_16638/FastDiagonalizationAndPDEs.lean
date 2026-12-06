module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivo Dravins, Marcel Koch, Victoria Griehl, and Katharina Kormann, "Performance evaluation of
mixed-precision Runge--Kutta methods for the solution of partial differential equations",
arXiv:2412.16638 (v1), https://arxiv.org/abs/2412.16638. Original paper copyright (c) 2024
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.FastDiagonalization
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.TimeIntegration.SplitRungeKutta
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Dimensional Fast Diagonalization Preconditioner, Tensor Kernels, and PDE Test Cases

Formalization of Sections 3, 4, and 5 of Dravins, Koch, Griehl, and Kormann (`arXiv:2412.16638v1`),
covering:
- the 3D Kronecker-sum preconditioner `precon3D A B C`, its identification with
  `Matrix.kroneckerSum3 C B A`, the fast-diagonalization inverse formula
  `precon3D_inv_eq_conj_diagonal`, and the triple-tensor factorization `tensorFactors3D_prod` with
  pairwise commutativity of `T_L`, `T_M`, and `T_R`;
- 3D lexicographical grid indexing `lexIndex3D`, coordinatewise strided sweep formulas for
  `T_R`, `T_M`, and `T_L`, and exact integer division/remainder index extraction for the GPU/OpenMP
  `T_M` tensor kernel (`gpu_tpm_index_extraction`);
- the 3D heat equation manufactured solution (`heatForcing3D`, `heatExactSol3D`), homogeneous
  Dirichlet boundary conditions, PDE residual verification, and symmetric positive definiteness of
  the discrete 3D heat preconditioner (`heatPrecon3D`, `heatPrecon3D_posDef_and_isUnit`);
- the 3D linear advection equation (`advectionInit3D`, `advectionExactSol3D`), transport PDE
  verification, skew-symmetry of the periodic central-difference operator (`periodicAdvection1D`),
  invertibility of the 3D advection preconditioner (`advectionPrecon3D_isUnit`), and the small-`τ`
  conditioning limit `lim_{τ → 0} κ₂((I + τ P_K)⁻¹ (a I + τ M_K)) = 1`.

## Main declarations

- `precon3D`, `precon3D_eq_kroneckerSum3`, `precon3D_inv_eq_conj_diagonal`,
  `tensorFactors3D_prod`, `commute_tensorL_tensorM`, `commute_tensorL_tensorR`,
  `commute_tensorM_tensorR`.
- `lexIndex3D`, `val_lexIndex3D`, `tensorR_mulVec_lex`, `tensorM_mulVec_lex`,
  `tensorL_mulVec_lex`, `gpu_tpm_index_extraction`.
- `heatForcing3D`, `heatExactSol3D`, `heatExactSol3D_initial`, `heatExactSol3D_boundary`,
  `heatExactSol3D_pde`, `heatPrecon3D`, `heatPrecon3D_posDef_and_isUnit`.
- `advectionInit3D`, `advectionExactSol3D`, `advectionExactSol3D_initial`,
  `advectionExactSol3D_pde`, `periodicAdvection1D`, `periodicAdvection1D_two_eq_zero`,
  `periodicAdvection1D_skewSymmetric`, `advectionPrecon3D_isUnit`,
  `tendsto_preconditioned_l2CondNumber_zero`.

## Source correspondence

- `Sections/mixedRK.tex`: eq. `(preconbasic)` (`precon3D`, `precon3D_eq_kroneckerSum3`),
  eq. `(Pinvform)` (`precon3D_inv_eq_conj_diagonal`), and eq. `(TensorDecomp)`
  (`tensorFactors3D_prod`).
- `Sections/Ginkgo.tex`: strided tensor sweeps (`tensorR_mulVec_lex`, `tensorM_mulVec_lex`,
  `tensorL_mulVec_lex`) and Listing 1 (`lst:gpu-tpm`, `gpu_tpm_index_extraction`).
- `Sections/Results.tex`: 3D heat test case (`heatForcing3D`, `heatExactSol3D`, `heatPrecon3D`,
  `heatPrecon3D_posDef_and_isUnit`), 3D periodic advection test case (`advectionInit3D`,
  `advectionExactSol3D`, `periodicAdvection1D`, `periodicAdvection1D_skewSymmetric`,
  `advectionPrecon3D_isUnit`), and the `τ → 0` condition-number limit
  (`tendsto_preconditioned_l2CondNumber_zero`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_16638

open scoped Matrix Kronecker Matrix.Norms.L2Operator Topology

/-! ### Section 3: 3D Kronecker-Sum Preconditioner and Fast Diagonalization -/

section Preconditioner3D

/-- The 3D Kronecker-sum preconditioner
`P = I_n ⊗ I_n ⊗ A + I_n ⊗ B ⊗ I_n + C ⊗ I_n ⊗ I_n` on `(Fin n × Fin n) × Fin n`
(`Sections/mixedRK.tex`, eq. `(preconbasic)`). -/
@[nolint defsWithUnderscore]
def precon3D {n : ℕ} {R : Type*} [Semiring R] (A B C : Matrix (Fin n) (Fin n) R) :
    Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) R :=
  Matrix.kronRight (Fin n) (Fin n) A + Matrix.kronMiddle (Fin n) (Fin n) B +
    Matrix.kronLeft (Fin n) (Fin n) C

/-- Definitional unfolding of `precon3D`. -/
theorem precon3D_def {n : ℕ} {R : Type*} [Semiring R] (A B C : Matrix (Fin n) (Fin n) R) :
    precon3D A B C =
      Matrix.kronRight (Fin n) (Fin n) A + Matrix.kronMiddle (Fin n) (Fin n) B +
        Matrix.kronLeft (Fin n) (Fin n) C := by
  rfl

/-- Entrywise evaluation of `precon3D`. -/
@[simp, grind =]
theorem precon3D_apply {n : ℕ} {R : Type*} [Semiring R] (A B C : Matrix (Fin n) (Fin n) R)
    (i j : (Fin n × Fin n) × Fin n) :
    precon3D A B C i j =
      (if i.1 = j.1 then A i.2 j.2 else 0) +
        (if i.1.1 = j.1.1 ∧ i.2 = j.2 then B i.1.2 j.1.2 else 0) +
        (if i.1.2 = j.1.2 ∧ i.2 = j.2 then C i.1.1 j.1.1 else 0) := by
  simp [precon3D_def]

/-- Identification of `precon3D A B C` with the 3-factor Kronecker sum
`Matrix.kroneckerSum3 C B A` (`Sections/mixedRK.tex`, eq. `(preconbasic)`). -/
theorem precon3D_eq_kroneckerSum3 {n : ℕ} {R : Type*} [Semiring R]
    (A B C : Matrix (Fin n) (Fin n) R) :
    precon3D A B C = Matrix.kroneckerSum3 C B A := by
  rw [precon3D_def, Matrix.kroneckerSum3_eq_add_kron]
  abel

/-- **3D Fast Diagonalization Inverse Formula** (`Sections/mixedRK.tex`, eq. `(Pinvform)`):
given spectral decompositions `A = Q_A * diagonal lam_A * Q_A⁻¹`,
`B = Q_B * diagonal lam_B * Q_B⁻¹`, `C = Q_C * diagonal lam_C * Q_C⁻¹` with invertible
`Q_A, Q_B, Q_C` and nonvanishing eigenvalue sums `lam_C k + lam_B j + lam_A i ≠ 0`, `precon3D A B C`
is invertible and its inverse is
`((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A) * diagonal (...)⁻¹ * ((Q_C⁻¹ ⊗ₖ Q_B⁻¹) ⊗ₖ Q_A⁻¹)`. -/
theorem precon3D_inv_eq_conj_diagonal {n : ℕ} {K : Type*} [Field K]
    {A B C Q_A Q_B Q_C : Matrix (Fin n) (Fin n) K} {lam_A lam_B lam_C : Fin n → K}
    (hQ_A : IsUnit Q_A) (hQ_B : IsUnit Q_B) (hQ_C : IsUnit Q_C)
    (hA : A = Q_A * Matrix.diagonal lam_A * Q_A⁻¹)
    (hB : B = Q_B * Matrix.diagonal lam_B * Q_B⁻¹)
    (hC : C = Q_C * Matrix.diagonal lam_C * Q_C⁻¹)
    (hlam : ∀ i j k, lam_C k + lam_B j + lam_A i ≠ 0) :
    IsUnit (precon3D A B C) ∧
      (precon3D A B C)⁻¹ =
        ((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A) *
          (Matrix.diagonal fun x ↦ lam_C x.1.1 + lam_B x.1.2 + lam_A x.2)⁻¹ *
          ((Q_C⁻¹ ⊗ₖ Q_B⁻¹) ⊗ₖ Q_A⁻¹) := by
  have hlam' : ∀ k j i, lam_C k + lam_B j + lam_A i ≠ 0 := fun k j i ↦ hlam i j k
  have hdiag :
      (Matrix.diagonal fun x : (Fin n × Fin n) × Fin n ↦
        lam_C x.1.1 + lam_B x.1.2 + lam_A x.2)⁻¹ =
      Matrix.diagonal fun x : (Fin n × Fin n) × Fin n ↦
        (lam_C x.1.1 + lam_B x.1.2 + lam_A x.2)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun x : (Fin n × Fin n) × Fin n ↦
        (lam_C x.1.1 + lam_B x.1.2 + lam_A x.2)⁻¹ *
          (lam_C x.1.1 + lam_B x.1.2 + lam_A x.2)) = fun _ ↦ 1 := by
      ext ⟨⟨k, j⟩, i⟩
      exact inv_mul_cancel₀ (hlam i j k)
    rw [h1, Matrix.diagonal_one]
  rw [precon3D_eq_kroneckerSum3]
  refine ⟨Matrix.isUnit_kroneckerSum3_of_eig_ne_zero hQ_C hQ_B hQ_A hC hB hA hlam', ?_⟩
  rw [Matrix.kroneckerSum3_inv_eq_conj_diagonal hQ_C hQ_B hQ_A hC hB hA hlam', hdiag]

/-- Factorization of `(Q_C ⊗ₖ Q_B) ⊗ₖ Q_A` into the directional tensor operators `T_L`, `T_M`,
and `T_R` (`Sections/mixedRK.tex`, eq. `(TensorDecomp)`). -/
theorem tensorFactors3D_prod {n : ℕ} {R : Type*} [Semiring R]
    (Q_A Q_B Q_C : Matrix (Fin n) (Fin n) R) :
    (Q_C ⊗ₖ Q_B) ⊗ₖ Q_A =
      Matrix.kronLeft (Fin n) (Fin n) Q_C * Matrix.kronMiddle (Fin n) (Fin n) Q_B *
        Matrix.kronRight (Fin n) (Fin n) Q_A :=
  Matrix.kronecker_three_eq_mul Q_C Q_B Q_A

/-- `T_L` and `T_M` commute over any commutative semiring. -/
theorem commute_tensorL_tensorM {n : ℕ} {R : Type*} [CommSemiring R]
    (Q_C Q_B : Matrix (Fin n) (Fin n) R) :
    Commute (Matrix.kronLeft (Fin n) (Fin n) Q_C) (Matrix.kronMiddle (Fin n) (Fin n) Q_B) :=
  Matrix.commute_kronLeft_kronMiddle Q_C Q_B

/-- `T_L` and `T_R` commute over any commutative semiring. -/
theorem commute_tensorL_tensorR {n : ℕ} {R : Type*} [CommSemiring R]
    (Q_C Q_A : Matrix (Fin n) (Fin n) R) :
    Commute (Matrix.kronLeft (Fin n) (Fin n) Q_C) (Matrix.kronRight (Fin n) (Fin n) Q_A) :=
  Matrix.commute_kronLeft_kronRight Q_C Q_A

/-- `T_M` and `T_R` commute over any commutative semiring. -/
theorem commute_tensorM_tensorR {n : ℕ} {R : Type*} [CommSemiring R]
    (Q_B Q_A : Matrix (Fin n) (Fin n) R) :
    Commute (Matrix.kronMiddle (Fin n) (Fin n) Q_B) (Matrix.kronRight (Fin n) (Fin n) Q_A) :=
  Matrix.commute_kronMiddle_kronRight Q_B Q_A

end Preconditioner3D

/-! ### Section 4: Lexicographical Tensor Sweeps and GPU/OpenMP `T_M` Indexing -/

section TensorKernels

/-- 3D lexicographical grid index `(i, j, k) ↦ i + j * n + k * n ^ 2` in `Fin (n ^ 3)`
(`Sections/Ginkgo.tex`, line 47). -/
@[nolint defsWithUnderscore]
def lexIndex3D (n : ℕ) (i j k : Fin n) : Fin (n ^ 3) :=
  (Matrix.lexIndex3Equiv n n n ((k, j), i)).cast (by ring)

/-- Definitional unfolding of `lexIndex3D`. -/
theorem lexIndex3D_def (n : ℕ) (i j k : Fin n) :
    lexIndex3D n i j k = (Matrix.lexIndex3Equiv n n n ((k, j), i)).cast (by ring) := by
  rfl

/-- Underlying `ℕ`-valued formula `(lexIndex3D n i j k).1 = i.1 + j.1 * n + k.1 * n ^ 2`. -/
@[simp, grind =]
theorem val_lexIndex3D (n : ℕ) (i j k : Fin n) :
    (lexIndex3D n i j k).1 = i.1 + j.1 * n + k.1 * n ^ 2 :=
  Matrix.val_lexIndex3Equiv_cube n k j i

/-- Unit-stride `T_R` sweep formula `(T_R x)_{ijk} = ∑ q, Q_{i q} x_{q j k}`
(`Sections/Ginkgo.tex`, line 43). -/
theorem tensorR_mulVec_lex {n : ℕ} {R : Type*} [Semiring R]
    (Q : Matrix (Fin n) (Fin n) R) (x : Fin (n ^ 3) → R) (i j k : Fin n) :
    (Matrix.kronRight (Fin n) (Fin n) Q *ᵥ
        (fun p ↦ x (lexIndex3D n p.2 p.1.2 p.1.1))) ((k, j), i) =
      ∑ q : Fin n, Q i q * x (lexIndex3D n q j k) := by
  rw [Matrix.kronRight_mulVec_apply]

/-- `n`-stride `T_M` sweep formula `(T_M x)_{ijk} = ∑ q, Q_{j q} x_{i q k}`
(`Sections/Ginkgo.tex`, line 44). -/
theorem tensorM_mulVec_lex {n : ℕ} {R : Type*} [Semiring R]
    (Q : Matrix (Fin n) (Fin n) R) (x : Fin (n ^ 3) → R) (i j k : Fin n) :
    (Matrix.kronMiddle (Fin n) (Fin n) Q *ᵥ
        (fun p ↦ x (lexIndex3D n p.2 p.1.2 p.1.1))) ((k, j), i) =
      ∑ q : Fin n, Q j q * x (lexIndex3D n i q k) := by
  rw [Matrix.kronMiddle_mulVec_apply]

/-- `n^2`-stride `T_L` sweep formula `(T_L x)_{ijk} = ∑ q, Q_{k q} x_{i j q}`
(`Sections/Ginkgo.tex`, line 45). -/
theorem tensorL_mulVec_lex {n : ℕ} {R : Type*} [Semiring R]
    (Q : Matrix (Fin n) (Fin n) R) (x : Fin (n ^ 3) → R) (i j k : Fin n) :
    (Matrix.kronLeft (Fin n) (Fin n) Q *ᵥ
        (fun p ↦ x (lexIndex3D n p.2 p.1.2 p.1.1))) ((k, j), i) =
      ∑ q : Fin n, Q k q * x (lexIndex3D n i j q) := by
  rw [Matrix.kronLeft_mulVec_apply]

/-- Exact integer arithmetic verification of the GPU/OpenMP `T_M` index decoding and strided
loop offset (`Sections/Ginkgo.tex`, Listing 1, `lst:gpu-tpm`, lines 72--79). -/
theorem gpu_tpm_index_extraction {n : ℕ} (i j k q : Fin n) :
    let g := i.1 + j.1 * n + k.1 * n ^ 2
    g < n ^ 3 ∧
      g / n ^ 2 = k.1 ∧
      (g - k.1 * n ^ 2) / n = j.1 ∧
      (g - k.1 * n ^ 2) % n = i.1 ∧
      (k.1 * n ^ 2 + i.1) + q.1 * n = i.1 + q.1 * n + k.1 * n ^ 2 := by
  dsimp only
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ i)
  have hn2 : 0 < n ^ 2 := sq_pos_of_pos hn
  have hij : i.1 + j.1 * n < n ^ 2 := by
    calc
      i.1 + j.1 * n < n + j.1 * n := Nat.add_lt_add_right i.isLt _
      _ = (j.1 + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n j.isLt
      _ = n ^ 2 := (sq n).symm
  have hsub : i.1 + j.1 * n + k.1 * n ^ 2 - k.1 * n ^ 2 = i.1 + j.1 * n :=
    Nat.add_sub_cancel _ _
  refine ⟨?_, ?_, ?_, ?_, by ring⟩
  · simpa only [val_lexIndex3D] using (lexIndex3D n i j k).isLt
  · rw [Nat.add_mul_div_right _ _ hn2, Nat.div_eq_of_lt hij, Nat.zero_add]
  · rw [hsub, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  · rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

end TensorKernels

/-! ### Section 5: 3D Heat and Advection PDEs, Preconditioners, and Conditioning -/

section HeatEquation3D

/-- Right-hand side forcing `g(x) = sin(π x₀) sin(π x₁) sin(π x₂)` for the 3D heat equation on
`[0, 1]³` (`Sections/Results.tex`, line 17). -/
@[nolint defsWithUnderscore]
noncomputable def heatForcing3D (x : Fin 3 → ℝ) : ℝ :=
  Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2)

/-- Definitional unfolding of `heatForcing3D`. -/
theorem heatForcing3D_def (x : Fin 3 → ℝ) :
    heatForcing3D x =
      Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2) := by
  rfl

/-- Evaluation of `heatForcing3D`. -/
@[grind =]
theorem heatForcing3D_apply (x : Fin 3 → ℝ) :
    heatForcing3D x =
      Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2) := by
  rfl

/-- Analytical solution `u_a(x, t) = g(x) (1 - exp(-3 π² t)) / (3 π²)` for the 3D heat equation
(`Sections/Results.tex`, line 19). -/
@[nolint defsWithUnderscore]
noncomputable def heatExactSol3D (x : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  heatForcing3D x * ((1 - Real.exp (-3 * Real.pi ^ 2 * t)) / (3 * Real.pi ^ 2))

/-- Definitional unfolding of `heatExactSol3D`. -/
theorem heatExactSol3D_def (x : Fin 3 → ℝ) (t : ℝ) :
    heatExactSol3D x t =
      heatForcing3D x * ((1 - Real.exp (-3 * Real.pi ^ 2 * t)) / (3 * Real.pi ^ 2)) := by
  rfl

/-- Evaluation of `heatExactSol3D`. -/
@[grind =]
theorem heatExactSol3D_apply (x : Fin 3 → ℝ) (t : ℝ) :
    heatExactSol3D x t =
      heatForcing3D x * ((1 - Real.exp (-3 * Real.pi ^ 2 * t)) / (3 * Real.pi ^ 2)) := by
  rfl

/-- Initial condition `u_a(x, 0) = 0` (`Sections/Results.tex`, line 17). -/
theorem heatExactSol3D_initial (x : Fin 3 → ℝ) : heatExactSol3D x 0 = 0 := by
  simp [heatExactSol3D_apply]

/-- Homogeneous Dirichlet boundary condition `u_a(x, t) = 0` whenever `x_m = 0` or `x_m = 1`
(`Sections/Results.tex`, line 15). -/
theorem heatExactSol3D_boundary {x : Fin 3 → ℝ} {m : Fin 3} (hm : x m = 0 ∨ x m = 1) (t : ℝ) :
    heatExactSol3D x t = 0 := by
  have hsin : Real.sin (Real.pi * x m) = 0 := by
    rcases hm with h0 | h1
    · simp [h0]
    · simp [h1]
  fin_cases m <;> simp_all [heatExactSol3D_apply, heatForcing3D_apply]

private lemma deriv_const_mul_sin_pi (c s : ℝ) :
    deriv (fun r : ℝ ↦ c * Real.sin (Real.pi * r)) s = c * (Real.pi * Real.cos (Real.pi * s)) := by
  have h1 : HasDerivAt (fun r : ℝ ↦ Real.pi * r) Real.pi s := by
    simpa using (hasDerivAt_id s).const_mul Real.pi
  have h2 : HasDerivAt (fun r : ℝ ↦ Real.sin (Real.pi * r)) (Real.cos (Real.pi * s) * Real.pi) s :=
    (Real.hasDerivAt_sin (Real.pi * s)).comp s h1
  have h3 : HasDerivAt (fun r : ℝ ↦ c * Real.sin (Real.pi * r))
      (c * (Real.cos (Real.pi * s) * Real.pi)) s :=
    h2.const_mul c
  rw [h3.deriv]
  ring

private lemma iteratedDeriv_two_const_mul_sin_pi (c s : ℝ) :
    iteratedDeriv 2 (fun r : ℝ ↦ c * Real.sin (Real.pi * r)) s =
      -(Real.pi ^ 2) * (c * Real.sin (Real.pi * s)) := by
  have hfn1 : deriv (fun r : ℝ ↦ c * Real.sin (Real.pi * r)) =
      fun r : ℝ ↦ (c * Real.pi) * Real.cos (Real.pi * r) := by
    ext r
    rw [deriv_const_mul_sin_pi]
    ring
  have h1 : HasDerivAt (fun r : ℝ ↦ Real.pi * r) Real.pi s := by
    simpa using (hasDerivAt_id s).const_mul Real.pi
  have h2 : HasDerivAt (fun r : ℝ ↦ Real.cos (Real.pi * r))
      (-Real.sin (Real.pi * s) * Real.pi) s :=
    (Real.hasDerivAt_cos (Real.pi * s)).comp s h1
  have h3 : HasDerivAt (fun r : ℝ ↦ (c * Real.pi) * Real.cos (Real.pi * r))
      ((c * Real.pi) * (-Real.sin (Real.pi * s) * Real.pi)) s :=
    h2.const_mul (c * Real.pi)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfn1, h3.deriv]
  ring

/-- Verification that `heatExactSol3D` solves the 3D forced heat equation
`∂_t u - Δ u = g` everywhere on `ℝ³ × ℝ` (`Sections/Results.tex`, line 15). -/
theorem heatExactSol3D_pde (x : Fin 3 → ℝ) (t : ℝ) :
    deriv (heatExactSol3D x) t -
        ∑ m : Fin 3, iteratedDeriv 2 (fun s ↦ heatExactSol3D (Function.update x m s) t) (x m) =
      heatForcing3D x := by
  have hden : 3 * Real.pi ^ 2 ≠ 0 := by positivity
  have ht1 : HasDerivAt (fun τ : ℝ ↦ -3 * Real.pi ^ 2 * τ) (-3 * Real.pi ^ 2 * 1) t :=
    (hasDerivAt_id t).const_mul (-3 * Real.pi ^ 2)
  have ht2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-3 * Real.pi ^ 2 * τ))
      (Real.exp (-3 * Real.pi ^ 2 * t) * (-3 * Real.pi ^ 2 * 1)) t :=
    (Real.hasDerivAt_exp (-3 * Real.pi ^ 2 * t)).comp t ht1
  have ht3 : HasDerivAt
      (fun τ : ℝ ↦ heatForcing3D x * ((1 - Real.exp (-3 * Real.pi ^ 2 * τ)) / (3 * Real.pi ^ 2)))
      (heatForcing3D x * (-(Real.exp (-3 * Real.pi ^ 2 * t) * (-3 * Real.pi ^ 2 * 1)) /
        (3 * Real.pi ^ 2))) t :=
    ((ht2.const_sub 1).div_const (3 * Real.pi ^ 2)).const_mul (heatForcing3D x)
  have hdt : deriv (heatExactSol3D x) t = heatForcing3D x * Real.exp (-3 * Real.pi ^ 2 * t) := by
    change deriv (fun τ ↦ heatExactSol3D x τ) t = _
    simp_rw [heatExactSol3D_def]
    rw [ht3.deriv]
    field_simp
  let φ : ℝ := (1 - Real.exp (-3 * Real.pi ^ 2 * t)) / (3 * Real.pi ^ 2)
  have h0 : iteratedDeriv 2 (fun s ↦ heatExactSol3D (Function.update x 0 s) t) (x 0) =
      -(Real.pi ^ 2) * heatExactSol3D x t := by
    have hfun : (fun s ↦ heatExactSol3D (Function.update x 0 s) t) =
        fun s ↦ (Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2) * φ) *
          Real.sin (Real.pi * s) := by
      ext s
      simp only [heatExactSol3D_def, heatForcing3D_def, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), φ]
      ring
    rw [hfun, iteratedDeriv_two_const_mul_sin_pi]
    simp only [heatExactSol3D_def, heatForcing3D_def, φ]
    ring
  have h1 : iteratedDeriv 2 (fun s ↦ heatExactSol3D (Function.update x 1 s) t) (x 1) =
      -(Real.pi ^ 2) * heatExactSol3D x t := by
    have hfun : (fun s ↦ heatExactSol3D (Function.update x 1 s) t) =
        fun s ↦ (Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 2) * φ) *
          Real.sin (Real.pi * s) := by
      ext s
      simp only [heatExactSol3D_def, heatForcing3D_def, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), φ]
      ring
    rw [hfun, iteratedDeriv_two_const_mul_sin_pi]
    simp only [heatExactSol3D_def, heatForcing3D_def, φ]
    ring
  have h2 : iteratedDeriv 2 (fun s ↦ heatExactSol3D (Function.update x 2 s) t) (x 2) =
      -(Real.pi ^ 2) * heatExactSol3D x t := by
    have hfun : (fun s ↦ heatExactSol3D (Function.update x 2 s) t) =
        fun s ↦ (Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * φ) *
          Real.sin (Real.pi * s) := by
      ext s
      simp only [heatExactSol3D_def, heatForcing3D_def, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), φ]
      ring
    rw [hfun, iteratedDeriv_two_const_mul_sin_pi]
    simp only [heatExactSol3D_def, heatForcing3D_def, φ]
    ring
  rw [Fin.sum_univ_three, h0, h1, h2, hdt, heatExactSol3D_def]
  have hcancel : (3 * Real.pi ^ 2) *
      ((1 - Real.exp (-3 * Real.pi ^ 2 * t)) / (3 * Real.pi ^ 2)) =
      1 - Real.exp (-3 * Real.pi ^ 2 * t) :=
    mul_div_cancel₀ _ hden
  calc
    heatForcing3D x * Real.exp (-3 * Real.pi ^ 2 * t) -
        (-(Real.pi ^ 2) * (heatForcing3D x *
          ((1 - Real.exp (-3 * Real.pi ^ 2 * t)) / (3 * Real.pi ^ 2))) +
          -(Real.pi ^ 2) * (heatForcing3D x *
            ((1 - Real.exp (-3 * Real.pi ^ 2 * t)) / (3 * Real.pi ^ 2))) +
          -(Real.pi ^ 2) * (heatForcing3D x *
            ((1 - Real.exp (-3 * Real.pi ^ 2 * t)) / (3 * Real.pi ^ 2))))
      = heatForcing3D x * Real.exp (-3 * Real.pi ^ 2 * t) +
          heatForcing3D x * ((3 * Real.pi ^ 2) *
            ((1 - Real.exp (-3 * Real.pi ^ 2 * t)) / (3 * Real.pi ^ 2))) := by ring
    _ = heatForcing3D x * Real.exp (-3 * Real.pi ^ 2 * t) +
          heatForcing3D x * (1 - Real.exp (-3 * Real.pi ^ 2 * t)) := by rw [hcancel]
    _ = heatForcing3D x := by ring

/-- 3D finite-difference heat preconditioner `precon3D (1 + τ L) (τ L) (τ L)` where
`L = Matrix.dirichletLaplacian1D n h = (1 / h ^ 2) • Matrix.poissonTridiag n`
(`Sections/Results.tex`, lines 23--25). -/
@[nolint defsWithUnderscore]
noncomputable def heatPrecon3D (n : ℕ) (τ h : ℝ) :
    Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) ℝ :=
  precon3D (1 + τ • Matrix.dirichletLaplacian1D n h)
    (τ • Matrix.dirichletLaplacian1D n h) (τ • Matrix.dirichletLaplacian1D n h)

/-- Definitional unfolding of `heatPrecon3D`. -/
theorem heatPrecon3D_def (n : ℕ) (τ h : ℝ) :
    heatPrecon3D n τ h =
      precon3D (1 + τ • Matrix.dirichletLaplacian1D n h)
        (τ • Matrix.dirichletLaplacian1D n h) (τ • Matrix.dirichletLaplacian1D n h) := by
  rfl

/-- For every `0 < τ` and `h ≠ 0`, `heatPrecon3D n τ h` is symmetric positive definite and
invertible (`Sections/Results.tex`, lines 23--25; `Sections/mixedRK.tex`, line 268). -/
theorem heatPrecon3D_posDef_and_isUnit (n : ℕ) {τ h : ℝ} (hτ : 0 < τ) (hh : h ≠ 0) :
    (heatPrecon3D n τ h).PosDef ∧ IsUnit (heatPrecon3D n τ h) := by
  have hL : (Matrix.dirichletLaplacian1D n h).PosDef := Matrix.posDef_dirichletLaplacian1D n hh
  have hτL : (τ • Matrix.dirichletLaplacian1D n h).PosDef := hL.smul hτ
  have hpos : (heatPrecon3D n τ h).PosDef := by
    rw [heatPrecon3D_def, precon3D_eq_kroneckerSum3]
    exact Matrix.PosDef.kroneckerSum3_of_posSemidef_left_posDef hτL.posSemidef hτL.posSemidef
      (Matrix.PosDef.one.add hτL)
  exact ⟨hpos, Matrix.isUnit_iff_isUnit_det _ |>.mpr hpos.det_pos.ne'.isUnit⟩

end HeatEquation3D

section AdvectionEquation3D

/-- Gaussian initial profile `u(x) = exp(-100 ((x₀ - 1/2)² + (x₁ - 1/2)² + (x₂ - 1/2)²))` for
the 3D advection test case (`Sections/Results.tex`, line 34). -/
@[nolint defsWithUnderscore]
noncomputable def advectionInit3D (x : Fin 3 → ℝ) : ℝ :=
  Real.exp (-100 * ((x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2 + (x 2 - 1 / 2) ^ 2))

/-- Definitional unfolding of `advectionInit3D`. -/
theorem advectionInit3D_def (x : Fin 3 → ℝ) :
    advectionInit3D x =
      Real.exp (-100 * ((x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2 + (x 2 - 1 / 2) ^ 2)) := by
  rfl

/-- Evaluation of `advectionInit3D`. -/
@[grind =]
theorem advectionInit3D_apply (x : Fin 3 → ℝ) :
    advectionInit3D x =
      Real.exp (-100 * ((x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2 + (x 2 - 1 / 2) ^ 2)) := by
  rfl

/-- Exact traveling-wave solution `u(x, t) = u₀(x - t · (1, 1, 1))` of the 3D linear advection
equation (`Sections/Results.tex`, lines 30--34). -/
@[nolint defsWithUnderscore]
noncomputable def advectionExactSol3D (x : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  advectionInit3D (fun m ↦ x m - t)

/-- Definitional unfolding of `advectionExactSol3D`. -/
theorem advectionExactSol3D_def (x : Fin 3 → ℝ) (t : ℝ) :
    advectionExactSol3D x t = advectionInit3D (fun m ↦ x m - t) := by
  rfl

/-- Evaluation of `advectionExactSol3D`. -/
@[grind =]
theorem advectionExactSol3D_apply (x : Fin 3 → ℝ) (t : ℝ) :
    advectionExactSol3D x t = advectionInit3D (fun m ↦ x m - t) := by
  rfl

/-- Initial condition `u(x, 0) = u₀(x)` (`Sections/Results.tex`, line 34). -/
theorem advectionExactSol3D_initial (x : Fin 3 → ℝ) :
    advectionExactSol3D x 0 = advectionInit3D x := by
  simp [advectionExactSol3D_apply]

private lemma deriv_exp_neg100_shift_sub (a b s : ℝ) :
    deriv (fun r : ℝ ↦ Real.exp (-100 * ((r - a) ^ 2 + b))) s =
      Real.exp (-100 * ((s - a) ^ 2 + b)) * (-200 * (s - a)) := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r - a) 1 s := (hasDerivAt_id s).sub_const a
  have h2 : HasDerivAt (fun r : ℝ ↦ (r - a) ^ 2 + b) (2 * (s - a) ^ (2 - 1) * 1) s :=
    (h1.pow 2).add_const b
  have h3 : HasDerivAt (fun r : ℝ ↦ -100 * ((r - a) ^ 2 + b))
      (-100 * (2 * (s - a) ^ (2 - 1) * 1)) s :=
    h2.const_mul (-100)
  have h4 : HasDerivAt (fun r : ℝ ↦ Real.exp (-100 * ((r - a) ^ 2 + b)))
      (Real.exp (-100 * ((s - a) ^ 2 + b)) * (-100 * (2 * (s - a) ^ (2 - 1) * 1))) s :=
    HasDerivAt.comp (h₂ := Real.exp) s (Real.hasDerivAt_exp (-100 * ((s - a) ^ 2 + b))) h3
  rw [h4.deriv]
  ring

/-- Verification that `advectionExactSol3D` solves the 3D advection equation
`∂_t u + ∂_{x₀} u + ∂_{x₁} u + ∂_{x₂} u = 0` (`Sections/Results.tex`, line 30). -/
theorem advectionExactSol3D_pde (x : Fin 3 → ℝ) (t : ℝ) :
    deriv (advectionExactSol3D x) t +
        ∑ m : Fin 3, deriv (fun s ↦ advectionExactSol3D (Function.update x m s) t) (x m) =
      0 := by
  let a₀ : ℝ := x 0 - 1 / 2
  let a₁ : ℝ := x 1 - 1 / 2
  let a₂ : ℝ := x 2 - 1 / 2
  let q : ℝ → ℝ := fun τ ↦ -100 * ((a₀ - τ) ^ 2 + (a₁ - τ) ^ 2 + (a₂ - τ) ^ 2)
  have hq0 : HasDerivAt (fun τ : ℝ ↦ a₀ - τ) (-1) t := (hasDerivAt_id t).const_sub a₀
  have hq1 : HasDerivAt (fun τ : ℝ ↦ a₁ - τ) (-1) t := (hasDerivAt_id t).const_sub a₁
  have hq2 : HasDerivAt (fun τ : ℝ ↦ a₂ - τ) (-1) t := (hasDerivAt_id t).const_sub a₂
  have hq : HasDerivAt q
      (-100 * ((2 * (a₀ - t) ^ (2 - 1) * (-1) + 2 * (a₁ - t) ^ (2 - 1) * (-1)) +
        2 * (a₂ - t) ^ (2 - 1) * (-1))) t :=
    (((hq0.pow 2).add (hq1.pow 2)).add (hq2.pow 2)).const_mul (-100)
  have hexp : HasDerivAt (fun τ ↦ Real.exp (q τ))
      (Real.exp (q t) *
        (-100 * ((2 * (a₀ - t) ^ (2 - 1) * (-1) + 2 * (a₁ - t) ^ (2 - 1) * (-1)) +
          2 * (a₂ - t) ^ (2 - 1) * (-1)))) t :=
    HasDerivAt.comp (h₂ := Real.exp) t (Real.hasDerivAt_exp (q t)) hq
  have hfn_t : (fun τ ↦ advectionExactSol3D x τ) = fun τ ↦ Real.exp (q τ) := by
    ext τ
    simp only [advectionExactSol3D_def, advectionInit3D_def, q, a₀, a₁, a₂]
    ring_nf
  have hdt : deriv (advectionExactSol3D x) t =
      advectionExactSol3D x t * (200 * ((a₀ - t) + (a₁ - t) + (a₂ - t))) := by
    change deriv (fun τ ↦ advectionExactSol3D x τ) t = _
    rw [hfn_t, hexp.deriv]
    simp only [advectionExactSol3D_def, advectionInit3D_def, q, a₀, a₁, a₂]
    have hexp_eq : Real.exp (-100 * ((x 0 - 1 / 2 - t) ^ 2 + (x 1 - 1 / 2 - t) ^ 2 +
        (x 2 - 1 / 2 - t) ^ 2)) =
        Real.exp (-100 * ((x 0 - t - 1 / 2) ^ 2 + (x 1 - t - 1 / 2) ^ 2 +
          (x 2 - t - 1 / 2) ^ 2)) := by
      congr 1; ring
    rw [hexp_eq]
    ring
  have hd0 : deriv (fun s ↦ advectionExactSol3D (Function.update x 0 s) t) (x 0) =
      advectionExactSol3D x t * (-200 * (a₀ - t)) := by
    have hfun : (fun s ↦ advectionExactSol3D (Function.update x 0 s) t) =
        fun s ↦ Real.exp (-100 * ((s - (t + 1 / 2)) ^ 2 + ((a₁ - t) ^ 2 + (a₂ - t) ^ 2))) := by
      ext s
      simp only [advectionExactSol3D_def, advectionInit3D_def, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), a₁, a₂]
      ring_nf
    rw [hfun, deriv_exp_neg100_shift_sub]
    simp only [advectionExactSol3D_def, advectionInit3D_def, a₀, a₁, a₂]
    have hexp_eq : Real.exp (-100 * ((x 0 - (t + 1 / 2)) ^ 2 +
        ((x 1 - 1 / 2 - t) ^ 2 + (x 2 - 1 / 2 - t) ^ 2))) =
        Real.exp (-100 * ((x 0 - t - 1 / 2) ^ 2 + (x 1 - t - 1 / 2) ^ 2 +
          (x 2 - t - 1 / 2) ^ 2)) := by
      congr 1; ring
    rw [hexp_eq]
    ring
  have hd1 : deriv (fun s ↦ advectionExactSol3D (Function.update x 1 s) t) (x 1) =
      advectionExactSol3D x t * (-200 * (a₁ - t)) := by
    have hfun : (fun s ↦ advectionExactSol3D (Function.update x 1 s) t) =
        fun s ↦ Real.exp (-100 * ((s - (t + 1 / 2)) ^ 2 + ((a₀ - t) ^ 2 + (a₂ - t) ^ 2))) := by
      ext s
      simp only [advectionExactSol3D_def, advectionInit3D_def, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), a₀, a₂]
      ring_nf
    rw [hfun, deriv_exp_neg100_shift_sub]
    simp only [advectionExactSol3D_def, advectionInit3D_def, a₀, a₁, a₂]
    have hexp_eq : Real.exp (-100 * ((x 1 - (t + 1 / 2)) ^ 2 +
        ((x 0 - 1 / 2 - t) ^ 2 + (x 2 - 1 / 2 - t) ^ 2))) =
        Real.exp (-100 * ((x 0 - t - 1 / 2) ^ 2 + (x 1 - t - 1 / 2) ^ 2 +
          (x 2 - t - 1 / 2) ^ 2)) := by
      congr 1; ring
    rw [hexp_eq]
    ring
  have hd2 : deriv (fun s ↦ advectionExactSol3D (Function.update x 2 s) t) (x 2) =
      advectionExactSol3D x t * (-200 * (a₂ - t)) := by
    have hfun : (fun s ↦ advectionExactSol3D (Function.update x 2 s) t) =
        fun s ↦ Real.exp (-100 * ((s - (t + 1 / 2)) ^ 2 + ((a₀ - t) ^ 2 + (a₁ - t) ^ 2))) := by
      ext s
      simp only [advectionExactSol3D_def, advectionInit3D_def, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), a₀, a₁]
      ring_nf
    rw [hfun, deriv_exp_neg100_shift_sub]
    simp only [advectionExactSol3D_def, advectionInit3D_def, a₀, a₁, a₂]
    have hexp_eq : Real.exp (-100 * ((x 2 - (t + 1 / 2)) ^ 2 +
        ((x 0 - 1 / 2 - t) ^ 2 + (x 1 - 1 / 2 - t) ^ 2))) =
        Real.exp (-100 * ((x 0 - t - 1 / 2) ^ 2 + (x 1 - t - 1 / 2) ^ 2 +
          (x 2 - t - 1 / 2) ^ 2)) := by
      congr 1; ring
    rw [hexp_eq]
    ring
  rw [Fin.sum_univ_three, hdt, hd0, hd1, hd2]
  ring

/-- 1D periodic central-difference operator `Tridiag(-1, 0, 1) + K^{(B)} ∈ ℝ^{n × n}`
(`Sections/Results.tex`, line 41), written literally as the sum of `Tridiag(-1, 0, 1)` and the
periodic wrap matrix `K^{(B)}` with `K^{(B)}_{0, n-1} = -1` and `K^{(B)}_{n-1, 0} = 1`. -/
@[nolint defsWithUnderscore]
def periodicAdvection1D (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (if i.1 + 1 = j.1 then (1 : ℝ) else 0) +
      (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) +
      (if i.1 = 0 ∧ j.1 + 1 = n then (-1 : ℝ) else 0) +
      (if j.1 = 0 ∧ i.1 + 1 = n then (1 : ℝ) else 0)

/-- Definitional unfolding of `periodicAdvection1D`. -/
theorem periodicAdvection1D_def (n : ℕ) :
    periodicAdvection1D n =
      Matrix.of fun i j ↦
        (if i.1 + 1 = j.1 then (1 : ℝ) else 0) +
          (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) +
          (if i.1 = 0 ∧ j.1 + 1 = n then (-1 : ℝ) else 0) +
          (if j.1 = 0 ∧ i.1 + 1 = n then (1 : ℝ) else 0) := by
  rfl

/-- Entry formula for `periodicAdvection1D`. -/
@[simp, grind =]
theorem periodicAdvection1D_apply (n : ℕ) (i j : Fin n) :
    periodicAdvection1D n i j =
      (if i.1 + 1 = j.1 then (1 : ℝ) else 0) +
        (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) +
        (if i.1 = 0 ∧ j.1 + 1 = n then (-1 : ℝ) else 0) +
        (if j.1 = 0 ∧ i.1 + 1 = n then (1 : ℝ) else 0) := by
  rfl

/-- At the degenerate grid size `n = 2`, `Tridiag(-1, 0, 1) + K^{(B)}` cancels identically
to `0`. -/
theorem periodicAdvection1D_two_eq_zero : periodicAdvection1D 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [periodicAdvection1D_apply]

/-- `periodicAdvection1D n` is skew-symmetric for every `n : ℕ`. -/
theorem periodicAdvection1D_skewSymmetric (n : ℕ) :
    (periodicAdvection1D n)ᵀ = -periodicAdvection1D n := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, periodicAdvection1D_apply]
  split_ifs <;> ring

/-- Nonsingularity of the 3D advection preconditioner `precon3D (1 + S) S S` with
`S = (τ / (2 * h)) • periodicAdvection1D n` for every `n : ℕ` and `τ, h : ℝ`
(`Sections/Results.tex`, lines 38--40). -/
theorem advectionPrecon3D_isUnit (n : ℕ) (τ h : ℝ) :
    let S := (τ / (2 * h)) • periodicAdvection1D n
    IsUnit (precon3D (1 + S) S S) := by
  dsimp only
  set S := (τ / (2 * h)) • periodicAdvection1D n
  have hS : Sᴴ = -S := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [S, Matrix.transpose_smul, periodicAdvection1D_skewSymmetric, smul_neg]
  rw [precon3D_eq_kroneckerSum3]
  exact Matrix.isUnit_kroneckerSum3_one_add_skewHermitian hS hS hS

/-- **Small-`τ` conditioning limit** (`Sections/Results.tex`, line 186): for fixed `n ≥ 1` and
`a ≠ 0`, the `ℓ²` condition number of the preconditioned system `(I + τ P_K)⁻¹ (a I + τ M_K)`
converges to `1` as `τ → 0`. -/
theorem tendsto_preconditioned_l2CondNumber_zero {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ≠ 0)
    (M_K P_K : Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) ℝ) :
    Filter.Tendsto
      (fun τ : ℝ ↦ ((1 + τ • P_K)⁻¹ * (a • 1 + τ • M_K)).l2CondNumber)
      (𝓝 0) (𝓝 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (by omega))
  exact Matrix.tendsto_l2CondNumber_leftPrecond_zero ha M_K P_K

end AdvectionEquation3D

end Papers.arxiv_2412_16638
