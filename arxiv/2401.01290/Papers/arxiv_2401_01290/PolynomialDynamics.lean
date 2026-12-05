module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Padovan, Blaine Vollmer, Daniel J.
   Bodony, "Data-driven model reduction via non-intrusive optimization of projection operators
   and reduced-order dynamics", arXiv:2401.01290 (v1), https://arxiv.org/abs/2401.01290, DOI:
   https://doi.org/10.1137/24m1628414. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Polynomial Reduced-Order Dynamics, Tensor Matricization, and Matrix Least Squares

This module formalizes polynomial reduced-order drift parameterizations, mode-1 matricizations of
third- and fourth-order tensors, and general matrix Frobenius/Tikhonov least-squares normal
equations and Moore–Penrose (`Matrix.pinv`) global optimality from Sections 2.2, 2.4, 3, and 4 of
`manuscript.tex` (`arXiv:2401.01290v1`, Padovan, Vollmer, and Bodony)
under standard Lean axioms.

## Main declarations

- **Polynomial reduced-order dynamics**:
  `quadTensorContract`, `quadTensorContract_smul_right`, `bilinTensorContract`,
  `cubicTensorContract`, `cubicTensorContract_smul_right`, `quadReducedDrift`,
  `cubicReducedDrift`.
- **Mode-1 tensor matricizations**:
  `tensor3Matricize`, `tensor3MatricizeEquiv`, `tensor3Matricize_mulVec_eq_quadTensorContract`,
  `sum_sq_eq_trace_transpose_mul_tensor3Matricize`, `tensor4Matricize`, `tensor4MatricizeEquiv`,
  `tensor4Matricize_mulVec_eq_cubicTensorContract`,
  `sum_sq_eq_trace_transpose_mul_tensor4Matricize`.
- **Matrix Frobenius/Tikhonov normal equations and Moore–Penrose global optimality**:
  `trace_transpose_mul_self_eq_sum_sq`, `trace_sub_mul_add_penalty_expansion`,
  `forall_le_trace_sub_mul_add_penalty_iff`, `posDef_mul_transpose_add_of_posDef`,
  `forall_le_trace_sub_mul_add_penalty_iff_eq_inv`,
  `existsUnique_minimizer_trace_sub_mul_add_penalty`, `mul_pinv_mul_self_transpose`,
  `trace_sub_mul_pinv_le`.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.01290v1`):
  - `\label{subsec:non_intrusive_models}`, `\eqref{eq:fr}` (lines 212–219):
    `quadTensorContract`, `bilinTensorContract`, `quadReducedDrift`.
  - `\label{sec:toy_model}` (lines 453–461): `tensor3Matricize`, `tensor3MatricizeEquiv`,
    `sum_sq_eq_trace_transpose_mul_tensor3Matricize`.
  - `\label{sec:cgl}`, `\eqref{eq:cgl_discrete}` (lines 545–553, 593–595):
    `cubicTensorContract`, `cubicReducedDrift`, `tensor4Matricize`, `tensor4MatricizeEquiv`,
    `tensor4Matricize_mulVec_eq_cubicTensorContract`,
    `sum_sq_eq_trace_transpose_mul_tensor4Matricize`.
  - `\label{subsec:connection}`, `\eqref{eq:opt_problem_opinf}` (lines 355–362):
    `forall_le_trace_sub_mul_add_penalty_iff`, `forall_le_trace_sub_mul_add_penalty_iff_eq_inv`,
    `existsUnique_minimizer_trace_sub_mul_add_penalty`, `mul_pinv_mul_self_transpose`,
    `trace_sub_mul_pinv_le`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2401_01290

/-! ### 1. Polynomial Reduced-Order Dynamics -/

section PolynomialDynamics

variable {r m : Type*} [Fintype r] [Fintype m]

/-- Quadratic third-order tensor contraction $(\mathbf{H}_r : \hat{\mathbf{z}}
\hat{\mathbf{z}}^{\mathsf{T}})_a = \sum_{b, c} H_{a,b,c} z_b z_c$. -/
def quadTensorContract (H : r → r → r → ℝ) (z : r → ℝ) : r → ℝ :=
  fun a ↦ ∑ b, ∑ c, H a b c * z b * z c

/-- Definitional expansion of `quadTensorContract`. -/
theorem quadTensorContract_def (H : r → r → r → ℝ) (z : r → ℝ) :
    quadTensorContract H z = fun a ↦ ∑ b, ∑ c, H a b c * z b * z c := by rfl

@[simp, grind =] theorem quadTensorContract_apply (H : r → r → r → ℝ) (z : r → ℝ) (a : r) :
    quadTensorContract H z a = ∑ b, ∑ c, H a b c * z b * z c := by rfl

@[simp, grind =] theorem quadTensorContract_zero_left (z : r → ℝ) :
    quadTensorContract (0 : r → r → r → ℝ) z = 0 := by ext a; simp

@[simp, grind =] theorem quadTensorContract_zero_right (H : r → r → r → ℝ) :
    quadTensorContract H (0 : r → ℝ) = 0 := by ext a; simp

/-- Quadratic homogeneity of `quadTensorContract` in the state argument. -/
theorem quadTensorContract_smul_right (H : r → r → r → ℝ) (α : ℝ) (z : r → ℝ) :
    quadTensorContract H (α • z) = (α ^ 2) • quadTensorContract H z := by
  ext a; simp only [quadTensorContract_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bilinear state–input third-order tensor contraction
$(\mathbf{L}_r : \hat{\mathbf{z}} \mathbf{u}^{\mathsf{T}})_a = \sum_{b, c} L_{a,b,c} z_b u_c$. -/
def bilinTensorContract (L : r → r → m → ℝ) (z : r → ℝ) (u : m → ℝ) : r → ℝ :=
  fun a ↦ ∑ b, ∑ c, L a b c * z b * u c

/-- Definitional expansion of `bilinTensorContract`. -/
theorem bilinTensorContract_def (L : r → r → m → ℝ) (z : r → ℝ) (u : m → ℝ) :
    bilinTensorContract L z u = fun a ↦ ∑ b, ∑ c, L a b c * z b * u c := by rfl

@[simp, grind =] theorem bilinTensorContract_apply (L : r → r → m → ℝ) (z : r → ℝ) (u : m → ℝ)
    (a : r) : bilinTensorContract L z u a = ∑ b, ∑ c, L a b c * z b * u c := by rfl

@[simp, grind =] theorem bilinTensorContract_zero_left (z : r → ℝ) (u : m → ℝ) :
    bilinTensorContract (0 : r → r → m → ℝ) z u = 0 := by ext a; simp

@[simp, grind =] theorem bilinTensorContract_zero_z (L : r → r → m → ℝ) (u : m → ℝ) :
    bilinTensorContract L (0 : r → ℝ) u = 0 := by ext a; simp

@[simp, grind =] theorem bilinTensorContract_zero_u (L : r → r → m → ℝ) (z : r → ℝ) :
    bilinTensorContract L z (0 : m → ℝ) = 0 := by ext a; simp

/-- Cubic fourth-order tensor contraction $(\mathbf{K} : (\mathbf{z}^{\otimes 3}))_a =
\sum_{b, c, d} K_{a,b,c,d} z_b z_c z_d$. -/
def cubicTensorContract (K : r → r → r → r → ℝ) (z : r → ℝ) : r → ℝ :=
  fun a ↦ ∑ b, ∑ c, ∑ d, K a b c d * z b * z c * z d

/-- Definitional expansion of `cubicTensorContract`. -/
theorem cubicTensorContract_def (K : r → r → r → r → ℝ) (z : r → ℝ) :
    cubicTensorContract K z = fun a ↦ ∑ b, ∑ c, ∑ d, K a b c d * z b * z c * z d := by rfl

@[simp, grind =] theorem cubicTensorContract_apply (K : r → r → r → r → ℝ) (z : r → ℝ) (a : r) :
    cubicTensorContract K z a = ∑ b, ∑ c, ∑ d, K a b c d * z b * z c * z d := by rfl

@[simp, grind =] theorem cubicTensorContract_zero_left (z : r → ℝ) :
    cubicTensorContract (0 : r → r → r → r → ℝ) z = 0 := by ext a; simp

@[simp, grind =] theorem cubicTensorContract_zero_right (K : r → r → r → r → ℝ) :
    cubicTensorContract K (0 : r → ℝ) = 0 := by ext a; simp

/-- Cubic homogeneity of `cubicTensorContract` in the state argument. -/
theorem cubicTensorContract_smul_right (K : r → r → r → r → ℝ) (α : ℝ) (z : r → ℝ) :
    cubicTensorContract K (α • z) = (α ^ 3) • cubicTensorContract K z := by
  ext a; simp only [cubicTensorContract_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic-linear reduced-order drift $\overline{\mathbf{f}}_r(z, u) = A_r z + B_r u +
H_r : z z^{\mathsf{T}}$. -/
def quadReducedDrift (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ)
    (z : r → ℝ) (u : m → ℝ) : r → ℝ :=
  Ar *ᵥ z + Br *ᵥ u + quadTensorContract Hr z

/-- Definitional expansion of `quadReducedDrift`. -/
theorem quadReducedDrift_def (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ)
    (z : r → ℝ) (u : m → ℝ) :
    quadReducedDrift Ar Hr Br z u = Ar *ᵥ z + Br *ᵥ u + quadTensorContract Hr z := by rfl

@[simp, grind =] theorem quadReducedDrift_apply (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ)
    (Br : Matrix r m ℝ) (z : r → ℝ) (u : m → ℝ) (a : r) :
    quadReducedDrift Ar Hr Br z u a =
      (Ar *ᵥ z) a + (Br *ᵥ u) a + quadTensorContract Hr z a := by rfl

@[simp, grind =] theorem quadReducedDrift_zero_params (z : r → ℝ) (u : m → ℝ) :
    quadReducedDrift (0 : Matrix r r ℝ) (0 : r → r → r → ℝ) (0 : Matrix r m ℝ) z u = 0 := by
  ext a; simp

/-- Cubic-linear reduced-order drift
$\mathbf{f}_r(z, u) = A_r z + K_r : (z^{\otimes 3}) + B_r u$. -/
def cubicReducedDrift (Ar : Matrix r r ℝ) (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ)
    (z : r → ℝ) (u : m → ℝ) : r → ℝ :=
  Ar *ᵥ z + cubicTensorContract Kr z + Br *ᵥ u

/-- Definitional expansion of `cubicReducedDrift`. -/
theorem cubicReducedDrift_def (Ar : Matrix r r ℝ) (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ)
    (z : r → ℝ) (u : m → ℝ) :
    cubicReducedDrift Ar Kr Br z u = Ar *ᵥ z + cubicTensorContract Kr z + Br *ᵥ u := by rfl

@[simp, grind =] theorem cubicReducedDrift_apply (Ar : Matrix r r ℝ) (Kr : r → r → r → r → ℝ)
    (Br : Matrix r m ℝ) (z : r → ℝ) (u : m → ℝ) (a : r) :
    cubicReducedDrift Ar Kr Br z u a =
      (Ar *ᵥ z) a + cubicTensorContract Kr z a + (Br *ᵥ u) a := by rfl

@[simp, grind =] theorem cubicReducedDrift_zero_params (z : r → ℝ) (u : m → ℝ) :
    cubicReducedDrift (0 : Matrix r r ℝ) (0 : r → r → r → r → ℝ) (0 : Matrix r m ℝ) z u = 0 := by
  ext a; simp

end PolynomialDynamics

/-! ### 2. Mode-1 Matricizations of Third- and Fourth-Order Tensors -/

section Matricization

/-- Mode-1 matricization $\mathrm{Mat}(H) \in \mathbb{R}^{r \times (r \times r)}$ of a third-order
tensor `H : r → r → r → ℝ`. -/
def tensor3Matricize {r : Type*} (H : r → r → r → ℝ) : Matrix r (r × r) ℝ :=
  Matrix.of fun a bc ↦ H a bc.1 bc.2

/-- Definitional expansion of `tensor3Matricize`. -/
theorem tensor3Matricize_def {r : Type*} (H : r → r → r → ℝ) :
    tensor3Matricize H = Matrix.of fun a bc ↦ H a bc.1 bc.2 := by rfl

@[simp, grind =] theorem tensor3Matricize_apply {r : Type*} (H : r → r → r → ℝ) (a : r)
    (bc : r × r) : tensor3Matricize H a bc = H a bc.1 bc.2 := by rfl

/-- Linear isomorphism between third-order tensors and mode-1 matricizations. -/
def tensor3MatricizeEquiv (r : Type*) : (r → r → r → ℝ) ≃ₗ[ℝ] Matrix r (r × r) ℝ where
  toFun := tensor3Matricize
  map_add' _ _ := by ext a bc; rfl
  map_smul' _ _ := by ext a bc; rfl
  invFun M a b c := M a (b, c)
  left_inv _ := rfl
  right_inv M := by ext a ⟨b, c⟩; rfl

@[simp, grind =] theorem tensor3MatricizeEquiv_apply {r : Type*} (H : r → r → r → ℝ) :
    tensor3MatricizeEquiv r H = tensor3Matricize H := by rfl

@[simp, grind =] theorem tensor3MatricizeEquiv_symm_apply {r : Type*} (M : Matrix r (r × r) ℝ)
    (a b c : r) : (tensor3MatricizeEquiv r).symm M a b c = M a (b, c) := by rfl

/-- Applying `tensor3Matricize H` to `bc ↦ z bc.1 * z bc.2` recovers `quadTensorContract H z`. -/
theorem tensor3Matricize_mulVec_eq_quadTensorContract {r : Type*} [Fintype r]
    (H : r → r → r → ℝ) (z : r → ℝ) :
    tensor3Matricize H *ᵥ (fun bc : r × r ↦ z bc.1 * z bc.2) = quadTensorContract H z := by
  ext a; simp only [Matrix.mulVec, dotProduct, tensor3Matricize_apply, quadTensorContract_apply]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-- Squared Frobenius norm identity $\sum_{a, b, c} H_{a,b,c}^2 =
\mathrm{Tr}(\mathrm{Mat}(H)^{\mathsf{T}} \mathrm{Mat}(H))$. -/
theorem sum_sq_eq_trace_transpose_mul_tensor3Matricize {r : Type*} [Fintype r]
    (H : r → r → r → ℝ) :
    ∑ a : r, ∑ b : r, ∑ c : r, (H a b c) ^ 2 =
      ((tensor3Matricize H)ᵀ * tensor3Matricize H).trace := by
  symm
  calc ((tensor3Matricize H)ᵀ * tensor3Matricize H).trace
      = ∑ bc : r × r, ∑ a : r, H a bc.1 bc.2 * H a bc.1 bc.2 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
            tensor3Matricize_apply]
    _ = ∑ a : r, ∑ bc : r × r, H a bc.1 bc.2 * H a bc.1 bc.2 := Finset.sum_comm
    _ = ∑ a : r, ∑ b : r, ∑ c : r, (H a b c) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ (sq (H a b c)).symm

/-- Mode-1 matricization $\mathrm{Mat}(K) \in \mathbb{R}^{r \times (r \times r \times r)}$ of a
fourth-order tensor `K : r → r → r → r → ℝ`. -/
def tensor4Matricize {r : Type*} (K : r → r → r → r → ℝ) : Matrix r (r × r × r) ℝ :=
  Matrix.of fun a bcd ↦ K a bcd.1 bcd.2.1 bcd.2.2

/-- Definitional expansion of `tensor4Matricize`. -/
theorem tensor4Matricize_def {r : Type*} (K : r → r → r → r → ℝ) :
    tensor4Matricize K = Matrix.of fun a bcd ↦ K a bcd.1 bcd.2.1 bcd.2.2 := by rfl

@[simp, grind =] theorem tensor4Matricize_apply {r : Type*} (K : r → r → r → r → ℝ) (a : r)
    (bcd : r × r × r) : tensor4Matricize K a bcd = K a bcd.1 bcd.2.1 bcd.2.2 := by rfl

/-- Linear isomorphism between fourth-order tensors and mode-1 matricizations. -/
def tensor4MatricizeEquiv (r : Type*) :
    (r → r → r → r → ℝ) ≃ₗ[ℝ] Matrix r (r × r × r) ℝ where
  toFun := tensor4Matricize
  map_add' _ _ := by ext a bcd; rfl
  map_smul' _ _ := by ext a bcd; rfl
  invFun M a b c d := M a (b, c, d)
  left_inv _ := rfl
  right_inv M := by ext a ⟨b, c, d⟩; rfl

/-- Definitional forward action of `tensor4MatricizeEquiv`. -/
theorem tensor4MatricizeEquiv_def {r : Type*} (K : r → r → r → r → ℝ) :
    tensor4MatricizeEquiv r K = tensor4Matricize K := by rfl

@[simp, grind =] theorem tensor4MatricizeEquiv_apply {r : Type*} (K : r → r → r → r → ℝ) :
    tensor4MatricizeEquiv r K = tensor4Matricize K := by rfl

@[simp, grind =] theorem tensor4MatricizeEquiv_symm_apply {r : Type*}
    (M : Matrix r (r × r × r) ℝ) (a b c d : r) :
    (tensor4MatricizeEquiv r).symm M a b c d = M a (b, c, d) := by rfl

/-- Applying `tensor4Matricize K` to `bcd ↦ z bcd.1 * z bcd.2.1 * z bcd.2.2` recovers
`cubicTensorContract K z`. -/
theorem tensor4Matricize_mulVec_eq_cubicTensorContract {r : Type*} [Fintype r]
    (K : r → r → r → r → ℝ) (z : r → ℝ) :
    tensor4Matricize K *ᵥ (fun bcd : r × r × r ↦ z bcd.1 * z bcd.2.1 * z bcd.2.2) =
      cubicTensorContract K z := by
  ext a
  simp only [Matrix.mulVec, dotProduct, tensor4Matricize_apply, cubicTensorContract_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring

/-- Squared Frobenius norm identity $\sum_{a, b, c, d} K_{a,b,c,d}^2 =
\mathrm{Tr}(\mathrm{Mat}(K)^{\mathsf{T}} \mathrm{Mat}(K))$ for fourth-order tensors. -/
theorem sum_sq_eq_trace_transpose_mul_tensor4Matricize {r : Type*} [Fintype r]
    (K : r → r → r → r → ℝ) :
    ∑ a : r, ∑ b : r, ∑ c : r, ∑ d : r, (K a b c d) ^ 2 =
      ((tensor4Matricize K)ᵀ * tensor4Matricize K).trace := by
  symm
  calc ((tensor4Matricize K)ᵀ * tensor4Matricize K).trace
      = ∑ bcd : r × r × r, ∑ a : r,
          K a bcd.1 bcd.2.1 bcd.2.2 * K a bcd.1 bcd.2.1 bcd.2.2 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
            tensor4Matricize_apply]
    _ = ∑ a : r, ∑ bcd : r × r × r,
          K a bcd.1 bcd.2.1 bcd.2.2 * K a bcd.1 bcd.2.1 bcd.2.2 := Finset.sum_comm
    _ = ∑ a : r, ∑ b : r, ∑ c : r, ∑ d : r, (K a b c d) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ (sq (K a b c d)).symm

end Matricization

/-! ### 3. General Matrix Frobenius/Tikhonov Least Squares and Moore–Penrose Optimality -/

section MatrixLeastSquares

/-- Squared Frobenius entry sum identity `(Aᵀ * A).trace = ∑ i, ∑ j, (A i j) ^ 2`. -/
theorem trace_transpose_mul_self_eq_sum_sq {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) : (Aᵀ * A).trace = ∑ i : α, ∑ j : β, (A i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

/-- Exact quadratic perturbation identity for the matrix Tikhonov least-squares objective. -/
theorem trace_sub_mul_add_penalty_expansion {r k s : Type*} [Fintype r] [Fintype k] [Fintype s]
    (Zdot : Matrix r s ℝ) (D : Matrix k s ℝ) {Γ : Matrix k k ℝ} (hΓsymm : Γ.IsSymm)
    (O Δ : Matrix r k ℝ) :
    (((Zdot - (O + Δ) * D)ᵀ * (Zdot - (O + Δ) * D)).trace + ((O + Δ) * Γ * (O + Δ)ᵀ).trace) -
      (((Zdot - O * D)ᵀ * (Zdot - O * D)).trace + (O * Γ * Oᵀ).trace) =
      2 * (Δᵀ * (O * (D * Dᵀ + Γ) - Zdot * Dᵀ)).trace +
        (Δ * (D * Dᵀ + Γ) * Δᵀ).trace := by
  set R := Zdot - O * D with hR_def
  have h1 : Zdot - (O + Δ) * D = R - Δ * D := by rw [hR_def, Matrix.add_mul, sub_sub]
  have hdata : ((R - Δ * D)ᵀ * (R - Δ * D)).trace - (Rᵀ * R).trace =
      -2 * (Δᵀ * (R * Dᵀ)).trace + ((Δ * D) * (Δ * D)ᵀ).trace := by
    have hcross1 : (Rᵀ * (Δ * D)).trace = (Δᵀ * (R * Dᵀ)).trace := by
      calc (Rᵀ * (Δ * D)).trace
          = ((Rᵀ * (Δ * D))ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = ((Dᵀ * Δᵀ) * R).trace := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = (Δᵀ * (R * Dᵀ)).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm Dᵀ (Δᵀ * R), Matrix.mul_assoc]
    have hcross2 : ((Δ * D)ᵀ * R).trace = (Δᵀ * (R * Dᵀ)).trace := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm Dᵀ (Δᵀ * R),
        Matrix.mul_assoc]
    have hquad : ((Δ * D)ᵀ * (Δ * D)).trace = ((Δ * D) * (Δ * D)ᵀ).trace :=
      Matrix.trace_mul_comm (Δ * D)ᵀ (Δ * D)
    rw [Matrix.transpose_sub R (Δ * D), Matrix.sub_mul, Matrix.mul_sub Rᵀ,
      Matrix.mul_sub (Δ * D)ᵀ, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      hcross1, hcross2, hquad]; ring
  have hpen : ((O + Δ) * Γ * (O + Δ)ᵀ).trace - (O * Γ * Oᵀ).trace =
      2 * (Δᵀ * (O * Γ)).trace + (Δ * Γ * Δᵀ).trace := by
    have hp1 : (O * Γ * Δᵀ).trace = (Δᵀ * (O * Γ)).trace := Matrix.trace_mul_comm (O * Γ) Δᵀ
    have hp2 : (Δ * Γ * Oᵀ).trace = (Δᵀ * (O * Γ)).trace := by
      calc (Δ * Γ * Oᵀ).trace
          = ((Δ * Γ * Oᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = (O * Γ * Δᵀ).trace := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              hΓsymm.eq, Matrix.mul_assoc]
        _ = (Δᵀ * (O * Γ)).trace := hp1
    rw [Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hp1, hp2]; ring
  have hlin : -(2 * (Δᵀ * (R * Dᵀ)).trace) + 2 * (Δᵀ * (O * Γ)).trace =
      2 * (Δᵀ * (O * (D * Dᵀ + Γ) - Zdot * Dᵀ)).trace := by
    have hR : O * (D * Dᵀ + Γ) - Zdot * Dᵀ = O * Γ - R * Dᵀ := by
      rw [hR_def, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [hR, Matrix.mul_sub, Matrix.trace_sub]; ring
  have hqtot : ((Δ * D) * (Δ * D)ᵀ).trace + (Δ * Γ * Δᵀ).trace =
      (Δ * (D * Dᵀ + Γ) * Δᵀ).trace := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    congr 1; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h1]; linarith

private lemma trace_mul_gram_add_nonneg {r k s : Type*} [Fintype r] [Fintype k] [Fintype s]
    (D : Matrix k s ℝ) {Γ : Matrix k k ℝ} (hΓ : Γ.PosSemidef) (Δ : Matrix r k ℝ) :
    0 ≤ (Δ * (D * Dᵀ + Γ) * Δᵀ).trace := by
  have hsplit : (Δ * (D * Dᵀ + Γ) * Δᵀ).trace =
      (((Δ * D)ᵀ)ᵀ * (Δ * D)ᵀ).trace + (Δ * Γ * Δᵀ).trace := by
    rw [Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    congr 1; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hsplit, trace_transpose_mul_self_eq_sum_sq (Δ * D)ᵀ]
  have h1 : 0 ≤ ∑ i : s, ∑ j : r, ((Δ * D)ᵀ i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ (Δ * Γ * Δᵀ).trace := by
    rw [Matrix.trace]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    have hrow : (Δ * Γ * Δᵀ) a a = dotProduct (Δ a) (Γ *ᵥ Δ a) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Matrix.diag_apply, hrow]
    simpa only [star_trivial] using hΓ.dotProduct_mulVec_nonneg (Δ a)
  linarith

/-- Normal-equation global optimality theorem: for `Γ.PosSemidef`, `O` globally minimizes
`((Zdot - O' * D)ᵀ * (Zdot - O' * D)).trace + (O' * Γ * O'ᵀ).trace` over all `O'` if and only if
`O * (D * Dᵀ + Γ) = Zdot * Dᵀ`. -/
theorem forall_le_trace_sub_mul_add_penalty_iff {r k s : Type*} [Fintype r] [Fintype k] [Fintype s]
    (Zdot : Matrix r s ℝ) (D : Matrix k s ℝ) {Γ : Matrix k k ℝ} (hΓ : Γ.PosSemidef)
    (O : Matrix r k ℝ) :
    (∀ O' : Matrix r k ℝ,
      ((Zdot - O * D)ᵀ * (Zdot - O * D)).trace + (O * Γ * Oᵀ).trace ≤
        ((Zdot - O' * D)ᵀ * (Zdot - O' * D)).trace + (O' * Γ * O'ᵀ).trace) ↔
      O * (D * Dᵀ + Γ) = Zdot * Dᵀ := by
  have hΓsymm : Γ.IsSymm := by
    change Γᵀ = Γ
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.1
  refine ⟨fun hmin ↦ ?_, fun hnorm O' ↦ ?_⟩
  · let E := O * (D * Dᵀ + Γ) - Zdot * Dᵀ
    have hE0 : (Eᵀ * E).trace ≤ 0 := by
      by_contra hpos'; push Not at hpos'
      let q := (E * (D * Dᵀ + Γ) * Eᵀ).trace
      have hq_nonneg : 0 ≤ q := trace_mul_gram_add_nonneg D hΓ E
      let c : ℝ := q + 1
      have hc_pos : 0 < c := by dsimp only [c]; linarith
      let t : ℝ := (Eᵀ * E).trace / c
      have ht_pos : 0 < t := div_pos hpos' hc_pos
      have hexp := trace_sub_mul_add_penalty_expansion Zdot D hΓsymm O (-(t • E))
      have hle := sub_nonneg.mpr (hmin (O + -(t • E))); rw [hexp] at hle
      have hlin : ((-(t • E))ᵀ * E).trace = -t * (Eᵀ * E).trace := by
        rw [Matrix.transpose_neg, Matrix.transpose_smul, Matrix.neg_mul, Matrix.smul_mul,
          Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, neg_mul]
      have hquad : ((-(t • E)) * (D * Dᵀ + Γ) * (-(t • E))ᵀ).trace = t ^ 2 * q := by
        rw [Matrix.transpose_neg, Matrix.transpose_smul, Matrix.neg_mul, Matrix.neg_mul,
          Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; dsimp only [q]; ring
      rw [hlin, hquad] at hle
      have hstrict : -2 * t * (Eᵀ * E).trace + t ^ 2 * q <
          -2 * t * (Eᵀ * E).trace + t ^ 2 * c := by
        have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
        have hqc : q < c := by dsimp only [c]; linarith
        nlinarith
      have hval : -2 * t * (Eᵀ * E).trace + t ^ 2 * c = -((Eᵀ * E).trace ^ 2 / c) := by
        dsimp only [t]; field_simp [hc_pos.ne']; ring
      have hneg : -((Eᵀ * E).trace ^ 2 / c) < 0 :=
        neg_lt_zero.mpr (div_pos (sq_pos_of_pos hpos') hc_pos)
      linarith
    rw [trace_transpose_mul_self_eq_sum_sq E] at hE0
    have hsum0 : ∑ i : r, ∑ j : k, (E i j) ^ 2 = 0 :=
      le_antisymm hE0 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    refine sub_eq_zero.mp (Matrix.ext fun i j ↦ ?_)
    have hi : ∑ j' : k, (E i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
        hsum0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
  · let Δ := O' - O
    have hexp := trace_sub_mul_add_penalty_expansion Zdot D hΓsymm O Δ
    rw [show O + Δ = O' from add_sub_cancel O O', hnorm, sub_self, Matrix.mul_zero,
      Matrix.trace_zero, mul_zero, zero_add] at hexp
    have hnn := trace_mul_gram_add_nonneg D hΓ Δ; linarith

/-- Adding `D * Dᵀ` to a positive-definite penalty `Γ` yields a positive-definite matrix. -/
theorem posDef_mul_transpose_add_of_posDef {k s : Type*} [Finite k] [Fintype s]
    (D : Matrix k s ℝ) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) : (D * Dᵀ + Γ).PosDef := by
  have : Fintype k := Fintype.ofFinite k
  have hDD : (D * Dᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose D
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hDD.1.add hΓ.1) fun x hx ↦ ?_
  have h1 : 0 ≤ dotProduct x ((D * Dᵀ) *ᵥ x) := by
    simpa only [star_trivial] using hDD.dotProduct_mulVec_nonneg x
  have h2 : 0 < dotProduct x (Γ *ᵥ x) := by
    simpa only [star_trivial] using hΓ.dotProduct_mulVec_pos hx
  simpa only [star_trivial, Matrix.add_mulVec, dotProduct_add] using add_pos_of_nonneg_of_pos h1 h2

/-- Closed-form global minimizer when `Γ.PosSemidef` and `D * Dᵀ + Γ` is invertible. -/
theorem forall_le_trace_sub_mul_add_penalty_iff_eq_inv {r k s : Type*}
    [Fintype r] [Fintype k] [Fintype s] [DecidableEq k] (Zdot : Matrix r s ℝ) (D : Matrix k s ℝ)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosSemidef) (hUnit : IsUnit (D * Dᵀ + Γ)) (O : Matrix r k ℝ) :
    (∀ O' : Matrix r k ℝ,
      ((Zdot - O * D)ᵀ * (Zdot - O * D)).trace + (O * Γ * Oᵀ).trace ≤
        ((Zdot - O' * D)ᵀ * (Zdot - O' * D)).trace + (O' * Γ * O'ᵀ).trace) ↔
      O = Zdot * Dᵀ * (D * Dᵀ + Γ)⁻¹ := by
  have hdet : IsUnit (D * Dᵀ + Γ).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  rw [forall_le_trace_sub_mul_add_penalty_iff Zdot D hΓ O]
  exact ⟨fun h ↦ by calc
      O = O * ((D * Dᵀ + Γ) * (D * Dᵀ + Γ)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = Zdot * Dᵀ * (D * Dᵀ + Γ)⁻¹ := by rw [← Matrix.mul_assoc, h],
    fun h ↦ by rw [h, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]⟩

/-- Existence and uniqueness of the global minimizer when `(D * Dᵀ + Γ).PosDef` and `Γ.PosSemidef`.
-/
theorem existsUnique_minimizer_trace_sub_mul_add_penalty {r k s : Type*}
    [Fintype r] [Fintype k] [Fintype s] (Zdot : Matrix r s ℝ) (D : Matrix k s ℝ)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosSemidef) (hPD : (D * Dᵀ + Γ).PosDef) :
    ∃! O : Matrix r k ℝ, ∀ O' : Matrix r k ℝ,
      ((Zdot - O * D)ᵀ * (Zdot - O * D)).trace + (O * Γ * Oᵀ).trace ≤
        ((Zdot - O' * D)ᵀ * (Zdot - O' * D)).trace + (O' * Γ * O'ᵀ).trace := by
  classical exact ⟨Zdot * Dᵀ * (D * Dᵀ + Γ)⁻¹,
    (forall_le_trace_sub_mul_add_penalty_iff_eq_inv Zdot D hΓ hPD.isUnit _).mpr rfl,
    fun O hO ↦ (forall_le_trace_sub_mul_add_penalty_iff_eq_inv Zdot D hΓ hPD.isUnit O).mp hO⟩

/-- Right normal-equation identity `D.pinv * (D * Dᵀ) = Dᵀ` for the Moore–Penrose pseudoinverse of
any real matrix `D : Matrix k s ℝ`. -/
theorem mul_pinv_mul_self_transpose {k s : Type*} [Fintype k] [Fintype s]
    (D : Matrix k s ℝ) : D.pinv * (D * Dᵀ) = Dᵀ := by
  have h := congrArg Matrix.conjTranspose (Matrix.conjTranspose_mul_self_mul_pinv Dᴴ)
  rw [Matrix.conjTranspose_conjTranspose, Matrix.pinv_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using h

/-- Unconditional Frobenius least-squares optimality of `Zdot * D.pinv` for every target matrix
`Zdot : Matrix r s ℝ` and feature matrix `D : Matrix k s ℝ`. -/
theorem trace_sub_mul_pinv_le {r k s : Type*} [Fintype r] [Fintype k] [Fintype s]
    (Zdot : Matrix r s ℝ) (D : Matrix k s ℝ) (O' : Matrix r k ℝ) :
    ((Zdot - (Zdot * D.pinv) * D)ᵀ * (Zdot - (Zdot * D.pinv) * D)).trace ≤
      ((Zdot - O' * D)ᵀ * (Zdot - O' * D)).trace := by
  have h0 := forall_le_trace_sub_mul_add_penalty_iff Zdot D
    (Matrix.PosSemidef.zero (n := k) (R := ℝ)) (Zdot * D.pinv)
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, add_zero] at h0
  refine h0.mpr ?_ O'
  rw [Matrix.mul_assoc, mul_pinv_mul_self_transpose]

end MatrixLeastSquares

end Papers.arxiv_2401_01290
