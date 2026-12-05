module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianluca Audone, Francesco Della Santa,
   Emma Perracchione, Sandra Pieraccini, "A Recipe for Learning Variably Scaled Kernels via
   Discontinuous Neural Networks", arXiv:2407.10651v2, https://arxiv.org/abs/2407.10651v2, DOI:
   https://doi.org/10.1016/j.cam.2025.116653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10651.VariablyScaledKernels

/-!
# Lagrange Cardinal Bases, Lebesgue Functions, and Native-Space Error Bounds for VSKs

This module formalizes Section 3.1 of
G. Audone, F. Della Santa, E. Perracchione, and S. Pieraccini,
*A Recipe for Learning Variably Scaled Kernels via Discontinuous Neural Networks*
(`arXiv:2407.10651v2`):

1. **Lagrange / Cardinal Bases (`VariablyScaledKernel`)**:
   cardinal basis functions `kernelLagrangeBasis`, `vskLagrangeBasis`, and
   `vskScalarLagrangeBasis`, their linear-system characterization
   $\mathsf{K}_{\bar{f}} \tilde{\boldsymbol{\varphi}} = \tilde{\boldsymbol{\kappa}}$ and
   uniqueness, span membership in the nodal kernel space, the Kronecker delta cardinal property,
   augmentation equivalence $\varphi_j^{\bar{f}}(x) = \varphi_j(\tilde{x})$, and the cardinal
   expansion $P_f^{\bar{f}}(x) = \sum_{j=0}^{n-1} f(x_j)\,\varphi_j^{\bar{f}}(x)$.
2. **Lebesgue Function, Lebesgue Constant, and Pointwise Bounds (`VariablyScaledKernel`)**:
   the VSK Lebesgue functions `vskLebesgueFun` and `vskScalarLebesgueFun` with nonnegativity and
   unit nodal value, the pointwise Lebesgue error bound (`abs_sub_vskScalarInterpolant_le`), the
   Lebesgue constant `vskScalarLebesgueConstant` with domain-boundedness guards (`BddAbove` under
   bounded kernel diagonal and unconditionally for strictly positive-definite radial kernels),
   $\Lambda_{\bar{f}} \ge 1$ for $n > 0$, uniform Lebesgue-constant error bounds, nodal-agreement
   vanishing of the second error term, and an explicit 2-node Gaussian counterexample showing that
   $\bar{f} \equiv f$ is not globally pointwise optimal
   (`exists_vskScalarInterpolant_strict_lt_self_scaling`).
3. **Native-Space Quadratic Forms, Power-Function Bounds, and the Native-Space Error Bound
   (`VariablyScaledKernel`)**:
   native-space interpolant elements `nativeInterpolantElem`, the exact quadratic-form squared-norm
   identity $\|P_g\|_{\mathcal{H}}^2 = \boldsymbol{g}^{\intercal} \mathsf{K}^{-1} \boldsymbol{g}$,
   Wendland's power-function error bound (`abs_sub_kernelInterpolant_le_powerFunction_mul_norm`),
   the stated native-space VSK error bound in both arbitrary reproducing kernel Hilbert spaces
   (`abs_sub_vskScalarInterpolant_le_native_rkhs`) and the canonical Kolmogorov native space
   (`abs_sub_vskScalarInterpolant_le_native`), the square-root repaired intermediate and final
   bounds (`abs_sub_vskScalarInterpolant_self_le_sqrt` and
   `abs_sub_vskScalarInterpolant_le_native_sqrt`), and an explicit planar unit-square Gaussian
   counterexample refuting the un-square-rooted norm identity and intermediate proof inequality
   (`corollary_proof_step_counterexample_unitSquare`).

## Main declarations

* `VariablyScaledKernel.kernelLagrangeBasis`, `VariablyScaledKernel.kernelLagrangeBasis_def`,
  `VariablyScaledKernel.kernelLagrangeBasis_apply`,
  `VariablyScaledKernel.collocMatrix_mulVec_kernelLagrangeBasis`,
  `VariablyScaledKernel.eq_kernelLagrangeBasis_iff`,
  `VariablyScaledKernel.kernelLagrangeBasis_mem_span`,
  `VariablyScaledKernel.kernelLagrangeBasis_apply_node`,
  `VariablyScaledKernel.kernelInterpolant_eq_sum_lagrangeBasis`.
* `VariablyScaledKernel.vskLagrangeBasis`, `VariablyScaledKernel.vskLagrangeBasis_eq_augmented`,
  `VariablyScaledKernel.vskInterpolant_eq_sum_lagrangeBasis`,
  `VariablyScaledKernel.vskScalarLagrangeBasis`,
  `VariablyScaledKernel.vskScalarLagrangeBasis_eq_augmented`,
  `VariablyScaledKernel.vskScalarCollocMatrix_mulVec_vskScalarLagrangeBasis`,
  `VariablyScaledKernel.vskScalarLagrangeBasis_mem_span`,
  `VariablyScaledKernel.vskScalarLagrangeBasis_apply_node`,
  `VariablyScaledKernel.vskScalarInterpolant_eq_sum_lagrangeBasis`.
* `VariablyScaledKernel.vskLebesgueFun`, `VariablyScaledKernel.vskScalarLebesgueFun`,
  `VariablyScaledKernel.vskScalarLebesgueFun_apply_node`,
  `VariablyScaledKernel.abs_sub_vskScalarInterpolant_le`,
  `VariablyScaledKernel.vskScalarLebesgueConstant`,
  `VariablyScaledKernel.bddAbove_range_vskScalarLebesgueFun_of_bddAbove_diag`,
  `VariablyScaledKernel.bddAbove_range_vskScalarLebesgueFun_radial`,
  `VariablyScaledKernel.one_le_vskScalarLebesgueConstant`,
  `VariablyScaledKernel.one_le_vskScalarLebesgueConstant_radial`,
  `VariablyScaledKernel.abs_sub_vskScalarInterpolant_le_lebesgueConstant_of_bddAbove_diag`,
  `VariablyScaledKernel.abs_sub_vskScalarInterpolant_le_lebesgueConstant_radial`,
  `VariablyScaledKernel.norm_nodalDiff_eq_zero_of_eq_on_nodes`,
  `VariablyScaledKernel.vskScalarInterpolant_self_eq_of_eq_on_nodes`,
  `VariablyScaledKernel.exists_vskScalarInterpolant_strict_lt_self_scaling`.
* `VariablyScaledKernel.nativeInterpolantElem`,
  `VariablyScaledKernel.nativeInterpolantElem_apply`,
  `VariablyScaledKernel.nativeInterpolantElem_mem_nodalSubspace`,
  `VariablyScaledKernel.norm_nativeInterpolantElem_sq`,
  `VariablyScaledKernel.norm_nativeInterpolantElem`,
  `VariablyScaledKernel.abs_sub_kernelInterpolant_le_powerFunction_mul_norm`,
  `VariablyScaledKernel.norm_sub_nativeInterpolantElem_le`,
  `VariablyScaledKernel.abs_sub_kernelInterpolant_le_norm_kerFun`,
  `VariablyScaledKernel.abs_sub_vskScalarInterpolant_le_native_rkhs`,
  `VariablyScaledKernel.abs_sub_vskScalarInterpolant_le_native`,
  `VariablyScaledKernel.abs_sub_vskScalarInterpolant_self_le_sqrt`,
  `VariablyScaledKernel.abs_sub_vskScalarInterpolant_le_native_sqrt`,
  `VariablyScaledKernel.corollary_proof_step_counterexample_unitSquare`.

## Source correspondence

Corresponds to `arXiv:2407.10651v2`, Section 3.1 (declarations live in
`Papers.arxiv_2407_10651.VariablyScaledKernel`):
- Cardinal/Lagrange bases: `kernelLagrangeBasis`, `vskLagrangeBasis`,
  `vskScalarLagrangeBasis`, `vskScalarLagrangeBasis_eq_augmented`,
  `vskScalarCollocMatrix_mulVec_vskScalarLagrangeBasis`, `vskScalarLagrangeBasis_mem_span`,
  `vskScalarLagrangeBasis_apply_node`, `vskScalarInterpolant_eq_sum_lagrangeBasis`.
- Proposition 3.1 (Eq. (7)): `vskLebesgueFun`,
  `vskScalarLebesgueFun`, `abs_sub_vskScalarInterpolant_le`.
- Lebesgue constant and uniform bound: `vskScalarLebesgueConstant`,
  `bddAbove_range_vskScalarLebesgueFun_of_bddAbove_diag`,
  `bddAbove_range_vskScalarLebesgueFun_radial`, `one_le_vskScalarLebesgueConstant`,
  `abs_sub_vskScalarInterpolant_le_lebesgueConstant_of_bddAbove_diag`,
  `abs_sub_vskScalarInterpolant_le_lebesgueConstant_radial`.
- Nodal agreement, Wendland power-function citation, and non-optimality of $\bar{f} \equiv f$:
  `norm_nodalDiff_eq_zero_of_eq_on_nodes`,
  `vskScalarInterpolant_self_eq_of_eq_on_nodes`,
  `abs_sub_kernelInterpolant_le_powerFunction_mul_norm`,
  `exists_vskScalarInterpolant_strict_lt_self_scaling`.
- Corollary 3.1 and proof:
  `abs_sub_vskScalarInterpolant_le_native_rkhs`, `abs_sub_vskScalarInterpolant_le_native`,
  `norm_nativeInterpolantElem_sq`, `norm_nativeInterpolantElem`,
  `abs_sub_vskScalarInterpolant_self_le_sqrt`, `abs_sub_vskScalarInterpolant_le_native_sqrt`,
  `corollary_proof_step_counterexample_unitSquare`.

## Formalization notes

In `arXiv:2407.10651v2`, Section 3.1, the final step of the proof of Corollary 3.1 writes
$\|P_{\bar{f}}^{\bar{f}}\|_{N_\kappa^{\bar{f}}} =
\bar{\boldsymbol{f}}^{\intercal} \mathsf{K}_{\bar{f}}^{-1} \bar{\boldsymbol{f}}$, omitting the
square on the left-hand side (the exact identity is
$\|P_{\bar{f}}^{\bar{f}}\|_{N_\kappa^{\bar{f}}}^2 =
\bar{\boldsymbol{f}}^{\intercal} \mathsf{K}_{\bar{f}}^{-1} \bar{\boldsymbol{f}}$, proved in
`norm_nativeInterpolantElem_sq`). Although the stated conclusion of Corollary 3.1 holds as
written (and is proved unconditionally in `abs_sub_vskScalarInterpolant_le_native_rkhs` and
`abs_sub_vskScalarInterpolant_le_native`, since native-space orthogonality already yields
$|(f - P_f^{\bar{f}})(\boldsymbol{x})| \le
\|f\|_{N_\kappa^{\bar{f}}}\,\|\kappa_{\bar{f}}(\cdot, \boldsymbol{x})\|_{N_\kappa^{\bar{f}}}$),
both the un-square-rooted norm equality and the intermediate bound of the proof fail strictly on
$[0, 1]^2 \subset \mathbb{R}^2$ with the Gaussian kernel and $\bar{f}(p) = \frac{1}{4} p_0$
(`corollary_proof_step_counterexample_unitSquare`). The square-root intermediate and final bounds
are proved in `abs_sub_vskScalarInterpolant_self_le_sqrt` and
`abs_sub_vskScalarInterpolant_le_native_sqrt`. See also `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix Set Function Filter
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2407_10651.VariablyScaledKernel

/-! ### 1. Cardinal / Lagrange Bases for Standard and Variably Scaled Kernels -/

section StandardLagrangeBasis

variable {X : Type*}

/-- The $j$-th cardinal (Lagrange) basis function $\varphi_j(z) =
(\mathsf{K}^{-1} \boldsymbol{\kappa}(z))_j$ associated with kernel $\kappa$ and nodes
$x : \mathrm{Fin}\,n \to X$. -/
noncomputable def kernelLagrangeBasis (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) (j : Fin n)
    (z : X) : ℝ :=
  ((collocMatrix κ x)⁻¹ *ᵥ (fun k ↦ κ z (x k))) j

/-- Definitional unfolding of `kernelLagrangeBasis`. -/
theorem kernelLagrangeBasis_def (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) (j : Fin n) (z : X) :
    kernelLagrangeBasis κ x j z = ((collocMatrix κ x)⁻¹ *ᵥ (fun k ↦ κ z (x k))) j := rfl

/-- Pointwise evaluation formula for `kernelLagrangeBasis`. -/
@[grind =]
theorem kernelLagrangeBasis_apply (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) (j : Fin n) (z : X) :
    kernelLagrangeBasis κ x j z = ((collocMatrix κ x)⁻¹ *ᵥ (fun k ↦ κ z (x k))) j := rfl

/-- Every cardinal basis function $z \mapsto \varphi_j(z)$ lies in the linear span of the nodal
kernel sections $\{z \mapsto \kappa(z, x_k) : k \in \mathrm{Fin}\,n\}$. -/
theorem kernelLagrangeBasis_mem_span (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) (j : Fin n) :
    (fun z ↦ kernelLagrangeBasis κ x j z) ∈
      Submodule.span ℝ (Set.range fun k ↦ fun z ↦ κ z (x k)) := by
  have heq : (fun z ↦ kernelLagrangeBasis κ x j z) =
      ∑ k : Fin n, ((collocMatrix κ x)⁻¹ j k) • (fun z ↦ κ z (x k)) := by
    ext z
    simp [kernelLagrangeBasis_def, Matrix.mulVec, dotProduct]
  rw [heq]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Under strict positive definiteness and distinct nodes, the Lagrange basis vector solves the
linear system $\mathsf{K} \boldsymbol{\varphi}(z) = \boldsymbol{\kappa}(z)$. -/
theorem collocMatrix_mulVec_kernelLagrangeBasis {κ : X → X → ℝ} (hκ : Matrix.IsStrictlyPosDef κ)
    {n : ℕ} {x : Fin n → X} (hx : Function.Injective x) (z : X) :
    collocMatrix κ x *ᵥ (fun j ↦ kernelLagrangeBasis κ x j z) = fun k ↦ κ z (x k) := by
  have hvec : (fun j ↦ kernelLagrangeBasis κ x j z) =
      (collocMatrix κ x)⁻¹ *ᵥ (fun k ↦ κ z (x k)) := rfl
  rw [hvec, Matrix.mulVec_mulVec, collocMatrix_mul_inv hκ hx, Matrix.one_mulVec]

/-- Unique characterization of the Lagrange basis vector as the solution of
$\mathsf{K} \boldsymbol{\varphi}(z) = \boldsymbol{\kappa}(z)$. -/
theorem eq_kernelLagrangeBasis_iff {κ : X → X → ℝ} (hκ : Matrix.IsStrictlyPosDef κ) {n : ℕ}
    {x : Fin n → X} (hx : Function.Injective x) (z : X) (φ : Fin n → ℝ) :
    φ = (fun j ↦ kernelLagrangeBasis κ x j z) ↔
      collocMatrix κ x *ᵥ φ = fun k ↦ κ z (x k) := by
  refine ⟨fun h ↦ h ▸ collocMatrix_mulVec_kernelLagrangeBasis hκ hx z, fun hsys ↦ ?_⟩
  have hvec : (fun j ↦ kernelLagrangeBasis κ x j z) =
      (collocMatrix κ x)⁻¹ *ᵥ (fun k ↦ κ z (x k)) := rfl
  rw [hvec, ← hsys, Matrix.mulVec_mulVec, collocMatrix_inv_mul hκ hx, Matrix.one_mulVec]

/-- Unique solvability of the Lagrange basis linear system
$\mathsf{K} \boldsymbol{\varphi}(z) = \boldsymbol{\kappa}(z)$. -/
theorem existsUnique_collocMatrix_mulVec_eq_kernel {κ : X → X → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) {n : ℕ} {x : Fin n → X} (hx : Function.Injective x)
    (z : X) :
    ∃! φ : Fin n → ℝ, collocMatrix κ x *ᵥ φ = fun k ↦ κ z (x k) :=
  ⟨fun j ↦ kernelLagrangeBasis κ x j z, collocMatrix_mulVec_kernelLagrangeBasis hκ hx z,
    fun _ h ↦ (eq_kernelLagrangeBasis_iff hκ hx z _).mpr h⟩

/-- **Kronecker cardinal property** $\varphi_j(x_i) = \delta_{i, j}$ for a strictly
positive-definite kernel on distinct nodes. -/
@[simp]
theorem kernelLagrangeBasis_apply_node {κ : X → X → ℝ} (hκ : Matrix.IsStrictlyPosDef κ)
    {n : ℕ} {x : Fin n → X} (hx : Function.Injective x) (j i : Fin n) :
    kernelLagrangeBasis κ x j (x i) = if i = j then 1 else 0 := by
  have hsymm : (collocMatrix κ x)ᵀ = collocMatrix κ x :=
    collocMatrix_transpose_of_isStrictlyPosDef hκ x
  have hrow : (fun k ↦ κ (x i) (x k)) = fun k ↦ collocMatrix κ x k i := funext fun k ↦ by
    rw [← collocMatrix_apply κ x i k]
    conv_lhs => rw [← hsymm]
    rfl
  rw [kernelLagrangeBasis_def, hrow]
  change ((collocMatrix κ x)⁻¹ * collocMatrix κ x) j i = if i = j then 1 else 0
  rw [collocMatrix_inv_mul hκ hx, Matrix.one_apply]
  simp only [eq_comm]

/-- Cardinal (Lagrange) expansion of the standard kernel interpolant:
$P_f(z) = \sum_{j=0}^{n-1} f(x_j)\,\varphi_j(z)$. -/
theorem kernelInterpolant_eq_sum_lagrangeBasis {κ : X → X → ℝ} (hκ : Matrix.IsStrictlyPosDef κ)
    {n : ℕ} {x : Fin n → X} (hx : Function.Injective x) (f : X → ℝ) (z : X) :
    kernelInterpolant κ x f z = ∑ j : Fin n, f (x j) * kernelLagrangeBasis κ x j z := by
  have hinvT : ((collocMatrix κ x)⁻¹)ᵀ = (collocMatrix κ x)⁻¹ :=
    collocMatrix_inv_transpose_of_isStrictlyPosDef hκ hx
  rw [kernelInterpolant_def]
  simp only [interpCoeffs_def, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kernelLagrangeBasis_def]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hentry : (collocMatrix κ x)⁻¹ k j = (collocMatrix κ x)⁻¹ j k := by
    conv_lhs => rw [← hinvT, Matrix.transpose_apply]
  rw [hentry]
  ring

end StandardLagrangeBasis

section VSKLagrangeBasis

variable {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {S : Set (EuclideanSpace ℝ (Fin m))}

/-- The $j$-th VSK cardinal (Lagrange) basis function $\varphi_j^{\bar{f}}$ associated with
kernel $\kappa$, scaling function $\bar{f} : \Omega \to \Sigma$, and nodes
$x : \mathrm{Fin}\,n \to \Omega$. -/
noncomputable def vskLagrangeBasis (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (j : Fin n) (z : Ω) : ℝ :=
  kernelLagrangeBasis (vskKernel κ fBar) x j z

/-- Definitional unfolding of `vskLagrangeBasis`. -/
theorem vskLagrangeBasis_def (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (j : Fin n) (z : Ω) :
    vskLagrangeBasis κ fBar x j z = kernelLagrangeBasis (vskKernel κ fBar) x j z := rfl

@[simp, grind =]
theorem vskLagrangeBasis_apply (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (j : Fin n) (z : Ω) :
    vskLagrangeBasis κ fBar x j z = kernelLagrangeBasis (vskKernel κ fBar) x j z := rfl

/-- Augmented-domain equivalence $\varphi_j^{\bar{f}}(z) = \varphi_j(\tilde{z})$ for
`vskLagrangeBasis`. -/
theorem vskLagrangeBasis_eq_augmented (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (j : Fin n) (z : Ω) :
    vskLagrangeBasis κ fBar x j z =
      kernelLagrangeBasis κ (vskGraph fBar ∘ x) j (vskGraph fBar z) := by
  rw [vskLagrangeBasis_def, kernelLagrangeBasis_def, kernelLagrangeBasis_def,
    ← vskCollocMatrix_def, vskCollocMatrix_eq_augmented_collocMatrix]
  simp only [vskKernel_apply, Function.comp_apply]

/-- Every VSK Lagrange basis function $z \mapsto \varphi_j^{\bar{f}}(z)$ lies in
$\mathrm{span}_{\mathbb{R}}\{\kappa_{\bar{f}}(\cdot, x_k) : k \in \mathrm{Fin}\,n\}$. -/
theorem vskLagrangeBasis_mem_span (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (j : Fin n) :
    (fun z ↦ vskLagrangeBasis κ fBar x j z) ∈
      Submodule.span ℝ (Set.range fun k ↦ fun z ↦ vskKernel κ fBar z (x k)) :=
  kernelLagrangeBasis_mem_span (vskKernel κ fBar) x j

/-- Linear-system characterization of `vskLagrangeBasis`:
$\mathsf{K}_{\bar{f}} \boldsymbol{\varphi}^{\bar{f}}(z) = \boldsymbol{\kappa}_{\bar{f}}(z)$. -/
theorem vskCollocMatrix_mulVec_vskLagrangeBasis {κ : augDomain Ω S → augDomain Ω S → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → S) {n : ℕ} {x : Fin n → Ω}
    (hx : Function.Injective x) (z : Ω) :
    vskCollocMatrix κ fBar x *ᵥ (fun j ↦ vskLagrangeBasis κ fBar x j z) =
      fun k ↦ vskKernel κ fBar z (x k) :=
  collocMatrix_mulVec_kernelLagrangeBasis (vskKernel_isStrictlyPosDef hκ fBar) hx z

/-- Unique characterization of `vskLagrangeBasis` as the solution of
$\mathsf{K}_{\bar{f}} \boldsymbol{\varphi} = \boldsymbol{\kappa}_{\bar{f}}(z)$. -/
theorem eq_vskLagrangeBasis_iff {κ : augDomain Ω S → augDomain Ω S → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → S) {n : ℕ} {x : Fin n → Ω}
    (hx : Function.Injective x) (z : Ω) (φ : Fin n → ℝ) :
    φ = (fun j ↦ vskLagrangeBasis κ fBar x j z) ↔
      vskCollocMatrix κ fBar x *ᵥ φ = fun k ↦ vskKernel κ fBar z (x k) :=
  eq_kernelLagrangeBasis_iff (vskKernel_isStrictlyPosDef hκ fBar) hx z φ

/-- Kronecker cardinal property $\varphi_j^{\bar{f}}(x_i) = \delta_{i, j}$ for
`vskLagrangeBasis`. -/
theorem vskLagrangeBasis_apply_node {κ : augDomain Ω S → augDomain Ω S → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → S) {n : ℕ} {x : Fin n → Ω}
    (hx : Function.Injective x) (j i : Fin n) :
    vskLagrangeBasis κ fBar x j (x i) = if i = j then 1 else 0 := by
  simp [vskKernel_isStrictlyPosDef hκ fBar, hx]

/-- Cardinal (Lagrange) expansion of `vskInterpolant`:
$P_f^{\bar{f}}(z) = \sum_{j=0}^{n-1} f(x_j)\,\varphi_j^{\bar{f}}(z)$. -/
theorem vskInterpolant_eq_sum_lagrangeBasis {κ : augDomain Ω S → augDomain Ω S → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → S) {n : ℕ} {x : Fin n → Ω}
    (hx : Function.Injective x) (f : Ω → ℝ) (z : Ω) :
    vskInterpolant κ fBar x f z = ∑ j : Fin n, f (x j) * vskLagrangeBasis κ fBar x j z := by
  rw [vskInterpolant_def]
  exact kernelInterpolant_eq_sum_lagrangeBasis (vskKernel_isStrictlyPosDef hκ fBar) hx f z

end VSKLagrangeBasis

section ScalarVSKLagrangeBasis

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The $j$-th scalar ($m = 1$) VSK cardinal (Lagrange) basis function $\varphi_j^{\bar{f}}$ for
$\bar{f} : \Omega \to \mathbb{R}$. -/
noncomputable def vskScalarLagrangeBasis
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (j : Fin n) (z : Ω) : ℝ :=
  kernelLagrangeBasis (vskScalarKernel κ fBar) x j z

/-- Definitional unfolding of `vskScalarLagrangeBasis`. -/
theorem vskScalarLagrangeBasis_def
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (j : Fin n) (z : Ω) :
    vskScalarLagrangeBasis κ fBar x j z = kernelLagrangeBasis (vskScalarKernel κ fBar) x j z :=
  rfl

@[simp, grind =]
theorem vskScalarLagrangeBasis_apply
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (j : Fin n) (z : Ω) :
    vskScalarLagrangeBasis κ fBar x j z = kernelLagrangeBasis (vskScalarKernel κ fBar) x j z :=
  rfl

/-- Augmented-domain equivalence $\varphi_j^{\bar{f}}(z) = \varphi_j(\tilde{z})$ for
`vskScalarLagrangeBasis`. -/
theorem vskScalarLagrangeBasis_eq_augmented
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (j : Fin n) (z : Ω) :
    vskScalarLagrangeBasis κ fBar x j z =
      kernelLagrangeBasis κ (vskScalarGraph fBar ∘ x) j (vskScalarGraph fBar z) := by
  have hmat : collocMatrix (vskScalarKernel κ fBar) x = collocMatrix κ (vskScalarGraph fBar ∘ x) :=
    by ext i k; simp only [collocMatrix_apply, vskScalarKernel_apply, Function.comp_apply]
  rw [vskScalarLagrangeBasis_def, kernelLagrangeBasis_def, kernelLagrangeBasis_def, hmat]
  simp only [vskScalarKernel_apply, Function.comp_apply]

/-- Every scalar VSK Lagrange basis function $z \mapsto \varphi_j^{\bar{f}}(z)$ lies in
$\mathrm{span}_{\mathbb{R}}\{\kappa_{\bar{f}}(\cdot, x_k) : k \in \mathrm{Fin}\,n\}$. -/
theorem vskScalarLagrangeBasis_mem_span
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (j : Fin n) :
    (fun z ↦ vskScalarLagrangeBasis κ fBar x j z) ∈
      Submodule.span ℝ (Set.range fun k ↦ fun z ↦ vskScalarKernel κ fBar z (x k)) :=
  kernelLagrangeBasis_mem_span (vskScalarKernel κ fBar) x j

/-- Linear-system characterization of `vskScalarLagrangeBasis`:
$\mathsf{K}_{\bar{f}} \boldsymbol{\varphi}^{\bar{f}}(z) = \boldsymbol{\kappa}_{\bar{f}}(z)$. -/
theorem vskScalarCollocMatrix_mulVec_vskScalarLagrangeBasis
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ) {n : ℕ} {x : Fin n → Ω}
    (hx : Function.Injective x) (z : Ω) :
    vskScalarCollocMatrix κ fBar x *ᵥ (fun j ↦ vskScalarLagrangeBasis κ fBar x j z) =
      fun k ↦ vskScalarKernel κ fBar z (x k) :=
  collocMatrix_mulVec_kernelLagrangeBasis (vskScalarKernel_isStrictlyPosDef hκ fBar) hx z

/-- Unique characterization of `vskScalarLagrangeBasis` as the solution of
$\mathsf{K}_{\bar{f}} \boldsymbol{\varphi} = \boldsymbol{\kappa}_{\bar{f}}(z)$. -/
theorem eq_vskScalarLagrangeBasis_iff
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ) {n : ℕ} {x : Fin n → Ω}
    (hx : Function.Injective x) (z : Ω) (φ : Fin n → ℝ) :
    φ = (fun j ↦ vskScalarLagrangeBasis κ fBar x j z) ↔
      vskScalarCollocMatrix κ fBar x *ᵥ φ = fun k ↦ vskScalarKernel κ fBar z (x k) :=
  eq_kernelLagrangeBasis_iff (vskScalarKernel_isStrictlyPosDef hκ fBar) hx z φ

/-- Kronecker cardinal property $\varphi_j^{\bar{f}}(x_i) = \delta_{i, j}$ for
`vskScalarLagrangeBasis`. -/
theorem vskScalarLagrangeBasis_apply_node
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ) {n : ℕ} {x : Fin n → Ω}
    (hx : Function.Injective x) (j i : Fin n) :
    vskScalarLagrangeBasis κ fBar x j (x i) = if i = j then 1 else 0 := by
  simp [vskScalarKernel_isStrictlyPosDef hκ fBar, hx]

/-- Cardinal (Lagrange) expansion of `vskScalarInterpolant`:
$P_f^{\bar{f}}(z) = \sum_{j=0}^{n-1} f(x_j)\,\varphi_j^{\bar{f}}(z)$. -/
theorem vskScalarInterpolant_eq_sum_lagrangeBasis
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ) {n : ℕ} {x : Fin n → Ω}
    (hx : Function.Injective x) (f : Ω → ℝ) (z : Ω) :
    vskScalarInterpolant κ fBar x f z =
      ∑ j : Fin n, f (x j) * vskScalarLagrangeBasis κ fBar x j z := by
  rw [vskScalarInterpolant_def]
  exact kernelInterpolant_eq_sum_lagrangeBasis (vskScalarKernel_isStrictlyPosDef hκ fBar) hx f z

end ScalarVSKLagrangeBasis

/-! ### 2. Lebesgue Functions, Lebesgue Constant, Pointwise Bound, and Non-Optimality -/

section LebesgueFunctionAndBounds

variable {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {S : Set (EuclideanSpace ℝ (Fin m))}

/-- The VSK Lebesgue function $\lambda_{\bar{f}}(z) = \sum_{j=0}^{n-1} |\varphi_j^{\bar{f}}(z)|$
for general scaling codomain $\Sigma \subseteq \mathbb{R}^m$. -/
noncomputable def vskLebesgueFun (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (z : Ω) : ℝ :=
  ∑ j : Fin n, |vskLagrangeBasis κ fBar x j z|

/-- Definitional unfolding of `vskLebesgueFun`. -/
theorem vskLebesgueFun_def (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (z : Ω) :
    vskLebesgueFun κ fBar x z = ∑ j : Fin n, |vskLagrangeBasis κ fBar x j z| := rfl

@[simp, grind =]
theorem vskLebesgueFun_apply (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (z : Ω) :
    vskLebesgueFun κ fBar x z = ∑ j : Fin n, |vskLagrangeBasis κ fBar x j z| := rfl

/-- The VSK Lebesgue function is everywhere nonnegative. -/
theorem vskLebesgueFun_nonneg (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (z : Ω) : 0 ≤ vskLebesgueFun κ fBar x z :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- At every interpolation node $x_i$, the VSK Lebesgue function evaluates to $1$. -/
theorem vskLebesgueFun_apply_node {κ : augDomain Ω S → augDomain Ω S → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → S) {n : ℕ} {x : Fin n → Ω}
    (hx : Function.Injective x) (i : Fin n) :
    vskLebesgueFun κ fBar x (x i) = 1 := by
  simp only [vskLebesgueFun_apply, vskLagrangeBasis_apply_node hκ fBar hx]
  have hterm : ∀ j : Fin n, |(if i = j then (1 : ℝ) else 0)| = if j = i then 1 else 0 := by
    intro j
    by_cases hij : i = j <;> simp [hij, eq_comm]
  simp [hterm]

end LebesgueFunctionAndBounds

section ScalarLebesgueAndProp

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The scalar ($m = 1$) VSK Lebesgue function
$\lambda_{\bar{f}}(z) = \sum_{j=0}^{n-1} |\varphi_j^{\bar{f}}(z)|$. -/
noncomputable def vskScalarLebesgueFun
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (z : Ω) : ℝ :=
  ∑ j : Fin n, |vskScalarLagrangeBasis κ fBar x j z|

/-- Definitional unfolding of `vskScalarLebesgueFun`. -/
theorem vskScalarLebesgueFun_def
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (z : Ω) :
    vskScalarLebesgueFun κ fBar x z = ∑ j : Fin n, |vskScalarLagrangeBasis κ fBar x j z| := rfl

@[simp, grind =]
theorem vskScalarLebesgueFun_apply
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (z : Ω) :
    vskScalarLebesgueFun κ fBar x z = ∑ j : Fin n, |vskScalarLagrangeBasis κ fBar x j z| := rfl

/-- The scalar VSK Lebesgue function is everywhere nonnegative. -/
theorem vskScalarLebesgueFun_nonneg
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (z : Ω) :
    0 ≤ vskScalarLebesgueFun κ fBar x z :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- At every interpolation node $x_i$, the scalar VSK Lebesgue function evaluates to $1$. -/
theorem vskScalarLebesgueFun_apply_node
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ) {n : ℕ} {x : Fin n → Ω}
    (hx : Function.Injective x) (i : Fin n) :
    vskScalarLebesgueFun κ fBar x (x i) = 1 := by
  simp only [vskScalarLebesgueFun_apply, vskScalarLagrangeBasis_apply_node hκ fBar hx]
  have hterm : ∀ j : Fin n, |(if i = j then (1 : ℝ) else 0)| = if j = i then 1 else 0 := by
    intro j
    by_cases hij : i = j <;> simp [hij, eq_comm]
  simp [hterm]

/-- **Pointwise VSK Lagrange error bound**: for a strictly positive-definite kernel $\kappa$ on
$\tilde{\Omega} = \Omega \times \mathbb{R}$, pairwise distinct nodes $x : \mathrm{Fin}\,n \to
\Omega$, scaling function $\bar{f} : \Omega \to \mathbb{R}$, and target $f : \Omega \to \mathbb{R}$,
$$|f(z) - P_f^{\bar{f}}(z)| \le |f(z) - P_{\bar{f}}^{\bar{f}}(z)| +
\|\boldsymbol{f} - \bar{\boldsymbol{f}}\|_\infty\,\lambda_{\bar{f}}(z).$$ -/
theorem abs_sub_vskScalarInterpolant_le {n : ℕ}
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ) {x : Fin n → Ω}
    (hx : Function.Injective x) (f : Ω → ℝ) (z : Ω) :
    |f z - vskScalarInterpolant κ fBar x f z| ≤
      |f z - vskScalarInterpolant κ fBar x fBar z| +
        ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBar (x i))‖ *
          vskScalarLebesgueFun κ fBar x z := by
  let diffVec : WithLp ⊤ (Fin n → ℝ) := WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBar (x i))
  have htri : |f z - vskScalarInterpolant κ fBar x f z| ≤
      |f z - vskScalarInterpolant κ fBar x fBar z| +
        |vskScalarInterpolant κ fBar x f z - vskScalarInterpolant κ fBar x fBar z| := by
    calc
      |f z - vskScalarInterpolant κ fBar x f z|
        = |(f z - vskScalarInterpolant κ fBar x fBar z) +
            (vskScalarInterpolant κ fBar x fBar z - vskScalarInterpolant κ fBar x f z)| := by
          ring_nf
      _ ≤ |f z - vskScalarInterpolant κ fBar x fBar z| +
            |vskScalarInterpolant κ fBar x fBar z - vskScalarInterpolant κ fBar x f z| :=
          abs_add_le _ _
      _ = |f z - vskScalarInterpolant κ fBar x fBar z| +
            |vskScalarInterpolant κ fBar x f z - vskScalarInterpolant κ fBar x fBar z| := by
          rw [abs_sub_comm (vskScalarInterpolant κ fBar x fBar z)]
  have hlin : |vskScalarInterpolant κ fBar x f z - vskScalarInterpolant κ fBar x fBar z| ≤
      ‖diffVec‖ * vskScalarLebesgueFun κ fBar x z := by
    have hsub : vskScalarInterpolant κ fBar x f z - vskScalarInterpolant κ fBar x fBar z =
        vskScalarInterpolant κ fBar x (f - fBar) z := by
      rw [vskScalarInterpolant_sub, Pi.sub_apply]
    rw [hsub, vskScalarInterpolant_eq_sum_lagrangeBasis hκ fBar hx (f - fBar) z]
    calc
      |∑ j : Fin n, (f - fBar) (x j) * vskScalarLagrangeBasis κ fBar x j z|
        ≤ ∑ j : Fin n, |(f - fBar) (x j) * vskScalarLagrangeBasis κ fBar x j z| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |f (x j) - fBar (x j)| * |vskScalarLagrangeBasis κ fBar x j z| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Pi.sub_apply, abs_mul]
      _ ≤ ∑ j : Fin n, ‖diffVec‖ * |vskScalarLagrangeBasis κ fBar x j z| := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          simpa [diffVec] using PiLp.norm_apply_le diffVec j
      _ = ‖diffVec‖ * vskScalarLebesgueFun κ fBar x z := by
          rw [← Finset.mul_sum, vskScalarLebesgueFun_apply]
  exact htri.trans (add_le_add_right hlin _)

/-- The scalar VSK Lebesgue constant
$\Lambda_{\bar{f}} = \sup_{z \in \Omega} \lambda_{\bar{f}}(z)$. -/
noncomputable def vskScalarLebesgueConstant
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) : ℝ :=
  sSup (Set.range (vskScalarLebesgueFun κ fBar x))

/-- Definitional unfolding of `vskScalarLebesgueConstant`. -/
theorem vskScalarLebesgueConstant_def
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) :
    vskScalarLebesgueConstant κ fBar x = sSup (Set.range (vskScalarLebesgueFun κ fBar x)) := rfl

/-- For zero interpolation nodes ($n = 0$), the VSK Lebesgue constant is $0$. -/
@[simp, grind =]
theorem vskScalarLebesgueConstant_zero_dim
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) (x : Fin 0 → Ω) :
    vskScalarLebesgueConstant κ fBar x = 0 := by
  rw [vskScalarLebesgueConstant_def]
  have hzero : ∀ z : Ω, vskScalarLebesgueFun κ fBar x z = 0 := fun z ↦ by
    simp [vskScalarLebesgueFun_apply]
  rcases isEmpty_or_nonempty Ω with hEmp | ⟨⟨z₀⟩⟩
  · have hemp : Set.range (vskScalarLebesgueFun κ fBar x) = ∅ := Set.range_eq_empty _
    rw [hemp, Real.sSup_empty]
  · have hsub : Set.range (vskScalarLebesgueFun κ fBar x) = {0} := by
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, rfl⟩
        exact (hzero z).symm
      · rintro rfl
        exact ⟨z₀, hzero z₀⟩
    rw [hsub, csSup_singleton]

/-- The VSK Lebesgue constant is everywhere nonnegative. -/
theorem vskScalarLebesgueConstant_nonneg
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) :
    0 ≤ vskScalarLebesgueConstant κ fBar x := by
  rw [vskScalarLebesgueConstant_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, rfl⟩
  exact vskScalarLebesgueFun_nonneg κ fBar x z

/-- Whenever the diagonal $u \mapsto \kappa(u, u)$ of a strictly positive-definite kernel $\kappa$
is bounded above on $\tilde{\Omega}$, the range of `vskScalarLebesgueFun κ fBar x` is bounded
above on $\Omega$. -/
theorem bddAbove_range_vskScalarLebesgueFun_of_bddAbove_diag
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω)
    (hbdd : BddAbove (Set.range fun u ↦ κ u u)) :
    BddAbove (Set.range (vskScalarLebesgueFun κ fBar x)) := by
  obtain ⟨M, hM⟩ := hbdd
  let M' : ℝ := max M 0
  have hM'0 : 0 ≤ M' := le_max_right M 0
  have hker_le : ∀ u v : augDomain (m := 1) Ω Set.univ, |κ u v| ≤ M' := fun u v ↦ by
    have hu : κ u u ≤ M' := (hM ⟨u, rfl⟩).trans (le_max_left M 0)
    have hv : κ v v ≤ M' := (hM ⟨v, rfl⟩).trans (le_max_left M 0)
    calc
      |κ u v| ≤ √(κ u u * κ v v) :=
        abs_apply_le_sqrt_mul_self_of_posSemidef hκ.posSemidef u v
      _ ≤ √(M' * M') :=
        Real.sqrt_le_sqrt (mul_le_mul hu hv hκ.posSemidef.diag_nonneg hM'0)
      _ = M' := by rw [← sq, Real.sqrt_sq hM'0]
  refine ⟨∑ j : Fin n, ∑ k : Fin n, |(vskScalarCollocMatrix κ fBar x)⁻¹ j k| * M', ?_⟩
  rintro _ ⟨z, rfl⟩
  rw [vskScalarLebesgueFun_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [vskScalarLagrangeBasis_apply, kernelLagrangeBasis_def, ← vskScalarCollocMatrix_def]
  simp only [Matrix.mulVec, dotProduct]
  calc
    |∑ k : Fin n, (vskScalarCollocMatrix κ fBar x)⁻¹ j k * vskScalarKernel κ fBar z (x k)|
      ≤ ∑ k : Fin n,
          |(vskScalarCollocMatrix κ fBar x)⁻¹ j k * vskScalarKernel κ fBar z (x k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin n, |(vskScalarCollocMatrix κ fBar x)⁻¹ j k| * M' := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, vskScalarKernel_apply]
        exact mul_le_mul_of_nonneg_left (hker_le _ _) (abs_nonneg _)

/-- Unconditional boundedness of the VSK Lebesgue function on $\Omega$ for every strictly
positive-definite radial kernel $\kappa_\varepsilon(u, v) = \phi(\varepsilon \|u - v\|_2)$. -/
theorem bddAbove_range_vskScalarLebesgueFun_radial {ϕ : ℝ → ℝ} {ε : ℝ}
    (hκ : Matrix.IsStrictlyPosDef (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε))
    (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) :
    BddAbove (Set.range
      (vskScalarLebesgueFun (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε) fBar x)) := by
  refine bddAbove_range_vskScalarLebesgueFun_of_bddAbove_diag hκ fBar x ⟨ϕ 0, ?_⟩
  rintro _ ⟨u, rfl⟩
  simp [radialKernelOn_apply, radialKernel_self]

/-- Pointwise domination $\lambda_{\bar{f}}(z) \le \Lambda_{\bar{f}}$ whenever the Lebesgue
function is bounded above on $\Omega$. -/
theorem vskScalarLebesgueFun_le_lebesgueConstant
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω)
    (hbdd : BddAbove (Set.range (vskScalarLebesgueFun κ fBar x))) (z : Ω) :
    vskScalarLebesgueFun κ fBar x z ≤ vskScalarLebesgueConstant κ fBar x :=
  le_csSup hbdd ⟨z, rfl⟩

/-- Supremum characterization of `vskScalarLebesgueConstant` on a nonempty domain $\Omega$. -/
theorem vskScalarLebesgueConstant_le_iff [Nonempty Ω]
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω)
    (hbdd : BddAbove (Set.range (vskScalarLebesgueFun κ fBar x))) {r : ℝ} :
    vskScalarLebesgueConstant κ fBar x ≤ r ↔
      ∀ z : Ω, vskScalarLebesgueFun κ fBar x z ≤ r := by
  rw [vskScalarLebesgueConstant_def, csSup_le_iff hbdd (Set.range_nonempty _),
    Set.forall_mem_range]

/-- Unconditional supremum characterization of `vskScalarLebesgueConstant` for a strictly
positive-definite radial kernel on a nonempty domain $\Omega$. -/
theorem vskScalarLebesgueConstant_le_iff_radial [Nonempty Ω] {ϕ : ℝ → ℝ} {ε : ℝ}
    (hκ : Matrix.IsStrictlyPosDef (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε))
    (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) {r : ℝ} :
    vskScalarLebesgueConstant (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε) fBar x ≤ r ↔
      ∀ z : Ω,
        vskScalarLebesgueFun (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε) fBar x z ≤ r :=
  vskScalarLebesgueConstant_le_iff fBar x (bddAbove_range_vskScalarLebesgueFun_radial hκ fBar x)

/-- Whenever $n > 0$ and the Lebesgue function is bounded above, the Lebesgue constant satisfies
$\Lambda_{\bar{f}} \ge 1$. -/
theorem one_le_vskScalarLebesgueConstant
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ) {n : ℕ} (hn : 0 < n) {x : Fin n → Ω}
    (hx : Function.Injective x)
    (hbdd : BddAbove (Set.range (vskScalarLebesgueFun κ fBar x))) :
    1 ≤ vskScalarLebesgueConstant κ fBar x := by
  let i₀ : Fin n := ⟨0, hn⟩
  calc
    (1 : ℝ) = vskScalarLebesgueFun κ fBar x (x i₀) :=
      (vskScalarLebesgueFun_apply_node hκ fBar hx i₀).symm
    _ ≤ vskScalarLebesgueConstant κ fBar x :=
      vskScalarLebesgueFun_le_lebesgueConstant fBar x hbdd (x i₀)

/-- Unconditionally for $n > 0$ and any strictly positive-definite radial kernel,
$\Lambda_{\bar{f}} \ge 1$. -/
theorem one_le_vskScalarLebesgueConstant_radial {ϕ : ℝ → ℝ} {ε : ℝ}
    (hκ : Matrix.IsStrictlyPosDef (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε))
    (fBar : Ω → ℝ) {n : ℕ} (hn : 0 < n) {x : Fin n → Ω} (hx : Function.Injective x) :
    1 ≤ vskScalarLebesgueConstant (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε) fBar x :=
  one_le_vskScalarLebesgueConstant hκ fBar hn hx
    (bddAbove_range_vskScalarLebesgueFun_radial hκ fBar x)

/-- Uniform Lebesgue-constant error bound when the Lebesgue function is bounded above on
$\Omega$: $|f(z) - P_f^{\bar{f}}(z)| \le |f(z) - P_{\bar{f}}^{\bar{f}}(z)| +
\|\boldsymbol{f} - \bar{\boldsymbol{f}}\|_\infty\,\Lambda_{\bar{f}}$. -/
theorem abs_sub_vskScalarInterpolant_le_lebesgueConstant {n : ℕ}
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ) {x : Fin n → Ω}
    (hx : Function.Injective x)
    (hbdd : BddAbove (Set.range (vskScalarLebesgueFun κ fBar x))) (f : Ω → ℝ) (z : Ω) :
    |f z - vskScalarInterpolant κ fBar x f z| ≤
      |f z - vskScalarInterpolant κ fBar x fBar z| +
        ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBar (x i))‖ *
          vskScalarLebesgueConstant κ fBar x := by
  have hle : vskScalarLebesgueFun κ fBar x z ≤ vskScalarLebesgueConstant κ fBar x :=
    vskScalarLebesgueFun_le_lebesgueConstant fBar x hbdd z
  exact (abs_sub_vskScalarInterpolant_le hκ fBar hx f z).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hle (norm_nonneg _)) _)

/-- Uniform Lebesgue-constant error bound for any strictly positive-definite kernel with bounded
diagonal on $\tilde{\Omega}$. -/
theorem abs_sub_vskScalarInterpolant_le_lebesgueConstant_of_bddAbove_diag {n : ℕ}
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (hbdd : BddAbove (Set.range fun u ↦ κ u u))
    (fBar : Ω → ℝ) {x : Fin n → Ω} (hx : Function.Injective x) (f : Ω → ℝ) (z : Ω) :
    |f z - vskScalarInterpolant κ fBar x f z| ≤
      |f z - vskScalarInterpolant κ fBar x fBar z| +
        ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBar (x i))‖ *
          vskScalarLebesgueConstant κ fBar x :=
  abs_sub_vskScalarInterpolant_le_lebesgueConstant hκ fBar hx
    (bddAbove_range_vskScalarLebesgueFun_of_bddAbove_diag hκ fBar x hbdd) f z

/-- Unconditional uniform Lebesgue-constant error bound for every strictly positive-definite
radial kernel on $\tilde{\Omega} = \Omega \times \mathbb{R}$. -/
theorem abs_sub_vskScalarInterpolant_le_lebesgueConstant_radial {n : ℕ} {ϕ : ℝ → ℝ} {ε : ℝ}
    (hκ : Matrix.IsStrictlyPosDef (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε))
    (fBar : Ω → ℝ) {x : Fin n → Ω} (hx : Function.Injective x) (f : Ω → ℝ) (z : Ω) :
    |f z -
        vskScalarInterpolant (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε) fBar x f z| ≤
      |f z -
          vskScalarInterpolant (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε)
            fBar x fBar z| +
        ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBar (x i))‖ *
          vskScalarLebesgueConstant (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε)
            fBar x :=
  abs_sub_vskScalarInterpolant_le_lebesgueConstant hκ fBar hx
    (bddAbove_range_vskScalarLebesgueFun_radial hκ fBar x) f z

/-- When $\bar{f}$ agrees with $f$ on all interpolation nodes $x_i$, the nodal-residual norm
$\|\boldsymbol{f} - \bar{\boldsymbol{f}}\|_\infty$ vanishes. -/
theorem norm_nodalDiff_eq_zero_of_eq_on_nodes {n : ℕ} {x : Fin n → Ω} {f fBar : Ω → ℝ}
    (hfg : ∀ i : Fin n, fBar (x i) = f (x i)) :
    ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBar (x i))‖ = 0 := by
  have hzero : (fun i : Fin n ↦ f (x i) - fBar (x i)) = 0 :=
    funext fun i ↦ sub_eq_zero.mpr (hfg i).symm
  rw [hzero]
  exact norm_zero

/-- When $\bar{f}$ agrees with $f$ on all interpolation nodes $x_i$, the self-interpolant
$P_{\bar{f}}^{\bar{f}}$ coincides with $P_f^{\bar{f}}$ everywhere on $\Omega$. -/
theorem vskScalarInterpolant_self_eq_of_eq_on_nodes
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    {n : ℕ} (x : Fin n → Ω) {f fBar : Ω → ℝ} (hfg : ∀ i : Fin n, fBar (x i) = f (x i)) :
    vskScalarInterpolant κ fBar x fBar = vskScalarInterpolant κ fBar x f :=
  vskScalarInterpolant_congr κ fBar x hfg

/-- **Non-optimality of self-scaling ($\bar{f} \equiv f$)**: on $\Omega = \mathbb{R}^1$ with the
Gaussian radial kernel $\kappa(u, v) = \exp(-\|u - v\|_2^2)$ and $n = 2$ distinct nodes, there
exist $f, \bar{f} : \Omega \to \mathbb{R}$ and $z \in \Omega$ such that
$|(f - P_f^{\bar{f}})(z)| < |(f - P_f^f)(z)|$. -/
theorem exists_vskScalarInterpolant_strict_lt_self_scaling :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ :=
      radialKernelOn (augDomain (m := 1) Ω Set.univ) (fun r ↦ Real.exp (-r ^ 2)) 1
    Matrix.IsStrictlyPosDef κ ∧
      ∃ (x : Fin 2 → Ω) (f fBar : Ω → ℝ) (z : Ω),
        Function.Injective x ∧
          |f z - vskScalarInterpolant κ fBar x f z| <
            |f z - vskScalarInterpolant κ f x f z| := by
  intro Ω κ
  let x₀ : Ω := ⟨0, trivial⟩
  let x₁ : Ω := ⟨scalarToEuclid1 (-1), trivial⟩
  let z : Ω := ⟨scalarToEuclid1 1, trivial⟩
  let x : Fin 2 → Ω := ![x₀, x₁]
  have hκ_eq : κ = fun u v : augDomain (m := 1) Ω Set.univ ↦ Real.exp (-‖u.1 - v.1‖ ^ 2) := by
    ext u v
    simp [κ, radialKernelOn_apply, radialKernel_def]
  have hκ : Matrix.IsStrictlyPosDef κ := by
    rw [hκ_eq]
    simpa using isStrictlyPosDef_gaussian_augDomain Ω Set.univ zero_lt_one
  have hx : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrArg (fun p : Ω ↦ p.1 0) hij
      simp [x, x₀, x₁] at h0
    · have h0 := congrArg (fun p : Ω ↦ p.1 0) hij
      simp [x, x₀, x₁] at h0
    · rfl
  let fBar : Ω → ℝ := 0
  let f : Ω → ℝ := fun w ↦ vskScalarKernel κ fBar w x₀
  have hinterp0 : vskScalarInterpolant κ fBar x f z = f z := by
    have hsys : vskScalarCollocMatrix κ fBar x *ᵥ ![1, 0] = fun i ↦ f (x i) := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, x, f]
    have hcoeff : vskScalarCoeffs κ fBar x f = ![1, 0] :=
      ((eq_vskScalarCoeffs_iff hκ fBar hx f ![1, 0]).mpr hsys).symm
    rw [vskScalarInterpolant_apply, hcoeff, Fin.sum_univ_two]
    simp [x, f]
  have hf_val : ∀ (w : Ω) (a : ℝ), w.1 0 = a → f w = Real.exp (-a ^ 2) := by
    intro w a ha
    have hnorm : ‖w.1 - x₀.1‖ ^ 2 = a ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, x₀, ha]
    rw [show f w = κ (vskScalarGraph fBar w) (vskScalarGraph fBar x₀) by
      simp [f, vskScalarKernel_apply]]
    rw [hκ_eq]
    dsimp only
    rw [norm_vskScalarGraph_sub_sq, hnorm]
    simp [fBar]
  have hfx0 : f x₀ = 1 := by simpa using hf_val x₀ 0 (by simp [x₀])
  have hfx1 : f x₁ = Real.exp (-1) := by simpa using hf_val x₁ (-1) (by simp [x₁])
  have hfz : f z = Real.exp (-1) := by simpa using hf_val z 1 (by simp [z])
  let e : ℝ := Real.exp (-1)
  let A : ℝ := Real.exp (-(1 + (1 - e) ^ 2))
  have he_pos : 0 < e := Real.exp_pos (-1)
  have he_lt_one : e < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hA_eq : A = e * Real.exp (-((1 - e) ^ 2)) := by
    dsimp [A, e]
    rw [← Real.exp_add]
    congr 1
    ring
  have hA_pos : 0 < A := Real.exp_pos _
  have hA_lt_e : A < e := by
    rw [hA_eq]
    have hsub_pos : 0 < (1 - e) ^ 2 := sq_pos_of_pos (sub_pos.mpr he_lt_one)
    have hexp_lt : Real.exp (-((1 - e) ^ 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hsub_pos)
    simpa using mul_lt_mul_of_pos_left hexp_lt he_pos
  have hA_lt_one : A < 1 := hA_lt_e.trans he_lt_one
  have hden_pos : 0 < 1 - A ^ 2 := sub_pos.mpr (by nlinarith)
  have hvsk_eval : ∀ (u v : Ω) (r : ℝ), ‖u.1 - v.1‖ ^ 2 = r ^ 2 →
      vskScalarKernel κ f u v = Real.exp (-(r ^ 2 + (f u - f v) ^ 2)) := by
    intro u v r hr
    rw [vskScalarKernel_apply, hκ_eq]
    dsimp only
    rw [norm_vskScalarGraph_sub_sq, hr]
  have hk_self : ∀ u : Ω, vskScalarKernel κ f u u = 1 := fun u ↦ by
    rw [hvsk_eval u u 0 (by simp)]
    simp
  have hk01 : vskScalarKernel κ f x₀ x₁ = A := by
    have hnorm : ‖x₀.1 - x₁.1‖ ^ 2 = 1 ^ 2 := by simp [x₀, x₁]
    rw [hvsk_eval x₀ x₁ 1 hnorm, hfx0, hfx1]
    congr 1; ring
  have hk10 : vskScalarKernel κ f x₁ x₀ = A := by
    have hnorm : ‖x₁.1 - x₀.1‖ ^ 2 = 1 ^ 2 := by simp [x₀, x₁]
    rw [hvsk_eval x₁ x₀ 1 hnorm, hfx0, hfx1]
    congr 1; ring
  have hkz0 : vskScalarKernel κ f z x₀ = A := by
    have hnorm : ‖z.1 - x₀.1‖ ^ 2 = 1 ^ 2 := by simp [z, x₀]
    rw [hvsk_eval z x₀ 1 hnorm, hfz, hfx0]
    congr 1; ring
  have hkz1 : vskScalarKernel κ f z x₁ = Real.exp (-4) := by
    have hnorm : ‖z.1 - x₁.1‖ ^ 2 = 2 ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, z, x₁]
      norm_num
    rw [hvsk_eval z x₁ 2 hnorm, hfz, hfx1]
    congr 1; ring
  let c₀ : ℝ := (1 - A * e) / (1 - A ^ 2)
  let c₁ : ℝ := (e - A) / (1 - A ^ 2)
  have hsys_self : vskScalarCollocMatrix κ f x *ᵥ ![c₀, c₁] = fun i ↦ f (x i) := by
    rw [vskScalarCollocMatrix_def, funext_iff, Fin.forall_fin_two]
    constructor
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, collocMatrix_apply,
        x, Matrix.cons_val_zero, Matrix.cons_val_one, hk_self, hk01, hfx0]
      dsimp [c₀, c₁]
      field_simp [hden_pos.ne']
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, collocMatrix_apply,
        x, Matrix.cons_val_zero, Matrix.cons_val_one, hk_self, hk10, hfx1]
      dsimp [c₀, c₁]
      field_simp [hden_pos.ne']
      ring
  have hcoeff_self : vskScalarCoeffs κ f x f = ![c₀, c₁] :=
    ((eq_vskScalarCoeffs_iff hκ f hx f ![c₀, c₁]).mpr hsys_self).symm
  have hinterp_self_lt : vskScalarInterpolant κ f x f z < f z := by
    rw [vskScalarInterpolant_apply, hcoeff_self, Fin.sum_univ_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, ← vskScalarKernel_apply,
      hkz0, hkz1, hfz]
    have hexp4 : Real.exp (-4) = e ^ 4 := by
      dsimp [e]
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp4]
    have he4_pos : 0 < 1 - e ^ 4 := sub_pos.mpr (pow_lt_one₀ he_pos.le he_lt_one (by norm_num))
    have hdiff : c₀ * A + c₁ * e ^ 4 - e = (A - e) * (1 - e ^ 4) / (1 - A ^ 2) := by
      dsimp [c₀, c₁]
      field_simp [hden_pos.ne']
      ring
    have hneg : (A - e) * (1 - e ^ 4) / (1 - A ^ 2) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hA_lt_e) he4_pos) hden_pos
    linarith
  refine ⟨hκ, x, f, fBar, z, hx, ?_⟩
  rw [hinterp0, sub_self, abs_zero]
  exact abs_pos.mpr (sub_ne_zero.mpr hinterp_self_lt.ne')

end ScalarLebesgueAndProp

/-! ### 3. Native-Space Quadratic Form, Power Function, and Native-Space Error Bound -/

section NativeSpaceGeneral

variable {Ω : Type*}

/-- The native-space interpolant element $P_g = \sum_{k=0}^{n-1} c_k\,k_{x_k} \in \mathcal{H}$,
where $\boldsymbol{c} = \mathsf{K}^{-1} \boldsymbol{g}$. -/
noncomputable def nativeInterpolantElem (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    (K : Ω → Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (g : Ω → ℝ) : H :=
  ∑ k : Fin n, interpCoeffs K x g k • RKHS.kerFun H (x k) 1

/-- Definitional unfolding of `nativeInterpolantElem`. -/
theorem nativeInterpolantElem_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Ω ℝ] (K : Ω → Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (g : Ω → ℝ) :
    nativeInterpolantElem H K x g =
      ∑ k : Fin n, interpCoeffs K x g k • RKHS.kerFun H (x k) 1 := rfl

/-- Pointwise evaluation of `nativeInterpolantElem` recovers `kernelInterpolant`. -/
@[simp, grind =]
theorem nativeInterpolantElem_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Ω ℝ] {K : Ω → Ω → ℝ}
    (hK_rkhs : ∀ y w, RKHS.kernel H y w 1 = K y w) {n : ℕ} (x : Fin n → Ω) (g : Ω → ℝ) (z : Ω) :
    (nativeInterpolantElem H K x g : Ω → ℝ) z = kernelInterpolant K x g z := by
  rw [nativeInterpolantElem_def, kernelInterpolant_def, ← RKHS.coeCLM_apply]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    RKHS.coeCLM_apply, RKHS.kerFun_apply, hK_rkhs]

/-- Every `nativeInterpolantElem` lies in the nodal subspace `RKHS.nodalSubspace H x`. -/
theorem nativeInterpolantElem_mem_nodalSubspace (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    (K : Ω → Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (g : Ω → ℝ) :
    nativeInterpolantElem H K x g ∈ RKHS.nodalSubspace H x := by
  rw [nativeInterpolantElem_def]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (RKHS.kerFun_mem_nodalSubspace x k)

/-- **Exact native-space squared-norm identity**:
$\|P_g\|_{\mathcal{H}}^2 = \boldsymbol{g}^{\intercal} \mathsf{K}^{-1} \boldsymbol{g}$. -/
theorem norm_nativeInterpolantElem_sq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Ω ℝ] {K : Ω → Ω → ℝ}
    (hK_rkhs : ∀ y w, RKHS.kernel H y w 1 = K y w) (hK : Matrix.IsStrictlyPosDef K)
    {n : ℕ} {x : Fin n → Ω} (hx : Function.Injective x) (g : Ω → ℝ) :
    ‖nativeInterpolantElem H K x g‖ ^ 2 =
      (fun i ↦ g (x i)) ⬝ᵥ ((collocMatrix K x)⁻¹ *ᵥ (fun i ↦ g (x i))) := by
  let c : Fin n → ℝ := interpCoeffs K x g
  calc
    ‖nativeInterpolantElem H K x g‖ ^ 2
      = ⟪∑ j : Fin n, c j • RKHS.kerFun H (x j) 1,
          ∑ k : Fin n, c k • RKHS.kerFun H (x k) 1⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, nativeInterpolantElem_def]
    _ = ∑ j : Fin n, ∑ k : Fin n,
          c j * c k * ⟪RKHS.kerFun H (x j) 1, RKHS.kerFun H (x k) 1⟫_ℝ := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right]
        ring
    _ = ∑ j : Fin n, ∑ k : Fin n, c j * (collocMatrix K x j k * c k) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have hker_inner : ⟪RKHS.kerFun H (x j) 1, RKHS.kerFun H (x k) 1⟫_ℝ =
            collocMatrix K x j k := by
          rw [RKHS.kerFun_inner, RKHS.kerFun_apply, hK_rkhs, real_inner_comm, RCLike.inner_apply,
            conj_trivial, one_mul, collocMatrix_apply]
        rw [hker_inner]
        ring
    _ = c ⬝ᵥ (collocMatrix K x *ᵥ c) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = c ⬝ᵥ (fun i ↦ g (x i)) := by
        rw [collocMatrix_mulVec_interpCoeffs hK hx g]
    _ = (fun i ↦ g (x i)) ⬝ᵥ ((collocMatrix K x)⁻¹ *ᵥ (fun i ↦ g (x i))) := by
        rw [dotProduct_comm]
        dsimp [c]
        rw [interpCoeffs_def]

/-- **Exact native-space norm identity**:
$\|P_g\|_{\mathcal{H}} = \sqrt{\boldsymbol{g}^{\intercal} \mathsf{K}^{-1} \boldsymbol{g}}$. -/
theorem norm_nativeInterpolantElem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Ω ℝ] {K : Ω → Ω → ℝ}
    (hK_rkhs : ∀ y w, RKHS.kernel H y w 1 = K y w) (hK : Matrix.IsStrictlyPosDef K)
    {n : ℕ} {x : Fin n → Ω} (hx : Function.Injective x) (g : Ω → ℝ) :
    ‖nativeInterpolantElem H K x g‖ =
      √((fun i ↦ g (x i)) ⬝ᵥ ((collocMatrix K x)⁻¹ *ᵥ (fun i ↦ g (x i)))) := by
  rw [← norm_nativeInterpolantElem_sq H hK_rkhs hK hx g, Real.sqrt_sq (norm_nonneg _)]

/-- **Wendland power-function error bound**: for every $f \in \mathcal{H}$,
$|f(z) - P_f(z)| \le P_X(z)\,\|f\|_{\mathcal{H}}$. -/
theorem abs_sub_kernelInterpolant_le_powerFunction_mul_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] {K : Ω → Ω → ℝ}
    (hK_rkhs : ∀ y w, RKHS.kernel H y w 1 = K y w) (hK : Matrix.IsStrictlyPosDef K)
    {n : ℕ} {x : Fin n → Ω} (hx : Function.Injective x) (f : H) (z : Ω) :
    |f z - kernelInterpolant K x f z| ≤ RKHS.powerFunction H x z * ‖f‖ := by
  let s : H := nativeInterpolantElem H K x f
  have hs_mem : s ∈ RKHS.nodalSubspace H x := nativeInterpolantElem_mem_nodalSubspace H K x f
  have hs_interp : ∀ i : Fin n, s (x i) = f (x i) := fun i ↦ by
    rw [nativeInterpolantElem_apply hK_rkhs, kernelInterpolant_apply_node hK hx]
  simpa [s, nativeInterpolantElem_apply hK_rkhs] using
    RKHS.abs_sub_apply_le_powerFunction_mul_norm hs_mem hs_interp z

/-- Native-space residual norm contraction $\|f - P_f\|_{\mathcal{H}} \le \|f\|_{\mathcal{H}}$. -/
theorem norm_sub_nativeInterpolantElem_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] {K : Ω → Ω → ℝ}
    (hK_rkhs : ∀ y w, RKHS.kernel H y w 1 = K y w) (hK : Matrix.IsStrictlyPosDef K)
    {n : ℕ} {x : Fin n → Ω} (hx : Function.Injective x) (f : H) :
    ‖f - nativeInterpolantElem H K x f‖ ≤ ‖f‖ := by
  let s : H := nativeInterpolantElem H K x f
  have hs_mem : s ∈ RKHS.nodalSubspace H x := nativeInterpolantElem_mem_nodalSubspace H K x f
  have hs_interp : ∀ i : Fin n, s (x i) = f (x i) := fun i ↦ by
    rw [nativeInterpolantElem_apply hK_rkhs, kernelInterpolant_apply_node hK hx]
  have hpyth := RKHS.norm_sq_eq_add_norm_sub_sq_of_interpolates hs_mem hs_interp
  exact (sq_le_sq₀ (norm_nonneg (f - s)) (norm_nonneg f)).mp (by linarith [sq_nonneg ‖s‖])

/-- Pointwise native-space interpolation error bound in terms of the reproducing kernel norm:
$|f(z) - P_f(z)| \le \|f\|_{\mathcal{H}}\,\|k_z\|_{\mathcal{H}}$. -/
theorem abs_sub_kernelInterpolant_le_norm_kerFun {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] {K : Ω → Ω → ℝ}
    (hK_rkhs : ∀ y w, RKHS.kernel H y w 1 = K y w) (hK : Matrix.IsStrictlyPosDef K)
    {n : ℕ} {x : Fin n → Ω} (hx : Function.Injective x) (f : H) (z : Ω) :
    |f z - kernelInterpolant K x f z| ≤ ‖f‖ * ‖RKHS.kerFun H z 1‖ := by
  let s : H := nativeInterpolantElem H K x f
  have hrep : f z - kernelInterpolant K x f z = ⟪f - s, RKHS.kerFun H z 1⟫_ℝ := by
    rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul,
      RKHS.coe_sub, Pi.sub_apply, nativeInterpolantElem_apply hK_rkhs]
  calc
    |f z - kernelInterpolant K x f z|
      = |⟪f - s, RKHS.kerFun H z 1⟫_ℝ| := by rw [hrep]
    _ ≤ ‖f - s‖ * ‖RKHS.kerFun H z 1‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f‖ * ‖RKHS.kerFun H z 1‖ :=
        mul_le_mul_of_nonneg_right (norm_sub_nativeInterpolantElem_le hK_rkhs hK hx f)
          (norm_nonneg _)

end NativeSpaceGeneral

section VSKCorollary

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- **Power-function error bound for VSK interpolation**: for every $f \in \mathcal{H}$ in a
complete real RKHS with kernel $\kappa_{\bar{f}}$,
$|f(z) - P_f^{\bar{f}}(z)| \le P_X(z)\,\|f\|_{\mathcal{H}}$. -/
theorem abs_sub_vskScalarInterpolant_le_powerFunction_mul_norm {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ)
    (hker : ∀ y w, RKHS.kernel H y w 1 = vskScalarKernel κ fBar y w)
    {x : Fin n → Ω} (hx : Function.Injective x) (f : H) (z : Ω) :
    |f z - vskScalarInterpolant κ fBar x f z| ≤ RKHS.powerFunction H x z * ‖f‖ := by
  rw [vskScalarInterpolant_def]
  exact abs_sub_kernelInterpolant_le_powerFunction_mul_norm hker
    (vskScalarKernel_isStrictlyPosDef hκ fBar) hx f z

/-- **Native-space VSK error bound (polymorphic RKHS form)**: for any complete real RKHS
$\mathcal{H}$ on $\Omega$ whose reproducing kernel equals $\kappa_{\bar{f}}$,
$$|f(z) - P_f^{\bar{f}}(z)| \le
\left(\|f\|_{\mathcal{H}} + \bar{\boldsymbol{f}}^{\intercal}\mathsf{K}_{\bar{f}}^{-1}
\bar{\boldsymbol{f}}\right)\|\kappa_{\bar{f}}(\cdot, z)\|_{\mathcal{H}} +
\|\boldsymbol{f} - \bar{\boldsymbol{f}}\|_\infty\,\lambda_{\bar{f}}(z).$$ -/
theorem abs_sub_vskScalarInterpolant_le_native_rkhs {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ)
    (hker : ∀ y w, RKHS.kernel H y w 1 = vskScalarKernel κ fBar y w)
    {x : Fin n → Ω} (hx : Function.Injective x) (f : H) (z : Ω) :
    |f z - vskScalarInterpolant κ fBar x f z| ≤
      (‖f‖ +
        (fun i ↦ fBar (x i)) ⬝ᵥ
          ((vskScalarCollocMatrix κ fBar x)⁻¹ *ᵥ (fun i ↦ fBar (x i)))) *
        ‖RKHS.kerFun H z 1‖ +
      ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBar (x i))‖ *
        vskScalarLebesgueFun κ fBar x z := by
  have hbase : |f z - vskScalarInterpolant κ fBar x f z| ≤ ‖f‖ * ‖RKHS.kerFun H z 1‖ := by
    rw [vskScalarInterpolant_def]
    exact abs_sub_kernelInterpolant_le_norm_kerFun hker
      (vskScalarKernel_isStrictlyPosDef hκ fBar) hx f z
  have hq : 0 ≤ (fun i ↦ fBar (x i)) ⬝ᵥ
      ((vskScalarCollocMatrix κ fBar x)⁻¹ *ᵥ (fun i ↦ fBar (x i))) := by
    rw [vskScalarCollocMatrix_def]
    exact dotProduct_collocMatrix_inv_mulVec_nonneg (vskScalarKernel_isStrictlyPosDef hκ fBar) hx _
  have hterm1 : ‖f‖ * ‖RKHS.kerFun H z 1‖ ≤
      (‖f‖ +
        (fun i ↦ fBar (x i)) ⬝ᵥ
          ((vskScalarCollocMatrix κ fBar x)⁻¹ *ᵥ (fun i ↦ fBar (x i)))) *
        ‖RKHS.kerFun H z 1‖ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hq) (norm_nonneg _)
  have hterm2 : 0 ≤ ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBar (x i))‖ *
      vskScalarLebesgueFun κ fBar x z :=
    mul_nonneg (norm_nonneg _) (vskScalarLebesgueFun_nonneg κ fBar x z)
  linarith

/-- **Native-space VSK error bound (canonical Kolmogorov space form)**: for every $f \in
\mathcal{N}_\kappa^{\bar{f}}$,
$$|f(z) - P_f^{\bar{f}}(z)| \le
\left(\|f\|_{\mathcal{N}_\kappa^{\bar{f}}} +
\bar{\boldsymbol{f}}^{\intercal}\mathsf{K}_{\bar{f}}^{-1}\bar{\boldsymbol{f}}\right)
\|\kappa_{\bar{f}}(\cdot, z)\|_{\mathcal{N}_\kappa^{\bar{f}}} +
\|\boldsymbol{f} - \bar{\boldsymbol{f}}\|_\infty\,\lambda_{\bar{f}}(z).$$ -/
theorem abs_sub_vskScalarInterpolant_le_native {n : ℕ}
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ) {x : Fin n → Ω}
    (hx : Function.Injective x)
    (f : (vskScalarKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace) (z : Ω) :
    let : RKHS ℝ (vskScalarKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace Ω ℝ :=
      (vskScalarKernel_isStrictlyPosDef hκ fBar).posSemidef.rkhs
    |f z - vskScalarInterpolant κ fBar x f z| ≤
      (‖f‖ +
        (fun i ↦ fBar (x i)) ⬝ᵥ
          ((vskScalarCollocMatrix κ fBar x)⁻¹ *ᵥ (fun i ↦ fBar (x i)))) *
        ‖RKHS.kerFun (vskScalarKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace
          z 1‖ +
      ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBar (x i))‖ *
        vskScalarLebesgueFun κ fBar x z := by
  intro
  exact abs_sub_vskScalarInterpolant_le_native_rkhs hκ fBar
    (vskScalarKernel_isStrictlyPosDef hκ fBar).posSemidef.rkhs_kernel_one hx f z

/-- **Repaired intermediate native-space bound**: for $f \in \mathcal{H}$,
$$|f(z) - P_{\bar{f}}^{\bar{f}}(z)| \le
\left(\|f\|_{\mathcal{H}} +
\sqrt{\bar{\boldsymbol{f}}^{\intercal}\mathsf{K}_{\bar{f}}^{-1}\bar{\boldsymbol{f}}}\right)
\|\kappa_{\bar{f}}(\cdot, z)\|_{\mathcal{H}}.$$ -/
theorem abs_sub_vskScalarInterpolant_self_le_sqrt {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ)
    (hker : ∀ y w, RKHS.kernel H y w 1 = vskScalarKernel κ fBar y w)
    {x : Fin n → Ω} (hx : Function.Injective x) (f : H) (z : Ω) :
    |f z - vskScalarInterpolant κ fBar x fBar z| ≤
      (‖f‖ +
        √((fun i ↦ fBar (x i)) ⬝ᵥ
          ((vskScalarCollocMatrix κ fBar x)⁻¹ *ᵥ (fun i ↦ fBar (x i))))) *
        ‖RKHS.kerFun H z 1‖ := by
  let p : H := nativeInterpolantElem H (vskScalarKernel κ fBar) x fBar
  have hp_norm : ‖p‖ =
      √((fun i ↦ fBar (x i)) ⬝ᵥ
        ((vskScalarCollocMatrix κ fBar x)⁻¹ *ᵥ (fun i ↦ fBar (x i)))) := by
    rw [vskScalarCollocMatrix_def]
    exact norm_nativeInterpolantElem H hker (vskScalarKernel_isStrictlyPosDef hκ fBar) hx fBar
  have hrep : f z - vskScalarInterpolant κ fBar x fBar z = ⟪f - p, RKHS.kerFun H z 1⟫_ℝ := by
    rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul,
      RKHS.coe_sub, Pi.sub_apply, nativeInterpolantElem_apply hker, ← vskScalarInterpolant_def]
  calc
    |f z - vskScalarInterpolant κ fBar x fBar z|
      = |⟪f - p, RKHS.kerFun H z 1⟫_ℝ| := by rw [hrep]
    _ ≤ ‖f - p‖ * ‖RKHS.kerFun H z 1‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖f‖ + ‖p‖) * ‖RKHS.kerFun H z 1‖ :=
        mul_le_mul_of_nonneg_right (norm_sub_le f p) (norm_nonneg _)
    _ = (‖f‖ +
          √((fun i ↦ fBar (x i)) ⬝ᵥ
            ((vskScalarCollocMatrix κ fBar x)⁻¹ *ᵥ (fun i ↦ fBar (x i))))) *
          ‖RKHS.kerFun H z 1‖ := by rw [hp_norm]

/-- **Repaired square-root native-space VSK error bound**: combining the pointwise Lebesgue bound
with the repaired intermediate bound gives
$$|f(z) - P_f^{\bar{f}}(z)| \le
\left(\|f\|_{\mathcal{H}} +
\sqrt{\bar{\boldsymbol{f}}^{\intercal}\mathsf{K}_{\bar{f}}^{-1}\bar{\boldsymbol{f}}}\right)
\|\kappa_{\bar{f}}(\cdot, z)\|_{\mathcal{H}} +
\|\boldsymbol{f} - \bar{\boldsymbol{f}}\|_\infty\,\lambda_{\bar{f}}(z).$$ -/
theorem abs_sub_vskScalarInterpolant_le_native_sqrt {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ)
    (hker : ∀ y w, RKHS.kernel H y w 1 = vskScalarKernel κ fBar y w)
    {x : Fin n → Ω} (hx : Function.Injective x) (f : H) (z : Ω) :
    |f z - vskScalarInterpolant κ fBar x f z| ≤
      (‖f‖ +
        √((fun i ↦ fBar (x i)) ⬝ᵥ
          ((vskScalarCollocMatrix κ fBar x)⁻¹ *ᵥ (fun i ↦ fBar (x i))))) *
        ‖RKHS.kerFun H z 1‖ +
      ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBar (x i))‖ *
        vskScalarLebesgueFun κ fBar x z :=
  (abs_sub_vskScalarInterpolant_le hκ fBar hx f z).trans
    (add_le_add_left (abs_sub_vskScalarInterpolant_self_le_sqrt hκ fBar hker hx f z) _)

/-- **Planar unit-square counterexample to the un-square-rooted proof step**: on
$\Omega = [0, 1]^2 \subset \mathbb{R}^2$ with the Gaussian kernel
$\kappa(u, v) = \exp(-\|u - v\|_2^2)$, two distinct nodes $x_0 = (0, 0)$ and $x_1 = (1, 0)$, and
scaling function $\bar{f}(p) = \frac{1}{4} p_0$, in the canonical native space
$\mathcal{N}_\kappa^{\bar{f}}$:
1. $\bar{\boldsymbol{f}}^{\intercal}\mathsf{K}_{\bar{f}}^{-1}\bar{\boldsymbol{f}} <
   \|P_{\bar{f}}^{\bar{f}}\|_{\mathcal{N}_\kappa^{\bar{f}}}$ (hence they are unequal), and
2. at $f = 0$ and $z = x_1$, the un-square-rooted intermediate inequality fails strictly. -/
theorem corollary_proof_step_counterexample_unitSquare :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}
    let κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ :=
      fun u v ↦ Real.exp (-‖u.1 - v.1‖ ^ 2)
    let x : Fin 2 → Ω := ![
      ⟨WithLp.toLp 2 ![0, 0], ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩,
      ⟨WithLp.toLp 2 ![1, 0], ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩⟩]
    let fBar : Ω → ℝ := fun p ↦ (1 / 4 : ℝ) * p.1 0
    ∃ (hκ : Matrix.IsStrictlyPosDef κ),
      Function.Injective x ∧
        let H := (vskScalarKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace
        let : RKHS ℝ H Ω ℝ := (vskScalarKernel_isStrictlyPosDef hκ fBar).posSemidef.rkhs
        let q : ℝ :=
          (fun i ↦ fBar (x i)) ⬝ᵥ
            ((vskScalarCollocMatrix κ fBar x)⁻¹ *ᵥ (fun i ↦ fBar (x i)))
        let f : H := 0
        let z : Ω := x 1
        q < ‖nativeInterpolantElem H (vskScalarKernel κ fBar) x fBar‖ ∧
          ‖nativeInterpolantElem H (vskScalarKernel κ fBar) x fBar‖ ≠ q ∧
          (‖f‖ + q) * ‖RKHS.kerFun H z 1‖ < |f z - vskScalarInterpolant κ fBar x fBar z| := by
  intro Ω κ x fBar
  have hκ : Matrix.IsStrictlyPosDef κ := by
    simpa [κ] using isStrictlyPosDef_gaussian_augDomain Ω Set.univ zero_lt_one
  have hx : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrArg (fun p : Ω ↦ p.1 0) hij
      simp [x] at h0
    · have h0 := congrArg (fun p : Ω ↦ p.1 0) hij
      simp [x] at h0
    · rfl
  let a : ℝ := Real.exp (-(17 / 16 : ℝ))
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt_half : a < 1 / 2 := by
    have hexp_ge : (33 / 16 : ℝ) ≤ Real.exp (17 / 16 : ℝ) := by
      linarith [Real.add_one_le_exp (17 / 16 : ℝ)]
    have hexp_gt_two : (2 : ℝ) < Real.exp (17 / 16 : ℝ) := by linarith
    have ha_inv : a = (Real.exp (17 / 16 : ℝ))⁻¹ := by
      dsimp [a]
      rw [Real.exp_neg]
    rw [ha_inv, one_div]
    exact inv_strictAnti₀ (by norm_num) hexp_gt_two
  have hden_gt : (3 / 4 : ℝ) < 1 - a ^ 2 := by
    have ha_sq : a ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      nlinarith
    linarith
  have hden_pos : 0 < 1 - a ^ 2 := by linarith
  have hfBar0 : fBar (x 0) = 0 := by simp [fBar, x]
  have hfBar1 : fBar (x 1) = 1 / 4 := by simp [fBar, x]
  have hK00 : vskScalarKernel κ fBar (x 0) (x 0) = 1 := by
    simp [κ, vskScalarKernel_apply]
  have hK11 : vskScalarKernel κ fBar (x 1) (x 1) = 1 := by
    simp [κ, vskScalarKernel_apply]
  have hK01 : vskScalarKernel κ fBar (x 0) (x 1) = a := by
    have hnorm : ‖(x 0).1 - (x 1).1‖ ^ 2 = 1 := by
      simp [EuclideanSpace.real_norm_sq_eq, x]
    rw [vskScalarKernel_apply]
    dsimp only [κ]
    rw [norm_vskScalarGraph_sub_sq, hnorm, hfBar0, hfBar1]
    norm_num [a]
  have hK10 : vskScalarKernel κ fBar (x 1) (x 0) = a := by
    have hnorm : ‖(x 1).1 - (x 0).1‖ ^ 2 = 1 := by
      simp [EuclideanSpace.real_norm_sq_eq, x]
    rw [vskScalarKernel_apply]
    dsimp only [κ]
    rw [norm_vskScalarGraph_sub_sq, hnorm, hfBar0, hfBar1]
    norm_num [a]
  let Minv : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 - a ^ 2)⁻¹ • Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else -a
  have hMinv : vskScalarCollocMatrix κ fBar x * Minv = 1 := by
    rw [vskScalarCollocMatrix_def, ← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Fin.sum_univ_two, collocMatrix_apply, hK00, hK11, hK01, hK10, Matrix.one_apply,
      Minv]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    · norm_num
      field_simp [hden_pos.ne']
      ring
  have hKinv_eq : (vskScalarCollocMatrix κ fBar x)⁻¹ = Minv := by
    have hmul := collocMatrix_inv_mul (vskScalarKernel_isStrictlyPosDef hκ fBar) hx
    rw [← vskScalarCollocMatrix_def] at hmul
    calc
      (vskScalarCollocMatrix κ fBar x)⁻¹
        = (vskScalarCollocMatrix κ fBar x)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (vskScalarCollocMatrix κ fBar x)⁻¹ * (vskScalarCollocMatrix κ fBar x * Minv) := by
          rw [hMinv]
      _ = ((vskScalarCollocMatrix κ fBar x)⁻¹ * vskScalarCollocMatrix κ fBar x) * Minv := by
          rw [Matrix.mul_assoc]
      _ = Minv := by rw [hmul, Matrix.one_mul]
  let H := (vskScalarKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace
  let : RKHS ℝ H Ω ℝ := (vskScalarKernel_isStrictlyPosDef hκ fBar).posSemidef.rkhs
  let q : ℝ :=
    (fun i ↦ fBar (x i)) ⬝ᵥ ((vskScalarCollocMatrix κ fBar x)⁻¹ *ᵥ (fun i ↦ fBar (x i)))
  have hq_eq : q = (1 / 16 : ℝ) / (1 - a ^ 2) := by
    dsimp [q]
    rw [hKinv_eq]
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Fin.sum_univ_two, hfBar0, hfBar1, Minv]
    norm_num
    ring
  have hq_pos : 0 < q := by
    rw [hq_eq]
    exact div_pos (by norm_num) hden_pos
  have hq_lt : q < 1 / 12 := by
    rw [hq_eq, div_lt_iff₀ hden_pos]
    linarith
  have hnorm_elem : ‖nativeInterpolantElem H (vskScalarKernel κ fBar) x fBar‖ = √q := by
    dsimp [q]
    rw [vskScalarCollocMatrix_def]
    exact norm_nativeInterpolantElem H
      (vskScalarKernel_isStrictlyPosDef hκ fBar).posSemidef.rkhs_kernel_one
      (vskScalarKernel_isStrictlyPosDef hκ fBar) hx fBar
  have hq_lt_sqrt : q < √q := by
    have hq_lt_one : q < 1 := by linarith
    have hq_sq : q ^ 2 < q := by nlinarith
    calc
      q = √(q ^ 2) := (Real.sqrt_sq hq_pos.le).symm
      _ < √q := Real.sqrt_lt_sqrt (sq_nonneg q) hq_sq
  let f : H := 0
  let z : Ω := x 1
  have hker_norm : ‖RKHS.kerFun H z 1‖ = 1 := by
    have hsq : ‖RKHS.kerFun H z 1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, RKHS.kerFun_inner, RKHS.kerFun_apply,
        (vskScalarKernel_isStrictlyPosDef hκ fBar).posSemidef.rkhs_kernel_one]
      simpa using hK11
    nlinarith [norm_nonneg (RKHS.kerFun H z 1)]
  have herr_eq : |f z - vskScalarInterpolant κ fBar x fBar z| = 1 / 4 := by
    have hf0 : f z = 0 := by simp [f]
    have hinterp : vskScalarInterpolant κ fBar x fBar z = 1 / 4 := by
      dsimp [z]
      rw [vskScalarInterpolant_apply_node hκ fBar hx fBar 1, hfBar1]
    rw [hf0, hinterp]
    norm_num
  refine ⟨hκ, hx, ?_, ?_, ?_⟩
  · change q < ‖nativeInterpolantElem H (vskScalarKernel κ fBar) x fBar‖
    rw [hnorm_elem]
    exact hq_lt_sqrt
  · exact (ne_of_lt (hnorm_elem ▸ hq_lt_sqrt)).symm
  · have hf_norm : ‖f‖ = 0 := by simp [f]
    rw [hf_norm, zero_add, hker_norm, mul_one, herr_eq]
    linarith

end VSKCorollary

end Papers.arxiv_2407_10651.VariablyScaledKernel
