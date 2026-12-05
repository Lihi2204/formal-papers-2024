module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodhinanda Chandra, Ryota Hashimoto, Ken
   Kamrin, Kenichi Soga, "Mixed material point method formulation, stabilization, and validation
   for a unified analysis of free-surface and seepage flow", arXiv:2402.11719 (v1),
   https://arxiv.org/abs/2402.11719, DOI: https://doi.org/10.1016/j.jcp.2024.113457. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11719.ContinuumBalance
public import Papers.arxiv_2402_11719.QuadraticBSpline

/-!
# WLS Kernel Correction, Iterative Non-Negativity, and Blurred Porosity Interfaces

This module formalizes the weighted-least-squares (WLS) boundary kernel-correction operator,
its exact polynomial and gradient reproduction theorems, the typographical second-factor
discrepancy and repair in the scalar correction formula, non-positivity of single-step WLS weights
on splashed or boundary stencils, the iterative WLS kernel-correction algorithm, and the blurred
porosity/permeability interface mapping and iterative Taylor porosity update from Section 2.5,
Section 2.6, and Appendix B of Bodhinanda Chandra, Ryota Hashimoto, Ken Kamrin, and Kenichi Soga,
*Mixed material point method formulation, stabilization, and validation for a unified analysis of
free-surface and seepage flow* (`arXiv:2402.11719v1`) under standard Lean axioms.

## Main declarations

* `wlsPolyBasis` and `wlsMomentMatrix` (`wlsMomentMatrix_isSymm`, `wlsMomentMatrix_quadForm_eq`,
  `wlsMomentMatrix_posSemidef`): affine polynomial basis $\mathbf{P}(\mathbf{z}) =
  [1, z_1, \dots, z_d]$ on `EuclideanSpace ℝ (Fin d)` and symmetric positive semi-definite
  $(d + 1) \times (d + 1)$ WLS moment matrix $\mathbf{M}(\mathbf{x}_p)$.
* `wlsBlockC1`, `wlsBlockC2`, `wlsBlockC3`, `wlsCorrectedBasis`, and `wlsCorrectedGrad`: block
  decomposition of $\mathbf{M}^{-1}$ and the kernel-correction operator
  $\mathcal{K}_c(S_{Ip}) = (\widehat{S}_{Ip}, \nabla \widehat{S}_{Ip})$.
* `sum_wlsCorrectedBasis`, `sum_wlsCorrectedBasis_smul_node`, `sum_wlsCorrectedBasis_affine`,
  `sum_wlsCorrectedGrad`, `sum_affine_smul_wlsCorrectedGrad`, and
  `wlsCorrectedBasis_eq_self_of_reproduces`: exact partition of unity, linear position
  reproduction, affine scalar reproduction, zero gradient of constants, exact gradient of affine
  fields, and interior identity preservation when $\mathbf{M}^{-1} \mathbf{M} = \mathbf{I}$.
* `printedWlsCorrectionFn`, `repairedWlsCorrectionFn`, `printedWlsCorrectionFn_self`,
  `repairedWlsCorrectionFn_self`, and `boundary1D_printedWlsCorrectionFn_counterexample`:
  comparison between the literal and repaired WLS scalar correction functions at
  $\mathbf{x} = \mathbf{x}_p$ and a concrete one-dimensional boundary counterexample on genuine
  quadratic B-spline weights.
* `exists_neg_weight_of_strict_separating` and `splashed1D_wlsCorrectedBasis_neg_witness`:
  general one-sided convex-hull obstruction to nonnegative linear-reproducing weights and a
  concrete positive-weight quadratic B-spline stencil where single-step WLS yields a strictly
  negative corrected weight.
* `clipNegativeWeights`, `wlsSingleStep`, `iterativeWlsLoop`, and `iterativeWlsKernelCorrection`
  (`iterativeWlsKernelCorrection_of_sum_eq_one`, `iterativeWlsKernelCorrection_one`,
  `iterativeWlsKernelCorrection_stabilizes`): iterative WLS kernel-correction algorithm, interior
  bypass when $\sum_I S_{Ip} = 1$, recovery of single-step WLS at $\mathrm{maxIter} = 1$, and
  early termination once corrected weights are nonnegative.
* `blurredNodalPorosity`, `blurredNodalParam`, `shepardNodalPorosity`, and
  `interfaceBlurredPorosity` (`sum_mul_blurredNodalPorosity`, `blurredNodalPorosity_const`,
  `shepardNodalPorosity_const`, `shepardNodalPorosity_eq_porous_on_interface`,
  `interfaceBlurredPorosity_mem_Ioo`, `interfaceBlurredPorosity_midpoint`,
  `interfaceBlurredPorosity_symm_sum`): volume-normalized blurred porosity and permeability P2G
  mapping, global discrete pore-volume conservation, and analytical comparison with porous-only
  Shepard interpolation across free-fluid / porous interfaces.
* `scaledParticleVolume`, `taylorPorosityUpdate`, `clampedPorosity`, and `iterParticleVolume`:
  particle mass-conserving volume scaling, first-order Taylor porosity update, physical porosity
  clamping, and within-iteration volume update (paired with `porosityViscosity` from
  `ContinuumBalance`).

## Source correspondence

Corresponds to `article.tex` (`arXiv:2402.11719v1`):
* Section 2.5 (`\label{subsec:porosity_field}`, `\label{eq:nodal_porosity}`,
  `\label{rem:smoothing_type}`, `\label{eq:nodal_porosity_NG}`, lines 386–430):
  `blurredNodalPorosity`, `blurredNodalParam`, `shepardNodalPorosity`,
  `sum_mul_blurredNodalPorosity`, `shepardNodalPorosity_eq_porous_on_interface`,
  `interfaceBlurredPorosity_mem_Ioo`, `scaledParticleVolume`.
* Section 2.6 (`\label{eq:iterative_porosity}`, lines 504–520): `taylorPorosityUpdate`,
  `clampedPorosity`, `clampedPorosity_physical_bounds`, `iterParticleVolume` (with
  within-iteration effective viscosity given by `porosityViscosity`).
* Appendix B (`\label{app:basis_funct_it_kc}`, `\label{eq:kernel_correction_function}`,
  `\label{eq:moment_matrix}`, `\label{eq:moment_matrix_inv}`,
  `\label{eq:kernel_correction_function_2}`, `\label{al:iterative_kc}`, lines 1481–1554):
  `wlsPolyBasis`, `wlsMomentMatrix`, `wlsCorrectedBasis`, `wlsCorrectedGrad`,
  `sum_wlsCorrectedBasis`, `sum_wlsCorrectedBasis_smul_node`, `sum_affine_smul_wlsCorrectedGrad`,
  `splashed1D_wlsCorrectedBasis_neg_witness`, `iterativeWlsKernelCorrection`.

-/

public section

open Matrix Set

noncomputable section

namespace Papers.arxiv_2402_11719

/-! ### Weighted-least-squares moment matrix and kernel-correction operator -/

/-- Linear polynomial basis vector $\mathbf{P}(\mathbf{z}) = [1, z_0, \dots, z_{d-1}] \in
\mathbb{R}^{d+1}$ associated with a relative spatial offset $\mathbf{z} \in \mathbb{R}^d$. -/
def wlsPolyBasis {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  Fin.cons 1 (fun j ↦ z j)
theorem wlsPolyBasis_def {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    wlsPolyBasis z = Fin.cons 1 (fun j ↦ z j) := by rfl
@[simp, grind =] theorem wlsPolyBasis_zero_idx {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    wlsPolyBasis z 0 = 1 := by rfl
@[simp, grind =] theorem wlsPolyBasis_succ {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    wlsPolyBasis z j.succ = z j := by rfl

/-- Weighted-least-squares $(d + 1) \times (d + 1)$ moment matrix
$\mathbf{M}(\mathbf{x}_p) = \sum_I S_I\,\mathbf{P}^T(\mathbf{x}_I - \mathbf{x}_p)\,
\mathbf{P}(\mathbf{x}_I - \mathbf{x}_p)$. -/
def wlsMomentMatrix {ι : Type*} [Fintype ι] {d : ℕ} (S : ι → ℝ)
    (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  ∑ I : ι, S I • Matrix.of (fun a b ↦
    wlsPolyBasis (xNode I - xp) a * wlsPolyBasis (xNode I - xp) b)
theorem wlsMomentMatrix_def {ι : Type*} [Fintype ι] {d : ℕ} (S : ι → ℝ)
    (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d)) :
    wlsMomentMatrix S xNode xp = ∑ I : ι, S I • Matrix.of (fun a b ↦
      wlsPolyBasis (xNode I - xp) a * wlsPolyBasis (xNode I - xp) b) := by rfl
@[simp, grind =] theorem wlsMomentMatrix_apply {ι : Type*} [Fintype ι] {d : ℕ} (S : ι → ℝ)
    (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d)) (a b : Fin (d + 1)) :
    wlsMomentMatrix S xNode xp a b =
      ∑ I : ι, S I * (wlsPolyBasis (xNode I - xp) a * wlsPolyBasis (xNode I - xp) b) := by
  simp [wlsMomentMatrix, Matrix.sum_apply]

/-- Top-left scalar block $C_1 = (\mathbf{M}^{-1})_{0,0}$ of an inverse moment matrix. -/
def wlsBlockC1 {d : ℕ} (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : ℝ := Minv 0 0
theorem wlsBlockC1_def {d : ℕ} (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    wlsBlockC1 Minv = Minv 0 0 := by rfl

/-- Lower-left spatial vector block $\mathbf{C}_2 \in \mathbb{R}^d$ given by
$(\mathbf{C}_2)_j = (\mathbf{M}^{-1})_{j+1, 0}$. -/
def wlsBlockC2 {d : ℕ} (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ Minv j.succ 0)
theorem wlsBlockC2_def {d : ℕ} (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    wlsBlockC2 Minv = WithLp.toLp 2 (fun j ↦ Minv j.succ 0) := by rfl
@[simp, grind =] theorem wlsBlockC2_apply {d : ℕ} (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (j : Fin d) : wlsBlockC2 Minv j = Minv j.succ 0 := by rfl

/-- Lower-right $d \times d$ spatial block
$(\mathbf{C}_3)_{i,j} = (\mathbf{M}^{-1})_{i+1, j+1}$. -/
def wlsBlockC3 {d : ℕ} (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun i j ↦ Minv i.succ j.succ)
theorem wlsBlockC3_def {d : ℕ} (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    wlsBlockC3 Minv = Matrix.of (fun i j ↦ Minv i.succ j.succ) := by rfl
@[simp, grind =] theorem wlsBlockC3_apply {d : ℕ} (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (i j : Fin d) : wlsBlockC3 Minv i j = Minv i.succ j.succ := by rfl

/-- WLS-corrected nodal basis function $\widehat{S}_{Ip} = \bigl(C_1 + \mathbf{C}_2 \cdot
(\mathbf{x}_I - \mathbf{x}_p)\bigr) S_{Ip}$. -/
def wlsCorrectedBasis {ι : Type*} {d : ℕ} (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : ι → ℝ) (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d))
    (I : ι) : ℝ :=
  (wlsBlockC1 Minv + inner ℝ (wlsBlockC2 Minv) (xNode I - xp)) * S I
theorem wlsCorrectedBasis_def {ι : Type*} {d : ℕ}
    (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (S : ι → ℝ)
    (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d)) (I : ι) :
    wlsCorrectedBasis Minv S xNode xp I =
      (wlsBlockC1 Minv + inner ℝ (wlsBlockC2 Minv) (xNode I - xp)) * S I := by rfl

/-- WLS-corrected nodal basis gradient $\nabla \widehat{S}_{Ip} = \bigl(\mathbf{C}_2 +
\mathbf{C}_3 (\mathbf{x}_I - \mathbf{x}_p)\bigr) S_{Ip}$ in `EuclideanSpace ℝ (Fin d)`. -/
def wlsCorrectedGrad {ι : Type*} {d : ℕ} (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : ι → ℝ) (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d))
    (I : ι) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦
    (wlsBlockC2 Minv j + ∑ k : Fin d, wlsBlockC3 Minv j k * (xNode I k - xp k)) * S I
theorem wlsCorrectedGrad_def {ι : Type*} {d : ℕ}
    (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (S : ι → ℝ)
    (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d)) (I : ι) :
    wlsCorrectedGrad Minv S xNode xp I = WithLp.toLp 2 fun j ↦
      (wlsBlockC2 Minv j + ∑ k : Fin d, wlsBlockC3 Minv j k * (xNode I k - xp k)) * S I := by rfl
@[simp, grind =] theorem wlsCorrectedGrad_apply {ι : Type*} {d : ℕ}
    (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (S : ι → ℝ)
    (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d)) (I : ι) (j : Fin d) :
    wlsCorrectedGrad Minv S xNode xp I j =
      (wlsBlockC2 Minv j + ∑ k : Fin d, wlsBlockC3 Minv j k * (xNode I k - xp k)) * S I := by rfl

private lemma wlsCorrectedBasis_eq_mulVec_zero {ι : Type*} {d : ℕ}
    {Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hSymm : Minv.IsSymm) (S : ι → ℝ)
    (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d)) (I : ι) :
    wlsCorrectedBasis Minv S xNode xp I =
      (Minv *ᵥ wlsPolyBasis (xNode I - xp)) 0 * S I := by
  rw [wlsCorrectedBasis_def, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [wlsPolyBasis_zero_idx, mul_one, wlsPolyBasis_succ, PiLp.sub_apply, wlsBlockC1_def,
    PiLp.inner_apply, wlsBlockC2_apply, RCLike.inner_apply, conj_trivial]
  have hsum : ∑ j : Fin d, (xNode I j - xp j) * Minv j.succ 0 =
      ∑ j : Fin d, Minv 0 j.succ * (xNode I j - xp j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hSymm.apply j.succ 0, mul_comm]
  rw [hsum]

private lemma wlsCorrectedGrad_eq_mulVec_succ {ι : Type*} {d : ℕ}
    (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (S : ι → ℝ)
    (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d)) (I : ι) (j : Fin d) :
    wlsCorrectedGrad Minv S xNode xp I j =
      (Minv *ᵥ wlsPolyBasis (xNode I - xp)) j.succ * S I := by
  rw [wlsCorrectedGrad_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp [wlsBlockC2_apply, wlsBlockC3_apply]

section WlsProperties

variable {ι : Type*} [Fintype ι] {d : ℕ}

private lemma sum_euclideanSpace_apply (v : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ I : ι, v I) j = ∑ I : ι, v I j := by
  have h1 : (∑ I : ι, v I) = nodalVecInterp (fun _ ↦ (1 : ℝ)) v := by
    simp [nodalVecInterp_def]
  rw [h1, nodalVecInterp_apply, nodalScalarInterp_def]
  exact Finset.sum_congr rfl fun I _ ↦ one_mul _

/-- The WLS moment matrix $\mathbf{M}(\mathbf{x}_p)$ is symmetric for arbitrary nodal weights. -/
theorem wlsMomentMatrix_isSymm (S : ι → ℝ) (xNode : ι → EuclideanSpace ℝ (Fin d))
    (xp : EuclideanSpace ℝ (Fin d)) :
    (wlsMomentMatrix S xNode xp).IsSymm := by
  refine Matrix.IsSymm.ext fun a b ↦ ?_
  simp only [wlsMomentMatrix_apply]
  exact Finset.sum_congr rfl fun I _ ↦ by ring

/-- Sum-of-squares factorization of the quadratic form associated with `wlsMomentMatrix`. -/
theorem wlsMomentMatrix_quadForm_eq (S : ι → ℝ) (xNode : ι → EuclideanSpace ℝ (Fin d))
    (xp : EuclideanSpace ℝ (Fin d)) (v : Fin (d + 1) → ℝ) :
    ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), v a * wlsMomentMatrix S xNode xp a b * v b =
      ∑ I : ι, S I * (∑ a : Fin (d + 1), v a * wlsPolyBasis (xNode I - xp) a) ^ 2 := by
  have hswap : ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), v a * wlsMomentMatrix S xNode xp a b * v b =
      ∑ I : ι, ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
        v a * (S I * (wlsPolyBasis (xNode I - xp) a * wlsPolyBasis (xNode I - xp) b)) * v b := by
    simp_rw [wlsMomentMatrix_apply, Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      arg 2
      ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  calc
    ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
        v a * (S I * (wlsPolyBasis (xNode I - xp) a * wlsPolyBasis (xNode I - xp) b)) * v b =
      S I * ((∑ a : Fin (d + 1), v a * wlsPolyBasis (xNode I - xp) a) *
        (∑ b : Fin (d + 1), v b * wlsPolyBasis (xNode I - xp) b)) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = S I * (∑ a : Fin (d + 1), v a * wlsPolyBasis (xNode I - xp) a) ^ 2 := by ring

/-- For nonnegative nodal weights $S_I \ge 0$, the WLS moment matrix is positive semi-definite. -/
theorem wlsMomentMatrix_posSemidef {S : ι → ℝ} (hS : ∀ I : ι, 0 ≤ S I)
    (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d))
    (v : Fin (d + 1) → ℝ) :
    0 ≤ ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), v a * wlsMomentMatrix S xNode xp a b * v b := by
  rw [wlsMomentMatrix_quadForm_eq]
  exact Finset.sum_nonneg fun I _ ↦ mul_nonneg (hS I) (sq_nonneg _)

/-- Any left inverse `Minv` of `wlsMomentMatrix S xNode xp` is automatically symmetric. -/
theorem isSymm_of_mul_wlsMomentMatrix_eq_one {Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {S : ι → ℝ} {xNode : ι → EuclideanSpace ℝ (Fin d)} {xp : EuclideanSpace ℝ (Fin d)}
    (hInv : Minv * wlsMomentMatrix S xNode xp = 1) :
    Minv.IsSymm := by
  have hT : (wlsMomentMatrix S xNode xp)ᵀ * Minvᵀ = 1 := by
    simpa [Matrix.transpose_mul] using congr_arg Matrix.transpose hInv
  rw [(wlsMomentMatrix_isSymm S xNode xp).eq] at hT
  exact Matrix.right_inv_eq_left_inv hT hInv

private lemma sum_mulVec_wlsPolyBasis_eq_one {Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {S : ι → ℝ} {xNode : ι → EuclideanSpace ℝ (Fin d)} {xp : EuclideanSpace ℝ (Fin d)}
    (hInv : Minv * wlsMomentMatrix S xNode xp = 1) (a b : Fin (d + 1)) :
    ∑ I : ι, ((Minv *ᵥ wlsPolyBasis (xNode I - xp)) a * S I) *
        wlsPolyBasis (xNode I - xp) b =
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) a b := by
  calc
    ∑ I : ι, ((Minv *ᵥ wlsPolyBasis (xNode I - xp)) a * S I) *
        wlsPolyBasis (xNode I - xp) b =
      ∑ I : ι, ∑ k : Fin (d + 1),
        Minv a k * (S I * (wlsPolyBasis (xNode I - xp) k * wlsPolyBasis (xNode I - xp) b)) := by
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : Fin (d + 1), Minv a k * wlsMomentMatrix S xNode xp k b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [wlsMomentMatrix_apply, Finset.mul_sum]
    _ = (Minv * wlsMomentMatrix S xNode xp) a b := Matrix.mul_apply.symm
    _ = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) a b := by rw [hInv]

/-- Exact partition of unity $\sum_I \widehat{S}_{Ip} = 1$ for WLS-corrected basis weights
whenever `Minv * wlsMomentMatrix S xNode xp = 1`. -/
theorem sum_wlsCorrectedBasis {Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {S : ι → ℝ} {xNode : ι → EuclideanSpace ℝ (Fin d)} {xp : EuclideanSpace ℝ (Fin d)}
    (hInv : Minv * wlsMomentMatrix S xNode xp = 1) :
    ∑ I : ι, wlsCorrectedBasis Minv S xNode xp I = 1 := by
  have hSymm := isSymm_of_mul_wlsMomentMatrix_eq_one hInv
  simpa [wlsCorrectedBasis_eq_mulVec_zero hSymm] using sum_mulVec_wlsPolyBasis_eq_one hInv 0 0

/-- Zero first-moment condition $\sum_I \widehat{S}_{Ip}\,(\mathbf{x}_I - \mathbf{x}_p) = 0$ for
WLS-corrected basis weights. -/
theorem sum_wlsCorrectedBasis_sub_eq_zero {Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {S : ι → ℝ} {xNode : ι → EuclideanSpace ℝ (Fin d)} {xp : EuclideanSpace ℝ (Fin d)}
    (hInv : Minv * wlsMomentMatrix S xNode xp = 1) (j : Fin d) :
    ∑ I : ι, wlsCorrectedBasis Minv S xNode xp I * (xNode I j - xp j) = 0 := by
  have hSymm := isSymm_of_mul_wlsMomentMatrix_eq_one hInv
  have hm := sum_mulVec_wlsPolyBasis_eq_one hInv 0 j.succ
  rw [Matrix.one_apply_ne (Fin.succ_ne_zero j).symm] at hm
  simpa [wlsCorrectedBasis_eq_mulVec_zero hSymm] using hm

/-- Exact linear coordinate reproduction $\sum_I \widehat{S}_{Ip}\,\mathbf{x}_I = \mathbf{x}_p$
for WLS-corrected basis weights whenever `Minv * wlsMomentMatrix S xNode xp = 1`. -/
theorem sum_wlsCorrectedBasis_smul_node {Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {S : ι → ℝ} {xNode : ι → EuclideanSpace ℝ (Fin d)} {xp : EuclideanSpace ℝ (Fin d)}
    (hInv : Minv * wlsMomentMatrix S xNode xp = 1) :
    ∑ I : ι, wlsCorrectedBasis Minv S xNode xp I • xNode I = xp := by
  ext j
  have h0 := sum_wlsCorrectedBasis_sub_eq_zero hInv j
  have h1 := sum_wlsCorrectedBasis hInv
  rw [← nodalVecInterp_def, nodalVecInterp_apply, nodalScalarInterp_def]
  have hsplit : ∑ I : ι, wlsCorrectedBasis Minv S xNode xp I * (xNode I j - xp j) =
      (∑ I : ι, wlsCorrectedBasis Minv S xNode xp I * xNode I j) -
        (∑ I : ι, wlsCorrectedBasis Minv S xNode xp I) * xp j := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun I _ ↦ by ring
  rw [hsplit, h1, one_mul] at h0
  linarith

/-- Exact affine scalar field reproduction
$\sum_I \widehat{S}_{Ip}\,(a + \langle \mathbf{b}, \mathbf{x}_I \rangle) =
a + \langle \mathbf{b}, \mathbf{x}_p \rangle$ for WLS-corrected basis weights. -/
theorem sum_wlsCorrectedBasis_affine {Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {S : ι → ℝ} {xNode : ι → EuclideanSpace ℝ (Fin d)} {xp : EuclideanSpace ℝ (Fin d)}
    (hInv : Minv * wlsMomentMatrix S xNode xp = 1)
    (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    ∑ I : ι, wlsCorrectedBasis Minv S xNode xp I * (a + inner ℝ b (xNode I)) =
      a + inner ℝ b xp := by
  have h1 := sum_wlsCorrectedBasis hInv
  have hpos := sum_wlsCorrectedBasis_smul_node hInv
  calc
    ∑ I : ι, wlsCorrectedBasis Minv S xNode xp I * (a + inner ℝ b (xNode I)) =
      (∑ I : ι, wlsCorrectedBasis Minv S xNode xp I) * a +
        inner ℝ b (∑ I : ι, wlsCorrectedBasis Minv S xNode xp I • xNode I) := by
      rw [Finset.sum_mul, inner_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [real_inner_smul_right]; ring
    _ = a + inner ℝ b xp := by rw [h1, one_mul, hpos]

/-- Zero gradient of constants $\sum_I \nabla \widehat{S}_{Ip} = \mathbf{0}$ for WLS-corrected
gradients whenever `Minv * wlsMomentMatrix S xNode xp = 1`. -/
theorem sum_wlsCorrectedGrad {Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {S : ι → ℝ} {xNode : ι → EuclideanSpace ℝ (Fin d)} {xp : EuclideanSpace ℝ (Fin d)}
    (hInv : Minv * wlsMomentMatrix S xNode xp = 1) :
    ∑ I : ι, wlsCorrectedGrad Minv S xNode xp I = 0 := by
  ext j
  rw [sum_euclideanSpace_apply, PiLp.zero_apply]
  have hm := sum_mulVec_wlsPolyBasis_eq_one hInv j.succ 0
  rw [Matrix.one_apply_ne (Fin.succ_ne_zero j)] at hm
  simpa [← wlsCorrectedGrad_eq_mulVec_succ] using hm

/-- Exact gradient reproduction $\sum_I (a + \langle \mathbf{b}, \mathbf{x}_I \rangle)\,
\nabla \widehat{S}_{Ip} = \mathbf{b}$ for any affine field under WLS kernel correction. -/
theorem sum_affine_smul_wlsCorrectedGrad {Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {S : ι → ℝ} {xNode : ι → EuclideanSpace ℝ (Fin d)} {xp : EuclideanSpace ℝ (Fin d)}
    (hInv : Minv * wlsMomentMatrix S xNode xp = 1)
    (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    ∑ I : ι, (a + inner ℝ b (xNode I)) • wlsCorrectedGrad Minv S xNode xp I = b := by
  ext j
  have h0 : ∑ I : ι, wlsCorrectedGrad Minv S xNode xp I j = 0 := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) (sum_wlsCorrectedGrad hInv)
    rwa [sum_euclideanSpace_apply, PiLp.zero_apply] at this
  have hkron : ∀ l : Fin d,
      ∑ I : ι, wlsCorrectedGrad Minv S xNode xp I j * xNode I l = if j = l then 1 else 0 := by
    intro l
    have hm := sum_mulVec_wlsPolyBasis_eq_one hInv j.succ l.succ
    simp only [← wlsCorrectedGrad_eq_mulVec_succ, wlsPolyBasis_succ, PiLp.sub_apply,
      Matrix.one_apply, Fin.succ_inj] at hm
    have hsplit : ∑ I : ι, wlsCorrectedGrad Minv S xNode xp I j * (xNode I l - xp l) =
        (∑ I : ι, wlsCorrectedGrad Minv S xNode xp I j * xNode I l) -
          (∑ I : ι, wlsCorrectedGrad Minv S xNode xp I j) * xp l := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun I _ ↦ by ring
    rw [hsplit, h0, zero_mul, sub_zero] at hm
    exact hm
  rw [← nodalVecInterp_def, nodalVecInterp_apply, nodalScalarInterp_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  calc
    ∑ I : ι, (a + ∑ l : Fin d, xNode I l * b l) * wlsCorrectedGrad Minv S xNode xp I j =
      a * (∑ I : ι, wlsCorrectedGrad Minv S xNode xp I j) +
        ∑ l : Fin d, b l * ∑ I : ι, wlsCorrectedGrad Minv S xNode xp I j * xNode I l := by
      rw [Finset.mul_sum]
      have hlin : ∑ l : Fin d, b l * ∑ I : ι, wlsCorrectedGrad Minv S xNode xp I j * xNode I l =
          ∑ I : ι, (∑ l : Fin d, xNode I l * b l) * wlsCorrectedGrad Minv S xNode xp I j := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hlin, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun I _ ↦ by ring
    _ = b j := by
      rw [h0, mul_zero, zero_add]
      simp_rw [hkron]
      simp

/-- Interior identity preservation: if the uncorrected weights `S` already satisfy partition of
unity $\sum_I S_I = 1$ and linear reproduction $\sum_I S_I \mathbf{x}_I = \mathbf{x}_p$, then
$C_1 = 1$, $\mathbf{C}_2 = \mathbf{0}$, and $\widehat{S}_{Ip} = S_{Ip}$ for every node $I$. -/
theorem wlsCorrectedBasis_eq_self_of_reproduces
    {Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {S : ι → ℝ}
    {xNode : ι → EuclideanSpace ℝ (Fin d)} {xp : EuclideanSpace ℝ (Fin d)}
    (hInv : Minv * wlsMomentMatrix S xNode xp = 1)
    (hPU : ∑ I : ι, S I = 1) (hLin : ∑ I : ι, S I • xNode I = xp) :
    wlsBlockC1 Minv = 1 ∧ wlsBlockC2 Minv = 0 ∧
      ∀ I : ι, wlsCorrectedBasis Minv S xNode xp I = S I := by
  let e0 : Fin (d + 1) → ℝ := Pi.single 0 1
  have hMe0 : wlsMomentMatrix S xNode xp *ᵥ e0 = e0 := by
    ext a
    refine Fin.cases ?_ (fun j ↦ ?_) a
    · simp [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hPU]
    · simp only [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_eq_same, mul_one,
        Pi.single_eq_of_ne (Fin.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero,
        wlsMomentMatrix_apply, wlsPolyBasis_succ, PiLp.sub_apply, wlsPolyBasis_zero_idx]
      have hj := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hLin
      rw [← nodalVecInterp_def, nodalVecInterp_apply, nodalScalarInterp_def] at hj
      have hsplit : ∑ I : ι, S I * (xNode I j - xp j) =
          (∑ I : ι, S I * xNode I j) - (∑ I : ι, S I) * xp j := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun I _ ↦ by ring
      rw [hsplit, hj, hPU, one_mul, sub_self]
  have hMinv_e0 : Minv *ᵥ e0 = e0 := by
    calc
      Minv *ᵥ e0 = Minv *ᵥ (wlsMomentMatrix S xNode xp *ᵥ e0) := by rw [hMe0]
      _ = (Minv * wlsMomentMatrix S xNode xp) *ᵥ e0 :=
        Matrix.mulVec_mulVec e0 Minv (wlsMomentMatrix S xNode xp)
      _ = e0 := by rw [hInv, Matrix.one_mulVec]
  have hC1 : wlsBlockC1 Minv = 1 := by
    have h0 := congr_fun hMinv_e0 0
    simpa [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, wlsBlockC1_def] using h0
  have hC2 : wlsBlockC2 Minv = 0 := by
    ext j
    have hj := congr_fun hMinv_e0 j.succ
    simpa [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, wlsBlockC2_apply] using hj
  refine ⟨hC1, hC2, fun I ↦ ?_⟩
  rw [wlsCorrectedBasis_def, hC1, hC2, inner_zero_left, add_zero, one_mul]

end WlsProperties

/-! ### Typographical discrepancy and repair in the WLS scalar correction formula -/

/-- Literal WLS scalar correction function
$\widehat{C}_{\mathrm{printed}}(\mathbf{x}, \mathbf{x}_I) =
\mathbf{P}(\mathbf{x} - \mathbf{x}_p)\,\mathbf{M}^{-1}\,\mathbf{P}^T(\mathbf{x} - \mathbf{x}_p)$,
whose second factor repeats $\mathbf{x} - \mathbf{x}_p$ independent of $\mathbf{x}_I$. -/
def printedWlsCorrectionFn {d : ℕ} (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (xp x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun _ ↦ dotProduct (wlsPolyBasis (x - xp)) (Minv *ᵥ wlsPolyBasis (x - xp))

/-- Repaired WLS scalar correction function $\widehat{C}(\mathbf{x}, \mathbf{x}_I) =
\mathbf{P}(\mathbf{x} - \mathbf{x}_p)\,\mathbf{M}^{-1}\,\mathbf{P}^T(\mathbf{x}_I - \mathbf{x}_p)$
using the nodal offset $\mathbf{x}_I - \mathbf{x}_p$ in the column factor. -/
def repairedWlsCorrectionFn {d : ℕ} (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (xp x xI : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dotProduct (wlsPolyBasis (x - xp)) (Minv *ᵥ wlsPolyBasis (xI - xp))

theorem printedWlsCorrectionFn_def {d : ℕ} (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (xp x xI : EuclideanSpace ℝ (Fin d)) :
    printedWlsCorrectionFn Minv xp x xI =
      dotProduct (wlsPolyBasis (x - xp)) (Minv *ᵥ wlsPolyBasis (x - xp)) := by rfl

theorem repairedWlsCorrectionFn_def {d : ℕ} (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (xp x xI : EuclideanSpace ℝ (Fin d)) :
    repairedWlsCorrectionFn Minv xp x xI =
      dotProduct (wlsPolyBasis (x - xp)) (Minv *ᵥ wlsPolyBasis (xI - xp)) := by rfl

/-- Evaluated at $\mathbf{x} = \mathbf{x}_p$, `printedWlsCorrectionFn` collapses to the
node-independent constant $C_1 = (\mathbf{M}^{-1})_{0,0}$. -/
@[simp, grind =]
theorem printedWlsCorrectionFn_self {d : ℕ} (Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (xp xI : EuclideanSpace ℝ (Fin d)) :
    printedWlsCorrectionFn Minv xp xp xI = wlsBlockC1 Minv := by
  simp [printedWlsCorrectionFn, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, wlsBlockC1_def]

/-- Evaluated at $\mathbf{x} = \mathbf{x}_p$ for symmetric $\mathbf{M}^{-1}$,
`repairedWlsCorrectionFn` equals
$C_1 + \langle \mathbf{C}_2, \mathbf{x}_I - \mathbf{x}_p \rangle$, matching the block-expanded
WLS operator `wlsCorrectedBasis`. -/
theorem repairedWlsCorrectionFn_self {d : ℕ} {Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hSymm : Minv.IsSymm) (xp xI : EuclideanSpace ℝ (Fin d)) :
    repairedWlsCorrectionFn Minv xp xp xI =
      wlsBlockC1 Minv + inner ℝ (wlsBlockC2 Minv) (xI - xp) := by
  rw [repairedWlsCorrectionFn, sub_self, dotProduct, Fin.sum_univ_succ]
  simp only [wlsPolyBasis_zero_idx, one_mul, PiLp.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_one,
    wlsPolyBasis_succ, PiLp.sub_apply, wlsBlockC1_def, PiLp.inner_apply, wlsBlockC2_apply,
    RCLike.inner_apply, conj_trivial]
  have hsum : ∑ j : Fin d, Minv 0 j.succ * (xI j - xp j) =
      ∑ j : Fin d, (xI j - xp j) * Minv j.succ 0 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hSymm.apply j.succ 0, mul_comm]
  rw [hsum]

/-- Multiplying `repairedWlsCorrectionFn Minv xp xp (xNode I)` by $S_I$ recovers
`wlsCorrectedBasis Minv S xNode xp I` for any symmetric `Minv`. -/
theorem repairedWlsCorrectionFn_mul_eq_wlsCorrectedBasis {ι : Type*} {d : ℕ}
    {Minv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hSymm : Minv.IsSymm)
    (S : ι → ℝ) (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d)) (I : ι) :
    repairedWlsCorrectionFn Minv xp xp (xNode I) * S I =
      wlsCorrectedBasis Minv S xNode xp I := by
  rw [repairedWlsCorrectionFn_self hSymm, wlsCorrectedBasis_def]

private lemma quadBSplineBasis_1D_eval (h xNode0 xp0 : ℝ) :
    quadBSplineBasis h (EuclideanSpace.single (0 : Fin 1) xNode0)
        (EuclideanSpace.single (0 : Fin 1) xp0) =
      quadBSpline1D ((xp0 - xNode0) / h) := by
  rw [quadBSplineBasis_def, Fin.prod_univ_one]
  simp

/-- Concrete 1D boundary counterexample ($d = 1$, $h = 1$, active domain nodes $x_0 = 0, x_1 = 1$,
boundary particle $x_p = 1 / 4 \in [0, h / 2)$) on genuine quadratic B-spline weights
$S_0 = 11 / 16 > 0$, $S_1 = 9 / 32 > 0$: the moment matrix $\mathbf{M}$ is invertible, yet
`printedWlsCorrectionFn` violates both partition of unity ($\sum_I \widehat{S}_I = 3193 / 3168
\ne 1$) and linear reproduction ($\sum_I \widehat{S}_I x_I = 103 / 352 \ne 1 / 4$), whereas
`repairedWlsCorrectionFn` satisfies both identities exactly. -/
theorem boundary1D_printedWlsCorrectionFn_counterexample :
    let xNode : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![EuclideanSpace.single 0 0, EuclideanSpace.single 0 1]
    let xp : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 4)
    let S : Fin 2 → ℝ := fun I ↦ quadBSplineBasis 1 (xNode I) xp
    let M : Matrix (Fin 2) (Fin 2) ℝ := wlsMomentMatrix S xNode xp
    (∀ I : Fin 2, 0 < S I) ∧
      ∑ I : Fin 2, S I < 1 ∧
      IsUnit M.det ∧
      ∑ I : Fin 2, printedWlsCorrectionFn M⁻¹ xp xp (xNode I) * S I ≠ 1 ∧
      ∑ I : Fin 2, (printedWlsCorrectionFn M⁻¹ xp xp (xNode I) * S I) • xNode I ≠ xp ∧
      ∑ I : Fin 2, repairedWlsCorrectionFn M⁻¹ xp xp (xNode I) * S I = 1 ∧
      ∑ I : Fin 2, (repairedWlsCorrectionFn M⁻¹ xp xp (xNode I) * S I) • xNode I = xp := by
  intro xNode xp S M
  have hS0 : S 0 = 11 / 16 := by
    change quadBSplineBasis 1 (EuclideanSpace.single 0 0) (EuclideanSpace.single 0 (1 / 4)) = _
    rw [quadBSplineBasis_1D_eval, quadBSpline1D_eq_central (by norm_num)]
    norm_num
  have hS1 : S 1 = 9 / 32 := by
    change quadBSplineBasis 1 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 (1 / 4)) = _
    rw [quadBSplineBasis_1D_eval, quadBSpline1D_eq_outer (by norm_num) (by norm_num)]
    norm_num
  let Minv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(103 / 99 : ℝ), -20 / 99], ![-20 / 99, 496 / 99]]
  have hMul : Minv * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Minv, M, wlsMomentMatrix_apply, Fin.sum_univ_two, hS0, hS1, xNode, xp, wlsPolyBasis,
        Matrix.mul_apply, PiLp.single_apply] <;> norm_num
  have hdet_eq : Minv.det * M.det = 1 := by
    simpa [Matrix.det_mul] using congr_arg Matrix.det hMul
  have hdet : IsUnit M.det := ⟨⟨M.det, Minv.det, mul_comm Minv.det M.det ▸ hdet_eq, hdet_eq⟩, rfl⟩
  have hMinv_eq : M⁻¹ = Minv := Matrix.inv_eq_left_inv hMul
  have hInv : M⁻¹ * M = 1 := hMinv_eq ▸ hMul
  have hSymm : (M⁻¹).IsSymm := isSymm_of_mul_wlsMomentMatrix_eq_one hInv
  refine ⟨?_, ?_, hdet, ?_, ?_, ?_, ?_⟩
  · intro I; fin_cases I <;> simp [hS0, hS1]
  · simp [Fin.sum_univ_two, hS0, hS1]; norm_num
  · simp [Fin.sum_univ_two, hMinv_eq, Minv, wlsBlockC1_def, hS0, hS1]; norm_num
  · intro hveq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hveq
    simp [Fin.sum_univ_two, hMinv_eq, Minv, wlsBlockC1_def, hS0, hS1, xNode, xp] at h0
    norm_num at h0
  · simp_rw [repairedWlsCorrectionFn_mul_eq_wlsCorrectedBasis hSymm]
    exact sum_wlsCorrectedBasis hInv
  · simp_rw [repairedWlsCorrectionFn_mul_eq_wlsCorrectedBasis hSymm]
    exact sum_wlsCorrectedBasis_smul_node hInv

/-! ### Non-positivity of single-step WLS and iterative kernel-correction algorithm -/

/-- General convex-hull obstruction: whenever a particle $\mathbf{x}_p$ is strictly separated by a
direction $\mathbf{u} \in \mathbb{R}^d$ from all active connectivity nodes ($\langle \mathbf{u},
\mathbf{x}_I - \mathbf{x}_p \rangle > 0$ for all $I$), any nodal weight family satisfying
partition of unity and linear position reproduction must assign a strictly negative weight to at
least one node. -/
theorem exists_neg_weight_of_strict_separating {ι : Type*} [Fintype ι] {d : ℕ}
    {w_hat : ι → ℝ} {xNode : ι → EuclideanSpace ℝ (Fin d)} {xp : EuclideanSpace ℝ (Fin d)}
    (hPU : ∑ I : ι, w_hat I = 1) (hLin : ∑ I : ι, w_hat I • xNode I = xp)
    (hSep : ∃ u : EuclideanSpace ℝ (Fin d), ∀ I : ι, 0 < inner ℝ u (xNode I - xp)) :
    ∃ I : ι, w_hat I < 0 := by
  rcases hSep with ⟨u, hu⟩
  by_contra hnonneg; push Not at hnonneg
  have hex_pos : ∃ I₀ : ι, 0 < w_hat I₀ := by
    by_contra hall0; push Not at hall0
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun I _ ↦ le_antisymm (hall0 I) (hnonneg I)]
  rcases hex_pos with ⟨I₀, hI₀⟩
  have hsum_pos : 0 < ∑ I : ι, w_hat I * inner ℝ u (xNode I - xp) :=
    Finset.sum_pos' (fun I _ ↦ mul_nonneg (hnonneg I) (hu I).le)
      ⟨I₀, Finset.mem_univ I₀, mul_pos hI₀ (hu I₀)⟩
  have hsum_zero : ∑ I : ι, w_hat I * inner ℝ u (xNode I - xp) = 0 := by
    calc ∑ I : ι, w_hat I * inner ℝ u (xNode I - xp)
        = inner ℝ u ((∑ I : ι, w_hat I • xNode I) - (∑ I : ι, w_hat I) • xp) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib, inner_sum]
          exact Finset.sum_congr rfl fun I _ ↦ by rw [← smul_sub, real_inner_smul_right]
      _ = 0 := by rw [hLin, hPU, one_smul, sub_self, inner_zero_right]
  linarith

/-- Concrete positive-weight quadratic B-spline witness ($d = 1$, $h = 1$, active nodes
$x_0 = 0, x_1 = 1$, splashed free-surface particle $x_p = -1 / 4$): both uncorrected B-spline
weights are strictly positive ($S_0 = 11 / 16 > 0$, $S_1 = 1 / 32 > 0$) and $\mathbf{M}$ is
invertible, yet single-step WLS yields $C_1 + \mathbf{C}_2 \cdot (\mathbf{x}_1 - \mathbf{x}_p) =
-8 < 0$ and $\widehat{S}_1 = -1 / 4 < 0$. -/
theorem splashed1D_wlsCorrectedBasis_neg_witness :
    let xNode : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![EuclideanSpace.single 0 0, EuclideanSpace.single 0 1]
    let xp : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 / 4)
    let S : Fin 2 → ℝ := fun I ↦ quadBSplineBasis 1 (xNode I) xp
    let M : Matrix (Fin 2) (Fin 2) ℝ := wlsMomentMatrix S xNode xp
    (∀ I : Fin 2, 0 < S I) ∧ IsUnit M.det ∧
      wlsBlockC1 M⁻¹ + inner ℝ (wlsBlockC2 M⁻¹) (xNode 1 - xp) < 0 ∧
      wlsCorrectedBasis M⁻¹ S xNode xp 1 < 0 := by
  intro xNode xp S M
  have hS0 : S 0 = 11 / 16 := by
    change quadBSplineBasis 1 (EuclideanSpace.single 0 0) (EuclideanSpace.single 0 (-1 / 4)) = _
    rw [quadBSplineBasis_1D_eval, quadBSpline1D_eq_central (by norm_num)]; norm_num
  have hS1 : S 1 = 1 / 32 := by
    change quadBSplineBasis 1 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 (-1 / 4)) = _
    rw [quadBSplineBasis_1D_eval, quadBSpline1D_eq_outer (by norm_num) (by norm_num)]; norm_num
  let Minv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(47 / 11 : ℝ), -108 / 11], ![-108 / 11, 368 / 11]]
  have hMul : Minv * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Minv, M, wlsMomentMatrix_apply, Fin.sum_univ_two, hS0, hS1, xNode, xp, wlsPolyBasis,
        Matrix.mul_apply, PiLp.single_apply] <;> norm_num
  have hdet_eq : Minv.det * M.det = 1 := by
    simpa [Matrix.det_mul] using congr_arg Matrix.det hMul
  have hdet : IsUnit M.det := ⟨⟨M.det, Minv.det, mul_comm Minv.det M.det ▸ hdet_eq, hdet_eq⟩, rfl⟩
  have hMinv_eq : M⁻¹ = Minv := Matrix.inv_eq_left_inv hMul
  refine ⟨fun I ↦ by fin_cases I <;> simp [hS0, hS1], hdet, ?_, ?_⟩
  · simp [hMinv_eq, Minv, wlsBlockC1_def, PiLp.inner_apply, wlsBlockC2_apply, xNode, xp,
      PiLp.single_apply]; norm_num
  · simp [wlsCorrectedBasis_def, hMinv_eq, Minv, wlsBlockC1_def, PiLp.inner_apply,
      wlsBlockC2_apply, xNode, xp, hS1, PiLp.single_apply]; norm_num

/-- Nonnegative clipping step $\widehat{S}_I \mapsto \max(\widehat{S}_I, 0)$ zeroing out negative
corrected basis weights between WLS iterations. -/
def clipNegativeWeights {ι : Type*} (w : ι → ℝ) (I : ι) : ℝ := max (w I) 0

/-- Single WLS kernel-correction pass computing $(\widehat{S}, \nabla \widehat{S}) =
\mathcal{K}_c(w)$ from the moment matrix of the current weight vector $w$. -/
def wlsSingleStep {ι : Type*} [Fintype ι] {d : ℕ}
    (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) :
    (ι → ℝ) × (ι → EuclideanSpace ℝ (Fin d)) :=
  let Minv := (wlsMomentMatrix w xNode xp)⁻¹
  (wlsCorrectedBasis Minv w xNode xp, wlsCorrectedGrad Minv w xNode xp)

/-- Bounded `while`-loop body of the iterative WLS kernel-correction algorithm: performs up to
`rem` WLS passes, terminating early if all corrected weights are nonnegative and otherwise
replacing negative weights by `0` before the next pass. -/
def iterativeWlsLoop {ι : Type*} [Fintype ι] {d : ℕ}
    (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d)) :
    ℕ → (ι → ℝ) → (ι → EuclideanSpace ℝ (Fin d)) → (ι → ℝ) × (ι → EuclideanSpace ℝ (Fin d))
  | 0, w, g => (w, g)
  | 1, w, _ => wlsSingleStep xNode xp w
  | r + 2, w, _ =>
    let step := wlsSingleStep xNode xp w
    if ∃ I : ι, step.1 I < 0 then
      iterativeWlsLoop xNode xp (r + 1) (clipNegativeWeights step.1) step.2
    else step

/-- Iterative WLS kernel-correction algorithm: returns the uncorrected pair $(S, \nabla S)$ when
partition of unity $\sum_I S_I = 1$ already holds, and otherwise executes `iterativeWlsLoop` for
at most `maxIter` iterations. -/
def iterativeWlsKernelCorrection {ι : Type*} [Fintype ι] {d : ℕ}
    (maxIter : ℕ) (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d))
    (S : ι → ℝ) (gradS : ι → EuclideanSpace ℝ (Fin d)) :
    (ι → ℝ) × (ι → EuclideanSpace ℝ (Fin d)) :=
  if ∑ I : ι, S I = 1 then (S, gradS) else iterativeWlsLoop xNode xp maxIter S gradS

theorem clipNegativeWeights_def {ι : Type*} (w : ι → ℝ) (I : ι) :
    clipNegativeWeights w I = max (w I) 0 := by rfl
@[simp] theorem clipNegativeWeights_nonneg {ι : Type*} (w : ι → ℝ) (I : ι) :
    0 ≤ clipNegativeWeights w I := by rw [clipNegativeWeights_def]; exact le_max_right _ _

/-- Negative weights are clipped to zero by `clipNegativeWeights`. -/
@[grind =] theorem clipNegativeWeights_of_neg {ι : Type*} {w : ι → ℝ} {I : ι} (h : w I < 0) :
    clipNegativeWeights w I = 0 := by rw [clipNegativeWeights_def]; exact max_eq_right h.le

/-- Nonnegative weights are preserved unchanged by `clipNegativeWeights`. -/
@[grind =] theorem clipNegativeWeights_of_nonneg {ι : Type*} {w : ι → ℝ} {I : ι} (h : 0 ≤ w I) :
    clipNegativeWeights w I = w I := by rw [clipNegativeWeights_def]; exact max_eq_left h

theorem wlsSingleStep_def {ι : Type*} [Fintype ι] {d : ℕ}
    (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) :
    wlsSingleStep xNode xp w = (wlsCorrectedBasis (wlsMomentMatrix w xNode xp)⁻¹ w xNode xp,
      wlsCorrectedGrad (wlsMomentMatrix w xNode xp)⁻¹ w xNode xp) := by rfl
@[simp] theorem iterativeWlsLoop_zero {ι : Type*} [Fintype ι] {d : ℕ}
    (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d))
    (w : ι → ℝ) (g : ι → EuclideanSpace ℝ (Fin d)) :
    iterativeWlsLoop xNode xp 0 w g = (w, g) := by rfl
@[simp] theorem iterativeWlsLoop_one {ι : Type*} [Fintype ι] {d : ℕ}
    (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d))
    (w : ι → ℝ) (g : ι → EuclideanSpace ℝ (Fin d)) :
    iterativeWlsLoop xNode xp 1 w g = wlsSingleStep xNode xp w := by rfl
theorem iterativeWlsKernelCorrection_def {ι : Type*} [Fintype ι] {d : ℕ}
    (maxIter : ℕ) (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d))
    (S : ι → ℝ) (gradS : ι → EuclideanSpace ℝ (Fin d)) :
    iterativeWlsKernelCorrection maxIter xNode xp S gradS =
      if ∑ I : ι, S I = 1 then (S, gradS) else iterativeWlsLoop xNode xp maxIter S gradS := by rfl

/-- When $\sum_I S_I = 1$, `iterativeWlsKernelCorrection` bypasses WLS inversion and returns the
uncorrected B-spline kernel and gradient unchanged. -/
theorem iterativeWlsKernelCorrection_of_sum_eq_one {ι : Type*} [Fintype ι] {d : ℕ}
    (maxIter : ℕ) (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d))
    {S : ι → ℝ} (gradS : ι → EuclideanSpace ℝ (Fin d)) (hPU : ∑ I : ι, S I = 1) :
    iterativeWlsKernelCorrection maxIter xNode xp S gradS = (S, gradS) := by
  rw [iterativeWlsKernelCorrection_def, ite_eq_left hPU]

/-- Setting `maxIter = 1` when $\sum_I S_I \ne 1$ recovers single-step WLS kernel correction
`wlsSingleStep xNode xp S`. -/
theorem iterativeWlsKernelCorrection_one {ι : Type*} [Fintype ι] {d : ℕ}
    (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d))
    {S : ι → ℝ} (gradS : ι → EuclideanSpace ℝ (Fin d)) (hPU : ∑ I : ι, S I ≠ 1) :
    iterativeWlsKernelCorrection 1 xNode xp S gradS = wlsSingleStep xNode xp S := by
  rw [iterativeWlsKernelCorrection_def, ite_eq_right hPU, iterativeWlsLoop]

/-- Early stabilization: for any iteration budget `maxIter ≥ 1` with $\sum_I S_I \ne 1$, if the
first WLS pass already produces nonnegative weights, `iterativeWlsKernelCorrection` halts
immediately and returns `wlsSingleStep xNode xp S`. -/
theorem iterativeWlsKernelCorrection_stabilizes {ι : Type*} [Fintype ι] {d : ℕ}
    {maxIter : ℕ} (hIter : 1 ≤ maxIter)
    (xNode : ι → EuclideanSpace ℝ (Fin d)) (xp : EuclideanSpace ℝ (Fin d))
    {S : ι → ℝ} (gradS : ι → EuclideanSpace ℝ (Fin d)) (hPU : ∑ I : ι, S I ≠ 1)
    (hNonneg : ∀ I : ι, 0 ≤ (wlsSingleStep xNode xp S).1 I) :
    iterativeWlsKernelCorrection maxIter xNode xp S gradS = wlsSingleStep xNode xp S := by
  rw [iterativeWlsKernelCorrection_def, ite_eq_right hPU]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hIter
  rcases k with _ | r
  · rfl
  · have hno_neg : ¬ ∃ I : ι, (wlsSingleStep xNode xp S).1 I < 0 := by push Not; exact hNonneg
    rw [show 1 + (r + 1) = r + 2 by omega, iterativeWlsLoop, ite_eq_right hno_neg]

/-! ### Blurred interface porosity & permeability mapping and iterative Taylor update -/

/-- Volume-normalized P2G blurred nodal porosity
$\theta_I = \frac{1}{V_I} \sum_{pp} S_I(\mathbf{x}_{pp})\,\theta_{pp}\,V_{pp}$. -/
def blurredNodalPorosity {ι_n ι_p : Type*} [Fintype ι_p]
    (V_node : ι_n → ℝ) (S : ι_n → ι_p → ℝ) (θ_pp V_pp : ι_p → ℝ) (I : ι_n) : ℝ :=
  (1 / V_node I) * ∑ pp : ι_p, S I pp * θ_pp pp * V_pp pp
theorem blurredNodalPorosity_def {ι_n ι_p : Type*} [Fintype ι_p]
    (V_node : ι_n → ℝ) (S : ι_n → ι_p → ℝ) (θ_pp V_pp : ι_p → ℝ) (I : ι_n) :
    blurredNodalPorosity V_node S θ_pp V_pp I =
      (1 / V_node I) * ∑ pp : ι_p, S I pp * θ_pp pp * V_pp pp := by rfl

/-- Volume-normalized P2G blurred nodal mapping
$\mathbf{\Pi}_I = \frac{1}{V_I} \sum_{pp} S_I(\mathbf{x}_{pp})\,V_{pp}\,\mathbf{\Pi}_{pp}$ for
scalar or vector porous-media parameters (intrinsic permeability $k$, Ergun constants $A, B$,
hydraulic conductivity $K$, or effective grain size $d$). -/
def blurredNodalParam {ι_n ι_p E : Type*} [Fintype ι_p] [AddCommMonoid E] [Module ℝ E]
    (V_node : ι_n → ℝ) (S : ι_n → ι_p → ℝ) (V_pp : ι_p → ℝ) (param_pp : ι_p → E) (I : ι_n) : E :=
  (1 / V_node I) • ∑ pp : ι_p, (S I pp * V_pp pp) • param_pp pp
theorem blurredNodalParam_def {ι_n ι_p E : Type*} [Fintype ι_p] [AddCommMonoid E] [Module ℝ E]
    (V_node : ι_n → ℝ) (S : ι_n → ι_p → ℝ) (V_pp : ι_p → ℝ) (param_pp : ι_p → E) (I : ι_n) :
    blurredNodalParam V_node S V_pp param_pp I =
      (1 / V_node I) • ∑ pp : ι_p, (S I pp * V_pp pp) • param_pp pp := by rfl
theorem blurredNodalParam_real_eq {ι_n ι_p : Type*} [Fintype ι_p]
    (V_node : ι_n → ℝ) (S : ι_n → ι_p → ℝ) (θ_pp V_pp : ι_p → ℝ) (I : ι_n) :
    blurredNodalParam V_node S V_pp θ_pp I = blurredNodalPorosity V_node S θ_pp V_pp I := by
  simp only [blurredNodalParam_def, blurredNodalPorosity_def, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun pp _ ↦ by ring

/-- Shepard nodal porosity interpolation
$\theta_I^{\mathrm{Shepard}} = \frac{\sum_{pp} S_I(\mathbf{x}_{pp})\,\theta_{pp}\,V_{pp}}
{\sum_{pp} S_I(\mathbf{x}_{pp})\,V_{pp}}$. -/
def shepardNodalPorosity {ι_n ι_p : Type*} [Fintype ι_p]
    (S : ι_n → ι_p → ℝ) (θ_pp V_pp : ι_p → ℝ) (I : ι_n) : ℝ :=
  (∑ pp : ι_p, S I pp * θ_pp pp * V_pp pp) / (∑ pp : ι_p, S I pp * V_pp pp)
theorem shepardNodalPorosity_def {ι_n ι_p : Type*} [Fintype ι_p]
    (S : ι_n → ι_p → ℝ) (θ_pp V_pp : ι_p → ℝ) (I : ι_n) :
    shepardNodalPorosity S θ_pp V_pp I =
      (∑ pp : ι_p, S I pp * θ_pp pp * V_pp pp) / (∑ pp : ι_p, S I pp * V_pp pp) := by rfl

/-- Two-domain blurred nodal porosity at a node of volume $V_I$ overlapping porous particles of
porosity $\theta_{\mathrm{pm}}$ with partial volume $V_{\mathrm{pm},I}$ and free-fluid complement
$V_I - V_{\mathrm{pm},I}$ of porosity $1$. -/
def interfaceBlurredPorosity (V_I V_pm_I θ_pm : ℝ) : ℝ :=
  (V_pm_I * θ_pm + (V_I - V_pm_I) * 1) / V_I
theorem interfaceBlurredPorosity_def (V_I V_pm_I θ_pm : ℝ) :
    interfaceBlurredPorosity V_I V_pm_I θ_pm =
      (V_pm_I * θ_pm + (V_I - V_pm_I) * 1) / V_I := by rfl

/-- Global discrete pore-volume conservation: if the basis functions satisfy partition of unity
$\sum_I S_I(\mathbf{x}_{pp}) = 1$ at every particle $pp$ and all nodal volumes $V_I$ are nonzero,
then $\sum_I V_I\,\theta_I = \sum_{pp} \theta_{pp}\,V_{pp}$. -/
theorem sum_mul_blurredNodalPorosity {ι_n ι_p : Type*} [Fintype ι_n] [Fintype ι_p]
    {V_node : ι_n → ℝ} {S : ι_n → ι_p → ℝ} (θ_pp V_pp : ι_p → ℝ)
    (hV : ∀ I : ι_n, V_node I ≠ 0) (hPU : ∀ pp : ι_p, ∑ I : ι_n, S I pp = 1) :
    ∑ I : ι_n, V_node I * blurredNodalPorosity V_node S θ_pp V_pp I =
      ∑ pp : ι_p, θ_pp pp * V_pp pp := by
  calc
    ∑ I : ι_n, V_node I * blurredNodalPorosity V_node S θ_pp V_pp I =
      ∑ I : ι_n, ∑ pp : ι_p, S I pp * θ_pp pp * V_pp pp :=
      Finset.sum_congr rfl fun I _ ↦ by
        rw [blurredNodalPorosity_def, ← mul_assoc, mul_one_div_cancel (hV I), one_mul]
    _ = ∑ pp : ι_p, (∑ I : ι_n, S I pp) * (θ_pp pp * V_pp pp) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun pp _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun I _ ↦ by ring
    _ = ∑ pp : ι_p, θ_pp pp * V_pp pp :=
      Finset.sum_congr rfl fun pp _ ↦ by rw [hPU pp, one_mul]

/-- Constant-porosity reproduction for `blurredNodalPorosity` when
$V_I = \sum_{pp} S_{I,pp} V_{pp} \ne 0$. -/
theorem blurredNodalPorosity_const {ι_n ι_p : Type*} [Fintype ι_p]
    {V_node : ι_n → ℝ} {S : ι_n → ι_p → ℝ} {θ_pp V_pp : ι_p → ℝ} {I : ι_n} {θ₀ : ℝ}
    (hV : V_node I = ∑ pp : ι_p, S I pp * V_pp pp) (hV0 : V_node I ≠ 0)
    (hθ : ∀ pp : ι_p, θ_pp pp = θ₀) :
    blurredNodalPorosity V_node S θ_pp V_pp I = θ₀ := by
  rw [blurredNodalPorosity_def]
  have hsum : ∑ pp : ι_p, S I pp * θ_pp pp * V_pp pp = V_node I * θ₀ := by
    rw [hV, Finset.sum_mul]; exact Finset.sum_congr rfl fun pp _ ↦ by rw [hθ pp]; ring
  rw [hsum, ← mul_assoc, one_div_mul_cancel hV0, one_mul]

/-- Constant-porosity reproduction for `shepardNodalPorosity` whenever the nodal weight-volume
denominator $\sum_{pp} S_{I,pp} V_{pp}$ is nonzero. -/
theorem shepardNodalPorosity_const {ι_n ι_p : Type*} [Fintype ι_p]
    {S : ι_n → ι_p → ℝ} {θ_pp V_pp : ι_p → ℝ} {I : ι_n} {θ₀ : ℝ}
    (hDenom : ∑ pp : ι_p, S I pp * V_pp pp ≠ 0) (hθ : ∀ pp : ι_p, θ_pp pp = θ₀) :
    shepardNodalPorosity S θ_pp V_pp I = θ₀ := by
  rw [shepardNodalPorosity_def]
  have hnum : ∑ pp : ι_p, S I pp * θ_pp pp * V_pp pp = θ₀ * ∑ pp : ι_p, S I pp * V_pp pp := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun pp _ ↦ by rw [hθ pp]; ring
  rw [hnum, mul_div_cancel_right₀ _ hDenom]

/-- Porous-only Shepard over-extension across interfaces: at any interface node $I$ overlapped by
porous particles of uniform porosity $\theta_{\mathrm{pm}}$ with positive partial volume
$0 < \sum_{pp} S_{I,pp} V_{pp} < V_I$, porous-only Shepard interpolation outputs
$\theta_{\mathrm{pm}}$ identically regardless of how small the overlap fraction is. -/
theorem shepardNodalPorosity_eq_porous_on_interface {ι_n ι_pm : Type*} [Fintype ι_pm]
    {S_pm : ι_n → ι_pm → ℝ} {θ_pm_p V_pm_p : ι_pm → ℝ} {I : ι_n} {θ_pm : ℝ}
    (hOverlap : 0 < ∑ pp : ι_pm, S_pm I pp * V_pm_p pp)
    (hθ : ∀ pp : ι_pm, θ_pm_p pp = θ_pm) :
    shepardNodalPorosity S_pm θ_pm_p V_pm_p I = θ_pm := by
  exact shepardNodalPorosity_const hOverlap.ne' hθ

/-- Equivalence between `interfaceBlurredPorosity` and `blurredNodalPorosity` over a disjoint
union `ι_pm ⊕ ι_ff` of porous particles ($\theta = \theta_{\mathrm{pm}}$) and free-fluid
particles ($\theta = 1$) partitioning the nodal volume $V_I$. -/
theorem blurredNodalPorosity_sum_domain_eq_interfaceBlurredPorosity
    {ι_n ι_pm ι_ff : Type*} [Fintype ι_pm] [Fintype ι_ff]
    {V_node : ι_n → ℝ} {S : ι_n → ι_pm ⊕ ι_ff → ℝ} {θ_pp V_pp : ι_pm ⊕ ι_ff → ℝ}
    {I : ι_n} {θ_pm : ℝ} (hθ_pm : ∀ p : ι_pm, θ_pp (Sum.inl p) = θ_pm)
    (hθ_ff : ∀ q : ι_ff, θ_pp (Sum.inr q) = 1)
    (hPart : (∑ p : ι_pm, S I (Sum.inl p) * V_pp (Sum.inl p)) +
      (∑ q : ι_ff, S I (Sum.inr q) * V_pp (Sum.inr q)) = V_node I) :
    blurredNodalPorosity V_node S θ_pp V_pp I = interfaceBlurredPorosity (V_node I)
      (∑ p : ι_pm, S I (Sum.inl p) * V_pp (Sum.inl p)) θ_pm := by
  rw [blurredNodalPorosity_def, interfaceBlurredPorosity_def, Fintype.sum_sum_type]
  have h1 : ∑ p : ι_pm, S I (Sum.inl p) * θ_pp (Sum.inl p) * V_pp (Sum.inl p) =
      (∑ p : ι_pm, S I (Sum.inl p) * V_pp (Sum.inl p)) * θ_pm := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ by rw [hθ_pm p]; ring
  have h2 : ∑ q : ι_ff, S I (Sum.inr q) * θ_pp (Sum.inr q) * V_pp (Sum.inr q) =
      (V_node I - ∑ p : ι_pm, S I (Sum.inl p) * V_pp (Sum.inl p)) * 1 := by
    have hq : ∑ q : ι_ff, S I (Sum.inr q) * θ_pp (Sum.inr q) * V_pp (Sum.inr q) =
        ∑ q : ι_ff, S I (Sum.inr q) * V_pp (Sum.inr q) :=
      Finset.sum_congr rfl fun q _ ↦ by rw [hθ_ff q]; ring
    rw [hq]; linarith
  rw [h1, h2]; ring

/-- For partial porous overlap $0 < V_{\mathrm{pm},I} < V_I$ and porous porosity
$\theta_{\mathrm{pm}} < 1$, `interfaceBlurredPorosity` lies strictly in
$(\theta_{\mathrm{pm}}, 1)$, strictly above the porous-only Shepard value
$\theta_{\mathrm{pm}}$. -/
theorem interfaceBlurredPorosity_mem_Ioo {V_I V_pm_I θ_pm : ℝ}
    (hpm_pos : 0 < V_pm_I) (hpm_lt : V_pm_I < V_I) (hθ : θ_pm < 1) :
    interfaceBlurredPorosity V_I V_pm_I θ_pm ∈ Ioo θ_pm 1 := by
  have hVI : 0 < V_I := lt_trans hpm_pos hpm_lt
  rw [interfaceBlurredPorosity_def, Set.mem_Ioo, lt_div_iff₀ hVI, div_lt_iff₀ hVI]
  exact ⟨by nlinarith, by nlinarith⟩

/-- At a centered interface ($V_{\mathrm{pm},I} = V_I / 2$ with $V_I \ne 0$),
`interfaceBlurredPorosity` evaluates to the exact midpoint $(1 + \theta_{\mathrm{pm}}) / 2$. -/
theorem interfaceBlurredPorosity_midpoint {V_I : ℝ} (hVI : V_I ≠ 0) (θ_pm : ℝ) :
    interfaceBlurredPorosity V_I (V_I / 2) θ_pm = (1 + θ_pm) / 2 := by
  rw [interfaceBlurredPorosity_def]; field_simp [hVI]; ring

/-- Anti-symmetric error cancellation around the interface midpoint: complementary overlap volumes
$V_{\mathrm{pm},I}$ and $V_I - V_{\mathrm{pm},I}$ have blurred porosities summing to
$1 + \theta_{\mathrm{pm}}$. -/
theorem interfaceBlurredPorosity_symm_sum {V_I : ℝ} (hVI : V_I ≠ 0) (V_pm_I θ_pm : ℝ) :
    interfaceBlurredPorosity V_I V_pm_I θ_pm +
      interfaceBlurredPorosity V_I (V_I - V_pm_I) θ_pm = 1 + θ_pm := by
  rw [interfaceBlurredPorosity_def, interfaceBlurredPorosity_def]; field_simp [hVI]; ring

/-! ### Particle volume scaling, Taylor porosity update, and physical clamping -/

/-- Mass-conserving scaled particle volume $V_p^n = \theta_p^{t_0} V_p^{t_0} / \theta_p^n$. -/
def scaledParticleVolume (θ₀ V₀ θ_n : ℝ) : ℝ := θ₀ * V₀ / θ_n
theorem scaledParticleVolume_def (θ₀ V₀ θ_n : ℝ) :
    scaledParticleVolume θ₀ V₀ θ_n = θ₀ * V₀ / θ_n := by rfl

/-- Constant particle mass invariance $\bar{\rho}_p^n V_p^n = (\theta_p^n \rho_p) V_p^n =
\theta_p^{t_0} \rho_p V_p^{t_0}$ for $\theta_p^n \ne 0$. -/
theorem effectiveDensity_mul_scaledParticleVolume {θ₀ V₀ θ_n ρ : ℝ} (hθ : θ_n ≠ 0) :
    (θ_n * ρ) * scaledParticleVolume θ₀ V₀ θ_n = θ₀ * ρ * V₀ := by
  rw [scaledParticleVolume_def]; field_simp [hθ]
theorem scaledParticleVolume_pos {θ₀ V₀ θ_n : ℝ}
    (hθ₀ : 0 < θ₀) (hV₀ : 0 < V₀) (hθn : 0 < θ_n) :
    0 < scaledParticleVolume θ₀ V₀ θ_n := by
  rw [scaledParticleVolume_def]; exact div_pos (mul_pos hθ₀ hV₀) hθn

/-- First-order Taylor iterative porosity update
$\theta_p^k = \theta_p^n + \langle \nabla \theta_p^n, \mathbf{u}_p^k \rangle$. -/
def taylorPorosityUpdate {d : ℕ} (θ_n : ℝ) (gradθ_n u_k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  θ_n + inner ℝ gradθ_n u_k
theorem taylorPorosityUpdate_def {d : ℕ} (θ_n : ℝ) (gradθ_n u_k : EuclideanSpace ℝ (Fin d)) :
    taylorPorosityUpdate θ_n gradθ_n u_k = θ_n + inner ℝ gradθ_n u_k := by rfl
@[grind =] theorem taylorPorosityUpdate_apply {d : ℕ} (θ_n : ℝ)
    (gradθ_n u_k : EuclideanSpace ℝ (Fin d)) :
    taylorPorosityUpdate θ_n gradθ_n u_k = θ_n + inner ℝ gradθ_n u_k := by rfl
@[simp, grind =] theorem taylorPorosityUpdate_zero_disp {d : ℕ} (θ_n : ℝ)
    (gradθ_n : EuclideanSpace ℝ (Fin d)) : taylorPorosityUpdate θ_n gradθ_n 0 = θ_n := by
  simp [taylorPorosityUpdate]
@[simp, grind =] theorem taylorPorosityUpdate_zero_grad {d : ℕ} (θ_n : ℝ)
    (u_k : EuclideanSpace ℝ (Fin d)) : taylorPorosityUpdate θ_n 0 u_k = θ_n := by
  simp [taylorPorosityUpdate]

/-- Cauchy–Schwarz bound $|\theta_p^k - \theta_p^n| \le \|\nabla \theta_p^n\|\,\|\mathbf{u}_p^k\|$
quantifying when the frozen-porosity approximation $\theta_p^k \approx \theta_p^n$ is accurate. -/
theorem abs_taylorPorosityUpdate_sub_le {d : ℕ} (θ_n : ℝ)
    (gradθ_n u_k : EuclideanSpace ℝ (Fin d)) :
    |taylorPorosityUpdate θ_n gradθ_n u_k - θ_n| ≤ ‖gradθ_n‖ * ‖u_k‖ := by
  rw [taylorPorosityUpdate_def, add_sub_cancel_left]; exact abs_real_inner_le_norm gradθ_n u_k

/-- Physical porosity clamp projecting an updated porosity candidate onto
$[\theta^{\min}, \theta^{\max}]$. -/
def clampedPorosity (θ_min θ_max θ_val : ℝ) : ℝ := min θ_max (max θ_min θ_val)
theorem clampedPorosity_def (θ_min θ_max θ_val : ℝ) :
    clampedPorosity θ_min θ_max θ_val = min θ_max (max θ_min θ_val) := by rfl
theorem clampedPorosity_eq_self {θ_min θ_max θ_val : ℝ} (h : θ_val ∈ Icc θ_min θ_max) :
    clampedPorosity θ_min θ_max θ_val = θ_val := by
  rw [clampedPorosity_def, max_eq_right h.1, min_eq_right h.2]

/-- Whenever $0 \le \theta^{\min} \le \theta^{\max} \le 1$, `clampedPorosity` enforces both local
connectivity bounds $\theta^{\min} \le \theta_p^k \le \theta^{\max}$ and global physical porosity
bounds $0 \le \theta_p^k \le 1$. -/
theorem clampedPorosity_physical_bounds {θ_min θ_max : ℝ}
    (h₀ : 0 ≤ θ_min) (h₁ : θ_min ≤ θ_max) (h₂ : θ_max ≤ 1) (θ_val : ℝ) :
    clampedPorosity θ_min θ_max θ_val ∈ Icc θ_min θ_max ∧
      clampedPorosity θ_min θ_max θ_val ∈ Icc 0 1 := by
  have hloc : clampedPorosity θ_min θ_max θ_val ∈ Icc θ_min θ_max := by
    rw [clampedPorosity_def]; exact ⟨le_min h₁ (le_max_left _ _), min_le_left _ _⟩
  exact ⟨hloc, ⟨le_trans h₀ hloc.1, le_trans hloc.2 h₂⟩⟩

/-- At zero incremental displacement $\mathbf{u}_p^k = \mathbf{0}$, the interpolated particle
porosity under any nonnegative partition of unity already lies in the nodal connectivity interval
$[\min_I \theta_I, \max_I \theta_I]$ and is fixed by `clampedPorosity`. -/
theorem clampedPorosity_nodalScalarInterp_zero_disp {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    {S θ_I : ι → ℝ} (hS₀ : ∀ I : ι, 0 ≤ S I) (hS₁ : ∑ I : ι, S I = 1)
    (gradθ_n : EuclideanSpace ℝ (Fin d)) :
    let θ_min := Finset.univ.inf' Finset.univ_nonempty θ_I
    let θ_max := Finset.univ.sup' Finset.univ_nonempty θ_I
    clampedPorosity θ_min θ_max (taylorPorosityUpdate (nodalScalarInterp S θ_I) gradθ_n 0) =
      nodalScalarInterp S θ_I := by
  intro θ_min θ_max; rw [taylorPorosityUpdate_zero_disp]
  refine clampedPorosity_eq_self (nodalScalarInterp_mem_Icc hS₀ hS₁ fun I ↦ ?_)
  exact ⟨Finset.inf'_le θ_I (Finset.mem_univ I), Finset.le_sup' θ_I (Finset.mem_univ I)⟩

/-- Within-iteration updated particle volume $V_p^k = V_p^n \theta_p^n / \theta_p^k$. -/
def iterParticleVolume (V_n θ_n θ_k : ℝ) : ℝ := V_n * θ_n / θ_k
theorem iterParticleVolume_def (V_n θ_n θ_k : ℝ) :
    iterParticleVolume V_n θ_n θ_k = V_n * θ_n / θ_k := by rfl

/-- Within-iteration fluid volume conservation $V_p^k \theta_p^k = V_p^n \theta_p^n$ for
$\theta_p^k \ne 0$. -/
theorem iterParticleVolume_mul_porosity {V_n θ_n θ_k : ℝ} (hθ : θ_k ≠ 0) :
    iterParticleVolume V_n θ_n θ_k * θ_k = V_n * θ_n := by
  rw [iterParticleVolume_def]; exact div_mul_cancel₀ _ hθ

/-- Composing `scaledParticleVolume` at step $n$ with `iterParticleVolume` at iteration $k$ yields
`scaledParticleVolume θ₀ V₀ θ_k` directly. -/
theorem iterParticleVolume_scaledParticleVolume {θ₀ V₀ θ_n θ_k : ℝ} (hθn : θ_n ≠ 0) :
    iterParticleVolume (scaledParticleVolume θ₀ V₀ θ_n) θ_n θ_k =
      scaledParticleVolume θ₀ V₀ θ_k := by
  rw [iterParticleVolume_def, scaledParticleVolume_def, scaledParticleVolume_def,
    div_mul_cancel₀ _ hθn]

end Papers.arxiv_2402_11719
