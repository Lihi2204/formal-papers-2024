module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Clayton Shonkwiler, "Geometric
   approaches to matrix normalization and graph balancing", arXiv:2405.06190,
   https://arxiv.org/abs/2405.06190, DOI: https://doi.org/10.1017/fms.2025.10105. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_06190/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2405_06190.LojasiewiczFlow
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Sequences
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Intrinsic Riemannian Gradients on the Unit Frobenius Sphere and Eigenvalue-Norm Continuity

This module establishes the shared round-sphere Riemannian gradient calculus, Frobenius–Euclidean
metric/topological bridge, and eigenvalue norm-square continuity underlying §3.1, §3.2, and §4.2
of Needham and Shonkwiler, *Geometric Approaches to Matrix Normalization and Graph Balancing*
(`arXiv:2405.06190`), under standard Lean axioms.

## Main declarations

* Frobenius–Euclidean isometric homeomorphism and metric-convergence bridge:
  `frobEuclideanCLE`, `norm_frobEuclideanCLE`, `inner_frobEuclideanCLE`, `dist_frobEuclideanCLE`,
  `tendsto_matrix_iff_dist_tendsto_zero`.
* Intrinsic Riemannian gradients on $\mathcal{U}_d$:
  `riemGradEnergy_eq`, `riemGradEnergy_eq_of_mem_unitSphere`,
  `inner_riemGradEnergy_self_of_mem_unitSphere`, `norm_gradEnergy_sq_eq_of_mem_unitSphere`,
  `contDiff_riemGradEnergy`, `riemGradBenergy_eq`, `riemGradBenergy_eq_of_mem_unitSphere`,
  `inner_riemGradBenergy_self_of_mem_unitSphere`, `norm_gradBenergy_sq_eq_of_mem_unitSphere`,
  `contDiff_riemGradBenergy`.
* Canonical round-sphere `TauCeti.Manifold.mgradient` bridge:
  `finrank_real_frobEuclidean`, `fact_finrank_real_frobEuclidean`,
  `mvfderiv_coe_mgradient_frobSphere`, `mvfderiv_coe_mgradient_nonNormalEnergy_sphere`,
  `mvfderiv_coe_mgradient_unbalancedEnergy_sphere`.
* Continuity and radial Euler identity of `eigNormSqSum`:
  `continuous_eigNormSqSum`, `riemGradEigNormSqSum`, `riemGradEigNormSqSum_def`,
  `inner_riemGradEigNormSqSum_self_of_mem_unitSphere`, `inner_gradEigNormSqSum_self`.

## Source correspondence

* §3.1 (`prop:intrinsic gradient`, `eq:riemannian gradient`, `main.tex:452-469`):
  `riemGradEnergy_eq_of_mem_unitSphere`, `inner_riemGradEnergy_self_of_mem_unitSphere`,
  `mvfderiv_coe_mgradient_nonNormalEnergy_sphere`.
* §4.2 (`prop:torus intrinsic gradient`, `main.tex:818-836`):
  `riemGradBenergy_eq_of_mem_unitSphere`, `inner_riemGradBenergy_self_of_mem_unitSphere`,
  `mvfderiv_coe_mgradient_unbalancedEnergy_sphere`.
* §3.1 & §4.2 (`lem:gradient dot product`, `lem:torus gradient dot product`, `main.tex:479-512`,
  `main.tex:842-851`): `continuous_eigNormSqSum`, `riemGradEigNormSqSum`,
  `inner_gradEigNormSqSum_self`.

## Formalization Notes

None in this shared foundation module; see `UnitSphereFlow.lean` and `README.md#formalization-notes`
for the sharp
differentiability hypothesis on `eigNormSqSum` in `lem:gradient dot product`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Filter Matrix Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold Matrix.Norms.Frobenius
open scoped RealInnerProductSpace Topology

/-! ### Frobenius–Euclidean Isometric Homeomorphism -/

section FrobEuclideanBridge

/-- Continuous $\mathbb{R}$-linear equivalence between $M_d(\mathbb{C})$ (with product topology) and
`EuclideanSpace ℂ (Fin d × Fin d)` preserving the Frobenius norm and real inner product. -/
def frobEuclideanCLE (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ ≃L[ℝ] EuclideanSpace ℂ (Fin d × Fin d) where
  toFun A := WithLp.toLp 2 fun p : Fin d × Fin d ↦ A p.1 p.2
  map_add' A B := by ext ⟨i, j⟩; simp
  map_smul' r A := by ext ⟨i, j⟩; simp
  invFun v i j := (WithLp.ofLp v) (i, j)
  left_inv A := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  continuous_toFun :=
    (PiLp.continuous_toLp 2 fun _ : Fin d × Fin d ↦ ℂ).comp
      (continuous_pi fun p : Fin d × Fin d ↦
        (continuous_apply p.2).comp (continuous_apply p.1))
  continuous_invFun :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 fun _ : Fin d × Fin d ↦ ℂ)

/-- Evaluation of `frobEuclideanCLE` at `(i, j)`. -/
@[simp]
theorem frobEuclideanCLE_apply (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (p : Fin d × Fin d) :
    (WithLp.ofLp (frobEuclideanCLE d A)) p = A p.1 p.2 := by
  rfl

/-- Evaluation of `(frobEuclideanCLE d).symm` at `(i, j)`. -/
@[simp]
theorem frobEuclideanCLE_symm_apply (d : ℕ) (v : EuclideanSpace ℂ (Fin d × Fin d)) (i j : Fin d) :
    (frobEuclideanCLE d).symm v i j = (WithLp.ofLp v) (i, j) := by
  rfl

/-- `frobEuclideanCLE` preserves the Frobenius norm. -/
@[simp]
theorem norm_frobEuclideanCLE {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖frobEuclideanCLE d A‖ = ‖A‖ := by
  have hlhs : ‖frobEuclideanCLE d A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rfl
  have hrhs : ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.normSq_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hlhs.trans hrhs.symm)

/-- `(frobEuclideanCLE d).symm` preserves the Frobenius norm. -/
@[simp]
theorem norm_frobEuclideanCLE_symm {d : ℕ} (v : EuclideanSpace ℂ (Fin d × Fin d)) :
    ‖(frobEuclideanCLE d).symm v‖ = ‖v‖ := by
  simpa using (norm_frobEuclideanCLE ((frobEuclideanCLE d).symm v)).symm

/-- `frobEuclideanCLE` preserves the real Frobenius inner product. -/
@[simp]
theorem inner_frobEuclideanCLE {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ⟪frobEuclideanCLE d A, frobEuclideanCLE d B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.frobenius_inner_def]
  rfl

/-- `frobEuclideanCLE` preserves Frobenius distance. -/
theorem dist_frobEuclideanCLE {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    dist (frobEuclideanCLE d A) (frobEuclideanCLE d B) = dist A B := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_frobEuclideanCLE]

/-- Convergence in `Matrix (Fin d) (Fin d) ℂ` (product topology) is equivalent to convergence of
the Frobenius distance to `0`. -/
theorem tendsto_matrix_iff_dist_tendsto_zero {α : Type*} {l : Filter α} {d : ℕ}
    {u : α → Matrix (Fin d) (Fin d) ℂ} {A₀ : Matrix (Fin d) (Fin d) ℂ} :
    Tendsto u l (𝓝 A₀) ↔ Tendsto (fun x ↦ dist (u x) A₀) l (𝓝 0) := by
  have heq : (fun x ↦ dist (frobEuclideanCLE d (u x)) (frobEuclideanCLE d A₀)) =
      fun x ↦ dist (u x) A₀ :=
    funext fun x ↦ dist_frobEuclideanCLE (u x) A₀
  rw [← heq, ← tendsto_iff_dist_tendsto_zero]
  constructor
  · exact fun h ↦ ((frobEuclideanCLE d).continuous.tendsto A₀).comp h
  · intro h
    have hsymm := ((frobEuclideanCLE d).symm.continuous.tendsto (frobEuclideanCLE d A₀)).comp h
    simpa [Function.comp_def] using hsymm

end FrobEuclideanBridge

/-! ### Intrinsic Riemannian Gradients of $\overline{E}$ and $\overline{B}$ -/

section IntrinsicGradients

/-- Algebraic expansion $\mathrm{grad}\,\overline{E}(A) = -4([A, [A, A^{\mathrm{H}}]] + E(A) A)$. -/
theorem riemGradEnergy_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    riemGradEnergy A =
      (-4 : ℝ) • (A * (A * Aᴴ - Aᴴ * A) - (A * Aᴴ - Aᴴ * A) * A + nonNormalEnergy A • A) := by
  rw [riemGradEnergy_def, inner_gradEnergy_self, gradEnergy_def, smul_add, smul_smul,
    sub_eq_add_neg, ← neg_smul]
  norm_num

/-- Formula for the intrinsic Riemannian gradient $\mathrm{grad}\,\overline{E}(A)$ on the unit
Frobenius sphere $\mathcal{U}_d$ (`prop:intrinsic gradient`). -/
theorem riemGradEnergy_eq_of_mem_unitSphere {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (_hA : A ∈ unitSphereMatrices d) :
    riemGradEnergy A =
      (-4 : ℝ) • (A * (A * Aᴴ - Aᴴ * A) - (A * Aᴴ - Aᴴ * A) * A + nonNormalEnergy A • A) :=
  riemGradEnergy_eq A

/-- Tangency of `riemGradEnergy` to the unit Frobenius sphere $\mathcal{U}_d$:
$\langle \mathrm{grad}\,\overline{E}(A), A \rangle_{\mathbb{R}} = 0$ when
$\|A\|_{\mathrm{F}} = 1$. -/
theorem inner_riemGradEnergy_self_of_mem_unitSphere {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ unitSphereMatrices d) :
    ⟪riemGradEnergy A, A⟫_ℝ = 0 := by
  rw [mem_unitSphereMatrices_iff] at hA
  rw [riemGradEnergy_def, inner_sub_left, Matrix.frobenius_inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq, hA]
  ring

/-- Orthogonal decomposition $\|\nabla E(A)\|_{\mathrm{F}}^2 =
\|\mathrm{grad}\,\overline{E}(A)\|_{\mathrm{F}}^2 + 16 E(A)^2$ on $\mathcal{U}_d$. -/
theorem norm_gradEnergy_sq_eq_of_mem_unitSphere {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ unitSphereMatrices d) :
    ‖gradEnergy A‖ ^ 2 = ‖riemGradEnergy A‖ ^ 2 + 16 * nonNormalEnergy A ^ 2 := by
  have hnorm : ‖A‖ = 1 := hA
  have hdecomp : gradEnergy A = riemGradEnergy A + (4 * nonNormalEnergy A) • A := by
    rw [riemGradEnergy_def, inner_gradEnergy_self, sub_add_cancel]
  have hperp : ⟪riemGradEnergy A, (4 * nonNormalEnergy A) • A⟫_ℝ = 0 := by
    rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm,
      inner_riemGradEnergy_self_of_mem_unitSphere hA, mul_zero]
  rw [hdecomp, norm_add_sq_real, hperp, norm_smul, hnorm, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- Analyticity (`C^ω`) of `riemGradEnergy` on $M_d(\mathbb{C})$. -/
theorem contDiff_riemGradEnergy (d : ℕ) :
    ContDiff ℝ ω (riemGradEnergy (d := d)) := by
  have heq : (riemGradEnergy (d := d)) =
      fun A ↦ gradEnergy A - (4 * nonNormalEnergy A) • A := by
    ext A i j
    rw [riemGradEnergy_def, inner_gradEnergy_self]
  rw [heq]
  exact (contDiff_gradEnergy d).sub
    ((contDiff_const.mul (contDiff_nonNormalEnergy d)).smul contDiff_id)

/-- Algebraic expansion
$\mathrm{grad}\,\overline{B}(A) = -4([A, \mathrm{diag}([A, A^{\mathrm{H}}])] + B(A) A)$. -/
theorem riemGradBenergy_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    riemGradBenergy A =
      (-4 : ℝ) • (A * Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag -
        Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag * A + unbalancedEnergy A • A) := by
  rw [riemGradBenergy_def, inner_gradBenergy_self, gradBenergy_def, smul_add, smul_smul,
    sub_eq_add_neg, ← neg_smul]
  norm_num

/-- Formula for the intrinsic Riemannian gradient $\mathrm{grad}\,\overline{B}(A)$ on the unit
Frobenius sphere $\mathcal{U}_d$ (`prop:torus intrinsic gradient`). -/
theorem riemGradBenergy_eq_of_mem_unitSphere {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (_hA : A ∈ unitSphereMatrices d) :
    riemGradBenergy A =
      (-4 : ℝ) • (A * Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag -
        Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag * A + unbalancedEnergy A • A) :=
  riemGradBenergy_eq A

/-- Tangency of `riemGradBenergy` to the unit Frobenius sphere $\mathcal{U}_d$:
$\langle \mathrm{grad}\,\overline{B}(A), A \rangle_{\mathbb{R}} = 0$ when
$\|A\|_{\mathrm{F}} = 1$. -/
theorem inner_riemGradBenergy_self_of_mem_unitSphere {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ unitSphereMatrices d) :
    ⟪riemGradBenergy A, A⟫_ℝ = 0 := by
  rw [mem_unitSphereMatrices_iff] at hA
  rw [riemGradBenergy_def, inner_sub_left, Matrix.frobenius_inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq, hA]
  ring

/-- Orthogonal decomposition $\|\nabla B(A)\|_{\mathrm{F}}^2 =
\|\mathrm{grad}\,\overline{B}(A)\|_{\mathrm{F}}^2 + 16 B(A)^2$ on $\mathcal{U}_d$. -/
theorem norm_gradBenergy_sq_eq_of_mem_unitSphere {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ unitSphereMatrices d) :
    ‖gradBenergy A‖ ^ 2 = ‖riemGradBenergy A‖ ^ 2 + 16 * unbalancedEnergy A ^ 2 := by
  have hnorm : ‖A‖ = 1 := hA
  have hdecomp : gradBenergy A = riemGradBenergy A + (4 * unbalancedEnergy A) • A := by
    rw [riemGradBenergy_def, inner_gradBenergy_self, sub_add_cancel]
  have hperp : ⟪riemGradBenergy A, (4 * unbalancedEnergy A) • A⟫_ℝ = 0 := by
    rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm,
      inner_riemGradBenergy_self_of_mem_unitSphere hA, mul_zero]
  rw [hdecomp, norm_add_sq_real, hperp, norm_smul, hnorm, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- Analyticity (`C^ω`) of `riemGradBenergy` on $M_d(\mathbb{C})$. -/
theorem contDiff_riemGradBenergy (d : ℕ) :
    ContDiff ℝ ω (riemGradBenergy (d := d)) := by
  have heq : (riemGradBenergy (d := d)) =
      fun A ↦ gradBenergy A - (4 * unbalancedEnergy A) • A := by
    ext A i j
    rw [riemGradBenergy_def, inner_gradBenergy_self]
  rw [heq]
  exact (contDiff_gradBenergy d).sub
    ((contDiff_const.mul (contDiff_unbalancedEnergy d)).smul contDiff_id)

end IntrinsicGradients

/-! ### Canonical Round-Sphere `TauCeti.Manifold.mgradient` Bridge -/

section SphereMGradientBridge

private lemma mvfderiv_coe_mgradient_sphere_aux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] {f : E → ℝ} {p : Metric.sphere (0 : E) 1}
    (hf : DifferentiableAt ℝ f (p : E)) :
    mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p
        (TauCeti.Manifold.mgradient (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ f (q : E)) p) =
      gradient f (p : E) - ⟪gradient f (p : E), (p : E)⟫_ℝ • (p : E) := by
  have _ : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by
    rw [Fact.out (p := Module.finrank ℝ E = n + 1)]
    exact Nat.succ_pos n)
  let a : E := gradient f (p : E)
  have hgrad : HasFDerivAt f (InnerProductSpace.toDual ℝ E a) (p : E) :=
    hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
  have hmv : mvfderiv (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ f (q : E)) p =
      mvfderiv (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫_ℝ) p := by
    ext v
    have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (g := ((↑) : Metric.sphere (0 : E) 1 → E)) (φ := f) (x := p) hf
      ((contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero) v
    rw [show (fun q : Metric.sphere (0 : E) 1 ↦ f (q : E)) = f ∘ (↑) from rfl, hcomp,
      hgrad.fderiv, InnerProductSpace.toDual_apply_apply, TauCeti.mvfderiv_inner_coe_sphere]
  have hmgrad : TauCeti.Manifold.mgradient (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ f (q : E)) p =
      TauCeti.Manifold.mgradient (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫_ℝ) p := by
    rw [TauCeti.Manifold.mgradient_def, TauCeti.Manifold.mgradient_def, hmv]
  rw [hmgrad, TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere]

/-- Real dimension of `EuclideanSpace ℂ (Fin d × Fin d)` equals $2 d^2$. -/
theorem finrank_real_frobEuclidean (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin d × Fin d)) = 2 * d ^ 2 := by
  rw [← (frobEuclideanCLE d).toLinearEquiv.finrank_eq, Module.finrank_matrix,
    Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin, Fintype.card_fin]
  ring

/-- For $d \ge 1$, `EuclideanSpace ℂ (Fin d × Fin d)` has real dimension $(2 d^2 - 1) + 1$. -/
theorem fact_finrank_real_frobEuclidean {d : ℕ} (hd : 1 ≤ d) :
    Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin d × Fin d)) = (2 * d ^ 2 - 1) + 1) := by
  refine ⟨?_⟩
  rw [finrank_real_frobEuclidean d]
  have hpos : 1 ≤ 2 * d ^ 2 := by nlinarith
  omega

/-- Point on `Metric.sphere (0 : EuclideanSpace ℂ (Fin d × Fin d)) 1` corresponding to
$A \in \mathcal{U}_d$ under `frobEuclideanCLE`. -/
def frobSpherePoint {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ unitSphereMatrices d) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin d × Fin d)) 1 :=
  ⟨frobEuclideanCLE d A, by simp [mem_unitSphereMatrices_iff.mp hA]⟩

/-- Ambient coercion of `frobSpherePoint hA` equals `frobEuclideanCLE d A`. -/
@[simp]
theorem coe_frobSpherePoint {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ unitSphereMatrices d) :
    (frobSpherePoint hA : EuclideanSpace ℂ (Fin d × Fin d)) = frobEuclideanCLE d A := by
  rfl

/-- Membership in $\mathcal{U}_d$ implies $1 \le d$. -/
theorem one_le_of_mem_unitSphereMatrices {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ unitSphereMatrices d) : 1 ≤ d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  subst hd0
  have hA0 : A = 0 := Subsingleton.elim A 0
  have hnorm : ‖A‖ = 1 := hA
  rw [hA0, norm_zero] at hnorm
  norm_num at hnorm

/-- Ambient matrix pullback of `TauCeti.Manifold.mgradient` on the isometric round sphere
`Metric.sphere (0 : EuclideanSpace ℂ (Fin d × Fin d)) 1` at $A \in \mathcal{U}_d$. -/
def frobSpherePullbackMGradient {d : ℕ} (f : Matrix (Fin d) (Fin d) ℂ → ℝ)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ unitSphereMatrices d) :
    Matrix (Fin d) (Fin d) ℂ :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin d × Fin d)) = (2 * d ^ 2 - 1) + 1) :=
    fact_finrank_real_frobEuclidean (one_le_of_mem_unitSphereMatrices hA)
  (frobEuclideanCLE d).symm
    (mvfderiv (𝓡 (2 * d ^ 2 - 1))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℂ (Fin d × Fin d)) 1 →
        EuclideanSpace ℂ (Fin d × Fin d)) (frobSpherePoint hA)
      (TauCeti.Manifold.mgradient (𝓡 (2 * d ^ 2 - 1))
        (fun q : Metric.sphere (0 : EuclideanSpace ℂ (Fin d × Fin d)) 1 ↦
          f ((frobEuclideanCLE d).symm (q : EuclideanSpace ℂ (Fin d × Fin d))))
        (frobSpherePoint hA)))

/-- Unfolded `TauCeti.Manifold.mgradient` formula for `frobSpherePullbackMGradient`. -/
theorem frobSpherePullbackMGradient_def {d : ℕ} (f : Matrix (Fin d) (Fin d) ℂ → ℝ)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ unitSphereMatrices d) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin d × Fin d)) = (2 * d ^ 2 - 1) + 1) :=
      fact_finrank_real_frobEuclidean (one_le_of_mem_unitSphereMatrices hA)
    frobSpherePullbackMGradient f hA =
      (frobEuclideanCLE d).symm
        (mvfderiv (𝓡 (2 * d ^ 2 - 1))
          ((↑) : Metric.sphere (0 : EuclideanSpace ℂ (Fin d × Fin d)) 1 →
            EuclideanSpace ℂ (Fin d × Fin d)) (frobSpherePoint hA)
          (TauCeti.Manifold.mgradient (𝓡 (2 * d ^ 2 - 1))
            (fun q : Metric.sphere (0 : EuclideanSpace ℂ (Fin d × Fin d)) 1 ↦
              f ((frobEuclideanCLE d).symm (q : EuclideanSpace ℂ (Fin d × Fin d))))
            (frobSpherePoint hA))) := by
  rfl

/-- **Canonical round-sphere Riemannian gradient bridge**: for any $f : M_d(\mathbb{C}) \to
\mathbb{R}$ with Fréchet derivative $\langle g, \cdot \rangle_{\mathbb{R}}$ at $A \in
\mathcal{U}_d$, pulling back `TauCeti.Manifold.mgradient` on the isometric round sphere via
`frobEuclideanCLE d` yields $g - \langle g, A \rangle_{\mathbb{R}} A$. -/
theorem mvfderiv_coe_mgradient_frobSphere {d : ℕ}
    {f : Matrix (Fin d) (Fin d) ℂ → ℝ} {A : Matrix (Fin d) (Fin d) ℂ}
    {g : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ unitSphereMatrices d)
    (hf : HasFDerivAt f (frobInnerSL g) A) :
    frobSpherePullbackMGradient f hA = g - ⟪g, A⟫_ℝ • A := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin d × Fin d)) = (2 * d ^ 2 - 1) + 1) :=
    fact_finrank_real_frobEuclidean (one_le_of_mem_unitSphereMatrices hA)
  rw [frobSpherePullbackMGradient_def]
  let p := frobSpherePoint hA
  let E := EuclideanSpace ℂ (Fin d × Fin d)
  let F : E → ℝ := fun v ↦ f ((frobEuclideanCLE d).symm v)
  have hp_val : (p : E) = frobEuclideanCLE d A := coe_frobSpherePoint hA
  have hp_symm : (frobEuclideanCLE d).symm (p : E) = A := by
    rw [hp_val, (frobEuclideanCLE d).symm_apply_apply]
  have hF_fderiv : HasFDerivAt F
      (InnerProductSpace.toDual ℝ E (frobEuclideanCLE d g)) (p : E) := by
    have hcomp : HasFDerivAt F
        ((frobInnerSL g).comp (frobEuclideanCLE d).symm.toContinuousLinearMap) (p : E) := by
      rw [show F = f ∘ (frobEuclideanCLE d).symm from rfl]
      exact (hp_symm ▸ hf).comp (p : E) (frobEuclideanCLE d).symm.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v
    change ⟪g, (frobEuclideanCLE d).symm v⟫_ℝ = ⟪frobEuclideanCLE d g, v⟫_ℝ
    rw [← inner_frobEuclideanCLE g ((frobEuclideanCLE d).symm v),
      (frobEuclideanCLE d).apply_symm_apply]
  have hF_grad : gradient F (p : E) = frobEuclideanCLE d g :=
    (hasGradientAt_iff_hasFDerivAt.mpr hF_fderiv).gradient
  have hmv := mvfderiv_coe_mgradient_sphere_aux (n := 2 * d ^ 2 - 1) (f := F) (p := p)
    hF_fderiv.differentiableAt
  have hinner : ⟪frobEuclideanCLE d g, (p : E)⟫_ℝ = ⟪g, A⟫_ℝ := by
    rw [hp_val, inner_frobEuclideanCLE]
  rw [hF_grad, hinner] at hmv
  change (frobEuclideanCLE d).symm (mvfderiv (𝓡 (2 * d ^ 2 - 1)) (↑) p _) = _
  rw [hmv, map_sub, map_smul, (frobEuclideanCLE d).symm_apply_apply, hp_symm]

/-- **Round-sphere `mgradient` identification for $\overline{E}$**: pulling back the round-sphere
Riemannian gradient of $E$ at $A \in \mathcal{U}_d$ yields `riemGradEnergy A`. -/
theorem mvfderiv_coe_mgradient_nonNormalEnergy_sphere {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ unitSphereMatrices d) :
    frobSpherePullbackMGradient nonNormalEnergy hA = riemGradEnergy A := by
  simpa only [riemGradEnergy_def] using
    mvfderiv_coe_mgradient_frobSphere hA (hasFDerivAt_nonNormalEnergy A)

/-- **Round-sphere `mgradient` identification for $\overline{B}$**: pulling back the round-sphere
Riemannian gradient of $B$ at $A \in \mathcal{U}_d$ yields `riemGradBenergy A`. -/
theorem mvfderiv_coe_mgradient_unbalancedEnergy_sphere {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ unitSphereMatrices d) :
    frobSpherePullbackMGradient unbalancedEnergy hA = riemGradBenergy A := by
  simpa only [riemGradBenergy_def] using
    mvfderiv_coe_mgradient_frobSphere hA (hasFDerivAt_unbalancedEnergy A)

end SphereMGradientBridge

/-! ### Continuity and Radial Derivative of `eigNormSqSum` -/

section EigNormSqSumCalculus

private lemma eigNormSqSum_eq_sum_diag_of_schur {d : ℕ} {A U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hT : (star U * A * U).IsUpperTriangular) :
    eigNormSqSum A = ∑ i : Fin d, ‖(star U * A * U) i i‖ ^ 2 := by
  rw [eigNormSqSum_def,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT]
  simp only [Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum]

/-- **Continuity of `eigNormSqSum`** on $M_d(\mathbb{C})$, proved via unitary Schur
triangularization and compactness of `Matrix.unitaryGroup (Fin d) ℂ`. -/
theorem continuous_eigNormSqSum (d : ℕ) :
    Continuous (eigNormSqSum (d := d)) := by
  suffices hE : Continuous (fun v : EuclideanSpace ℂ (Fin d × Fin d) ↦
      eigNormSqSum ((frobEuclideanCLE d).symm v)) by
    have heq : (eigNormSqSum (d := d)) =
        (fun v ↦ eigNormSqSum ((frobEuclideanCLE d).symm v)) ∘ frobEuclideanCLE d := by
      ext A
      simp
    rw [heq]
    exact hE.comp (frobEuclideanCLE d).continuous
  refine continuous_iff_seqContinuous.mpr fun v v₀ hv ↦ ?_
  let u : ℕ → Matrix (Fin d) (Fin d) ℂ := fun n ↦ (frobEuclideanCLE d).symm (v n)
  let A₀ : Matrix (Fin d) (Fin d) ℂ := (frobEuclideanCLE d).symm v₀
  have hu : Tendsto u atTop (𝓝 A₀) :=
    (frobEuclideanCLE d).symm.continuous.continuousAt.tendsto.comp hv
  change Tendsto (fun n ↦ eigNormSqSum (u n)) atTop (𝓝 (eigNormSqSum A₀))
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hfar⟩
  have hex : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ε ≤ dist (eigNormSqSum (u n)) (eigNormSqSum A₀) := hfar
  let ψ : ℕ → ℕ := fun k ↦ Nat.recOn k (Classical.choose (hex 0))
    fun _ prev ↦ Classical.choose (hex (prev + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hex (ψ k + 1))).1
  have hψ_far : ∀ k : ℕ, ε ≤ dist (eigNormSqSum (u (ψ k))) (eigNormSqSum A₀) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hex 0)).2
    | succ k => exact (Classical.choose_spec (hex (ψ k + 1))).2
  let U : ℕ → Matrix (Fin d) (Fin d) ℂ := fun k ↦
    Classical.choose (Matrix.exists_mem_unitaryGroup_isUpperTriangular (u (ψ k)))
  have hU_mem : ∀ k : ℕ, U k ∈ Matrix.unitaryGroup (Fin d) ℂ := fun k ↦
    (Classical.choose_spec (Matrix.exists_mem_unitaryGroup_isUpperTriangular (u (ψ k)))).1
  have hU_tri : ∀ k : ℕ, (star (U k) * u (ψ k) * U k).IsUpperTriangular := fun k ↦
    (Classical.choose_spec (Matrix.exists_mem_unitaryGroup_isUpperTriangular (u (ψ k)))).2
  have hK : IsCompact
      (frobEuclideanCLE d '' (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ))) :=
    (TauCeti.Matrix.isCompact_unitaryGroup (n := Fin d) (𝕜 := ℂ)).image
      (frobEuclideanCLE d).continuous
  obtain ⟨w₀, ⟨U₀, hU₀, hw₀⟩, φ, hφ_mono, hφ_limE⟩ :=
    hK.tendsto_subseq fun k ↦ ⟨U k, hU_mem k, rfl⟩
  have hφ_lim : Tendsto (U ∘ φ) atTop (𝓝 U₀) := by
    have h1 := ((frobEuclideanCLE d).symm.continuous.tendsto w₀).comp hφ_limE
    rw [← hw₀, (frobEuclideanCLE d).symm_apply_apply] at h1
    simpa [Function.comp_def] using h1
  have hu_sub : Tendsto (fun m ↦ u (ψ (φ m))) atTop (𝓝 A₀) :=
    hu.comp (hψ_mono.comp hφ_mono).tendsto_atTop
  let T : ℕ → Matrix (Fin d) (Fin d) ℂ := fun m ↦
    star (U (φ m)) * u (ψ (φ m)) * U (φ m)
  let T₀ : Matrix (Fin d) (Fin d) ℂ := star U₀ * A₀ * U₀
  have hT_lim : Tendsto T atTop (𝓝 T₀) :=
    (hφ_lim.star.mul hu_sub).mul hφ_lim
  have hT₀_tri : T₀.IsUpperTriangular := by
    intro i j hij
    have hentry : Continuous fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i j :=
      (continuous_apply j).comp (continuous_apply i)
    have hlim_ij : Tendsto (fun m ↦ T m i j) atTop (𝓝 (T₀ i j)) :=
      (hentry.tendsto T₀).comp hT_lim
    have hzero : (fun m ↦ T m i j) = fun _ ↦ (0 : ℂ) :=
      funext fun m ↦ hU_tri (φ m) hij
    rw [hzero] at hlim_ij
    exact tendsto_nhds_unique hlim_ij tendsto_const_nhds
  have hdiag_cont : Continuous fun M : Matrix (Fin d) (Fin d) ℂ ↦ ∑ i : Fin d, ‖M i i‖ ^ 2 :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (((continuous_apply i).comp (continuous_apply i) :
        Continuous fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i i).norm.pow 2)
  have hsum_lim : Tendsto (fun m ↦ ∑ i : Fin d, ‖T m i i‖ ^ 2) atTop
      (𝓝 (∑ i : Fin d, ‖T₀ i i‖ ^ 2)) :=
    (hdiag_cont.tendsto T₀).comp hT_lim
  have heig_eq : (fun m ↦ eigNormSqSum (u (ψ (φ m)))) = fun m ↦ ∑ i : Fin d, ‖T m i i‖ ^ 2 :=
    funext fun m ↦ eigNormSqSum_eq_sum_diag_of_schur (hU_mem (φ m)) (hU_tri (φ m))
  have heig₀ : eigNormSqSum A₀ = ∑ i : Fin d, ‖T₀ i i‖ ^ 2 :=
    eigNormSqSum_eq_sum_diag_of_schur hU₀ hT₀_tri
  rw [← heig_eq, ← heig₀] at hsum_lim
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hsum_lim) ε hε
  exact absurd (hM M le_rfl) (not_lt.mpr (hψ_far (φ M)))

/-- Euclidean gradient of `eigNormSqSum` on $M_d(\mathbb{C})$ pulled back from
`EuclideanSpace ℂ (Fin d × Fin d)` via `frobEuclideanCLE`. -/
def gradEigNormSqSum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (frobEuclideanCLE d).symm
    (gradient (fun v : EuclideanSpace ℂ (Fin d × Fin d) ↦
      eigNormSqSum ((frobEuclideanCLE d).symm v)) (frobEuclideanCLE d A))

/-- Definitional expansion of `gradEigNormSqSum`. -/
theorem gradEigNormSqSum_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    gradEigNormSqSum A =
      (frobEuclideanCLE d).symm
        (gradient (fun v : EuclideanSpace ℂ (Fin d × Fin d) ↦
          eigNormSqSum ((frobEuclideanCLE d).symm v)) (frobEuclideanCLE d A)) := by
  rfl

/-- Tangential projection $\mathrm{grad}\,s(A) = \nabla s(A) - \langle \nabla s(A), A \rangle A$
of the Euclidean gradient of `eigNormSqSum`. -/
def riemGradEigNormSqSum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  gradEigNormSqSum A - ⟪gradEigNormSqSum A, A⟫_ℝ • A

/-- Definitional expansion of `riemGradEigNormSqSum`. -/
theorem riemGradEigNormSqSum_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    riemGradEigNormSqSum A = gradEigNormSqSum A - ⟪gradEigNormSqSum A, A⟫_ℝ • A := by
  rfl

/-- At any matrix where `eigNormSqSum` is differentiable, `frobInnerSL (gradEigNormSqSum A)` is
the Fréchet derivative of `eigNormSqSum` at `A`. -/
theorem hasFDerivAt_eigNormSqSum_of_differentiableAt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hs : DifferentiableAt ℝ (eigNormSqSum (d := d)) A) :
    HasFDerivAt (eigNormSqSum (d := d)) (frobInnerSL (gradEigNormSqSum A)) A := by
  let E := EuclideanSpace ℂ (Fin d × Fin d)
  let S : E → ℝ := fun v ↦ eigNormSqSum ((frobEuclideanCLE d).symm v)
  have hS_diff : DifferentiableAt ℝ S (frobEuclideanCLE d A) := by
    have h1 : DifferentiableAt ℝ (eigNormSqSum (d := d))
        ((frobEuclideanCLE d).symm (frobEuclideanCLE d A)) := by
      simpa using hs
    exact h1.comp (frobEuclideanCLE d A) (frobEuclideanCLE d).symm.differentiableAt
  have hS_fderiv : HasFDerivAt S (InnerProductSpace.toDual ℝ E (gradient S (frobEuclideanCLE d A)))
      (frobEuclideanCLE d A) :=
    hasGradientAt_iff_hasFDerivAt.mp hS_diff.hasGradientAt
  have hcomp : HasFDerivAt (S ∘ frobEuclideanCLE d)
      ((InnerProductSpace.toDual ℝ E (gradient S (frobEuclideanCLE d A))).comp
        (frobEuclideanCLE d).toContinuousLinearMap) A :=
    hS_fderiv.comp A (frobEuclideanCLE d).hasFDerivAt
  have heq_fn : S ∘ frobEuclideanCLE d = eigNormSqSum (d := d) := by
    ext B
    simp [S]
  rw [heq_fn] at hcomp
  refine hcomp.congr_fderiv ?_
  ext B
  change ⟪gradient S (frobEuclideanCLE d A), frobEuclideanCLE d B⟫_ℝ = ⟪gradEigNormSqSum A, B⟫_ℝ
  rw [gradEigNormSqSum_def, ← inner_frobEuclideanCLE, (frobEuclideanCLE d).apply_symm_apply]

/-- Round-sphere `mgradient` identification for `eigNormSqSum` at any $A \in \mathcal{U}_d$ where
`eigNormSqSum` is differentiable. -/
theorem mvfderiv_coe_mgradient_eigNormSqSum_sphere {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ unitSphereMatrices d)
    (hs : DifferentiableAt ℝ (eigNormSqSum (d := d)) A) :
    frobSpherePullbackMGradient eigNormSqSum hA = riemGradEigNormSqSum A := by
  simpa only [riemGradEigNormSqSum_def] using
    mvfderiv_coe_mgradient_frobSphere hA (hasFDerivAt_eigNormSqSum_of_differentiableAt hs)

/-- Tangency $\langle \mathrm{grad}\,s(A), A \rangle_{\mathbb{R}} = 0$ for $A \in \mathcal{U}_d$. -/
theorem inner_riemGradEigNormSqSum_self_of_mem_unitSphere {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ unitSphereMatrices d) :
    ⟪riemGradEigNormSqSum A, A⟫_ℝ = 0 := by
  have hnorm : ‖A‖ = 1 := hA
  rw [riemGradEigNormSqSum_def, inner_sub_left, Matrix.frobenius_inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq, hnorm]
  ring

/-- Quadratic Euler identity $\langle \nabla s(A), A \rangle_{\mathbb{R}} = 2 s(A)$ at any matrix
where `eigNormSqSum` is differentiable (`main.tex:507-510`). -/
theorem inner_gradEigNormSqSum_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hs : DifferentiableAt ℝ (eigNormSqSum (d := d)) A) :
    ⟪gradEigNormSqSum A, A⟫_ℝ = 2 * eigNormSqSum A := by
  have hgrad : HasFDerivAt (eigNormSqSum (d := d)) (frobInnerSL (gradEigNormSqSum A))
      (A + (0 : ℝ) • A) := by
    simpa using hasFDerivAt_eigNormSqSum_of_differentiableAt hs
  have hline : HasDerivAt (fun t : ℝ ↦ A + t • A) A 0 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).smul_const A).const_add A
    rwa [one_smul] at hd
  have hcomp : HasDerivAt (fun t : ℝ ↦ eigNormSqSum (A + t • A))
      ⟪gradEigNormSqSum A, A⟫_ℝ 0 := by
    have hc := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) 0 hgrad hline
    exact hc
  have hscale : (fun t : ℝ ↦ eigNormSqSum (A + t • A)) =
      fun t : ℝ ↦ (1 + t) ^ 2 * eigNormSqSum A := by
    funext t
    have h1 : A + t • A = ((1 + t : ℝ) : ℂ) • A := by
      ext i j
      simp [Complex.real_smul]
      ring
    rw [h1, eigNormSqSum_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hpoly : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2 * eigNormSqSum A)
      (2 * eigNormSqSum A) 0 := by
    have hd := (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (eigNormSqSum A)
    simpa using hd
  rw [hscale] at hcomp
  exact hcomp.unique hpoly

end EigNormSqSumCalculus

end Papers.arxiv_2405_06190

end
