module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E. Diegel, Cheng Wang, Steven M.
   Wise, "Convergence Analysis of a Preconditioned Steepest Descent Solver for the Cahn-Hilliard
   Equation with Logarithmic Potential", arXiv:2401.16316 (v2),
   https://arxiv.org/abs/2401.16316v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Periodic 2D Staggered Finite-Difference Grid Spaces

Periodic cell-centered and edge-centered discrete function spaces on $\Omega = [0,1]^2$ with
uniform mesh spacing $h = 1/N$, discrete averaging and difference operators, summation-by-parts
identities, discrete $H_h^1$ and $H_h^{-1}$ inner products and norms, and the discrete
$L^2$--$H_h^{-1}$--$H_h^1$ interpolation inequality.

## Main declarations

- `Papers.arxiv_2401_16316.GridFun`: cell-centered periodic grid functions
  $\mathcal{C}_{\mathrm{per}}$.
- `Papers.arxiv_2401_16316.EdgeVec`: staggered edge-centered vector fields
  $\vec{\mathcal{E}}_{\mathrm{per}}$.
- `Papers.arxiv_2401_16316.MeanZeroGrid`: mean-zero cell-centered subspace
  $\mathring{\mathcal{C}}_{\mathrm{per}}$.
- `Papers.arxiv_2401_16316.discreteGrad`, `Papers.arxiv_2401_16316.discreteDiv`,
  `Papers.arxiv_2401_16316.discreteLaplacian`: discrete gradient $\nabla_h$, divergence
  $\nabla_h \cdot$, and Laplacian $\Delta_h$.
- `Papers.arxiv_2401_16316.inner_discreteDiv_eq_neg` and
  `Papers.arxiv_2401_16316.inner_weightedLaplacian_eq_neg`: discrete summation-by-parts
  identities (Proposition 2.1).
- `Papers.arxiv_2401_16316.weightedInvElliptic` and `Papers.arxiv_2401_16316.hMinusOneNorm`:
  inverse elliptic operator $\mathcal{L}_{\mathcal{D}}^{-1}$ and discrete $H_h^{-1}$ norm.
- `Papers.arxiv_2401_16316.l2Norm_le_sqrt_hMinusOne_mul_grad`: discrete interpolation inequality
  $\|\phi\|_2 \le \|\phi\|_{-1,h}^{1/2} \|\nabla_h \phi\|_2^{1/2}$ (Proposition 2.2).

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v2), Section 2.1:
  `\label{def:mean-zero-space}`,
  `\label{prop:grad-minus1-split}`.

## Formalization notes

None in Section 2.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open Finset

/-- Periodic 2D grid index `(i, j)` in `(ZMod N) × (ZMod N)`. -/
abbrev GridIdx (N : ℕ) := ZMod N × ZMod N

/-- Periodic cell-centered grid function space $\mathcal{C}_{\mathrm{per}}$. -/
abbrev GridFun (N : ℕ) := GridIdx N → ℝ

/-- Periodic edge-centered vector field $\vec{\mathcal{E}}_{\mathrm{per}}$. -/
@[ext]
structure EdgeVec (N : ℕ) where
  /-- East-west edge values at `(i + 1/2, j)`. -/
  x : GridIdx N → ℝ
  /-- North-south edge values at `(i, j + 1/2)`. -/
  y : GridIdx N → ℝ

/-- Uniform mesh spacing $h = 1 / N$. -/
def meshSize (N : ℕ) : ℝ := 1 / (N : ℝ)

lemma meshSize_pos (N : ℕ) [NeZero N] : 0 < meshSize N := by
  unfold meshSize
  exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))

/-- Cell-centered discrete $L^2$ inner product $\langle \nu, \xi \rangle =
h^2 \sum_{i,j} \nu_{i,j} \xi_{i,j}$. -/
def cellInner {N : ℕ} [NeZero N] (u v : GridFun N) : ℝ :=
  (meshSize N) ^ 2 * ∑ p : GridIdx N, u p * v p

/-- Spatial average $\overline{\nu} = |\Omega|^{-1} \langle \nu, 1 \rangle$. -/
def gridMean {N : ℕ} [NeZero N] (u : GridFun N) : ℝ :=
  cellInner u (fun _ ↦ 1)

/-- Linear functional computing the spatial average on $\mathcal{C}_{\mathrm{per}}$. -/
def gridMeanLinear (N : ℕ) [NeZero N] : GridFun N →ₗ[ℝ] ℝ where
  toFun := gridMean
  map_add' u v := by
    simp [gridMean, cellInner, Finset.sum_add_distrib, mul_add]
  map_smul' c u := by
    simp only [gridMean, cellInner, Pi.smul_apply, smul_eq_mul, mul_one, RingHom.id_apply,
      ← Finset.mul_sum]
    ring

/-- Mean-zero cell-centered subspace $\mathring{\mathcal{C}}_{\mathrm{per}}$. -/
abbrev MeanZeroGrid (N : ℕ) [NeZero N] := LinearMap.ker (gridMeanLinear N)

/-- East-west cell-to-edge averaging operator $(A_x \nu)_{i+1/2,j}$. -/
def avgX {N : ℕ} (u : GridFun N) : GridIdx N → ℝ :=
  fun p ↦ (1 / 2 : ℝ) * (u (p.1 + 1, p.2) + u p)

/-- North-south cell-to-edge averaging operator $(A_y \nu)_{i,j+1/2}$. -/
def avgY {N : ℕ} (u : GridFun N) : GridIdx N → ℝ :=
  fun p ↦ (1 / 2 : ℝ) * (u (p.1, p.2 + 1) + u p)

/-- East-west cell-to-edge forward difference $(D_x \nu)_{i+1/2,j}$. -/
def diffX {N : ℕ} (u : GridFun N) : GridIdx N → ℝ :=
  fun p ↦ (meshSize N)⁻¹ * (u (p.1 + 1, p.2) - u p)

/-- North-south cell-to-edge forward difference $(D_y \nu)_{i,j+1/2}$. -/
def diffY {N : ℕ} (u : GridFun N) : GridIdx N → ℝ :=
  fun p ↦ (meshSize N)⁻¹ * (u (p.1, p.2 + 1) - u p)

/-- East-west edge-to-cell averaging operator $(a_x f)_{i,j}$. -/
def edgeAvgX {N : ℕ} (f : GridIdx N → ℝ) : GridFun N :=
  fun p ↦ (1 / 2 : ℝ) * (f p + f (p.1 - 1, p.2))

/-- North-south edge-to-cell averaging operator $(a_y f)_{i,j}$. -/
def edgeAvgY {N : ℕ} (f : GridIdx N → ℝ) : GridFun N :=
  fun p ↦ (1 / 2 : ℝ) * (f p + f (p.1, p.2 - 1))

/-- East-west edge-to-cell backward difference $(d_x f)_{i,j}$. -/
def edgeDiffX {N : ℕ} (f : GridIdx N → ℝ) : GridFun N :=
  fun p ↦ (meshSize N)⁻¹ * (f p - f (p.1 - 1, p.2))

/-- North-south edge-to-cell backward difference $(d_y f)_{i,j}$. -/
def edgeDiffY {N : ℕ} (f : GridIdx N → ℝ) : GridFun N :=
  fun p ↦ (meshSize N)⁻¹ * (f p - f (p.1, p.2 - 1))

/-- Discrete gradient $\nabla_h \nu = (D_x \nu, D_y \nu) \in \vec{\mathcal{E}}_{\mathrm{per}}$. -/
def discreteGrad {N : ℕ} (u : GridFun N) : EdgeVec N where
  x := diffX u
  y := diffY u

/-- Discrete divergence $\nabla_h \cdot \vec{f} = d_x f^x + d_y f^y$. -/
def discreteDiv {N : ℕ} (f : EdgeVec N) : GridFun N :=
  fun p ↦ edgeDiffX f.x p + edgeDiffY f.y p

/-- Pointwise multiplication of an edge scalar field $\mathcal{D}$ by $\vec{f}$. -/
def edgeScale {N : ℕ} (D : EdgeVec N) (f : EdgeVec N) : EdgeVec N where
  x := fun p ↦ D.x p * f.x p
  y := fun p ↦ D.y p * f.y p

/-- Variable-coefficient discrete diffusion $\nabla_h \cdot (\mathcal{D} \nabla_h \nu)$. -/
def weightedLaplacian {N : ℕ} (D : EdgeVec N) (u : GridFun N) : GridFun N :=
  discreteDiv (edgeScale D (discreteGrad u))

/-- Standard 2D discrete Laplacian $\Delta_h \nu = \nabla_h \cdot (\nabla_h \nu)$. -/
def discreteLaplacian {N : ℕ} (u : GridFun N) : GridFun N :=
  fun p ↦ edgeDiffX (diffX u) p + edgeDiffY (diffY u) p

/-- East-west edge inner product $[f, g]_{\mathrm{x}} = \langle a_x(f g), 1 \rangle$. -/
def edgeInnerX {N : ℕ} [NeZero N] (f g : GridIdx N → ℝ) : ℝ :=
  cellInner (edgeAvgX (fun p ↦ f p * g p)) (fun _ ↦ 1)

/-- North-south edge inner product $[f, g]_{\mathrm{y}} = \langle a_y(f g), 1 \rangle$. -/
def edgeInnerY {N : ℕ} [NeZero N] (f g : GridIdx N → ℝ) : ℝ :=
  cellInner (edgeAvgY (fun p ↦ f p * g p)) (fun _ ↦ 1)

/-- Vector edge inner product $\langle \vec{f}_1, \vec{f}_2 \rangle =
[f_1^x, f_2^x]_{\mathrm{x}} + [f_1^y, f_2^y]_{\mathrm{y}}$. -/
def edgeInner {N : ℕ} [NeZero N] (f g : EdgeVec N) : ℝ :=
  edgeInnerX f.x g.x + edgeInnerY f.y g.y

/-- Discrete cell $L^2$ norm $\|\nu\|_2 = \sqrt{\langle \nu, \nu \rangle}$. -/
def l2Norm {N : ℕ} [NeZero N] (u : GridFun N) : ℝ :=
  Real.sqrt (cellInner u u)

/-- Discrete cell $L^\infty$ norm $\|\nu\|_\infty = \sup_{p} |\nu_p|$. -/
def linfNorm {N : ℕ} [NeZero N] (u : GridFun N) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty (fun p ↦ |u p|)

/-- Discrete gradient $L^2$ norm $\|\nabla_h \nu\|_2$. -/
def gradNorm {N : ℕ} [NeZero N] (u : GridFun N) : ℝ :=
  Real.sqrt (edgeInner (discreteGrad u) (discreteGrad u))

/-- Discrete $H_h^1$ norm $\|\nu\|_{H_h^1} = \sqrt{\|\nu\|_2^2 + \|\nabla_h \nu\|_2^2}$. -/
def h1Norm {N : ℕ} [NeZero N] (u : GridFun N) : ℝ :=
  Real.sqrt ((l2Norm u) ^ 2 + (gradNorm u) ^ 2)

@[simp]
lemma cellInner_add_left {N : ℕ} [NeZero N] (u v w : GridFun N) :
    cellInner (u + v) w = cellInner u w + cellInner v w := by
  simp [cellInner, add_mul, Finset.sum_add_distrib, mul_add]

@[simp]
lemma cellInner_add_right {N : ℕ} [NeZero N] (u v w : GridFun N) :
    cellInner u (v + w) = cellInner u v + cellInner u w := by
  simp [cellInner, mul_add, Finset.sum_add_distrib]

@[simp]
lemma cellInner_sub_left {N : ℕ} [NeZero N] (u v w : GridFun N) :
    cellInner (u - v) w = cellInner u w - cellInner v w := by
  simp [cellInner, sub_mul, Finset.sum_sub_distrib, mul_sub]

@[simp]
lemma cellInner_sub_right {N : ℕ} [NeZero N] (u v w : GridFun N) :
    cellInner u (v - w) = cellInner u v - cellInner u w := by
  simp [cellInner, mul_sub, Finset.sum_sub_distrib]

@[simp]
lemma cellInner_smul_left {N : ℕ} [NeZero N] (c : ℝ) (u v : GridFun N) :
    cellInner (c • u) v = c * cellInner u v := by
  simp only [cellInner, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

@[simp]
lemma cellInner_smul_right {N : ℕ} [NeZero N] (c : ℝ) (u v : GridFun N) :
    cellInner u (c • v) = c * cellInner u v := by
  simp only [cellInner, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]

lemma cellInner_comm {N : ℕ} [NeZero N] (u v : GridFun N) :
    cellInner u v = cellInner v u := by
  simp [cellInner, mul_comm]

lemma cellInner_self_nonneg {N : ℕ} [NeZero N] (u : GridFun N) :
    0 ≤ cellInner u u := by
  unfold cellInner
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

@[simp]
lemma sq_l2Norm {N : ℕ} [NeZero N] (u : GridFun N) :
    (l2Norm u) ^ 2 = cellInner u u :=
  Real.sq_sqrt (cellInner_self_nonneg u)

lemma l2Norm_nonneg {N : ℕ} [NeZero N] (u : GridFun N) :
    0 ≤ l2Norm u :=
  Real.sqrt_nonneg _

private lemma sum_shiftX {N : ℕ} [NeZero N] (f : GridIdx N → ℝ) :
    ∑ p : GridIdx N, f (p.1 - 1, p.2) = ∑ p : GridIdx N, f p := by
  refine Finset.sum_bijective (fun p : GridIdx N ↦ (p.1 - 1, p.2)) ?_ ?_ ?_
  · refine ⟨fun p q h ↦ ?_, fun p ↦ ⟨(p.1 + 1, p.2), by simp⟩⟩
    ext
    · exact sub_left_injective (Prod.mk.inj h).1
    · exact (Prod.mk.inj h).2
  · intro _; simp
  · intro _ _; rfl

private lemma sum_shiftY {N : ℕ} [NeZero N] (f : GridIdx N → ℝ) :
    ∑ p : GridIdx N, f (p.1, p.2 - 1) = ∑ p : GridIdx N, f p := by
  refine Finset.sum_bijective (fun p : GridIdx N ↦ (p.1, p.2 - 1)) ?_ ?_ ?_
  · refine ⟨fun p q h ↦ ?_, fun p ↦ ⟨(p.1, p.2 + 1), by simp⟩⟩
    ext
    · exact (Prod.mk.inj h).1
    · exact sub_left_injective (Prod.mk.inj h).2
  · intro _; simp
  · intro _ _; rfl

lemma edgeInnerX_eq_sum {N : ℕ} [NeZero N] (f g : GridIdx N → ℝ) :
    edgeInnerX f g = (meshSize N) ^ 2 * ∑ p : GridIdx N, f p * g p := by
  unfold edgeInnerX cellInner edgeAvgX
  simp only [mul_one]
  have h1 : ∑ p : GridIdx N, (1 / 2 : ℝ) * (f p * g p + f (p.1 - 1, p.2) * g (p.1 - 1, p.2)) =
      (1 / 2 : ℝ) * ((∑ p : GridIdx N, f p * g p) +
        ∑ p : GridIdx N, f (p.1 - 1, p.2) * g (p.1 - 1, p.2)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [h1, sum_shiftX (fun p ↦ f p * g p)]
  ring

lemma edgeInnerY_eq_sum {N : ℕ} [NeZero N] (f g : GridIdx N → ℝ) :
    edgeInnerY f g = (meshSize N) ^ 2 * ∑ p : GridIdx N, f p * g p := by
  unfold edgeInnerY cellInner edgeAvgY
  simp only [mul_one]
  have h1 : ∑ p : GridIdx N, (1 / 2 : ℝ) * (f p * g p + f (p.1, p.2 - 1) * g (p.1, p.2 - 1)) =
      (1 / 2 : ℝ) * ((∑ p : GridIdx N, f p * g p) +
        ∑ p : GridIdx N, f (p.1, p.2 - 1) * g (p.1, p.2 - 1)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [h1, sum_shiftY (fun p ↦ f p * g p)]
  ring

lemma edgeInner_self_nonneg {N : ℕ} [NeZero N] (f : EdgeVec N) :
    0 ≤ edgeInner f f := by
  unfold edgeInner
  rw [edgeInnerX_eq_sum, edgeInnerY_eq_sum]
  exact add_nonneg
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))

@[simp]
lemma sq_gradNorm {N : ℕ} [NeZero N] (u : GridFun N) :
    (gradNorm u) ^ 2 = edgeInner (discreteGrad u) (discreteGrad u) :=
  Real.sq_sqrt (edgeInner_self_nonneg _)

@[simp]
lemma sq_h1Norm {N : ℕ} [NeZero N] (u : GridFun N) :
    (h1Norm u) ^ 2 = (l2Norm u) ^ 2 + (gradNorm u) ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma cellInner_edgeDiffX {N : ℕ} [NeZero N] (u : GridFun N) (f : GridIdx N → ℝ) :
    cellInner u (edgeDiffX f) = -edgeInnerX (diffX u) f := by
  rw [edgeInnerX_eq_sum]
  unfold cellInner edgeDiffX diffX
  have hshift : ∑ p : GridIdx N, u p * f (p.1 - 1, p.2) =
      ∑ p : GridIdx N, u (p.1 + 1, p.2) * f p := by
    have h := sum_shiftX (fun p : GridIdx N ↦ u (p.1 + 1, p.2) * f p)
    simp only [sub_add_cancel] at h
    exact h
  have hsum : ∑ p : GridIdx N, u p * ((meshSize N)⁻¹ * (f p - f (p.1 - 1, p.2))) =
      (meshSize N)⁻¹ * ((∑ p : GridIdx N, u p * f p) -
        ∑ p : GridIdx N, u p * f (p.1 - 1, p.2)) := by
    calc ∑ p : GridIdx N, u p * ((meshSize N)⁻¹ * (f p - f (p.1 - 1, p.2)))
        = ∑ p : GridIdx N, ((meshSize N)⁻¹ * (u p * f p) -
            (meshSize N)⁻¹ * (u p * f (p.1 - 1, p.2))) := by
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ = (meshSize N)⁻¹ * ((∑ p : GridIdx N, u p * f p) -
            ∑ p : GridIdx N, u p * f (p.1 - 1, p.2)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_sub]
  have hsum2 : ∑ p : GridIdx N, ((meshSize N)⁻¹ * (u (p.1 + 1, p.2) - u p)) * f p =
      (meshSize N)⁻¹ * ((∑ p : GridIdx N, u (p.1 + 1, p.2) * f p) -
        ∑ p : GridIdx N, u p * f p) := by
    simp only [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
  rw [hsum, hshift, hsum2]
  ring

private lemma cellInner_edgeDiffY {N : ℕ} [NeZero N] (u : GridFun N) (f : GridIdx N → ℝ) :
    cellInner u (edgeDiffY f) = -edgeInnerY (diffY u) f := by
  rw [edgeInnerY_eq_sum]
  unfold cellInner edgeDiffY diffY
  have hshift : ∑ p : GridIdx N, u p * f (p.1, p.2 - 1) =
      ∑ p : GridIdx N, u (p.1, p.2 + 1) * f p := by
    have h := sum_shiftY (fun p : GridIdx N ↦ u (p.1, p.2 + 1) * f p)
    simp only [sub_add_cancel] at h
    exact h
  have hsum : ∑ p : GridIdx N, u p * ((meshSize N)⁻¹ * (f p - f (p.1, p.2 - 1))) =
      (meshSize N)⁻¹ * ((∑ p : GridIdx N, u p * f p) -
        ∑ p : GridIdx N, u p * f (p.1, p.2 - 1)) := by
    calc ∑ p : GridIdx N, u p * ((meshSize N)⁻¹ * (f p - f (p.1, p.2 - 1)))
        = ∑ p : GridIdx N, ((meshSize N)⁻¹ * (u p * f p) -
            (meshSize N)⁻¹ * (u p * f (p.1, p.2 - 1))) := by
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ = (meshSize N)⁻¹ * ((∑ p : GridIdx N, u p * f p) -
            ∑ p : GridIdx N, u p * f (p.1, p.2 - 1)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_sub]
  have hsum2 : ∑ p : GridIdx N, ((meshSize N)⁻¹ * (u (p.1, p.2 + 1) - u p)) * f p =
      (meshSize N)⁻¹ * ((∑ p : GridIdx N, u (p.1, p.2 + 1) * f p) -
        ∑ p : GridIdx N, u p * f p) := by
    simp only [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
  rw [hsum, hshift, hsum2]
  ring

/-- Proposition 2.1(a): Summation by parts for discrete gradient and divergence,
$\langle \psi, \nabla_h \cdot \vec{f} \rangle = -\langle \nabla_h \psi, \vec{f} \rangle$. -/
theorem inner_discreteDiv_eq_neg {N : ℕ} [NeZero N] (u : GridFun N) (f : EdgeVec N) :
    cellInner u (discreteDiv f) = -edgeInner (discreteGrad u) f := by
  have hdiv : discreteDiv f = edgeDiffX f.x + edgeDiffY f.y := rfl
  rw [hdiv, cellInner_add_right, cellInner_edgeDiffX, cellInner_edgeDiffY]
  unfold edgeInner discreteGrad
  ring

/-- Proposition 2.1(b): Summation by parts for variable-coefficient discrete Laplacian,
$\langle \psi, \nabla_h \cdot (\mathcal{D} \nabla_h \nu) \rangle =
-\langle \nabla_h \psi, \mathcal{D} \nabla_h \nu \rangle$. -/
theorem inner_weightedLaplacian_eq_neg {N : ℕ} [NeZero N] (D : EdgeVec N) (u v : GridFun N) :
    cellInner u (weightedLaplacian D v) =
      -edgeInner (discreteGrad u) (edgeScale D (discreteGrad v)) :=
  inner_discreteDiv_eq_neg u (edgeScale D (discreteGrad v))

/-- Corollary for the standard discrete Laplacian:
$\langle \psi, \Delta_h \nu \rangle = -\langle \nabla_h \psi, \nabla_h \nu \rangle$. -/
theorem inner_discreteLaplacian_eq_neg {N : ℕ} [NeZero N] (u v : GridFun N) :
    cellInner u (discreteLaplacian v) = -edgeInner (discreteGrad u) (discreteGrad v) := by
  have hlap : discreteLaplacian v = discreteDiv (discreteGrad v) := rfl
  rw [hlap, inner_discreteDiv_eq_neg]

lemma gridMean_discreteDiv {N : ℕ} [NeZero N] (f : EdgeVec N) :
    gridMean (discreteDiv f) = 0 := by
  unfold gridMean
  rw [cellInner_comm, inner_discreteDiv_eq_neg]
  simp [edgeInner, edgeInnerX_eq_sum, edgeInnerY_eq_sum, discreteGrad, diffX, diffY]

lemma gridMean_discreteLaplacian {N : ℕ} [NeZero N] (u : GridFun N) :
    gridMean (discreteLaplacian u) = 0 :=
  gridMean_discreteDiv (discreteGrad u)

/-- Positive periodic edge diffusion coefficient $\mathcal{D}$. -/
structure PosEdgeCoeff (N : ℕ) where
  /-- Edge coefficient values on east-west and north-south edges. -/
  coeff : EdgeVec N
  /-- Strict positivity on east-west edges. -/
  pos_x : ∀ p, 0 < coeff.x p
  /-- Strict positivity on north-south edges. -/
  pos_y : ∀ p, 0 < coeff.y p

/-- Constant unit edge coefficient $\mathcal{D} \equiv 1$. -/
def unitEdgeCoeff (N : ℕ) : PosEdgeCoeff N where
  coeff := ⟨fun _ ↦ 1, fun _ ↦ 1⟩
  pos_x := fun _ ↦ zero_lt_one
  pos_y := fun _ ↦ zero_lt_one

/-- Elliptic operator $\mathcal{L}_{\mathcal{D}} \psi = -\nabla_h \cdot (\mathcal{D} \nabla_h \psi)$
restricted to $\mathring{\mathcal{C}}_{\mathrm{per}}$. -/
def weightedEllipticOp {N : ℕ} [NeZero N] (D : PosEdgeCoeff N) :
    MeanZeroGrid N →ₗ[ℝ] MeanZeroGrid N where
  toFun u := ⟨fun p ↦ -weightedLaplacian D.coeff u.1 p, by
    change gridMean (fun p ↦ -weightedLaplacian D.coeff u.1 p) = 0
    have hmean : gridMean (discreteDiv (edgeScale D.coeff (discreteGrad u.1))) = 0 :=
      gridMean_discreteDiv _
    unfold gridMean cellInner at hmean ⊢
    have hneg : ∑ p : GridIdx N, -weightedLaplacian D.coeff u.1 p * 1 =
        -(∑ p : GridIdx N, discreteDiv (edgeScale D.coeff (discreteGrad u.1)) p * 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by dsimp [weightedLaplacian]; ring
    rw [hneg]
    linarith [mul_eq_zero.mp hmean]⟩
  map_add' u v := by
    ext p
    simp only [Submodule.coe_add, Pi.add_apply, weightedLaplacian, discreteDiv, edgeScale,
      discreteGrad, diffX, diffY, edgeDiffX, edgeDiffY]
    ring
  map_smul' c u := by
    ext p
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      weightedLaplacian, discreteDiv, edgeScale, discreteGrad, diffX, diffY, edgeDiffX, edgeDiffY]
    ring

private lemma const_of_discreteGrad_zero {N : ℕ} [NeZero N] {u : GridFun N}
    (hx : diffX u = 0) (hy : diffY u = 0) : ∀ p q : GridIdx N, u p = u q := by
  have hh : (meshSize N)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (meshSize_pos N))
  have hstepX : ∀ i j : ZMod N, u (i + 1, j) = u (i, j) := by
    intro i j
    have h0 := congr_fun hx (i, j)
    simp only [diffX, Pi.zero_apply, mul_eq_zero, hh, false_or, sub_eq_zero] at h0
    exact h0
  have hstepY : ∀ i j : ZMod N, u (i, j + 1) = u (i, j) := by
    intro i j
    have h0 := congr_fun hy (i, j)
    simp only [diffY, Pi.zero_apply, mul_eq_zero, hh, false_or, sub_eq_zero] at h0
    exact h0
  have hnatX : ∀ (k : ℕ) (i j : ZMod N), u (i + k, j) = u (i, j) := by
    intro k
    induction k with
    | zero => intro i j; simp
    | succ k ih =>
      intro i j
      rw [Nat.cast_succ, ← add_assoc, hstepX, ih]
  have hnatY : ∀ (k : ℕ) (i j : ZMod N), u (i, j + k) = u (i, j) := by
    intro k
    induction k with
    | zero => intro i j; simp
    | succ k ih =>
      intro i j
      rw [Nat.cast_succ, ← add_assoc, hstepY, ih]
  intro p q
  have hp1 : p.1 = 0 + (ZMod.val p.1 : ZMod N) := by simp
  have hp2 : p.2 = 0 + (ZMod.val p.2 : ZMod N) := by simp
  have hq1 : q.1 = 0 + (ZMod.val q.1 : ZMod N) := by simp
  have hq2 : q.2 = 0 + (ZMod.val q.2 : ZMod N) := by simp
  calc u p = u (p.1, p.2) := rfl
    _ = u (0 + (ZMod.val p.1 : ZMod N), 0 + (ZMod.val p.2 : ZMod N)) := by rw [← hp1, ← hp2]
    _ = u (0, 0) := by rw [hnatX, hnatY]
    _ = u (0 + (ZMod.val q.1 : ZMod N), 0 + (ZMod.val q.2 : ZMod N)) := by rw [hnatX, hnatY]
    _ = u q := by rw [← hq1, ← hq2]

lemma weightedEllipticOp_injective {N : ℕ} [NeZero N] (D : PosEdgeCoeff N) :
    Function.Injective (weightedEllipticOp D) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have h0 : cellInner u.1 (weightedLaplacian D.coeff u.1) = 0 := by
    have hval : (weightedEllipticOp D u).1 = 0 := congr_arg Subtype.val hu
    have hneg : weightedLaplacian D.coeff u.1 = 0 := by
      ext p
      have hp : -weightedLaplacian D.coeff u.1 p = 0 := congr_fun hval p
      exact neg_eq_zero.mp hp
    simp [cellInner, hneg]
  rw [inner_weightedLaplacian_eq_neg, neg_eq_zero] at h0
  unfold edgeInner at h0
  rw [edgeInnerX_eq_sum, edgeInnerY_eq_sum] at h0
  have hh2 : 0 < (meshSize N) ^ 2 := sq_pos_of_pos (meshSize_pos N)
  have hx_nonneg : 0 ≤ (meshSize N) ^ 2 *
      ∑ p : GridIdx N, (discreteGrad u.1).x p * (edgeScale D.coeff (discreteGrad u.1)).x p :=
    mul_nonneg (le_of_lt hh2) (Finset.sum_nonneg fun p _ ↦ by
      dsimp [edgeScale]
      nlinarith [D.pos_x p, sq_nonneg ((discreteGrad u.1).x p)])
  have hy_nonneg : 0 ≤ (meshSize N) ^ 2 *
      ∑ p : GridIdx N, (discreteGrad u.1).y p * (edgeScale D.coeff (discreteGrad u.1)).y p :=
    mul_nonneg (le_of_lt hh2) (Finset.sum_nonneg fun p _ ↦ by
      dsimp [edgeScale]
      nlinarith [D.pos_y p, sq_nonneg ((discreteGrad u.1).y p)])
  have hx0 : ∑ p : GridIdx N,
      (discreteGrad u.1).x p * (edgeScale D.coeff (discreteGrad u.1)).x p = 0 := by
    have := (add_eq_zero_iff_of_nonneg hx_nonneg hy_nonneg).mp h0
    exact (mul_eq_zero.mp this.1).resolve_left (ne_of_gt hh2)
  have hy0 : ∑ p : GridIdx N,
      (discreteGrad u.1).y p * (edgeScale D.coeff (discreteGrad u.1)).y p = 0 := by
    have := (add_eq_zero_iff_of_nonneg hx_nonneg hy_nonneg).mp h0
    exact (mul_eq_zero.mp this.2).resolve_left (ne_of_gt hh2)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ by
    dsimp [edgeScale]; nlinarith [D.pos_x p, sq_nonneg ((discreteGrad u.1).x p)])] at hx0
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ by
    dsimp [edgeScale]; nlinarith [D.pos_y p, sq_nonneg ((discreteGrad u.1).y p)])] at hy0
  have hdx : diffX u.1 = 0 := by
    ext p
    have hp := hx0 p (Finset.mem_univ p)
    dsimp [edgeScale, discreteGrad] at hp
    have hD : 0 < D.coeff.x p := D.pos_x p
    have hsq : D.coeff.x p * (diffX u.1 p) ^ 2 = 0 := by linarith
    have hsq0 : (diffX u.1 p) ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left (ne_of_gt hD)
    exact sq_eq_zero_iff.mp hsq0
  have hdy : diffY u.1 = 0 := by
    ext p
    have hp := hy0 p (Finset.mem_univ p)
    dsimp [edgeScale, discreteGrad] at hp
    have hD : 0 < D.coeff.y p := D.pos_y p
    have hsq : D.coeff.y p * (diffY u.1 p) ^ 2 = 0 := by linarith
    have hsq0 : (diffY u.1 p) ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left (ne_of_gt hD)
    exact sq_eq_zero_iff.mp hsq0
  have hconst := const_of_discreteGrad_zero hdx hdy
  ext p
  have hmean : gridMean u.1 = 0 := u.2
  unfold gridMean cellInner at hmean
  have hsum : ∑ q : GridIdx N, u.1 q * 1 = (Fintype.card (GridIdx N) : ℝ) * u.1 p := by
    rw [Finset.sum_eq_card_nsmul (b := u.1 p)]
    · simp
    · intro q _; simp [hconst q p]
  rw [hsum] at hmean
  have hcard : (Fintype.card (GridIdx N) : ℝ) ≠ 0 := by
    simp [NeZero.ne N]
  have h1 := (mul_eq_zero.mp hmean).resolve_left (ne_of_gt hh2)
  exact (mul_eq_zero.mp h1).resolve_left hcard

/-- Linear equivalence $\mathcal{L}_{\mathcal{D}} : \mathring{\mathcal{C}}_{\mathrm{per}}
\simeqₗ[\mathbb{R}] \mathring{\mathcal{C}}_{\mathrm{per}}$. -/
def weightedEllipticEquiv {N : ℕ} [NeZero N] (D : PosEdgeCoeff N) :
    MeanZeroGrid N ≃ₗ[ℝ] MeanZeroGrid N :=
  LinearEquiv.ofBijective (weightedEllipticOp D)
    ⟨weightedEllipticOp_injective D,
      LinearMap.injective_iff_surjective.mp (weightedEllipticOp_injective D)⟩

/-- Inverse elliptic operator $\mathcal{L}_{\mathcal{D}}^{-1}$ on
$\mathring{\mathcal{C}}_{\mathrm{per}}$. -/
def weightedInvElliptic {N : ℕ} [NeZero N] (D : PosEdgeCoeff N) :
    MeanZeroGrid N →ₗ[ℝ] MeanZeroGrid N :=
  (weightedEllipticEquiv D).symm.toLinearMap

@[simp]
lemma weightedElliptic_weightedInvElliptic {N : ℕ} [NeZero N] (D : PosEdgeCoeff N)
    (u : MeanZeroGrid N) :
    weightedEllipticOp D (weightedInvElliptic D u) = u :=
  (weightedEllipticEquiv D).apply_symm_apply u

@[simp]
lemma weightedInvElliptic_weightedElliptic {N : ℕ} [NeZero N] (D : PosEdgeCoeff N)
    (u : MeanZeroGrid N) :
    weightedInvElliptic D (weightedEllipticOp D u) = u :=
  (weightedEllipticEquiv D).symm_apply_apply u

/-- Weighted discrete $H^{-1}$ inner product
$\langle \phi_1, \phi_2 \rangle_{\mathcal{L}_{\mathcal{D}}^{-1}}$
on $\mathring{\mathcal{C}}_{\mathrm{per}}$. -/
def weightedHMinusOneInner {N : ℕ} [NeZero N] (D : PosEdgeCoeff N)
    (u v : MeanZeroGrid N) : ℝ :=
  edgeInner (edgeScale D.coeff (discreteGrad (weightedInvElliptic D u).1))
    (discreteGrad (weightedInvElliptic D v).1)

/-- Standard discrete $H_h^{-1}$ inner product $\langle \phi_1, \phi_2 \rangle_{-1,h}$. -/
def hMinusOneInner {N : ℕ} [NeZero N] (u v : MeanZeroGrid N) : ℝ :=
  weightedHMinusOneInner (unitEdgeCoeff N) u v

/-- Standard discrete $H_h^{-1}$ norm
$\|\phi\|_{-1,h} = \sqrt{\langle \phi, \phi \rangle_{-1,h}}$. -/
def hMinusOneNorm {N : ℕ} [NeZero N] (u : MeanZeroGrid N) : ℝ :=
  Real.sqrt (hMinusOneInner u u)

lemma weightedHMinusOneInner_eq_cellInner {N : ℕ} [NeZero N] (D : PosEdgeCoeff N)
    (u v : MeanZeroGrid N) :
    weightedHMinusOneInner D u v = cellInner u.1 (weightedInvElliptic D v).1 := by
  let ψ1 := weightedInvElliptic D u
  let ψ2 := weightedInvElliptic D v
  have h1 : (weightedEllipticOp D ψ1).1 = u.1 :=
    congr_arg Subtype.val (weightedElliptic_weightedInvElliptic D u)
  have hcell : cellInner u.1 ψ2.1 = -cellInner (weightedLaplacian D.coeff ψ1.1) ψ2.1 := by
    have hu : u.1 = fun p ↦ -weightedLaplacian D.coeff ψ1.1 p := h1.symm
    rw [hu]
    unfold cellInner
    simp only [neg_mul, Finset.sum_neg_distrib, mul_neg]
  rw [hcell, cellInner_comm, inner_weightedLaplacian_eq_neg]
  unfold weightedHMinusOneInner edgeInner
  rw [edgeInnerX_eq_sum, edgeInnerY_eq_sum, edgeInnerX_eq_sum, edgeInnerY_eq_sum]
  dsimp [edgeScale, ψ1, ψ2]
  have hx : ∑ p : GridIdx N, (discreteGrad ψ2.1).x p * (D.coeff.x p * (discreteGrad ψ1.1).x p) =
      ∑ p : GridIdx N, D.coeff.x p * (discreteGrad ψ1.1).x p * (discreteGrad ψ2.1).x p :=
    Finset.sum_congr rfl fun p _ ↦ by ring
  have hy : ∑ p : GridIdx N, (discreteGrad ψ2.1).y p * (D.coeff.y p * (discreteGrad ψ1.1).y p) =
      ∑ p : GridIdx N, D.coeff.y p * (discreteGrad ψ1.1).y p * (discreteGrad ψ2.1).y p :=
    Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hx, hy]
  ring

lemma hMinusOneInner_eq_cellInner {N : ℕ} [NeZero N] (u v : MeanZeroGrid N) :
    hMinusOneInner u v = cellInner u.1 (weightedInvElliptic (unitEdgeCoeff N) v).1 :=
  weightedHMinusOneInner_eq_cellInner (unitEdgeCoeff N) u v

lemma hMinusOneInner_self_eq_sq_gradNorm {N : ℕ} [NeZero N] (u : MeanZeroGrid N) :
    hMinusOneInner u u = (gradNorm (weightedInvElliptic (unitEdgeCoeff N) u).1) ^ 2 := by
  rw [sq_gradNorm]
  unfold hMinusOneInner weightedHMinusOneInner unitEdgeCoeff edgeInner edgeScale
  simp

lemma hMinusOneInner_self_nonneg {N : ℕ} [NeZero N] (u : MeanZeroGrid N) :
    0 ≤ hMinusOneInner u u := by
  rw [hMinusOneInner_self_eq_sq_gradNorm]
  exact sq_nonneg _

@[simp]
lemma sq_hMinusOneNorm {N : ℕ} [NeZero N] (u : MeanZeroGrid N) :
    (hMinusOneNorm u) ^ 2 = hMinusOneInner u u :=
  Real.sq_sqrt (hMinusOneInner_self_nonneg u)

private lemma cellInner_sq_le_l2Norm_sq {N : ℕ} [NeZero N] (u v : GridFun N) :
    (cellInner u v) ^ 2 ≤ (l2Norm u) ^ 2 * (l2Norm v) ^ 2 := by
  rw [sq_l2Norm, sq_l2Norm]
  unfold cellInner
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (GridIdx N)) u v
  have hh4 : 0 ≤ (meshSize N) ^ 4 := by positivity
  calc ((meshSize N) ^ 2 * ∑ p : GridIdx N, u p * v p) ^ 2
      = (meshSize N) ^ 4 * (∑ p : GridIdx N, u p * v p) ^ 2 := by ring
    _ ≤ (meshSize N) ^ 4 * ((∑ p : GridIdx N, u p ^ 2) * ∑ p : GridIdx N, v p ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hh4
    _ = ((meshSize N) ^ 2 * ∑ p : GridIdx N, u p * u p) *
          ((meshSize N) ^ 2 * ∑ p : GridIdx N, v p * v p) := by
        simp only [sq]; ring

lemma abs_cellInner_le_l2Norm {N : ℕ} [NeZero N] (u v : GridFun N) :
    |cellInner u v| ≤ l2Norm u * l2Norm v := by
  have hsq : |cellInner u v| ^ 2 ≤ (l2Norm u * l2Norm v) ^ 2 := by
    rw [sq_abs, mul_pow]
    exact cellInner_sq_le_l2Norm_sq u v
  nlinarith [abs_nonneg (cellInner u v), Real.sqrt_nonneg (cellInner u u),
    Real.sqrt_nonneg (cellInner v v), show 0 ≤ l2Norm u * l2Norm v from
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]

private lemma edgeInner_sq_le_gradNorm_sq {N : ℕ} [NeZero N] (u v : GridFun N) :
    (edgeInner (discreteGrad u) (discreteGrad v)) ^ 2 ≤
      (gradNorm u) ^ 2 * (gradNorm v) ^ 2 := by
  rw [sq_gradNorm, sq_gradNorm]
  unfold edgeInner
  rw [edgeInnerX_eq_sum, edgeInnerY_eq_sum, edgeInnerX_eq_sum, edgeInnerY_eq_sum,
    edgeInnerX_eq_sum, edgeInnerY_eq_sum]
  let fu : GridIdx N ⊕ GridIdx N → ℝ := Sum.elim (discreteGrad u).x (discreteGrad u).y
  let fv : GridIdx N ⊕ GridIdx N → ℝ := Sum.elim (discreteGrad v).x (discreteGrad v).y
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (GridIdx N ⊕ GridIdx N)) fu fv
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, fu, fv] at hcs
  have hh4 : 0 ≤ (meshSize N) ^ 4 := by positivity
  calc ((meshSize N) ^ 2 * ∑ p : GridIdx N, (discreteGrad u).x p * (discreteGrad v).x p +
          (meshSize N) ^ 2 * ∑ p : GridIdx N, (discreteGrad u).y p * (discreteGrad v).y p) ^ 2
      = (meshSize N) ^ 4 * ((∑ p : GridIdx N, (discreteGrad u).x p * (discreteGrad v).x p) +
          ∑ p : GridIdx N, (discreteGrad u).y p * (discreteGrad v).y p) ^ 2 := by ring
    _ ≤ (meshSize N) ^ 4 *
          (((∑ p : GridIdx N, (discreteGrad u).x p ^ 2) +
            ∑ p : GridIdx N, (discreteGrad u).y p ^ 2) *
          ((∑ p : GridIdx N, (discreteGrad v).x p ^ 2) +
            ∑ p : GridIdx N, (discreteGrad v).y p ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hh4
    _ = ((meshSize N) ^ 2 * ∑ p : GridIdx N, (discreteGrad u).x p * (discreteGrad u).x p +
          (meshSize N) ^ 2 * ∑ p : GridIdx N, (discreteGrad u).y p * (discreteGrad u).y p) *
        ((meshSize N) ^ 2 * ∑ p : GridIdx N, (discreteGrad v).x p * (discreteGrad v).x p +
          (meshSize N) ^ 2 * ∑ p : GridIdx N, (discreteGrad v).y p * (discreteGrad v).y p) := by
        simp only [sq]; ring

lemma abs_edgeInner_grad_le {N : ℕ} [NeZero N] (u v : GridFun N) :
    |edgeInner (discreteGrad u) (discreteGrad v)| ≤ gradNorm u * gradNorm v := by
  have hsq : |edgeInner (discreteGrad u) (discreteGrad v)| ^ 2 ≤ (gradNorm u * gradNorm v) ^ 2 := by
    rw [sq_abs, mul_pow]
    exact edgeInner_sq_le_gradNorm_sq u v
  nlinarith [abs_nonneg (edgeInner (discreteGrad u) (discreteGrad v)),
    Real.sqrt_nonneg (edgeInner (discreteGrad u) (discreteGrad u)),
    Real.sqrt_nonneg (edgeInner (discreteGrad v) (discreteGrad v)),
    show 0 ≤ gradNorm u * gradNorm v from mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]

/-- Proposition 2.2: Discrete $L^2$--$H_h^{-1}$--$H_h^1$ interpolation inequality
$\|\phi\|_2 \le \|\phi\|_{-1,h}^{1/2} \|\nabla_h \phi\|_2^{1/2}$
for $\phi \in \mathring{\mathcal{C}}_{\mathrm{per}}$. -/
theorem l2Norm_le_sqrt_hMinusOne_mul_grad {N : ℕ} [NeZero N] (u : MeanZeroGrid N) :
    l2Norm u.1 ≤ Real.sqrt (hMinusOneNorm u) * Real.sqrt (gradNorm u.1) := by
  let ψ := weightedInvElliptic (unitEdgeCoeff N) u
  have hu_eq : u.1 = fun p ↦ -discreteLaplacian ψ.1 p := by
    have h1 := congr_arg Subtype.val (weightedElliptic_weightedInvElliptic (unitEdgeCoeff N) u)
    ext p
    have hp : -(edgeDiffX (fun q ↦ 1 * (discreteGrad ψ.1).x q) p +
        edgeDiffY (fun q ↦ 1 * (discreteGrad ψ.1).y q) p) = u.1 p := congr_fun h1 p
    simp only [one_mul] at hp
    change -(edgeDiffX (diffX ψ.1) p + edgeDiffY (diffY ψ.1) p) = u.1 p at hp
    dsimp [discreteLaplacian]
    linarith
  have hcell : cellInner u.1 u.1 = edgeInner (discreteGrad u.1) (discreteGrad ψ.1) := by
    calc cellInner u.1 u.1
        = cellInner u.1 (fun p ↦ -discreteLaplacian ψ.1 p) := by rw [← hu_eq]
      _ = -cellInner u.1 (discreteLaplacian ψ.1) := by
          unfold cellInner
          simp only [mul_neg, Finset.sum_neg_distrib]
      _ = edgeInner (discreteGrad u.1) (discreteGrad ψ.1) := by
          rw [inner_discreteLaplacian_eq_neg, neg_neg]
  have hsq : (l2Norm u.1) ^ 2 ≤ hMinusOneNorm u * gradNorm u.1 := by
    rw [sq_l2Norm, hcell]
    have hgradψ : gradNorm ψ.1 = hMinusOneNorm u := by
      unfold hMinusOneNorm
      rw [hMinusOneInner_self_eq_sq_gradNorm]
      exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
    calc edgeInner (discreteGrad u.1) (discreteGrad ψ.1)
        ≤ |edgeInner (discreteGrad u.1) (discreteGrad ψ.1)| := le_abs_self _
      _ ≤ gradNorm u.1 * gradNorm ψ.1 := abs_edgeInner_grad_le u.1 ψ.1
      _ = hMinusOneNorm u * gradNorm u.1 := by rw [hgradψ, mul_comm]
  have hsqrt : Real.sqrt ((l2Norm u.1) ^ 2) ≤ Real.sqrt (hMinusOneNorm u * gradNorm u.1) :=
    Real.sqrt_le_sqrt hsq
  have hleft : Real.sqrt ((l2Norm u.1) ^ 2) = l2Norm u.1 :=
    Real.sqrt_sq (Real.sqrt_nonneg _)
  have hright : Real.sqrt (hMinusOneNorm u * gradNorm u.1) =
      Real.sqrt (hMinusOneNorm u) * Real.sqrt (gradNorm u.1) :=
    Real.sqrt_mul (Real.sqrt_nonneg _) (gradNorm u.1)
  rw [hleft, hright] at hsqrt
  exact hsqrt

lemma abs_apply_le_linfNorm {N : ℕ} [NeZero N] (u : GridFun N) (p : GridIdx N) :
    |u p| ≤ linfNorm u :=
  Finset.le_sup' (fun q ↦ |u q|) (Finset.mem_univ p)

lemma linfNorm_lt_iff {N : ℕ} [NeZero N] (u : GridFun N) {M : ℝ} :
    linfNorm u < M ↔ ∀ p : GridIdx N, |u p| < M := by
  unfold linfNorm
  rw [Finset.sup'_lt_iff]
  simp

lemma l2Norm_le_linfNorm {N : ℕ} [NeZero N] (u : GridFun N) :
    l2Norm u ≤ linfNorm u := by
  have hlinf : 0 ≤ linfNorm u := le_trans (abs_nonneg (u (0, 0))) (abs_apply_le_linfNorm u (0, 0))
  have hsq : (l2Norm u) ^ 2 ≤ (linfNorm u) ^ 2 := by
    rw [sq_l2Norm]
    unfold cellInner
    have hsum : ∑ p : GridIdx N, u p * u p ≤ (Fintype.card (GridIdx N) : ℝ) * (linfNorm u) ^ 2 := by
      calc ∑ p : GridIdx N, u p * u p
          ≤ ∑ _p : GridIdx N, (linfNorm u) ^ 2 := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have hp := abs_apply_le_linfNorm u p
            nlinarith [abs_nonneg (u p), sq_abs (u p)]
        _ = (Fintype.card (GridIdx N) : ℝ) * (linfNorm u) ^ 2 := by simp
    have hcard : (meshSize N) ^ 2 * (Fintype.card (GridIdx N) : ℝ) = 1 := by
      unfold meshSize
      simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, one_div]
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      field_simp [hN]
    calc (meshSize N) ^ 2 * ∑ p : GridIdx N, u p * u p
        ≤ (meshSize N) ^ 2 * ((Fintype.card (GridIdx N) : ℝ) * (linfNorm u) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = ((meshSize N) ^ 2 * (Fintype.card (GridIdx N) : ℝ)) * (linfNorm u) ^ 2 := by ring
      _ = (linfNorm u) ^ 2 := by rw [hcard, one_mul]
  nlinarith [Real.sqrt_nonneg (cellInner u u)]

@[simp]
lemma cellInner_zero_left {N : ℕ} [NeZero N] (v : GridFun N) :
    cellInner 0 v = 0 := by
  simp [cellInner]

@[simp]
lemma cellInner_zero_right {N : ℕ} [NeZero N] (u : GridFun N) :
    cellInner u 0 = 0 := by
  simp [cellInner]

@[simp]
lemma cellInner_neg_left {N : ℕ} [NeZero N] (u v : GridFun N) :
    cellInner (-u) v = -cellInner u v := by
  simp [cellInner, Finset.sum_neg_distrib]

@[simp]
lemma cellInner_neg_right {N : ℕ} [NeZero N] (u v : GridFun N) :
    cellInner u (-v) = -cellInner u v := by
  simp [cellInner, Finset.sum_neg_distrib]

lemma cellInner_eq_mul_one {N : ℕ} [NeZero N] (u v : GridFun N) :
    cellInner u v = cellInner (fun p ↦ u p * v p) (fun _ ↦ 1) := by
  simp [cellInner]

lemma cellInner_single {N : ℕ} [NeZero N] (g : GridFun N) (p : GridIdx N) :
    cellInner g (fun r ↦ if r = p then 1 else 0) = (meshSize N) ^ 2 * g p := by
  simp [cellInner]

lemma cellInner_const_meanZero {N : ℕ} [NeZero N] {g : GridFun N}
    (hg : ∀ p q : GridIdx N, g p = g q) (v : MeanZeroGrid N) :
    cellInner g v.1 = 0 := by
  have hmean : gridMean v.1 = 0 := v.2
  unfold gridMean cellInner at hmean
  unfold cellInner
  have hsum : ∑ p : GridIdx N, g p * v.1 p = g (0, 0) * ∑ p : GridIdx N, v.1 p * 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hg p (0, 0), mul_one]
  rw [hsum]
  have hh2 : (meshSize N) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (meshSize_pos N))
  have hv0 : ∑ p : GridIdx N, v.1 p * 1 = 0 := (mul_eq_zero.mp hmean).resolve_left hh2
  rw [hv0, mul_zero, mul_zero]

lemma cellInner_nonneg_of_nonneg {N : ℕ} [NeZero N] {u v : GridFun N}
    (hu : ∀ p, 0 ≤ u p) (hv : ∀ p, 0 ≤ v p) :
    0 ≤ cellInner u v := by
  unfold cellInner
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hu p) (hv p))

lemma cellInner_le_cellInner_of_nonneg {N : ℕ} [NeZero N] {u v w : GridFun N}
    (hw : ∀ p, 0 ≤ w p) (huv : ∀ p, u p ≤ v p) :
    cellInner u w ≤ cellInner v w := by
  unfold cellInner
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (huv p) (hw p)

lemma cellInner_self_eq_zero_iff {N : ℕ} [NeZero N] (u : GridFun N) :
    cellInner u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    unfold cellInner at h
    have hsum0 := (mul_eq_zero.mp h).resolve_left (ne_of_gt (sq_pos_of_pos (meshSize_pos N)))
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)] at hsum0
    ext p
    exact mul_self_eq_zero.mp (hsum0 p (Finset.mem_univ p))
  · rintro rfl
    exact cellInner_zero_left 0

@[simp]
lemma gridMean_zero {N : ℕ} [NeZero N] : gridMean (0 : GridFun N) = 0 :=
  (gridMeanLinear N).map_zero

@[simp]
lemma gridMean_add {N : ℕ} [NeZero N] (u v : GridFun N) :
    gridMean (u + v) = gridMean u + gridMean v :=
  (gridMeanLinear N).map_add u v

@[simp]
lemma gridMean_sub {N : ℕ} [NeZero N] (u v : GridFun N) :
    gridMean (u - v) = gridMean u - gridMean v :=
  (gridMeanLinear N).map_sub u v

@[simp]
lemma gridMean_smul {N : ℕ} [NeZero N] (c : ℝ) (u : GridFun N) :
    gridMean (c • u) = c * gridMean u :=
  (gridMeanLinear N).map_smul c u

@[simp]
lemma gridMean_const {N : ℕ} [NeZero N] (c : ℝ) :
    gridMean (fun _ : GridIdx N ↦ c) = c := by
  unfold gridMean cellInner
  have hcard : (meshSize N) ^ 2 * (Fintype.card (GridIdx N) : ℝ) = 1 := by
    unfold meshSize
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, one_div]
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp [hN]
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (meshSize N) ^ 2 * ((Fintype.card (GridIdx N) : ℝ) * c)
      = ((meshSize N) ^ 2 * (Fintype.card (GridIdx N) : ℝ)) * c := by ring
    _ = c := by rw [hcard, one_mul]

lemma continuous_cellInner_apply {N : ℕ} [NeZero N] {f : ℝ → ℝ} (hf : Continuous f)
    (v : GridFun N) :
    Continuous (fun u : GridFun N ↦ cellInner (fun p ↦ f (u p)) v) := by
  unfold cellInner
  fun_prop

lemma continuous_cellInner_right {N : ℕ} [NeZero N] (v : GridFun N) :
    Continuous (fun u : GridFun N ↦ cellInner v u) := by
  unfold cellInner
  fun_prop

lemma continuous_gridMean {N : ℕ} [NeZero N] :
    Continuous (fun u : GridFun N ↦ gridMean u) := by
  unfold gridMean cellInner
  fun_prop

lemma continuous_gradNorm_sq {N : ℕ} [NeZero N] :
    Continuous (fun u : GridFun N ↦ (gradNorm u) ^ 2) := by
  have heq : (fun u : GridFun N ↦ (gradNorm u) ^ 2) =
      fun u ↦ (meshSize N) ^ 2 * ∑ p : GridIdx N, (discreteGrad u).x p * (discreteGrad u).x p +
        (meshSize N) ^ 2 * ∑ p : GridIdx N, (discreteGrad u).y p * (discreteGrad u).y p := by
    ext u
    rw [sq_gradNorm]
    unfold edgeInner
    rw [edgeInnerX_eq_sum, edgeInnerY_eq_sum]
  rw [heq]
  dsimp [discreteGrad, diffX, diffY]
  fun_prop

lemma continuous_hMinusOneInner_self {N : ℕ} [NeZero N] :
    Continuous (fun w : MeanZeroGrid N ↦ hMinusOneInner w w) := by
  have hinv : Continuous (fun w : MeanZeroGrid N ↦
      (weightedInvElliptic (unitEdgeCoeff N) w).1) :=
    continuous_subtype_val.comp
      (weightedInvElliptic (unitEdgeCoeff N)).continuous_of_finiteDimensional
  have heq : (fun w : MeanZeroGrid N ↦ hMinusOneInner w w) =
      fun w ↦ (gradNorm (weightedInvElliptic (unitEdgeCoeff N) w).1) ^ 2 := by
    ext w
    exact hMinusOneInner_self_eq_sq_gradNorm w
  rw [heq]
  exact continuous_gradNorm_sq.comp hinv

lemma linfNorm_le_iff {N : ℕ} [NeZero N] (u : GridFun N) {M : ℝ} :
    linfNorm u ≤ M ↔ ∀ p : GridIdx N, |u p| ≤ M := by
  unfold linfNorm
  rw [Finset.sup'_le_iff]
  simp

lemma discreteLaplacian_weightedInvElliptic {N : ℕ} [NeZero N] (w : MeanZeroGrid N) :
    discreteLaplacian (weightedInvElliptic (unitEdgeCoeff N) w).1 = -w.1 := by
  have hinv := congr_arg Subtype.val (weightedElliptic_weightedInvElliptic (unitEdgeCoeff N) w)
  ext p
  have hp : -(edgeDiffX (fun q ↦ 1 *
        (discreteGrad (weightedInvElliptic (unitEdgeCoeff N) w).1).x q) p +
      edgeDiffY (fun q ↦ 1 *
        (discreteGrad (weightedInvElliptic (unitEdgeCoeff N) w).1).y q) p) =
      w.1 p := congr_fun hinv p
  simp only [one_mul] at hp
  dsimp [discreteLaplacian, discreteGrad] at hp ⊢
  linarith

@[simp]
lemma discreteLaplacian_add {N : ℕ} (u v : GridFun N) :
    discreteLaplacian (u + v) = discreteLaplacian u + discreteLaplacian v := by
  ext p
  dsimp [discreteLaplacian, edgeDiffX, edgeDiffY, diffX, diffY]
  ring

@[simp]
lemma discreteLaplacian_sub {N : ℕ} (u v : GridFun N) :
    discreteLaplacian (u - v) = discreteLaplacian u - discreteLaplacian v := by
  ext p
  dsimp [discreteLaplacian, edgeDiffX, edgeDiffY, diffX, diffY]
  ring

@[simp]
lemma discreteLaplacian_smul {N : ℕ} (c : ℝ) (u : GridFun N) :
    discreteLaplacian (c • u) = c • discreteLaplacian u := by
  ext p
  dsimp [discreteLaplacian, edgeDiffX, edgeDiffY, diffX, diffY]
  ring

lemma discreteLaplacian_eq_zero_of_const {N : ℕ} {g : GridFun N}
    (hg : ∀ p q : GridIdx N, g p = g q) :
    discreteLaplacian g = 0 := by
  ext p
  change discreteLaplacian g p = 0
  dsimp [discreteLaplacian, edgeDiffX, edgeDiffY, diffX, diffY]
  rw [hg (p.1 + 1, p.2) p, hg (p.1 - 1, p.2) p, hg (p.1, p.2 + 1) p, hg (p.1, p.2 - 1) p]
  ring

lemma const_of_discreteLaplacian_zero {N : ℕ} [NeZero N] {g : GridFun N}
    (hlap : discreteLaplacian g = 0) (p q : GridIdx N) : g p = g q := by
  have h0 : cellInner g (discreteLaplacian g) = 0 := by
    rw [hlap, cellInner_zero_right]
  rw [inner_discreteLaplacian_eq_neg, neg_eq_zero] at h0
  unfold edgeInner at h0
  rw [edgeInnerX_eq_sum, edgeInnerY_eq_sum] at h0
  have hh2 : 0 < (meshSize N) ^ 2 := sq_pos_of_pos (meshSize_pos N)
  have hx_nn : 0 ≤ (meshSize N) ^ 2 * ∑ r : GridIdx N,
      (discreteGrad g).x r * (discreteGrad g).x r :=
    mul_nonneg (le_of_lt hh2) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hy_nn : 0 ≤ (meshSize N) ^ 2 * ∑ r : GridIdx N,
      (discreteGrad g).y r * (discreteGrad g).y r :=
    mul_nonneg (le_of_lt hh2) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hxy := (add_eq_zero_iff_of_nonneg hx_nn hy_nn).mp h0
  have hx0 := (mul_eq_zero.mp hxy.1).resolve_left (ne_of_gt hh2)
  have hy0 := (mul_eq_zero.mp hxy.2).resolve_left (ne_of_gt hh2)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)] at hx0 hy0
  have hdx : diffX g = 0 := by
    ext r
    exact mul_self_eq_zero.mp (hx0 r (Finset.mem_univ r))
  have hdy : diffY g = 0 := by
    ext r
    exact mul_self_eq_zero.mp (hy0 r (Finset.mem_univ r))
  exact const_of_discreteGrad_zero hdx hdy p q

lemma edgeInner_grad_comm {N : ℕ} [NeZero N] (u v : GridFun N) :
    edgeInner (discreteGrad u) (discreteGrad v) = edgeInner (discreteGrad v) (discreteGrad u) := by
  unfold edgeInner
  rw [edgeInnerX_eq_sum, edgeInnerY_eq_sum, edgeInnerX_eq_sum, edgeInnerY_eq_sum]
  simp only [mul_comm]

@[simp]
lemma edgeInner_grad_add_left {N : ℕ} [NeZero N] (u v w : GridFun N) :
    edgeInner (discreteGrad (u + v)) (discreteGrad w) =
      edgeInner (discreteGrad u) (discreteGrad w) +
        edgeInner (discreteGrad v) (discreteGrad w) := by
  unfold edgeInner
  rw [edgeInnerX_eq_sum, edgeInnerY_eq_sum, edgeInnerX_eq_sum, edgeInnerY_eq_sum,
    edgeInnerX_eq_sum, edgeInnerY_eq_sum]
  dsimp [discreteGrad, diffX, diffY]
  have hx : ∑ p : GridIdx N,
      (meshSize N)⁻¹ * (u (p.1 + 1, p.2) + v (p.1 + 1, p.2) - (u p + v p)) *
      ((meshSize N)⁻¹ * (w (p.1 + 1, p.2) - w p)) =
      ∑ p : GridIdx N, (meshSize N)⁻¹ * (u (p.1 + 1, p.2) - u p) *
        ((meshSize N)⁻¹ * (w (p.1 + 1, p.2) - w p)) +
      ∑ p : GridIdx N, (meshSize N)⁻¹ * (v (p.1 + 1, p.2) - v p) *
        ((meshSize N)⁻¹ * (w (p.1 + 1, p.2) - w p)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hy : ∑ p : GridIdx N,
      (meshSize N)⁻¹ * (u (p.1, p.2 + 1) + v (p.1, p.2 + 1) - (u p + v p)) *
      ((meshSize N)⁻¹ * (w (p.1, p.2 + 1) - w p)) =
      ∑ p : GridIdx N, (meshSize N)⁻¹ * (u (p.1, p.2 + 1) - u p) *
        ((meshSize N)⁻¹ * (w (p.1, p.2 + 1) - w p)) +
      ∑ p : GridIdx N, (meshSize N)⁻¹ * (v (p.1, p.2 + 1) - v p) *
        ((meshSize N)⁻¹ * (w (p.1, p.2 + 1) - w p)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hx, hy]
  ring

@[simp]
lemma edgeInner_grad_add_right {N : ℕ} [NeZero N] (u v w : GridFun N) :
    edgeInner (discreteGrad u) (discreteGrad (v + w)) =
      edgeInner (discreteGrad u) (discreteGrad v) +
        edgeInner (discreteGrad u) (discreteGrad w) := by
  rw [edgeInner_grad_comm u (v + w), edgeInner_grad_add_left,
    edgeInner_grad_comm v u, edgeInner_grad_comm w u]

@[simp]
lemma edgeInner_grad_smul_left {N : ℕ} [NeZero N] (c : ℝ) (u v : GridFun N) :
    edgeInner (discreteGrad (c • u)) (discreteGrad v) =
      c * edgeInner (discreteGrad u) (discreteGrad v) := by
  unfold edgeInner
  rw [edgeInnerX_eq_sum, edgeInnerY_eq_sum, edgeInnerX_eq_sum, edgeInnerY_eq_sum]
  dsimp [discreteGrad, diffX, diffY]
  have hx : ∑ p : GridIdx N,
      (meshSize N)⁻¹ * (c * u (p.1 + 1, p.2) - c * u p) *
      ((meshSize N)⁻¹ * (v (p.1 + 1, p.2) - v p)) =
      c * ∑ p : GridIdx N, (meshSize N)⁻¹ * (u (p.1 + 1, p.2) - u p) *
        ((meshSize N)⁻¹ * (v (p.1 + 1, p.2) - v p)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hy : ∑ p : GridIdx N,
      (meshSize N)⁻¹ * (c * u (p.1, p.2 + 1) - c * u p) *
      ((meshSize N)⁻¹ * (v (p.1, p.2 + 1) - v p)) =
      c * ∑ p : GridIdx N, (meshSize N)⁻¹ * (u (p.1, p.2 + 1) - u p) *
        ((meshSize N)⁻¹ * (v (p.1, p.2 + 1) - v p)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hx, hy]
  ring

@[simp]
lemma edgeInner_grad_smul_right {N : ℕ} [NeZero N] (c : ℝ) (u v : GridFun N) :
    edgeInner (discreteGrad u) (discreteGrad (c • v)) =
      c * edgeInner (discreteGrad u) (discreteGrad v) := by
  rw [edgeInner_grad_comm u (c • v), edgeInner_grad_smul_left, edgeInner_grad_comm v u]

@[simp]
lemma edgeInner_grad_sub_left {N : ℕ} [NeZero N] (u v w : GridFun N) :
    edgeInner (discreteGrad (u - v)) (discreteGrad w) =
      edgeInner (discreteGrad u) (discreteGrad w) -
        edgeInner (discreteGrad v) (discreteGrad w) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, edgeInner_grad_add_left, edgeInner_grad_smul_left]
  ring

@[simp]
lemma edgeInner_grad_sub_right {N : ℕ} [NeZero N] (u v w : GridFun N) :
    edgeInner (discreteGrad u) (discreteGrad (v - w)) =
      edgeInner (discreteGrad u) (discreteGrad v) -
        edgeInner (discreteGrad u) (discreteGrad w) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ w, edgeInner_grad_add_right, edgeInner_grad_smul_right]
  ring

lemma hMinusOneInner_comm {N : ℕ} [NeZero N] (u v : MeanZeroGrid N) :
    hMinusOneInner u v = hMinusOneInner v u := by
  unfold hMinusOneInner weightedHMinusOneInner edgeInner
  rw [edgeInnerX_eq_sum, edgeInnerY_eq_sum, edgeInnerX_eq_sum, edgeInnerY_eq_sum]
  dsimp [edgeScale]
  congr 1 <;> congr 1 <;> exact Finset.sum_congr rfl fun p _ ↦ by ring

@[simp]
lemma hMinusOneInner_add_left {N : ℕ} [NeZero N] (u v w : MeanZeroGrid N) :
    hMinusOneInner (u + v) w = hMinusOneInner u w + hMinusOneInner v w := by
  rw [hMinusOneInner_eq_cellInner, hMinusOneInner_eq_cellInner, hMinusOneInner_eq_cellInner]
  exact cellInner_add_left u.1 v.1 _

@[simp]
lemma hMinusOneInner_add_right {N : ℕ} [NeZero N] (u v w : MeanZeroGrid N) :
    hMinusOneInner u (v + w) = hMinusOneInner u v + hMinusOneInner u w := by
  rw [hMinusOneInner_eq_cellInner, hMinusOneInner_eq_cellInner, hMinusOneInner_eq_cellInner,
    map_add, Submodule.coe_add, cellInner_add_right]

@[simp]
lemma hMinusOneInner_smul_left {N : ℕ} [NeZero N] (c : ℝ) (u v : MeanZeroGrid N) :
    hMinusOneInner (c • u) v = c * hMinusOneInner u v := by
  rw [hMinusOneInner_eq_cellInner, hMinusOneInner_eq_cellInner, Submodule.coe_smul_of_tower,
    cellInner_smul_left]

@[simp]
lemma hMinusOneInner_smul_right {N : ℕ} [NeZero N] (c : ℝ) (u v : MeanZeroGrid N) :
    hMinusOneInner u (c • v) = c * hMinusOneInner u v := by
  rw [hMinusOneInner_eq_cellInner, hMinusOneInner_eq_cellInner, map_smul,
    Submodule.coe_smul_of_tower, cellInner_smul_right]

@[simp]
lemma hMinusOneInner_sub_left {N : ℕ} [NeZero N] (u v w : MeanZeroGrid N) :
    hMinusOneInner (u - v) w = hMinusOneInner u w - hMinusOneInner v w := by
  rw [hMinusOneInner_eq_cellInner, hMinusOneInner_eq_cellInner, hMinusOneInner_eq_cellInner,
    Submodule.coe_sub, cellInner_sub_left]

@[simp]
lemma hMinusOneInner_sub_right {N : ℕ} [NeZero N] (u v w : MeanZeroGrid N) :
    hMinusOneInner u (v - w) = hMinusOneInner u v - hMinusOneInner u w := by
  rw [hMinusOneInner_eq_cellInner, hMinusOneInner_eq_cellInner, hMinusOneInner_eq_cellInner,
    map_sub, Submodule.coe_sub, cellInner_sub_right]

/-- Discrete 2D $L^\infty$--$L^2$ inverse bound $\|u\|_\infty \le h^{-1} \|u\|_2$. -/
lemma linfNorm_le_inv_meshSize_mul_l2Norm {N : ℕ} [NeZero N] (u : GridFun N) :
    linfNorm u ≤ (meshSize N)⁻¹ * l2Norm u := by
  rw [linfNorm_le_iff]
  intro p
  have hh : 0 < meshSize N := meshSize_pos N
  have hsq_le : |u p| ^ 2 ≤ ((meshSize N)⁻¹ * l2Norm u) ^ 2 := by
    rw [mul_pow, sq_l2Norm, sq_abs, sq]
    unfold cellInner
    have hsum : u p * u p ≤ ∑ q : GridIdx N, u q * u q := by
      have hp : p ∈ (Finset.univ : Finset (GridIdx N)) := Finset.mem_univ p
      exact Finset.single_le_sum (fun q _ ↦ mul_self_nonneg (u q)) hp
    have hh2_ne : (meshSize N) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hh)
    calc u p * u p
        = ((meshSize N)⁻¹ ^ 2 * (meshSize N) ^ 2) * (u p * u p) := by
            field_simp [hh2_ne]
      _ = (meshSize N)⁻¹ ^ 2 * ((meshSize N) ^ 2 * (u p * u p)) := by ring
      _ ≤ (meshSize N)⁻¹ ^ 2 * ((meshSize N) ^ 2 * ∑ q : GridIdx N, u q * u q) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)) (sq_nonneg _)
  have hrhs : 0 ≤ (meshSize N)⁻¹ * l2Norm u :=
    mul_nonneg (inv_nonneg.mpr (le_of_lt hh)) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (u p)]

lemma cellInner_def {N : ℕ} [NeZero N] (u v : GridFun N) :
    cellInner u v = (meshSize N) ^ 2 * ∑ p : GridIdx N, u p * v p := by
  unfold cellInner; rfl

lemma gridMean_def {N : ℕ} [NeZero N] (u : GridFun N) :
    gridMean u = cellInner u (fun _ ↦ 1) := by
  unfold gridMean; rfl

lemma mem_meanZeroGrid_iff {N : ℕ} [NeZero N] (u : GridFun N) :
    u ∈ MeanZeroGrid N ↔ gridMean u = 0 := by
  unfold MeanZeroGrid gridMeanLinear
  simp

lemma discreteLaplacian_apply {N : ℕ} (u : GridFun N) (p : GridIdx N) :
    discreteLaplacian u p =
      (meshSize N)⁻¹ *
        ((meshSize N)⁻¹ * (u (p.1 + 1, p.2) - u p) -
          (meshSize N)⁻¹ * (u p - u (p.1 - 1, p.2))) +
      (meshSize N)⁻¹ *
        ((meshSize N)⁻¹ * (u (p.1, p.2 + 1) - u p) -
          (meshSize N)⁻¹ * (u p - u (p.1, p.2 - 1))) := by
  unfold discreteLaplacian edgeDiffX edgeDiffY diffX diffY
  simp only [sub_add_cancel]

lemma edgeInner_grad_def {N : ℕ} [NeZero N] (u v : GridFun N) :
    edgeInner (discreteGrad u) (discreteGrad v) =
      (meshSize N) ^ 2 * ∑ p : GridIdx N,
        ((meshSize N)⁻¹ * (u (p.1 + 1, p.2) - u p)) *
        ((meshSize N)⁻¹ * (v (p.1 + 1, p.2) - v p)) +
      (meshSize N) ^ 2 * ∑ p : GridIdx N,
        ((meshSize N)⁻¹ * (u (p.1, p.2 + 1) - u p)) *
        ((meshSize N)⁻¹ * (v (p.1, p.2 + 1) - v p)) := by
  unfold edgeInner
  rw [edgeInnerX_eq_sum, edgeInnerY_eq_sum]
  rfl

@[simp]
lemma edgeInner_grad_neg_left {N : ℕ} [NeZero N] (u v : GridFun N) :
    edgeInner (discreteGrad (-u)) (discreteGrad v) =
      -edgeInner (discreteGrad u) (discreteGrad v) := by
  rw [← neg_one_smul ℝ u, edgeInner_grad_smul_left]
  ring

@[simp]
lemma edgeInner_grad_neg_right {N : ℕ} [NeZero N] (u v : GridFun N) :
    edgeInner (discreteGrad u) (discreteGrad (-v)) =
      -edgeInner (discreteGrad u) (discreteGrad v) := by
  rw [← neg_one_smul ℝ v, edgeInner_grad_smul_right]
  ring

lemma hMinusOneInner_def {N : ℕ} [NeZero N] (u v : MeanZeroGrid N) :
    hMinusOneInner u v =
      edgeInner (discreteGrad (weightedInvElliptic (unitEdgeCoeff N) u).1)
        (discreteGrad (weightedInvElliptic (unitEdgeCoeff N) v).1) := by
  unfold hMinusOneInner weightedHMinusOneInner edgeScale unitEdgeCoeff
  simp

end Papers.arxiv_2401_16316
