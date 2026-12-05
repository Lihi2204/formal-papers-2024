module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Li, Zhonghua Qiao, Cheng Wang, Nan
   Zheng, "Global-in-time energy stability analysis for the exponential time differencing
   Runge-Kutta scheme for the phase field crystal equation", arXiv:2406.06272,
   https://arxiv.org/abs/2406.06272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Three-Dimensional Periodic Finite-Difference Operators, Inner Products, and Free Energy

Formalizes the spatial finite-difference discretization on $\Omega = (0, L)^3$ with periodic
boundary conditions from Section 2.1 and Section 2.2 of Xiao Li, Zhonghua Qiao, Cheng Wang, and
Nan Zheng, *Global-in-time energy stability analysis for the exponential time differencing
Runge--Kutta scheme for the phase field crystal equation* (`arXiv:2406.06272`).

## Main declarations

* `Papers.arxiv_2406_06272.GridIdx`, `Papers.arxiv_2406_06272.GridFun`,
  `Papers.arxiv_2406_06272.GridFunC`, `Papers.arxiv_2406_06272.VecGridFun`,
  `Papers.arxiv_2406_06272.meshSize`: periodic grid carriers on `(ZMod N)^3`.
* `Papers.arxiv_2406_06272.diffX`, `Papers.arxiv_2406_06272.diffY`,
  `Papers.arxiv_2406_06272.diffZ`, `Papers.arxiv_2406_06272.gradH`,
  `Papers.arxiv_2406_06272.avgX`, `Papers.arxiv_2406_06272.avgY`,
  `Papers.arxiv_2406_06272.avgZ`, `Papers.arxiv_2406_06272.bdiffX`,
  `Papers.arxiv_2406_06272.bdiffY`, `Papers.arxiv_2406_06272.bdiffZ`,
  `Papers.arxiv_2406_06272.divH`, `Papers.arxiv_2406_06272.lapH`,
  `Papers.arxiv_2406_06272.lapH2`, `Papers.arxiv_2406_06272.lapH3`,
  `Papers.arxiv_2406_06272.lapH_eq_neg_periodicLaplacian`: discrete differential operators and
  connection to `Matrix.periodicLaplacian`.
* `Papers.arxiv_2406_06272.innerH`, `Papers.arxiv_2406_06272.norm2H`,
  `Papers.arxiv_2406_06272.meanH`, `Papers.arxiv_2406_06272.IsMeanZero`,
  `Papers.arxiv_2406_06272.edgeInnerX`, `Papers.arxiv_2406_06272.edgeInnerY`,
  `Papers.arxiv_2406_06272.edgeInnerZ`, `Papers.arxiv_2406_06272.vecInnerH`,
  `Papers.arxiv_2406_06272.normInfH`, `Papers.arxiv_2406_06272.gradNorm2H`,
  `Papers.arxiv_2406_06272.normH1H`, `Papers.arxiv_2406_06272.normH2H`,
  `Papers.arxiv_2406_06272.energyH`: discrete inner products, norms, spatial mean, and discrete
  phase field crystal free energy.
* `Papers.arxiv_2406_06272.innerH_divH`, `Papers.arxiv_2406_06272.innerH_lapH`,
  `Papers.arxiv_2406_06272.innerH_lapH2`, `Papers.arxiv_2406_06272.innerH_lapH_lapH2`,
  `Papers.arxiv_2406_06272.innerH_lapH3_lapH2`: summation-by-parts identities (Lemma 2.1).

## Source correspondence

* `draft1.tex` (Section 2.1, Section 2.2):
  * `\label{lemma1}`: `innerH_divH`, `innerH_lapH`, `innerH_lapH2`, `innerH_lapH_lapH2`,
    `innerH_lapH3_lapH2`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2406_06272

/-! ### 1. Periodic 3D Grid Carriers and Mesh Spacing -/

section GridCarriers

/-- Index set of a uniform 3D periodic grid with `N` points per coordinate direction. -/
abbrev GridIdx (N : ℕ) := ZMod N × ZMod N × ZMod N

lemma GridIdx_def (N : ℕ) : GridIdx N = (ZMod N × ZMod N × ZMod N) := rfl

/-- Space $\mathcal{C}_{\mathrm{per}}$ of real-valued periodic 3D grid functions. -/
abbrev GridFun (N : ℕ) := GridIdx N → ℝ

/-- Space of complex-valued periodic 3D grid functions. -/
abbrev GridFunC (N : ℕ) := GridIdx N → ℂ

/-- Space of staggered face-centered 3D periodic vector grid functions `(f^x, f^y, f^z)`. -/
abbrev VecGridFun (N : ℕ) := GridFun N × GridFun N × GridFun N

/-- Uniform spatial mesh size $h = L / N$ on $\Omega = (0, L)^3$. -/
noncomputable def meshSize (L : ℝ) (N : ℕ) : ℝ := L / (N : ℝ)

theorem meshSize_def (L : ℝ) (N : ℕ) : meshSize L N = L / (N : ℝ) := rfl

lemma meshSize_pos {L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L) : 0 < meshSize L N :=
  div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))

lemma meshSize_nonneg {L : ℝ} (N : ℕ) (hL : 0 ≤ L) : 0 ≤ meshSize L N :=
  div_nonneg hL (Nat.cast_nonneg N)

lemma meshSize_ne_zero {L : ℝ} {N : ℕ} [NeZero N] (hL : L ≠ 0) : meshSize L N ≠ 0 :=
  div_ne_zero hL (Nat.cast_ne_zero.mpr (NeZero.ne N))

lemma natCast_mul_meshSize (L : ℝ) (N : ℕ) [NeZero N] : (N : ℝ) * meshSize L N = L := by
  rw [meshSize_def]
  exact mul_div_cancel₀ L (Nat.cast_ne_zero.mpr (NeZero.ne N))

lemma natCast_cube_mul_meshSize_cube (L : ℝ) (N : ℕ) [NeZero N] :
    (N : ℝ) ^ 3 * meshSize L N ^ 3 = L ^ 3 := by
  calc (N : ℝ) ^ 3 * meshSize L N ^ 3 = ((N : ℝ) * meshSize L N) ^ 3 := by ring
    _ = L ^ 3 := by rw [natCast_mul_meshSize]

end GridCarriers

/-! ### 2. Discrete Differential and Averaging Operators -/

section DiscreteOperators

variable {N : ℕ}

/-- Forward discrete difference $D_x f$ in the $x$-direction. -/
noncomputable def diffX (h : ℝ) (f : GridFun N) : GridFun N :=
  fun p ↦ (f (p.1 + 1, p.2.1, p.2.2) - f p) / h

/-- Forward discrete difference $D_y f$ in the $y$-direction. -/
noncomputable def diffY (h : ℝ) (f : GridFun N) : GridFun N :=
  fun p ↦ (f (p.1, p.2.1 + 1, p.2.2) - f p) / h

/-- Forward discrete difference $D_z f$ in the $z$-direction. -/
noncomputable def diffZ (h : ℝ) (f : GridFun N) : GridFun N :=
  fun p ↦ (f (p.1, p.2.1, p.2.2 + 1) - f p) / h

/-- Discrete gradient $\nabla_h \phi = (D_x \phi, D_y \phi, D_z \phi)$. -/
noncomputable def gradH (h : ℝ) (f : GridFun N) : VecGridFun N :=
  (diffX h f, diffY h f, diffZ h f)

lemma diffX_def (h : ℝ) (f : GridFun N) :
    diffX h f = fun p ↦ (f (p.1 + 1, p.2.1, p.2.2) - f p) / h := rfl

lemma diffY_def (h : ℝ) (f : GridFun N) :
    diffY h f = fun p ↦ (f (p.1, p.2.1 + 1, p.2.2) - f p) / h := rfl

lemma diffZ_def (h : ℝ) (f : GridFun N) :
    diffZ h f = fun p ↦ (f (p.1, p.2.1, p.2.2 + 1) - f p) / h := rfl

lemma gradH_def (h : ℝ) (f : GridFun N) : gradH h f = (diffX h f, diffY h f, diffZ h f) := rfl

/-- Staggered cell-center average $a_x f^x$ in the $x$-direction. -/
noncomputable def avgX (f : GridFun N) : GridFun N :=
  fun p ↦ (f p + f (p.1 - 1, p.2.1, p.2.2)) / 2

/-- Staggered cell-center average $a_y f^y$ in the $y$-direction. -/
noncomputable def avgY (f : GridFun N) : GridFun N :=
  fun p ↦ (f p + f (p.1, p.2.1 - 1, p.2.2)) / 2

/-- Staggered cell-center average $a_z f^z$ in the $z$-direction. -/
noncomputable def avgZ (f : GridFun N) : GridFun N :=
  fun p ↦ (f p + f (p.1, p.2.1, p.2.2 - 1)) / 2

/-- Staggered cell-center backward difference $d_x f^x$ in the $x$-direction. -/
noncomputable def bdiffX (h : ℝ) (f : GridFun N) : GridFun N :=
  fun p ↦ (f p - f (p.1 - 1, p.2.1, p.2.2)) / h

/-- Staggered cell-center backward difference $d_y f^y$ in the $y$-direction. -/
noncomputable def bdiffY (h : ℝ) (f : GridFun N) : GridFun N :=
  fun p ↦ (f p - f (p.1, p.2.1 - 1, p.2.2)) / h

/-- Staggered cell-center backward difference $d_z f^z$ in the $z$-direction. -/
noncomputable def bdiffZ (h : ℝ) (f : GridFun N) : GridFun N :=
  fun p ↦ (f p - f (p.1, p.2.1, p.2.2 - 1)) / h

/-- Discrete divergence $\nabla_h \cdot \vec{f} = d_x f^x + d_y f^y + d_z f^z$. -/
noncomputable def divH (h : ℝ) (v : VecGridFun N) : GridFun N :=
  fun p ↦ bdiffX h v.1 p + bdiffY h v.2.1 p + bdiffZ h v.2.2 p

/-- Discrete seven-point periodic Laplacian $\Delta_h \phi = \nabla_h \cdot (\nabla_h \phi)$. -/
noncomputable def lapH (h : ℝ) (f : GridFun N) : GridFun N :=
  divH h (gradH h f)

/-- Iterated biharmonic discrete Laplacian $\Delta_h^2 f = \Delta_h (\Delta_h f)$. -/
noncomputable def lapH2 (h : ℝ) (f : GridFun N) : GridFun N :=
  lapH h (lapH h f)

/-- Iterated triharmonic discrete Laplacian $\Delta_h^3 f = \Delta_h (\Delta_h^2 f)$. -/
noncomputable def lapH3 (h : ℝ) (f : GridFun N) : GridFun N :=
  lapH h (lapH2 h f)

@[simp] lemma diffX_apply (h : ℝ) (f : GridFun N) (p : GridIdx N) :
    diffX h f p = (f (p.1 + 1, p.2.1, p.2.2) - f p) / h := rfl

@[simp] lemma diffY_apply (h : ℝ) (f : GridFun N) (p : GridIdx N) :
    diffY h f p = (f (p.1, p.2.1 + 1, p.2.2) - f p) / h := rfl

@[simp] lemma diffZ_apply (h : ℝ) (f : GridFun N) (p : GridIdx N) :
    diffZ h f p = (f (p.1, p.2.1, p.2.2 + 1) - f p) / h := rfl

@[simp] lemma avgX_apply (f : GridFun N) (p : GridIdx N) :
    avgX f p = (f p + f (p.1 - 1, p.2.1, p.2.2)) / 2 := rfl

@[simp] lemma avgY_apply (f : GridFun N) (p : GridIdx N) :
    avgY f p = (f p + f (p.1, p.2.1 - 1, p.2.2)) / 2 := rfl

@[simp] lemma avgZ_apply (f : GridFun N) (p : GridIdx N) :
    avgZ f p = (f p + f (p.1, p.2.1, p.2.2 - 1)) / 2 := rfl

@[simp] lemma bdiffX_apply (h : ℝ) (f : GridFun N) (p : GridIdx N) :
    bdiffX h f p = (f p - f (p.1 - 1, p.2.1, p.2.2)) / h := rfl

@[simp] lemma bdiffY_apply (h : ℝ) (f : GridFun N) (p : GridIdx N) :
    bdiffY h f p = (f p - f (p.1, p.2.1 - 1, p.2.2)) / h := rfl

@[simp] lemma bdiffZ_apply (h : ℝ) (f : GridFun N) (p : GridIdx N) :
    bdiffZ h f p = (f p - f (p.1, p.2.1, p.2.2 - 1)) / h := rfl

@[simp] lemma divH_apply (h : ℝ) (v : VecGridFun N) (p : GridIdx N) :
    divH h v p = bdiffX h v.1 p + bdiffY h v.2.1 p + bdiffZ h v.2.2 p := rfl

lemma lapH_def (h : ℝ) (f : GridFun N) : lapH h f = divH h (gradH h f) := rfl

lemma lapH2_def (h : ℝ) (f : GridFun N) : lapH2 h f = lapH h (lapH h f) := rfl

lemma lapH3_def (h : ℝ) (f : GridFun N) : lapH3 h f = lapH h (lapH2 h f) := rfl

/-- Seven-point stencil expansion of the discrete periodic Laplacian $\Delta_h f$. -/
theorem lapH_apply (h : ℝ) (f : GridFun N) (p : GridIdx N) :
    lapH h f p =
      (f (p.1 + 1, p.2.1, p.2.2) + f (p.1 - 1, p.2.1, p.2.2) +
        f (p.1, p.2.1 + 1, p.2.2) + f (p.1, p.2.1 - 1, p.2.2) +
        f (p.1, p.2.1, p.2.2 + 1) + f (p.1, p.2.1, p.2.2 - 1) - 6 * f p) / h ^ 2 := by
  simp only [lapH_def, divH_apply, gradH, bdiffX_apply, bdiffY_apply, bdiffZ_apply,
    diffX_apply, diffY_apply, diffZ_apply, sub_add_cancel]
  ring

/-- Exact bridge between `Δ_h f` and the Kronecker sum of `Matrix.periodicLaplacian N`. -/
theorem lapH_eq_neg_periodicLaplacian [NeZero N] (h : ℝ) (f : GridFun N) (i j k : ZMod N) :
    lapH h f (i, j, k) =
      -(((Matrix.periodicLaplacian N *ᵥ fun i' ↦ f (i', j, k)) i +
          (Matrix.periodicLaplacian N *ᵥ fun j' ↦ f (i, j', k)) j +
          (Matrix.periodicLaplacian N *ᵥ fun k' ↦ f (i, j, k')) k) / h ^ 2) := by
  rw [lapH_apply, Matrix.periodicLaplacian_mulVec, Matrix.periodicLaplacian_mulVec,
    Matrix.periodicLaplacian_mulVec]
  ring

lemma diffX_add (h : ℝ) (f g : GridFun N) : diffX h (f + g) = diffX h f + diffX h g := by
  ext p; simp only [diffX_apply, Pi.add_apply]; ring

lemma diffY_add (h : ℝ) (f g : GridFun N) : diffY h (f + g) = diffY h f + diffY h g := by
  ext p; simp only [diffY_apply, Pi.add_apply]; ring

lemma diffZ_add (h : ℝ) (f g : GridFun N) : diffZ h (f + g) = diffZ h f + diffZ h g := by
  ext p; simp only [diffZ_apply, Pi.add_apply]; ring

lemma diffX_sub (h : ℝ) (f g : GridFun N) : diffX h (f - g) = diffX h f - diffX h g := by
  ext p; simp only [diffX_apply, Pi.sub_apply]; ring

lemma diffY_sub (h : ℝ) (f g : GridFun N) : diffY h (f - g) = diffY h f - diffY h g := by
  ext p; simp only [diffY_apply, Pi.sub_apply]; ring

lemma diffZ_sub (h : ℝ) (f g : GridFun N) : diffZ h (f - g) = diffZ h f - diffZ h g := by
  ext p; simp only [diffZ_apply, Pi.sub_apply]; ring

lemma diffX_smul (h c : ℝ) (f : GridFun N) : diffX h (c • f) = c • diffX h f := by
  ext p; simp only [diffX_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma diffY_smul (h c : ℝ) (f : GridFun N) : diffY h (c • f) = c • diffY h f := by
  ext p; simp only [diffY_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma diffZ_smul (h c : ℝ) (f : GridFun N) : diffZ h (c • f) = c • diffZ h f := by
  ext p; simp only [diffZ_apply, Pi.smul_apply, smul_eq_mul]; ring

@[simp] lemma diffX_zero (h : ℝ) : diffX h (0 : GridFun N) = 0 := by ext p; simp
@[simp] lemma diffY_zero (h : ℝ) : diffY h (0 : GridFun N) = 0 := by ext p; simp
@[simp] lemma diffZ_zero (h : ℝ) : diffZ h (0 : GridFun N) = 0 := by ext p; simp

lemma lapH_add (h : ℝ) (f g : GridFun N) : lapH h (f + g) = lapH h f + lapH h g := by
  ext p; simp only [lapH_apply, Pi.add_apply]; ring

lemma lapH_sub (h : ℝ) (f g : GridFun N) : lapH h (f - g) = lapH h f - lapH h g := by
  ext p; simp only [lapH_apply, Pi.sub_apply]; ring

lemma lapH_smul (h c : ℝ) (f : GridFun N) : lapH h (c • f) = c • lapH h f := by
  ext p; simp only [lapH_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma lapH_neg (h : ℝ) (f : GridFun N) : lapH h (-f) = -lapH h f := by
  ext p; simp only [lapH_apply, Pi.neg_apply]; ring

@[simp] lemma lapH_zero (h : ℝ) : lapH h (0 : GridFun N) = 0 := by ext p; simp [lapH_apply]

lemma lapH2_add (h : ℝ) (f g : GridFun N) : lapH2 h (f + g) = lapH2 h f + lapH2 h g := by
  simp only [lapH2_def, lapH_add]

lemma lapH2_sub (h : ℝ) (f g : GridFun N) : lapH2 h (f - g) = lapH2 h f - lapH2 h g := by
  simp only [lapH2_def, lapH_sub]

lemma lapH2_smul (h c : ℝ) (f : GridFun N) : lapH2 h (c • f) = c • lapH2 h f := by
  simp only [lapH2_def, lapH_smul]

/-- Forward $x$-difference commutes with the discrete periodic Laplacian $\Delta_h$. -/
lemma diffX_lapH (h : ℝ) (f : GridFun N) : diffX h (lapH h f) = lapH h (diffX h f) := by
  ext p
  have h1 : p.1 + 1 - 1 = p.1 := add_sub_cancel_right p.1 1
  have h2 : p.1 - 1 + 1 = p.1 := sub_add_cancel p.1 1
  simp only [diffX_apply, lapH_apply, h1, h2]
  ring

/-- Forward $y$-difference commutes with the discrete periodic Laplacian $\Delta_h$. -/
lemma diffY_lapH (h : ℝ) (f : GridFun N) : diffY h (lapH h f) = lapH h (diffY h f) := by
  ext p
  have h1 : p.2.1 + 1 - 1 = p.2.1 := add_sub_cancel_right p.2.1 1
  have h2 : p.2.1 - 1 + 1 = p.2.1 := sub_add_cancel p.2.1 1
  simp only [diffY_apply, lapH_apply, h1, h2]
  ring

/-- Forward $z$-difference commutes with the discrete periodic Laplacian $\Delta_h$. -/
lemma diffZ_lapH (h : ℝ) (f : GridFun N) : diffZ h (lapH h f) = lapH h (diffZ h f) := by
  ext p
  have h1 : p.2.2 + 1 - 1 = p.2.2 := add_sub_cancel_right p.2.2 1
  have h2 : p.2.2 - 1 + 1 = p.2.2 := sub_add_cancel p.2.2 1
  simp only [diffZ_apply, lapH_apply, h1, h2]
  ring

lemma diffX_lapH2 (h : ℝ) (f : GridFun N) : diffX h (lapH2 h f) = lapH2 h (diffX h f) := by
  rw [lapH2_def, diffX_lapH, diffX_lapH, ← lapH2_def]

lemma diffY_lapH2 (h : ℝ) (f : GridFun N) : diffY h (lapH2 h f) = lapH2 h (diffY h f) := by
  rw [lapH2_def, diffY_lapH, diffY_lapH, ← lapH2_def]

lemma diffZ_lapH2 (h : ℝ) (f : GridFun N) : diffZ h (lapH2 h f) = lapH2 h (diffZ h f) := by
  rw [lapH2_def, diffZ_lapH, diffZ_lapH, ← lapH2_def]

end DiscreteOperators

/-! ### 3. Discrete Inner Products, Norms, Spatial Mean, and Free Energy -/

section InnerProductsAndNorms

/-- Discrete $L^2$ inner product $\langle f, g \rangle = h^3 \sum_{i,j,k} f_{i,j,k} g_{i,j,k}$. -/
noncomputable def innerH (h : ℝ) {N : ℕ} [NeZero N] (f g : GridFun N) : ℝ :=
  h ^ 3 * ∑ p : GridIdx N, f p * g p

/-- Discrete $\ell^2$ norm $\|f\|_2 = \langle f, f \rangle^{1/2}$. -/
noncomputable def norm2H (h : ℝ) {N : ℕ} [NeZero N] (f : GridFun N) : ℝ :=
  Real.sqrt (innerH h f f)

/-- Discrete spatial average $\bar{f} = \frac{1}{N^3} \sum_{i,j,k} f_{i,j,k}$. -/
noncomputable def meanH (N : ℕ) [NeZero N] (f : GridFun N) : ℝ :=
  (∑ p : GridIdx N, f p) / ((N : ℝ) ^ 3)

/-- Mean-zero periodic subspace $\mathring{\mathcal{C}}_{\mathrm{per}}$. -/
def IsMeanZero (N : ℕ) [NeZero N] (f : GridFun N) : Prop :=
  meanH N f = 0

/-- Edge inner product $[f^x, g^x]_x = \langle a_x(f^x g^x), 1 \rangle$. -/
noncomputable def edgeInnerX (h : ℝ) {N : ℕ} [NeZero N] (fx gx : GridFun N) : ℝ :=
  innerH h (avgX fun p ↦ fx p * gx p) (fun _ ↦ 1)

/-- Edge inner product $[f^y, g^y]_y = \langle a_y(f^y g^y), 1 \rangle$. -/
noncomputable def edgeInnerY (h : ℝ) {N : ℕ} [NeZero N] (fy gy : GridFun N) : ℝ :=
  innerH h (avgY fun p ↦ fy p * gy p) (fun _ ↦ 1)

/-- Edge inner product $[f^z, g^z]_z = \langle a_z(f^z g^z), 1 \rangle$. -/
noncomputable def edgeInnerZ (h : ℝ) {N : ℕ} [NeZero N] (fz gz : GridFun N) : ℝ :=
  innerH h (avgZ fun p ↦ fz p * gz p) (fun _ ↦ 1)

/-- Discrete vector inner product $\langle \vec{f}, \vec{g} \rangle$. -/
noncomputable def vecInnerH (h : ℝ) {N : ℕ} [NeZero N] (v w : VecGridFun N) : ℝ :=
  edgeInnerX h v.1 w.1 + edgeInnerY h v.2.1 w.2.1 + edgeInnerZ h v.2.2 w.2.2

/-- Discrete maximum norm $\|f\|_\infty = \max_{i,j,k} |f_{i,j,k}|$. -/
noncomputable def normInfH (N : ℕ) [NeZero N] (f : GridFun N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : GridIdx N ↦ |f p|

variable {N : ℕ} [NeZero N]

/-- Discrete gradient $\ell^2$ norm
$\|\nabla_h f\|_2 = \langle \nabla_h f, \nabla_h f \rangle^{1/2}$. -/
noncomputable def gradNorm2H (h : ℝ) (f : GridFun N) : ℝ :=
  Real.sqrt (vecInnerH h (gradH h f) (gradH h f))

/-- Discrete $H_h^1$ norm $\|f\|_{H_h^1} = (\|f\|_2^2 + \|\nabla_h f\|_2^2)^{1/2}$. -/
noncomputable def normH1H (h : ℝ) (f : GridFun N) : ℝ :=
  Real.sqrt (norm2H h f ^ 2 + gradNorm2H h f ^ 2)

/-- Discrete $H_h^2$ norm $\|f\|_{H_h^2} = (\|f\|_{H_h^1}^2 + \|\Delta_h f\|_2^2)^{1/2}$. -/
noncomputable def normH2H (h : ℝ) (f : GridFun N) : ℝ :=
  Real.sqrt (normH1H h f ^ 2 + norm2H h (lapH h f) ^ 2)

/-- Discrete phase field crystal free energy functional $E_h(u)$. -/
noncomputable def energyH (ε h : ℝ) (u : GridFun N) : ℝ :=
  (1 / 4) * innerH h (fun p ↦ u p ^ 4) (fun _ ↦ 1) +
    ((1 - ε) / 2) * norm2H h u ^ 2 - gradNorm2H h u ^ 2 + (1 / 2) * norm2H h (lapH h u) ^ 2

theorem energyH_def (ε h : ℝ) (u : GridFun N) :
    energyH ε h u =
      (1 / 4) * innerH h (fun p ↦ u p ^ 4) (fun _ ↦ 1) +
        ((1 - ε) / 2) * norm2H h u ^ 2 - gradNorm2H h u ^ 2 + (1 / 2) * norm2H h (lapH h u) ^ 2 :=
  rfl

theorem innerH_def (h : ℝ) (f g : GridFun N) :
    innerH h f g = h ^ 3 * ∑ p : GridIdx N, f p * g p := rfl

theorem innerH_comm (h : ℝ) (f g : GridFun N) : innerH h f g = innerH h g f := by
  simp only [innerH_def, mul_comm]

lemma innerH_add_left (h : ℝ) (f₁ f₂ g : GridFun N) :
    innerH h (f₁ + f₂) g = innerH h f₁ g + innerH h f₂ g := by
  simp only [innerH_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

lemma innerH_add_right (h : ℝ) (f g₁ g₂ : GridFun N) :
    innerH h f (g₁ + g₂) = innerH h f g₁ + innerH h f g₂ := by
  rw [innerH_comm h, innerH_add_left, innerH_comm h g₁, innerH_comm h g₂]

lemma innerH_sub_left (h : ℝ) (f₁ f₂ g : GridFun N) :
    innerH h (f₁ - f₂) g = innerH h f₁ g - innerH h f₂ g := by
  simp only [innerH_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

lemma innerH_sub_right (h : ℝ) (f g₁ g₂ : GridFun N) :
    innerH h f (g₁ - g₂) = innerH h f g₁ - innerH h f g₂ := by
  rw [innerH_comm h, innerH_sub_left, innerH_comm h g₁, innerH_comm h g₂]

lemma innerH_smul_left (h c : ℝ) (f g : GridFun N) :
    innerH h (c • f) g = c * innerH h f g := by
  simp only [innerH_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

lemma innerH_smul_right (h c : ℝ) (f g : GridFun N) :
    innerH h f (c • g) = c * innerH h f g := by
  rw [innerH_comm h, innerH_smul_left, innerH_comm h]

lemma innerH_neg_left (h : ℝ) (f g : GridFun N) :
    innerH h (-f) g = -innerH h f g := by
  simp only [innerH_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]

lemma innerH_neg_right (h : ℝ) (f g : GridFun N) :
    innerH h f (-g) = -innerH h f g := by
  rw [innerH_comm h, innerH_neg_left, innerH_comm h]

@[simp] lemma innerH_zero_left (h : ℝ) (g : GridFun N) : innerH h 0 g = 0 := by
  simp [innerH_def]

@[simp] lemma innerH_zero_right (h : ℝ) (f : GridFun N) : innerH h f 0 = 0 := by
  simp [innerH_def]

lemma innerH_self_nonneg {h : ℝ} (hh : 0 ≤ h) (f : GridFun N) : 0 ≤ innerH h f f := by
  rw [innerH_def]
  exact mul_nonneg (pow_nonneg hh 3) (Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (f p))

@[simp] lemma norm2H_sq {h : ℝ} (hh : 0 ≤ h) (f : GridFun N) :
    norm2H h f ^ 2 = innerH h f f :=
  Real.sq_sqrt (innerH_self_nonneg hh f)

lemma norm2H_nonneg (h : ℝ) (f : GridFun N) : 0 ≤ norm2H h f :=
  Real.sqrt_nonneg _

@[simp] lemma norm2H_zero (h : ℝ) : norm2H h (0 : GridFun N) = 0 := by
  simp [norm2H]

/-- Discrete Cauchy–Schwarz inequality $|\langle f, g \rangle| \le \|f\|_2 \|g\|_2$. -/
theorem abs_innerH_le_norm2H_mul_norm2H {h : ℝ} (hh : 0 ≤ h) (f g : GridFun N) :
    |innerH h f g| ≤ norm2H h f * norm2H h g := by
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm2H_nonneg h f) (norm2H_nonneg h g)),
    sq_abs, mul_pow, norm2H_sq hh, norm2H_sq hh, innerH_def, innerH_def, innerH_def]
  have hcs : (∑ p : GridIdx N, f p * g p) ^ 2 ≤
      (∑ p : GridIdx N, f p ^ 2) * (∑ p : GridIdx N, g p ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simp only [sq] at hcs ⊢
  calc (h ^ 3 * ∑ p : GridIdx N, f p * g p) * (h ^ 3 * ∑ p : GridIdx N, f p * g p)
      = (h ^ 3 * h ^ 3) * ((∑ p : GridIdx N, f p * g p) * (∑ p : GridIdx N, f p * g p)) := by ring
    _ ≤ (h ^ 3 * h ^ 3) * ((∑ p : GridIdx N, f p * f p) * (∑ p : GridIdx N, g p * g p)) :=
        mul_le_mul_of_nonneg_left hcs (mul_self_nonneg _)
    _ = (h ^ 3 * ∑ p : GridIdx N, f p * f p) * (h ^ 3 * ∑ p : GridIdx N, g p * g p) := by ring

theorem innerH_le_norm2H_mul_norm2H {h : ℝ} (hh : 0 ≤ h) (f g : GridFun N) :
    innerH h f g ≤ norm2H h f * norm2H h g :=
  (le_abs_self _).trans (abs_innerH_le_norm2H_mul_norm2H hh f g)

lemma norm2H_add_sq {h : ℝ} (hh : 0 ≤ h) (f g : GridFun N) :
    norm2H h (f + g) ^ 2 = norm2H h f ^ 2 + 2 * innerH h f g + norm2H h g ^ 2 := by
  rw [norm2H_sq hh, norm2H_sq hh, norm2H_sq hh, innerH_add_left, innerH_add_right,
    innerH_add_right, innerH_comm h g f]
  ring

lemma norm2H_sub_sq {h : ℝ} (hh : 0 ≤ h) (f g : GridFun N) :
    norm2H h (f - g) ^ 2 = norm2H h f ^ 2 - 2 * innerH h f g + norm2H h g ^ 2 := by
  rw [norm2H_sq hh, norm2H_sq hh, norm2H_sq hh, innerH_sub_left, innerH_sub_right,
    innerH_sub_right, innerH_comm h g f]
  ring

lemma norm2H_add_le {h : ℝ} (hh : 0 ≤ h) (f g : GridFun N) :
    norm2H h (f + g) ≤ norm2H h f + norm2H h g := by
  rw [← sq_le_sq₀ (norm2H_nonneg h _) (add_nonneg (norm2H_nonneg h f) (norm2H_nonneg h g)),
    norm2H_add_sq hh]
  nlinarith [innerH_le_norm2H_mul_norm2H hh f g]

lemma norm2H_sub_le {h : ℝ} (hh : 0 ≤ h) (f g : GridFun N) :
    norm2H h (f - g) ≤ norm2H h f + norm2H h g := by
  have hneg : norm2H h (-g) = norm2H h g := by
    rw [norm2H, norm2H, innerH_neg_left, innerH_neg_right, neg_neg]
  simpa only [sub_eq_add_neg, hneg] using norm2H_add_le hh f (-g)

lemma meanH_eq_innerH_div {L : ℝ} (hL : 0 < L) (f : GridFun N) :
    meanH N f = innerH (meshSize L N) f (fun _ ↦ 1) / L ^ 3 := by
  rw [meanH, innerH_def]
  simp only [mul_one]
  rw [← natCast_cube_mul_meshSize_cube L N]
  have hh : meshSize L N ^ 3 ≠ 0 := pow_ne_zero 3 (meshSize_ne_zero hL.ne')
  have hN : (N : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  field_simp [hh, hN]
  exact (mul_div_mul_right _ _ (meshSize_ne_zero hL.ne')).symm

lemma abs_apply_le_normInfH (f : GridFun N) (p : GridIdx N) : |f p| ≤ normInfH N f :=
  Finset.le_sup' (fun q : GridIdx N ↦ |f q|) (Finset.mem_univ p)

lemma normInfH_nonneg (f : GridFun N) : 0 ≤ normInfH N f :=
  (abs_nonneg (f (0, 0, 0))).trans (abs_apply_le_normInfH f (0, 0, 0))

lemma normInfH_le {f : GridFun N} {C : ℝ} (hf : ∀ p : GridIdx N, |f p| ≤ C) :
    normInfH N f ≤ C :=
  Finset.sup'_le _ _ fun p _ ↦ hf p

private def shiftXEquiv (N : ℕ) : GridIdx N ≃ GridIdx N where
  toFun p := (p.1 - 1, p.2.1, p.2.2)
  invFun p := (p.1 + 1, p.2.1, p.2.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private def shiftYEquiv (N : ℕ) : GridIdx N ≃ GridIdx N where
  toFun p := (p.1, p.2.1 - 1, p.2.2)
  invFun p := (p.1, p.2.1 + 1, p.2.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private def shiftZEquiv (N : ℕ) : GridIdx N ≃ GridIdx N where
  toFun p := (p.1, p.2.1, p.2.2 - 1)
  invFun p := (p.1, p.2.1, p.2.2 + 1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Shift invariance of periodic sums allows simplifying `[f^x, g^x]_x = ⟨f^x, g^x⟩`. -/
theorem edgeInnerX_eq_innerH (h : ℝ) (fx gx : GridFun N) :
    edgeInnerX h fx gx = innerH h fx gx := by
  simp only [edgeInnerX, innerH_def, avgX_apply, mul_one, ← Finset.sum_div, Finset.sum_add_distrib]
  have hshift : ∑ p : GridIdx N, fx (p.1 - 1, p.2.1, p.2.2) * gx (p.1 - 1, p.2.1, p.2.2) =
      ∑ p : GridIdx N, fx p * gx p :=
    Equiv.sum_comp (shiftXEquiv N) fun p ↦ fx p * gx p
  rw [hshift]; ring

/-- Shift invariance of periodic sums allows simplifying `[f^y, g^y]_y = ⟨f^y, g^y⟩`. -/
theorem edgeInnerY_eq_innerH (h : ℝ) (fy gy : GridFun N) :
    edgeInnerY h fy gy = innerH h fy gy := by
  simp only [edgeInnerY, innerH_def, avgY_apply, mul_one, ← Finset.sum_div, Finset.sum_add_distrib]
  have hshift : ∑ p : GridIdx N, fy (p.1, p.2.1 - 1, p.2.2) * gy (p.1, p.2.1 - 1, p.2.2) =
      ∑ p : GridIdx N, fy p * gy p :=
    Equiv.sum_comp (shiftYEquiv N) fun p ↦ fy p * gy p
  rw [hshift]; ring

/-- Shift invariance of periodic sums allows simplifying `[f^z, g^z]_z = ⟨f^z, g^z⟩`. -/
theorem edgeInnerZ_eq_innerH (h : ℝ) (fz gz : GridFun N) :
    edgeInnerZ h fz gz = innerH h fz gz := by
  simp only [edgeInnerZ, innerH_def, avgZ_apply, mul_one, ← Finset.sum_div, Finset.sum_add_distrib]
  have hshift : ∑ p : GridIdx N, fz (p.1, p.2.1, p.2.2 - 1) * gz (p.1, p.2.1, p.2.2 - 1) =
      ∑ p : GridIdx N, fz p * gz p :=
    Equiv.sum_comp (shiftZEquiv N) fun p ↦ fz p * gz p
  rw [hshift]; ring

theorem vecInnerH_eq_sum_innerH (h : ℝ) (v w : VecGridFun N) :
    vecInnerH h v w = innerH h v.1 w.1 + innerH h v.2.1 w.2.1 + innerH h v.2.2 w.2.2 := by
  rw [vecInnerH, edgeInnerX_eq_innerH, edgeInnerY_eq_innerH, edgeInnerZ_eq_innerH]

theorem gradNorm2H_sq {h : ℝ} (hh : 0 ≤ h) (f : GridFun N) :
    gradNorm2H h f ^ 2 =
      norm2H h (diffX h f) ^ 2 + norm2H h (diffY h f) ^ 2 + norm2H h (diffZ h f) ^ 2 := by
  have hnonneg : 0 ≤ vecInnerH h (gradH h f) (gradH h f) := by
    rw [vecInnerH_eq_sum_innerH]
    exact add_nonneg (add_nonneg (innerH_self_nonneg hh _) (innerH_self_nonneg hh _))
      (innerH_self_nonneg hh _)
  rw [gradNorm2H, Real.sq_sqrt hnonneg, vecInnerH_eq_sum_innerH, gradH, norm2H_sq hh,
    norm2H_sq hh, norm2H_sq hh]

lemma gradNorm2H_nonneg (h : ℝ) (f : GridFun N) : 0 ≤ gradNorm2H h f :=
  Real.sqrt_nonneg _

lemma normH1H_sq (h : ℝ) (f : GridFun N) :
    normH1H h f ^ 2 = norm2H h f ^ 2 + gradNorm2H h f ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma normH2H_sq (h : ℝ) (f : GridFun N) :
    normH2H h f ^ 2 = normH1H h f ^ 2 + norm2H h (lapH h f) ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

end InnerProductsAndNorms

/-! ### 4. Discrete Summation-by-Parts Identities (Lemma 2.1) -/

section SummationByParts

variable {N : ℕ} [NeZero N]

lemma innerH_bdiffX (h : ℝ) (ψ fx : GridFun N) :
    innerH h ψ (bdiffX h fx) = -innerH h (diffX h ψ) fx := by
  have hshift : ∑ p : GridIdx N, ψ p * fx (p.1 - 1, p.2.1, p.2.2) =
      ∑ p : GridIdx N, ψ (p.1 + 1, p.2.1, p.2.2) * fx p := by
    have hcomp := (Equiv.sum_comp (shiftXEquiv N).symm
      fun p ↦ ψ p * fx (p.1 - 1, p.2.1, p.2.2)).symm
    dsimp [shiftXEquiv] at hcomp
    simp_rw [add_sub_cancel_right] at hcomp
    exact hcomp
  rw [innerH_def, innerH_def]
  simp_rw [bdiffX_apply, diffX_apply, mul_div_assoc', div_mul_eq_mul_div, mul_sub, sub_mul]
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hshift]
  ring

lemma innerH_bdiffY (h : ℝ) (ψ fy : GridFun N) :
    innerH h ψ (bdiffY h fy) = -innerH h (diffY h ψ) fy := by
  have hshift : ∑ p : GridIdx N, ψ p * fy (p.1, p.2.1 - 1, p.2.2) =
      ∑ p : GridIdx N, ψ (p.1, p.2.1 + 1, p.2.2) * fy p := by
    have hcomp := (Equiv.sum_comp (shiftYEquiv N).symm
      fun p ↦ ψ p * fy (p.1, p.2.1 - 1, p.2.2)).symm
    dsimp [shiftYEquiv] at hcomp
    simp_rw [add_sub_cancel_right] at hcomp
    exact hcomp
  rw [innerH_def, innerH_def]
  simp_rw [bdiffY_apply, diffY_apply, mul_div_assoc', div_mul_eq_mul_div, mul_sub, sub_mul]
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hshift]
  ring

lemma innerH_bdiffZ (h : ℝ) (ψ fz : GridFun N) :
    innerH h ψ (bdiffZ h fz) = -innerH h (diffZ h ψ) fz := by
  have hshift : ∑ p : GridIdx N, ψ p * fz (p.1, p.2.1, p.2.2 - 1) =
      ∑ p : GridIdx N, ψ (p.1, p.2.1, p.2.2 + 1) * fz p := by
    have hcomp := (Equiv.sum_comp (shiftZEquiv N).symm
      fun p ↦ ψ p * fz (p.1, p.2.1, p.2.2 - 1)).symm
    dsimp [shiftZEquiv] at hcomp
    simp_rw [add_sub_cancel_right] at hcomp
    exact hcomp
  rw [innerH_def, innerH_def]
  simp_rw [bdiffZ_apply, diffZ_apply, mul_div_assoc', div_mul_eq_mul_div, mul_sub, sub_mul]
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hshift]
  ring

/-- **Lemma 2.1 (Identity 1)**: $\langle \psi, \nabla_h \cdot \vec{f} \rangle =
-\langle \nabla_h \psi, \vec{f} \rangle$. -/
theorem innerH_divH (h : ℝ) (ψ : GridFun N) (v : VecGridFun N) :
    innerH h ψ (divH h v) = -vecInnerH h (gradH h ψ) v := by
  have h1 : innerH h ψ (divH h v) =
      innerH h ψ (bdiffX h v.1) + innerH h ψ (bdiffY h v.2.1) + innerH h ψ (bdiffZ h v.2.2) := by
    simp only [innerH_def, divH_apply, mul_add, Finset.sum_add_distrib]
  rw [h1, innerH_bdiffX, innerH_bdiffY, innerH_bdiffZ, vecInnerH_eq_sum_innerH, gradH]
  ring

/-- **Lemma 2.1 (Identity 2)**: $\langle \psi, \Delta_h \phi \rangle =
-\langle \nabla_h \psi, \nabla_h \phi \rangle$. -/
theorem innerH_lapH (h : ℝ) (ψ φ : GridFun N) :
    innerH h ψ (lapH h φ) = -vecInnerH h (gradH h ψ) (gradH h φ) :=
  innerH_divH h ψ (gradH h φ)

/-- Self inner product with $\Delta_h$: $\langle \phi, \Delta_h \phi \rangle =
-\|\nabla_h \phi\|_2^2$. -/
theorem innerH_lapH_self {h : ℝ} (hh : 0 ≤ h) (φ : GridFun N) :
    innerH h φ (lapH h φ) = -gradNorm2H h φ ^ 2 := by
  have hnonneg : 0 ≤ vecInnerH h (gradH h φ) (gradH h φ) := by
    rw [vecInnerH_eq_sum_innerH]
    exact add_nonneg (add_nonneg (innerH_self_nonneg hh _) (innerH_self_nonneg hh _))
      (innerH_self_nonneg hh _)
  rw [innerH_lapH, gradNorm2H, Real.sq_sqrt hnonneg]

/-- Symmetry of $\Delta_h$ with respect to $\langle \cdot, \cdot \rangle$. -/
theorem innerH_lapH_symm (h : ℝ) (ψ φ : GridFun N) :
    innerH h ψ (lapH h φ) = innerH h (lapH h ψ) φ := by
  rw [innerH_lapH, innerH_comm h (lapH h ψ), innerH_lapH]
  simp only [vecInnerH_eq_sum_innerH, innerH_comm h]

/-- **Lemma 2.1 (Identity 3)**: $\langle \psi, \Delta_h^2 \phi \rangle =
\langle \Delta_h \psi, \Delta_h \phi \rangle$. -/
theorem innerH_lapH2 (h : ℝ) (ψ φ : GridFun N) :
    innerH h ψ (lapH2 h φ) = innerH h (lapH h ψ) (lapH h φ) := by
  rw [lapH2_def, innerH_lapH_symm]

/-- **Lemma 2.1 (Identity 4)**: $\langle \Delta_h \psi, \Delta_h^2 \phi \rangle =
-\langle \nabla_h \psi, \nabla_h \Delta_h^2 \phi \rangle$. -/
theorem innerH_lapH_lapH2 (h : ℝ) (ψ φ : GridFun N) :
    innerH h (lapH h ψ) (lapH2 h φ) = -vecInnerH h (gradH h ψ) (gradH h (lapH2 h φ)) := by
  rw [← innerH_lapH_symm, innerH_lapH]

/-- **Lemma 2.1 (Identity 5)**: $\langle \Delta_h^3 \psi, \Delta_h^2 \phi \rangle =
-\langle \nabla_h \Delta_h^2 \psi, \nabla_h \Delta_h^2 \phi \rangle$. -/
theorem innerH_lapH3_lapH2 (h : ℝ) (ψ φ : GridFun N) :
    innerH h (lapH3 h ψ) (lapH2 h φ) =
      -vecInnerH h (gradH h (lapH2 h ψ)) (gradH h (lapH2 h φ)) := by
  rw [lapH3_def, ← innerH_lapH_symm, innerH_lapH]

end SummationByParts

end Papers.arxiv_2406_06272
