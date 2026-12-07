module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Mukherjee, Melissa M. Stadt, Lena
   Podina, Mohammad Kohandel, Jun Liu, "Denoising Diffusion Restoration Tackles Forward and
   Inverse Problems for the Laplace Operator", arXiv:2402.08563 (v2),
   https://arxiv.org/abs/2402.08563v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Compact

/-!
# 2D Laplace Operator, Classical Poisson Predicates, and Weak Maximum Principle on $[0, 1]^2$

This module defines the unit square domain $\Omega = [0, 1]^2$, its interior and boundary,
coordinate partial derivatives, the two-dimensional gradient and Laplace operator
$\Delta = \partial_x^2 + \partial_y^2$, a bridge to Mathlib's coordinate-free
`Laplacian.laplacian` on `EuclideanSpace ℝ (Fin 2)`, genuine
$C([0, 1]^2) \cap C^2((0, 1)^2)$ predicates for the homogeneous Dirichlet Poisson problem and its
noisy forward and inverse observation models, and the weak maximum principle on $[0, 1]^2$ with
uniqueness and explicit bounds for $\Delta v = 1$.

## Main declarations

* `Papers.arxiv_2402_08563.unitSquare`, `unitSquareInterior`, `unitSquareBoundary`:
  the spatial domain $\Omega = [0, 1]^2$, its open interior $(0, 1)^2$, and its boundary
  $\partial\Omega$.
* `Papers.arxiv_2402_08563.laplacian2D`: the 2D Laplace operator
  $\Delta u(x, y) = \partial_x^2 u(x, y) + \partial_y^2 u(x, y)$.
* `Papers.arxiv_2402_08563.euclid2Equiv` and
  `Papers.arxiv_2402_08563.laplacian2D_eq_innerProductSpace_laplacian`: identification of
  `laplacian2D` with `Laplacian.laplacian` for $C^2$ functions.
* `Papers.arxiv_2402_08563.IsDirichletZero`, `IsPoissonSolution`,
  `IsForwardNoisyObservation`, `IsInverseNoisyObservation`: genuine
  $C([0, 1]^2) \cap C^2((0, 1)^2)$ PDE predicates.
* `Papers.arxiv_2402_08563.nonpos_of_laplacian2D_pos_of_isDirichletNonpos`,
  `Papers.arxiv_2402_08563.nonpos_of_laplacian2D_nonneg_of_isDirichletNonpos`,
  `Papers.arxiv_2402_08563.eqOn_of_isPoissonSolution`,
  `Papers.arxiv_2402_08563.bounds_of_isPoissonSolution_one`: weak maximum principle on $[0, 1]^2$,
  uniqueness of Dirichlet Poisson solutions, and the sharp enclosure $-1/8 \le v \le 0$ for
  $\Delta v = 1$, $v|_{\partial\Omega} = 0$.

## Source correspondence

* `eq:Poisson2D` (`colt2024-sample.tex:97`): `IsPoissonSolution`
* `eq:Blindforward` (`colt2024-sample.tex:106`): `IsForwardNoisyObservation`
* `eq:Blindinverse` (`colt2024-sample.tex:115`): `IsInverseNoisyObservation`

## Formalization notes

None in this module. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_08563

open Filter Set Topology

/-! ### 1. Domain $\Omega = [0, 1]^2$, interior $(0, 1)^2$, and boundary $\partial\Omega$ -/

/-- The spatial domain $\Omega = [0, 1]^2 \subset \mathbb{R}^2$. -/
def unitSquare : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

theorem unitSquare_def : unitSquare = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by rfl

@[simp]
theorem mem_unitSquare_iff {p : ℝ × ℝ} :
    p ∈ unitSquare ↔ (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1) := by
  rw [unitSquare, mem_prod, mem_Icc, mem_Icc]

theorem isCompact_unitSquare : IsCompact unitSquare :=
  isCompact_Icc.prod isCompact_Icc

theorem nonempty_unitSquare : unitSquare.Nonempty :=
  ⟨(0, 0), by simp⟩

/-- The open interior $(0, 1)^2$ of the unit square $\Omega = [0, 1]^2$. -/
def unitSquareInterior : Set (ℝ × ℝ) :=
  Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

theorem unitSquareInterior_def : unitSquareInterior = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by rfl

@[simp]
theorem mem_unitSquareInterior_iff {p : ℝ × ℝ} :
    p ∈ unitSquareInterior ↔ (0 < p.1 ∧ p.1 < 1) ∧ (0 < p.2 ∧ p.2 < 1) := by
  rw [unitSquareInterior, mem_prod, mem_Ioo, mem_Ioo]

theorem unitSquareInterior_subset_unitSquare : unitSquareInterior ⊆ unitSquare := by
  intro p hp
  rw [mem_unitSquareInterior_iff] at hp
  rw [mem_unitSquare_iff]
  exact ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩

theorem isOpen_unitSquareInterior : IsOpen unitSquareInterior :=
  isOpen_Ioo.prod isOpen_Ioo

/-- The boundary $\partial\Omega$ of the unit square $\Omega = [0, 1]^2$, consisting of points in
$[0, 1]^2$ where $x \in \{0, 1\}$ or $y \in \{0, 1\}$. -/
def unitSquareBoundary : Set (ℝ × ℝ) :=
  {p ∈ unitSquare | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1}

theorem unitSquareBoundary_def :
    unitSquareBoundary = {p ∈ unitSquare | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1} := by rfl

@[simp]
theorem mem_unitSquareBoundary_iff {p : ℝ × ℝ} :
    p ∈ unitSquareBoundary ↔
      p ∈ unitSquare ∧ (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) :=
  Iff.rfl

theorem unitSquareBoundary_subset_unitSquare : unitSquareBoundary ⊆ unitSquare :=
  fun _ hp ↦ hp.1

theorem mem_unitSquareInterior_or_mem_unitSquareBoundary {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    p ∈ unitSquareInterior ∨ p ∈ unitSquareBoundary := by
  by_cases hbd : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1
  · exact Or.inr ⟨hp, hbd⟩
  · left
    rw [mem_unitSquare_iff] at hp
    rw [mem_unitSquareInterior_iff]
    push Not at hbd
    exact ⟨⟨lt_of_le_of_ne hp.1.1 (Ne.symm hbd.1), lt_of_le_of_ne hp.1.2 hbd.2.1⟩,
      ⟨lt_of_le_of_ne hp.2.1 (Ne.symm hbd.2.2.1), lt_of_le_of_ne hp.2.2 hbd.2.2.2⟩⟩

/-- The explicit four-edge definition of $\partial\Omega$ coincides with the topological frontier
`frontier unitSquare` in $\mathbb{R}^2$. -/
theorem unitSquareBoundary_eq_frontier : unitSquareBoundary = frontier unitSquare := by
  have hIcc_closure : closure (Icc (0 : ℝ) 1) = Icc (0 : ℝ) 1 := isClosed_Icc.closure_eq
  have hIcc_frontier : frontier (Icc (0 : ℝ) 1) = ({0, 1} : Set ℝ) :=
    frontier_Icc (by norm_num : (0 : ℝ) ≤ 1)
  ext ⟨x, y⟩
  rw [unitSquare, frontier_prod_eq, hIcc_closure, hIcc_frontier]
  simp only [mem_unitSquareBoundary_iff, mem_unitSquare_iff, mem_union, mem_prod,
    mem_insert_iff, mem_singleton_iff, mem_Icc]
  grind

/-- The four corners $(0, 0), (1, 0), (0, 1), (1, 1)$ lie on $\partial\Omega$. -/
theorem zero_zero_mem_unitSquareBoundary : ((0 : ℝ), (0 : ℝ)) ∈ unitSquareBoundary := by
  simp

theorem one_zero_mem_unitSquareBoundary : ((1 : ℝ), (0 : ℝ)) ∈ unitSquareBoundary := by
  simp

theorem zero_one_mem_unitSquareBoundary : ((0 : ℝ), (1 : ℝ)) ∈ unitSquareBoundary := by
  simp

theorem one_one_mem_unitSquareBoundary : ((1 : ℝ), (1 : ℝ)) ∈ unitSquareBoundary := by
  simp

/-- The center point $(1/2, 1/2)$ lies in the interior $(0, 1)^2 \subset \Omega$ and not on
$\partial\Omega$. -/
theorem center_mem_unitSquareInterior : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquareInterior := by
  simp
  norm_num

theorem center_mem_unitSquare : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare := by
  simp
  norm_num

theorem center_notMem_unitSquareBoundary :
    ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∉ unitSquareBoundary := by
  simp

/-! ### 2. Partial derivatives, gradient, and the 2D Laplace operator -/

/-- First partial derivative $\partial_x u(x, y)$ with respect to the first coordinate. -/
noncomputable def partialX (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ u (x, p.2)) p.1

theorem partialX_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX u p = deriv (fun x ↦ u (x, p.2)) p.1 := by rfl

/-- First partial derivative $\partial_y u(x, y)$ with respect to the second coordinate. -/
noncomputable def partialY (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ u (p.1, y)) p.2

theorem partialY_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY u p = deriv (fun y ↦ u (p.1, y)) p.2 := by rfl

/-- Second partial derivative $\partial_x^2 u(x, y)$ with respect to the first coordinate. -/
noncomputable def partialXX (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) p.1

theorem partialXX_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXX u p = deriv (fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) p.1 := by rfl

/-- Second partial derivative $\partial_y^2 u(x, y)$ with respect to the second coordinate. -/
noncomputable def partialYY (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) p.2

theorem partialYY_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialYY u p = deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) p.2 := by rfl

/-- The two-dimensional gradient vector
$\nabla u(x, y) = (\partial_x u(x, y), \partial_y u(x, y))$. -/
noncomputable def grad2D (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (partialX u p, partialY u p)

theorem grad2D_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    grad2D u p = (partialX u p, partialY u p) := by rfl

/-- Squared Euclidean norm $\|\nabla u(x, y)\|^2 = (\partial_x u(x, y))^2 + (\partial_y u(x, y))^2$
of the 2D gradient. -/
noncomputable def gradNormSq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (partialX u p) ^ 2 + (partialY u p) ^ 2

theorem gradNormSq_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    gradNormSq u p = (partialX u p) ^ 2 + (partialY u p) ^ 2 := by rfl

theorem gradNormSq_nonneg (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ gradNormSq u p := by
  rw [gradNormSq_def]
  positivity

/-- Euclidean norm $\|\nabla u(x, y)\| = \sqrt{(\partial_x u(x, y))^2 + (\partial_y u(x, y))^2}$
of the 2D gradient. -/
noncomputable def gradNorm (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (gradNormSq u p)

theorem gradNorm_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    gradNorm u p = Real.sqrt (gradNormSq u p) := by rfl

theorem gradNorm_nonneg (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ gradNorm u p :=
  Real.sqrt_nonneg _

/-- The two-dimensional Laplace operator
$\Delta u(x, y) = \partial_x^2 u(x, y) + \partial_y^2 u(x, y)$. -/
noncomputable def laplacian2D (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialXX u p + partialYY u p

theorem laplacian2D_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    laplacian2D u p = partialXX u p + partialYY u p := by rfl

@[simp]
theorem partialX_const (c : ℝ) (p : ℝ × ℝ) : partialX (fun _ ↦ c) p = 0 := by
  simp [partialX_def]

@[simp]
theorem partialY_const (c : ℝ) (p : ℝ × ℝ) : partialY (fun _ ↦ c) p = 0 := by
  simp [partialY_def]

@[simp]
theorem partialXX_const (c : ℝ) (p : ℝ × ℝ) : partialXX (fun _ ↦ c) p = 0 := by
  simp [partialXX_def]

@[simp]
theorem partialYY_const (c : ℝ) (p : ℝ × ℝ) : partialYY (fun _ ↦ c) p = 0 := by
  simp [partialYY_def]

@[simp]
theorem laplacian2D_const (c : ℝ) (p : ℝ × ℝ) : laplacian2D (fun _ ↦ c) p = 0 := by
  simp [laplacian2D_def]

@[simp]
theorem partialX_const_mul (c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ c * u q) p = c * partialX u p := by
  simp [partialX_def, deriv_const_mul_field]

@[simp]
theorem partialY_const_mul (c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY (fun q ↦ c * u q) p = c * partialY u p := by
  simp [partialY_def, deriv_const_mul_field]

@[simp]
theorem partialXX_const_mul (c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXX (fun q ↦ c * u q) p = c * partialXX u p := by
  simp [partialXX_def, deriv_const_mul_field]

@[simp]
theorem partialYY_const_mul (c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialYY (fun q ↦ c * u q) p = c * partialYY u p := by
  simp [partialYY_def, deriv_const_mul_field]

/-- The 2D Laplacian commutes with scalar multiplication: $\Delta(c u) = c \Delta u$. -/
@[simp]
theorem laplacian2D_const_mul (c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    laplacian2D (fun q ↦ c * u q) p = c * laplacian2D u p := by
  simp [laplacian2D_def, mul_add]

@[simp]
theorem partialX_neg (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ -u q) p = -partialX u p := by
  simpa using partialX_const_mul (-1) u p

@[simp]
theorem partialY_neg (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY (fun q ↦ -u q) p = -partialY u p := by
  simpa using partialY_const_mul (-1) u p

@[simp]
theorem partialXX_neg (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXX (fun q ↦ -u q) p = -partialXX u p := by
  simpa using partialXX_const_mul (-1) u p

@[simp]
theorem partialYY_neg (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialYY (fun q ↦ -u q) p = -partialYY u p := by
  simpa using partialYY_const_mul (-1) u p

@[simp]
theorem laplacian2D_neg (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    laplacian2D (fun q ↦ -u q) p = -laplacian2D u p := by
  simpa using laplacian2D_const_mul (-1) u p

private theorem contDiffAt_slice_fst {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p) :
    ContDiffAt ℝ 2 (fun x ↦ u (x, p.2)) p.1 :=
  hu.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

private theorem contDiffAt_slice_snd {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p) :
    ContDiffAt ℝ 2 (fun y ↦ u (p.1, y)) p.2 :=
  hu.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)

private theorem differentiableAt_deriv_of_contDiffAt {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) : DifferentiableAt ℝ (deriv f) t :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp t
    ((hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))

private theorem deriv2_add_of_contDiffAt {f g : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) (hg : ContDiffAt ℝ 2 g t) :
    deriv (deriv (fun s ↦ f s + g s)) t = deriv (deriv f) t + deriv (deriv g) t := by
  have hfev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s :=
    (hf.eventually (by decide)).mono fun s hs ↦ hs.differentiableAt (by decide)
  have hgev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ g s :=
    (hg.eventually (by decide)).mono fun s hs ↦ hs.differentiableAt (by decide)
  have heq : deriv (fun s ↦ f s + g s) =ᶠ[𝓝 t] fun s ↦ deriv f s + deriv g s := by
    filter_upwards [hfev, hgev] with s hfs hgs
    exact deriv_fun_add hfs hgs
  rw [heq.deriv_eq]
  have hf1 : DifferentiableAt ℝ (deriv f) t := differentiableAt_deriv_of_contDiffAt hf
  have hg1 : DifferentiableAt ℝ (deriv g) t := differentiableAt_deriv_of_contDiffAt hg
  exact deriv_fun_add hf1 hg1

theorem partialX_add {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ (fun x ↦ u (x, p.2)) p.1)
    (hv : DifferentiableAt ℝ (fun x ↦ v (x, p.2)) p.1) :
    partialX (fun q ↦ u q + v q) p = partialX u p + partialX v p := by
  simpa [partialX_def] using deriv_fun_add hu hv

theorem partialY_add {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u (p.1, y)) p.2)
    (hv : DifferentiableAt ℝ (fun y ↦ v (p.1, y)) p.2) :
    partialY (fun q ↦ u q + v q) p = partialY u p + partialY v p := by
  simpa [partialY_def] using deriv_fun_add hu hv

theorem partialXX_add {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    partialXX (fun q ↦ u q + v q) p = partialXX u p + partialXX v p := by
  simpa [partialXX_def] using
    deriv2_add_of_contDiffAt (contDiffAt_slice_fst hu) (contDiffAt_slice_fst hv)

theorem partialYY_add {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    partialYY (fun q ↦ u q + v q) p = partialYY u p + partialYY v p := by
  simpa [partialYY_def] using
    deriv2_add_of_contDiffAt (contDiffAt_slice_snd hu) (contDiffAt_slice_snd hv)

/-- Additivity of the 2D Laplacian for $C^2$ functions: $\Delta(u + v) = \Delta u + \Delta v$. -/
theorem laplacian2D_add {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    laplacian2D (fun q ↦ u q + v q) p = laplacian2D u p + laplacian2D v p := by
  rw [laplacian2D_def, partialXX_add hu hv, partialYY_add hu hv, laplacian2D_def, laplacian2D_def]
  ring

/-- First partial derivative in $x$ of a separable product $u(x, y) = X(x) Y(y)$. -/
theorem partialX_mul_separable (X Y : ℝ → ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ X q.1 * Y q.2) p = deriv X p.1 * Y p.2 := by
  simp [partialX_def]

/-- First partial derivative in $y$ of a separable product $u(x, y) = X(x) Y(y)$. -/
theorem partialY_mul_separable (X Y : ℝ → ℝ) (p : ℝ × ℝ) :
    partialY (fun q ↦ X q.1 * Y q.2) p = X p.1 * deriv Y p.2 := by
  simp [partialY_def, deriv_const_mul_field]

/-- Second partial derivative in $x$ of a separable product $u(x, y) = X(x) Y(y)$. -/
theorem partialXX_mul_separable (X Y : ℝ → ℝ) (p : ℝ × ℝ) :
    partialXX (fun q ↦ X q.1 * Y q.2) p = deriv (deriv X) p.1 * Y p.2 := by
  simp [partialXX_def]

/-- Second partial derivative in $y$ of a separable product $u(x, y) = X(x) Y(y)$. -/
theorem partialYY_mul_separable (X Y : ℝ → ℝ) (p : ℝ × ℝ) :
    partialYY (fun q ↦ X q.1 * Y q.2) p = X p.1 * deriv (deriv Y) p.2 := by
  simp [partialYY_def, deriv_const_mul_field]

/-- Separation of variables for the 2D Laplace operator: for $u(x, y) = X(x) Y(y)$,
$\Delta u(x, y) = X''(x) Y(y) + X(x) Y''(y)$. -/
theorem laplacian2D_mul_separable (X Y : ℝ → ℝ) (p : ℝ × ℝ) :
    laplacian2D (fun q ↦ X q.1 * Y q.2) p =
      deriv (deriv X) p.1 * Y p.2 + X p.1 * deriv (deriv Y) p.2 := by
  rw [laplacian2D_def, partialXX_mul_separable, partialYY_mul_separable]

/-- Separation-of-variables eigenvalue principle: if $X''(x) = \mu_1 X(x)$ and
$Y''(y) = \mu_2 Y(y)$, then $u(x, y) = X(x) Y(y)$ satisfies
$\Delta u(x, y) = (\mu_1 + \mu_2) u(x, y)$. -/
theorem laplacian2D_separable_eigenfunction {X Y : ℝ → ℝ} {μ₁ μ₂ : ℝ} {p : ℝ × ℝ}
    (hX : deriv (deriv X) p.1 = μ₁ * X p.1)
    (hY : deriv (deriv Y) p.2 = μ₂ * Y p.2) :
    laplacian2D (fun q ↦ X q.1 * Y q.2) p = (μ₁ + μ₂) * (X p.1 * Y p.2) := by
  rw [laplacian2D_mul_separable, hX, hY]
  ring

/-! ### 3. Canonical Mathlib bridge (`Laplacian.laplacian`) -/

/-- Canonical continuous linear equivalence identifying `EuclideanSpace ℝ (Fin 2)` with
`ℝ × ℝ` via `x ↦ (x 0, x 1)`. -/
noncomputable def euclid2Equiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

theorem euclid2Equiv_def :
    euclid2Equiv =
      (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) := by
  rfl

@[simp]
theorem euclid2Equiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclid2Equiv x = (x 0, x 1) := by rfl

private theorem iteratedFDeriv_two_diag_eq_deriv2_line
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {x v : EuclideanSpace ℝ (Fin 2)}
    (hg : ContDiffAt ℝ 2 g x) :
    iteratedFDeriv ℝ 2 g x ![v, v] = deriv (deriv (fun t : ℝ ↦ g (x + t • v))) 0 := by
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hline : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hline_at0 : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa using (hline.continuousAt (x := (0 : ℝ))).tendsto
  have hgev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by decide)
  have hderiv_ev :
      deriv (fun t : ℝ ↦ g (x + t • v)) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ fderiv ℝ g (x + t • v) v := by
    filter_upwards [hline_at0.eventually hgev] with t ht
    have hfl : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact (ht.hasFDerivAt.comp_hasDerivAt t hfl).deriv
  rw [hderiv_ev.deriv_eq]
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hfl0 : HasDerivAt (fun s : ℝ ↦ x + s • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (x + t • v))
      (fderiv ℝ (fderiv ℝ g) x v) (0 : ℝ) := by
    have hfd0 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) (x + (0 : ℝ) • v) := by
      simpa using hfd.hasFDerivAt
    exact hfd0.comp_hasDerivAt (0 : ℝ) hfl0
  have happ : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (x + t • v) v)
      (fderiv ℝ (fderiv ℝ g) x v v) (0 : ℝ) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
  exact happ.deriv.symm

private theorem deriv2_shift {f : ℝ → ℝ} {a : ℝ} (hf : ContDiffAt ℝ 2 f a) :
    deriv (deriv (fun t : ℝ ↦ f (a + t))) 0 = deriv (deriv f) a := by
  have hcont : Continuous (fun t : ℝ ↦ a + t) := continuous_const.add continuous_id
  have hshift : Tendsto (fun t : ℝ ↦ a + t) (𝓝 (0 : ℝ)) (𝓝 a) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have hfev : ∀ᶠ s in 𝓝 a, DifferentiableAt ℝ f s :=
    (hf.eventually (by decide)).mono fun s hs ↦ hs.differentiableAt (by decide)
  have h1 : deriv (fun t : ℝ ↦ f (a + t)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ deriv f (a + t) := by
    filter_upwards [hshift.eventually hfev] with t ht
    have hadd : HasDerivAt (fun s : ℝ ↦ a + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add a
    simpa [Function.comp_def] using (ht.hasDerivAt.comp t hadd).deriv
  rw [h1.deriv_eq]
  have hf' : DifferentiableAt ℝ (deriv f) a := differentiableAt_deriv_of_contDiffAt hf
  have hf'0 : HasDerivAt (deriv f) (deriv (deriv f) a) (a + 0) := by
    simpa using hf'.hasDerivAt
  have hadd0 : HasDerivAt (fun s : ℝ ↦ a + s) 1 (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add a
  simpa [Function.comp_def] using (hf'0.comp (0 : ℝ) hadd0).deriv

/-- For any $C^2$ function $u : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, Mathlib's
coordinate-free `Laplacian.laplacian` on `EuclideanSpace ℝ (Fin 2)` agrees with
`laplacian2D u` via `euclid2Equiv`. -/
theorem laplacian2D_eq_innerProductSpace_laplacian {u : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u (euclid2Equiv x)) :
    Laplacian.laplacian (u ∘ euclid2Equiv) x = laplacian2D u (euclid2Equiv x) := by
  have hcomp : ContDiffAt ℝ 2 (u ∘ euclid2Equiv) x :=
    hu.comp x euclid2Equiv.contDiff.contDiffAt
  have hlap := congrFun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (f := u ∘ euclid2Equiv) (EuclideanSpace.basisFun (Fin 2) ℝ)) x
  rw [hlap, Fin.sum_univ_two]
  rw [iteratedFDeriv_two_diag_eq_deriv2_line hcomp,
    iteratedFDeriv_two_diag_eq_deriv2_line hcomp]
  have h0 : (fun t : ℝ ↦ (u ∘ euclid2Equiv) (x + t • EuclideanSpace.basisFun (Fin 2) ℝ 0)) =
      fun t : ℝ ↦ u (x 0 + t, x 1) := by
    ext t
    simp [Function.comp_apply, EuclideanSpace.basisFun_apply]
  have h1 : (fun t : ℝ ↦ (u ∘ euclid2Equiv) (x + t • EuclideanSpace.basisFun (Fin 2) ℝ 1)) =
      fun t : ℝ ↦ u (x 0, x 1 + t) := by
    ext t
    simp [Function.comp_apply, EuclideanSpace.basisFun_apply]
  have hux : ContDiffAt ℝ 2 (fun s ↦ u (s, x 1)) (x 0) := by
    simpa [euclid2Equiv_apply] using contDiffAt_slice_fst hu
  have huy : ContDiffAt ℝ 2 (fun s ↦ u (x 0, s)) (x 1) := by
    simpa [euclid2Equiv_apply] using contDiffAt_slice_snd hu
  rw [h0, h1, deriv2_shift hux, deriv2_shift huy]
  rw [laplacian2D_def, partialXX_def, partialYY_def, euclid2Equiv_apply]

/-! ### 4. Genuine $C^2$ PDE predicates and noisy observation models -/

/-- Homogeneous Dirichlet boundary condition $u = 0$ on $\partial\Omega$. -/
def IsDirichletZero (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ unitSquareBoundary, u p = 0

theorem isDirichletZero_iff {u : ℝ × ℝ → ℝ} :
    IsDirichletZero u ↔ ∀ p ∈ unitSquareBoundary, u p = 0 := Iff.rfl

theorem IsDirichletZero.add {u v : ℝ × ℝ → ℝ} (hu : IsDirichletZero u) (hv : IsDirichletZero v) :
    IsDirichletZero (fun p ↦ u p + v p) := by
  intro p hp
  simp [hu p hp, hv p hp]

theorem IsDirichletZero.sub {u v : ℝ × ℝ → ℝ} (hu : IsDirichletZero u) (hv : IsDirichletZero v) :
    IsDirichletZero (fun p ↦ u p - v p) := by
  intro p hp
  simp [hu p hp, hv p hp]

theorem IsDirichletZero.const_mul {u : ℝ × ℝ → ℝ} (c : ℝ) (hu : IsDirichletZero u) :
    IsDirichletZero (fun p ↦ c * u p) := by
  intro p hp
  simp [hu p hp]

theorem IsDirichletZero.neg {u : ℝ × ℝ → ℝ} (hu : IsDirichletZero u) :
    IsDirichletZero (fun p ↦ -u p) := by
  intro p hp
  simp [hu p hp]

/-- A pair $(u, f)$ solves the 2D Dirichlet Poisson problem $\Delta u = f$ on $\Omega = [0, 1]^2$
subject to $u \in C(\Omega) \cap C^2((0, 1)^2)$ and $u = 0$ on $\partial\Omega$. -/
def IsPoissonSolution (u f : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn u unitSquare ∧ ContDiffOn ℝ 2 u unitSquareInterior ∧ IsDirichletZero u ∧
    ∀ p ∈ unitSquareInterior, laplacian2D u p = f p

theorem isPoissonSolution_iff {u f : ℝ × ℝ → ℝ} :
    IsPoissonSolution u f ↔
      ContinuousOn u unitSquare ∧ ContDiffOn ℝ 2 u unitSquareInterior ∧ IsDirichletZero u ∧
        ∀ p ∈ unitSquareInterior, laplacian2D u p = f p := Iff.rfl

/-- Constructor for `IsPoissonSolution` from global $C^2$ regularity on the closed unit square
$[0, 1]^2$. -/
theorem isPoissonSolution_of_contDiffOn {u f : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u unitSquare) (hbd : IsDirichletZero u)
    (hlap : ∀ p ∈ unitSquareInterior, laplacian2D u p = f p) :
    IsPoissonSolution u f :=
  ⟨hu.continuousOn, hu.mono unitSquareInterior_subset_unitSquare, hbd, hlap⟩

/-- The noisy forward problem observation model $f = \Delta u_0 + z_f$ on $(0, 1)^2$ with
$u_0 \in C(\Omega) \cap C^2((0, 1)^2)$, $u_0 = 0$ on $\partial\Omega$, and $f \in C(\Omega)$. -/
def IsForwardNoisyObservation (u₀ z_f f : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn u₀ unitSquare ∧ ContDiffOn ℝ 2 u₀ unitSquareInterior ∧ IsDirichletZero u₀ ∧
    ContinuousOn f unitSquare ∧ ∀ p ∈ unitSquareInterior, f p = laplacian2D u₀ p + z_f p

theorem isForwardNoisyObservation_iff {u₀ z_f f : ℝ × ℝ → ℝ} :
    IsForwardNoisyObservation u₀ z_f f ↔
      ContinuousOn u₀ unitSquare ∧ ContDiffOn ℝ 2 u₀ unitSquareInterior ∧ IsDirichletZero u₀ ∧
        ContinuousOn f unitSquare ∧ ∀ p ∈ unitSquareInterior, f p = laplacian2D u₀ p + z_f p :=
  Iff.rfl

/-- The noisy inverse problem observation model $f_0 = \Delta u_0$ and $u = u_0 + z_u$ on
$\Omega = [0, 1]^2$ where both $u_0$ and the noise bridge $z_u$ satisfy $u_0 = z_u = 0$ on
$\partial\Omega$. -/
def IsInverseNoisyObservation (u₀ f₀ z_u u : ℝ × ℝ → ℝ) : Prop :=
  IsPoissonSolution u₀ f₀ ∧ IsDirichletZero z_u ∧ ∀ p ∈ unitSquare, u p = u₀ p + z_u p

theorem isInverseNoisyObservation_iff {u₀ f₀ z_u u : ℝ × ℝ → ℝ} :
    IsInverseNoisyObservation u₀ f₀ z_u u ↔
      IsPoissonSolution u₀ f₀ ∧ IsDirichletZero z_u ∧
        ∀ p ∈ unitSquare, u p = u₀ p + z_u p := Iff.rfl

/-- In the noisy inverse problem $u = u_0 + z_u$, because both $u_0$ and the noise $z_u$ vanish
on $\partial\Omega$, the observed signal $u$ also vanishes on $\partial\Omega$. -/
theorem IsInverseNoisyObservation.isDirichletZero_obs {u₀ f₀ z_u u : ℝ × ℝ → ℝ}
    (h : IsInverseNoisyObservation u₀ f₀ z_u u) : IsDirichletZero u := by
  intro p hp
  rw [h.2.2 p hp.1, h.1.2.2.1 p hp, h.2.1 p hp, add_zero]

/-! ### 5. Weak Maximum Principle on $[0, 1]^2$ -/

/-- Second-derivative test at an interior local maximum of a $C^2$ function of one variable. -/
theorem deriv2_nonpos_of_isLocalMax {f : ℝ → ℝ} {x₀ : ℝ}
    (hmax : IsLocalMax f x₀) (hf : ContDiffAt ℝ 2 f x₀) :
    deriv (deriv f) x₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hf'_zero : deriv f x₀ = 0 := hmax.deriv_eq_zero
  have hf'_diff : HasDerivAt (deriv f) (deriv (deriv f) x₀) x₀ :=
    (differentiableAt_deriv_of_contDiffAt hf).hasDerivAt
  have hslope := hf'_diff.tendsto_slope_zero_right
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (deriv f (x₀ + t) - deriv f x₀) :=
    hslope.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
  rcases hpos_ev with ⟨δ₁, hδ₁_pos, hδ₁⟩
  have hdiff_ev : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x :=
    (hf.eventually (by decide)).mono fun x hx ↦ hx.differentiableAt (by decide)
  have hboth : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x ∧ f x ≤ f x₀ :=
    hdiff_ev.and hmax
  rw [Metric.eventually_nhds_iff] at hboth
  rcases hboth with ⟨δ₂, hδ₂_pos, hδ₂⟩
  set δ : ℝ := min δ₁ δ₂ / 2 with hδ_def
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < δ₁ := by
    have : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
    linarith [lt_min hδ₁_pos hδ₂_pos, hδ_def]
  have hδ_lt2 : δ < δ₂ := by
    have : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
    linarith [lt_min hδ₁_pos hδ₂_pos, hδ_def]
  have hcont : ContinuousOn f (Icc x₀ (x₀ + δ)) := by
    intro x hx
    have hdist : dist x x₀ < δ₂ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
    exact (hδ₂ hdist).1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Ioo x₀ (x₀ + δ)) := by
    intro x hx
    have hdist : dist x x₀ < δ₂ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
    exact (hδ₂ hdist).1.differentiableWithinAt
  rcases exists_deriv_eq_slope f (by linarith : x₀ < x₀ + δ) hcont hdiff with ⟨c, hc, hce⟩
  have hfc_pos : 0 < deriv f c := by
    have ht_pos : 0 < c - x₀ := by linarith [hc.1]
    have ht_dist : dist (c - x₀) 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      linarith [hc.2]
    have hinv := hδ₁ ht_dist ht_pos
    rw [smul_eq_mul, add_sub_cancel, hf'_zero, sub_zero] at hinv
    have hmul := mul_pos ht_pos hinv
    rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
  have hfx1_le : f (x₀ + δ) ≤ f x₀ := by
    have hdist : dist (x₀ + δ) x₀ < δ₂ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact hδ_lt2
    exact (hδ₂ hdist).2
  have hslope_nonpos : (f (x₀ + δ) - f x₀) / (x₀ + δ - x₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- Strict weak maximum principle on $[0, 1]^2$: if $h \in C([0, 1]^2) \cap C^2((0, 1)^2)$
satisfies $h \le 0$ on $\partial\Omega$ and $\Delta h > 0$ on $(0, 1)^2$, then $h \le 0$ throughout
$[0, 1]^2$. -/
theorem nonpos_of_laplacian2D_pos_of_isDirichletNonpos {h : ℝ × ℝ → ℝ}
    (hh_cont : ContinuousOn h unitSquare)
    (hh_int : ContDiffOn ℝ 2 h unitSquareInterior)
    (hbd : ∀ p ∈ unitSquareBoundary, h p ≤ 0)
    (hlap : ∀ p ∈ unitSquareInterior, 0 < laplacian2D h p) :
    ∀ p ∈ unitSquare, h p ≤ 0 := by
  rcases isCompact_unitSquare.exists_isMaxOn nonempty_unitSquare hh_cont with
    ⟨p₀, hp₀_mem, hp₀_max⟩
  intro p hp
  have hle : h p ≤ h p₀ := hp₀_max hp
  rcases mem_unitSquareInterior_or_mem_unitSquareBoundary hp₀_mem with hp₀_int | hp₀_bd
  · exfalso
    have hh_at : ContDiffAt ℝ 2 h p₀ :=
      hh_int.contDiffAt (isOpen_unitSquareInterior.mem_nhds hp₀_int)
    have hmax_x : IsLocalMax (fun x ↦ h (x, p₀.2)) p₀.1 := by
      have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝 p₀.1 :=
        isOpen_Ioo.mem_nhds (mem_unitSquareInterior_iff.mp hp₀_int).1
      filter_upwards [hmem] with x hx
      have hxp : (x, p₀.2) ∈ unitSquare :=
        unitSquareInterior_subset_unitSquare
          (mem_unitSquareInterior_iff.mpr ⟨hx, (mem_unitSquareInterior_iff.mp hp₀_int).2⟩)
      exact hp₀_max hxp
    have hmax_y : IsLocalMax (fun y ↦ h (p₀.1, y)) p₀.2 := by
      have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝 p₀.2 :=
        isOpen_Ioo.mem_nhds (mem_unitSquareInterior_iff.mp hp₀_int).2
      filter_upwards [hmem] with y hy
      have hyp : (p₀.1, y) ∈ unitSquare :=
        unitSquareInterior_subset_unitSquare
          (mem_unitSquareInterior_iff.mpr ⟨(mem_unitSquareInterior_iff.mp hp₀_int).1, hy⟩)
      exact hp₀_max hyp
    have hxx : partialXX h p₀ ≤ 0 :=
      deriv2_nonpos_of_isLocalMax hmax_x (contDiffAt_slice_fst hh_at)
    have hyy : partialYY h p₀ ≤ 0 :=
      deriv2_nonpos_of_isLocalMax hmax_y (contDiffAt_slice_snd hh_at)
    have hpos := hlap p₀ hp₀_int
    rw [laplacian2D_def] at hpos
    linarith
  · exact hle.trans (hbd p₀ hp₀_bd)

private theorem laplacian2D_quad_barrier (p : ℝ × ℝ) :
    laplacian2D (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 - 2) p = 4 := by
  have hx1 : deriv (fun x : ℝ ↦ x ^ 2 + p.2 ^ 2 - 2) = fun x : ℝ ↦ 2 * x := by
    ext x
    have h : HasDerivAt (fun t : ℝ ↦ t ^ 2 + p.2 ^ 2 - 2) (2 * x) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      simpa using (h1.add_const (p.2 ^ 2)).sub_const 2
    exact h.deriv
  have hy1 : deriv (fun y : ℝ ↦ p.1 ^ 2 + y ^ 2 - 2) = fun y : ℝ ↦ 2 * y := by
    ext y
    have h : HasDerivAt (fun t : ℝ ↦ p.1 ^ 2 + t ^ 2 - 2) (2 * y) y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
        simpa using (hasDerivAt_pow 2 y)
      simpa using (h1.const_add (p.1 ^ 2)).sub_const 2
    exact h.deriv
  have hxx : partialXX (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 - 2) p = 2 := by
    rw [partialXX_def, hx1]
    have h : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 p.1 := by
      simpa using (hasDerivAt_id p.1).const_mul 2
    exact h.deriv
  have hyy : partialYY (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 - 2) p = 2 := by
    rw [partialYY_def, hy1]
    have h : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 p.2 := by
      simpa using (hasDerivAt_id p.2).const_mul 2
    exact h.deriv
  rw [laplacian2D_def, hxx, hyy]
  norm_num

/-- Weak maximum principle on $[0, 1]^2$: if $h \in C([0, 1]^2) \cap C^2((0, 1)^2)$ satisfies
$h \le 0$ on $\partial\Omega$ and $\Delta h \ge 0$ on $(0, 1)^2$, then $h \le 0$ throughout
$[0, 1]^2$. -/
theorem nonpos_of_laplacian2D_nonneg_of_isDirichletNonpos {h : ℝ × ℝ → ℝ}
    (hh_cont : ContinuousOn h unitSquare)
    (hh_int : ContDiffOn ℝ 2 h unitSquareInterior)
    (hbd : ∀ p ∈ unitSquareBoundary, h p ≤ 0)
    (hlap : ∀ p ∈ unitSquareInterior, 0 ≤ laplacian2D h p) :
    ∀ p ∈ unitSquare, h p ≤ 0 := by
  have hq_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 - 2) := by
    exact ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).sub contDiff_const
  intro p hp
  by_contra hpos
  push Not at hpos
  set ε : ℝ := h p / 4
  have hε_pos : 0 < ε := by positivity
  let hε : ℝ × ℝ → ℝ := fun q ↦ h q + ε * (q.1 ^ 2 + q.2 ^ 2 - 2)
  have hhε_cont : ContinuousOn hε unitSquare :=
    hh_cont.add (hq_cd.continuous.continuousOn.const_mul _)
  have hhε_int : ContDiffOn ℝ 2 hε unitSquareInterior :=
    hh_int.add ((contDiff_const.mul hq_cd).contDiffOn)
  have hhε_bd : ∀ q ∈ unitSquareBoundary, hε q ≤ 0 := by
    intro q hq
    have hq_sq := mem_unitSquare_iff.mp hq.1
    have hq_le : q.1 ^ 2 + q.2 ^ 2 - 2 ≤ 0 := by
      nlinarith [hq_sq.1.1, hq_sq.1.2, hq_sq.2.1, hq_sq.2.2]
    have h1 : h q ≤ 0 := hbd q hq
    have h2 : ε * (q.1 ^ 2 + q.2 ^ 2 - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le hq_le
    dsimp only [hε]
    linarith
  have hhε_lap : ∀ q ∈ unitSquareInterior, 0 < laplacian2D hε q := by
    intro q hq
    have hh_at : ContDiffAt ℝ 2 h q :=
      hh_int.contDiffAt (isOpen_unitSquareInterior.mem_nhds hq)
    have hq_at : ContDiffAt ℝ 2 (fun r : ℝ × ℝ ↦ ε * (r.1 ^ 2 + r.2 ^ 2 - 2)) q :=
      (contDiff_const.mul hq_cd).contDiffAt
    have hadd := laplacian2D_add hh_at hq_at
    dsimp only [hε]
    rw [hadd, laplacian2D_const_mul, laplacian2D_quad_barrier]
    linarith [hlap q hq]
  have hle0 : hε p ≤ 0 :=
    nonpos_of_laplacian2D_pos_of_isDirichletNonpos hhε_cont hhε_int hhε_bd hhε_lap p hp
  have hge : -2 ≤ p.1 ^ 2 + p.2 ^ 2 - 2 := by
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  dsimp only [hε] at hle0
  have hbound : -2 * ε ≤ ε * (p.1 ^ 2 + p.2 ^ 2 - 2) := by nlinarith
  have hε_eq : ε = h p / 4 := rfl
  linarith

/-- Uniqueness of classical $C([0, 1]^2) \cap C^2((0, 1)^2)$ solutions to the homogeneous
Dirichlet Poisson problem on $[0, 1]^2$. -/
theorem eqOn_of_isPoissonSolution {u₁ u₂ f : ℝ × ℝ → ℝ}
    (h₁ : IsPoissonSolution u₁ f) (h₂ : IsPoissonSolution u₂ f) :
    ∀ p ∈ unitSquare, u₁ p = u₂ p := by
  have hle : ∀ {a b : ℝ × ℝ → ℝ}, IsPoissonSolution a f → IsPoissonSolution b f →
      ∀ p ∈ unitSquare, a p ≤ b p := by
    intro a b ha hb p hp
    have hsub_le : (a - b) p ≤ 0 := by
      refine nonpos_of_laplacian2D_nonneg_of_isDirichletNonpos (ha.1.sub hb.1)
        (ha.2.1.sub hb.2.1) ?_ ?_ p hp
      · intro q hq
        change a q - b q ≤ 0
        rw [ha.2.2.1 q hq, hb.2.2.1 q hq, sub_zero]
      · intro q hq
        have ha_at : ContDiffAt ℝ 2 a q := ha.2.1.contDiffAt (isOpen_unitSquareInterior.mem_nhds hq)
        have hb_at : ContDiffAt ℝ 2 (fun r ↦ -b r) q :=
          hb.2.1.neg.contDiffAt (isOpen_unitSquareInterior.mem_nhds hq)
        have heq : a - b = fun r ↦ a r + -b r :=
          funext fun r ↦ sub_eq_add_neg (a r) (b r)
        rw [heq, laplacian2D_add ha_at hb_at, laplacian2D_neg, ha.2.2.2 q hq, hb.2.2.2 q hq,
          add_neg_cancel]
    exact sub_nonpos.mp hsub_le
  intro p hp
  exact le_antisymm (hle h₁ h₂ p hp) (hle h₂ h₁ p hp)

/-- Sharp pointwise bounds $-1/8 \le v(x, y) \le 0$ on $[0, 1]^2$ for any classical
$C([0, 1]^2) \cap C^2((0, 1)^2)$ solution $v$ of $\Delta v = 1$ with homogeneous Dirichlet boundary
condition $v = 0$ on $\partial\Omega$. -/
theorem bounds_of_isPoissonSolution_one {v : ℝ × ℝ → ℝ}
    (hv : IsPoissonSolution v (fun _ ↦ 1)) :
    ∀ p ∈ unitSquare, -(1 / 8 : ℝ) ≤ v p ∧ v p ≤ 0 := by
  have hup : ∀ p ∈ unitSquare, v p ≤ 0 := by
    refine nonpos_of_laplacian2D_nonneg_of_isDirichletNonpos hv.1 hv.2.1 ?_ ?_
    · intro p hp
      rw [hv.2.2.1 p hp]
    · intro p hp
      rw [hv.2.2.2 p hp]
      norm_num
  have hlow : ∀ p ∈ unitSquare, -(1 / 8 : ℝ) ≤ v p := by
    let g : ℝ × ℝ → ℝ := fun q ↦ -(1 / 2 : ℝ) * q.1 * (1 - q.1)
    have hg_cd : ContDiff ℝ 2 g :=
      (contDiff_const.mul contDiff_fst).mul (contDiff_const.sub contDiff_fst)
    have hg_lap : ∀ q : ℝ × ℝ, laplacian2D g q = 1 := by
      intro q
      have hx1 : deriv (fun x : ℝ ↦ -(1 / 2 : ℝ) * x * (1 - x)) =
          fun x : ℝ ↦ x - 1 / 2 := by
        ext x
        have hfun : (fun t : ℝ ↦ -(1 / 2 : ℝ) * t * (1 - t)) =
            fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * t := by
          ext t
          ring
        rw [hfun]
        have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * t)
            (x - 1 / 2) x := by
          have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) ((1 / 2 : ℝ) * (2 * x)) x := by
            convert (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ) using 1
            ring
          have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) (1 / 2 : ℝ) x := by
            simpa using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
          convert h1.sub h2 using 1
          ring
        exact hd.deriv
      have hxx : partialXX g q = 1 := by
        rw [partialXX_def]
        dsimp only [g]
        rw [hx1]
        have hd : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 q.1 :=
          (hasDerivAt_id q.1).sub_const (1 / 2 : ℝ)
        exact hd.deriv
      have hyy : partialYY g q = 0 := by
        rw [partialYY_def]
        simp [g]
      rw [laplacian2D_def, hxx, hyy, add_zero]
    let h : ℝ × ℝ → ℝ := fun q ↦ -v q + g q
    have hh_cont : ContinuousOn h unitSquare := hv.1.neg.add hg_cd.continuous.continuousOn
    have hh_int : ContDiffOn ℝ 2 h unitSquareInterior := hv.2.1.neg.add hg_cd.contDiffOn
    have hh_bd : ∀ q ∈ unitSquareBoundary, h q ≤ 0 := by
      intro q hq
      have hq_sq := mem_unitSquare_iff.mp hq.1
      dsimp only [h, g]
      rw [hv.2.2.1 q hq]
      nlinarith [hq_sq.1.1, hq_sq.1.2]
    have hh_lap : ∀ q ∈ unitSquareInterior, 0 ≤ laplacian2D h q := by
      intro q hq
      have hv_at : ContDiffAt ℝ 2 (fun r ↦ -v r) q :=
        hv.2.1.neg.contDiffAt (isOpen_unitSquareInterior.mem_nhds hq)
      have hadd := laplacian2D_add hv_at hg_cd.contDiffAt
      dsimp only [h]
      rw [hadd, laplacian2D_neg, hv.2.2.2 q hq, hg_lap q]
      norm_num
    have hh_nonpos :=
      nonpos_of_laplacian2D_nonneg_of_isDirichletNonpos hh_cont hh_int hh_bd hh_lap
    intro p hp
    have hhp := hh_nonpos p hp
    dsimp only [h, g] at hhp
    nlinarith [sq_nonneg (p.1 - 1 / 2)]
  intro p hp
  exact ⟨hlow p hp, hup p hp⟩

end Papers.arxiv_2402_08563
