module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Issa Allassane Kaboye, Mamadou Ciss, Abdoul
   Salam Diallo, "On a family of Einstein like Walker metrics", arXiv:2410.06445v1
   (arXiv:2410.06445), https://arxiv.org/abs/2410.06445v1,
   DOI: https://doi.org/10.22098/jfga.2025.16924.1150. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Walker Metrics, Levi-Civita Connection, Neutral Signature, and Geodesic Equations

This module formalizes under standard Lean axioms the foundational geometry of the family of
four-dimensional Walker metrics $g_a$ on open submanifolds $O \subseteq \mathbb{R}^4$:

$$g_a = 2(dx_1 \circ dx_3 + dx_2 \circ dx_4) + a(x_1, x_2, x_3, x_4)(dx_3 \circ dx_3 +
  dx_4 \circ dx_4),$$

where coordinates on $\mathbb{R}^4 \simeq (\mathrm{Fin}\,4 \to \mathbb{R})$ are indexed by
$0, 1, 2, 3 : \mathrm{Fin}\,4$ corresponding to $(x_1, x_2, x_3, x_4)$.

## Main declarations

- `Papers.arxiv_2410_06445.pderiv1`, `pderiv2`, `pderiv3`: partial derivatives up to third order
  on $\mathrm{Fin}\,4 \to \mathbb{R}$, with smoothness preservation, Leibniz rules, and Schwarz
  mixed-partial symmetry (`pderiv2_comm`, `pderiv3_swap_first_second`, `pderiv3_swap_second_third`,
  `pderiv3_swap_first_third`).
- `Papers.arxiv_2410_06445.walkerGramMatrix`, `walkerInvMatrix`, `walkerBilinCLM`,
  `walkerMetric`, `walkerMetricUniv`: the Gram matrix, explicit inverse matrix, continuous bilinear
  form, and smooth nondegenerate metric `ContMDiffNondegenerateMetric` on any open submanifold
  $O \subseteq \mathbb{R}^4$.
- `Papers.arxiv_2410_06445.coordField`, `coordBasis`, `contMDiff_coordField`,
  `mlieBracket_coordField`, `mvfderiv_comp_subtype_coordField`, `walkerMetric_coordField`:
  the coordinate vector frame $\partial_1, \partial_2, \partial_3, \partial_4$ on $O$.
- `Papers.arxiv_2410_06445.walkerChristoffel`, `leviCivita_coordField`,
  `leviCivita_sum_smul_coordField`: the Christoffel symbols and explicit Levi-Civita covariant
  derivatives of coordinate and general vector fields on $(O, g_a)$.
- `Papers.arxiv_2410_06445.IsWalkerDistribution`, `IsWalkerMetric`, `walkerMetric_signature`,
  `walkerNullDist`, `isWalkerDistribution_walkerNullDist`, `isWalkerMetric_walkerMetric`:
  the intrinsic definition of a four-dimensional Walker metric (neutral signature $(2, 2)$ together
  with a smooth rank-$2$ parallel null distribution) and proof that every $g_a$ is a Walker metric.
- `Papers.arxiv_2410_06445.IsWalkerGeodesicODE`,
  `isPseudoGeodesicCurveOn_walkerMetric_iff`, `isPseudoGeodesicCurve_walkerMetric_iff`:
  equivalence between intrinsic pseudo-Riemannian geodesics of $g_a$ and the four-component
  second-order geodesic ODE system.

## Source correspondence

`main.tex` (`arXiv:2410.06445v1`):
- Abstract and Section 1 (lines 56–70): neutral signature $(2, 2)$ and parallel null two-plane
  distribution defining Walker manifolds.
- Section 2, `\label{eq21}` (lines 108–118): the metric family $g_a$ on $O \subseteq \mathbb{R}^4$.
- Section 2, `\label{eq22}` (lines 119–131): the Levi-Civita connection components
  $\nabla_{\partial_i} \partial_j$.
- Section 2 (lines 133–146): the geodesic ODE system (normalizing the typographical $\dot{u}_4$ on
  line 141 to $\dot{x}_4$).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TopologicalSpace
  VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2410_06445

/-! ### 1. Partial derivative API on `Fin 4 → ℝ` -/

/-- First partial derivative $\partial_i f(x)$ of $f : (\mathrm{Fin}\,4 \to \mathbb{R}) \to
\mathbb{R}$ along the $i$-th standard basis vector. -/
def pderiv1 (f : (Fin 4 → ℝ) → ℝ) (i : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Second iterated partial derivative $\partial_j (\partial_i f)$ on
$\mathrm{Fin}\,4 \to \mathbb{R}$. -/
def pderiv2 (f : (Fin 4 → ℝ) → ℝ) (i j : Fin 4) : (Fin 4 → ℝ) → ℝ :=
  pderiv1 (pderiv1 f i) j

/-- Third iterated partial derivative $\partial_k (\partial_j (\partial_i f))$ on
$\mathrm{Fin}\,4 \to \mathbb{R}$. -/
def pderiv3 (f : (Fin 4 → ℝ) → ℝ) (i j k : Fin 4) : (Fin 4 → ℝ) → ℝ :=
  pderiv1 (pderiv2 f i j) k

theorem pderiv1_def (f : (Fin 4 → ℝ) → ℝ) (i : Fin 4) (x : Fin 4 → ℝ) :
    pderiv1 f i x = fderiv ℝ f x (Pi.single i 1) := by rfl

theorem pderiv2_def (f : (Fin 4 → ℝ) → ℝ) (i j : Fin 4) :
    pderiv2 f i j = pderiv1 (pderiv1 f i) j := by rfl

@[simp]
theorem pderiv2_apply (f : (Fin 4 → ℝ) → ℝ) (i j : Fin 4) (x : Fin 4 → ℝ) :
    pderiv2 f i j x = pderiv1 (pderiv1 f i) j x := by rfl

theorem pderiv3_def (f : (Fin 4 → ℝ) → ℝ) (i j k : Fin 4) :
    pderiv3 f i j k = pderiv1 (pderiv2 f i j) k := by rfl

@[simp]
theorem pderiv3_apply (f : (Fin 4 → ℝ) → ℝ) (i j k : Fin 4) (x : Fin 4 → ℝ) :
    pderiv3 f i j k x = pderiv1 (pderiv2 f i j) k x := by rfl

/-- Two functions that agree near $x$ have equal first partial derivatives at $x$. -/
theorem pderiv1_congr_of_eventuallyEq {f g : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (h : f =ᶠ[𝓝 x] g) (i : Fin 4) :
    pderiv1 f i x = pderiv1 g i x := by
  rw [pderiv1_def, pderiv1_def, h.fderiv_eq]

/-- Smoothness on an open set $s \subseteq (\mathrm{Fin}\,4 \to \mathbb{R})$ is preserved by
`pderiv1`. -/
theorem ContDiffOn.pderiv1 {f : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (i : Fin 4) :
    ContDiffOn ℝ ∞ (pderiv1 f i) s := by
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ f s) s :=
    hf.fderivWithin hs.uniqueDiffOn (m := ∞) (by simp)
  have happ : ContDiffOn ℝ ∞ (fun y ↦ fderivWithin ℝ f s y (Pi.single i 1)) s :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : Fin 4 → ℝ)).contDiff.comp_contDiffOn hd
  refine happ.congr fun y hy ↦ ?_
  rw [pderiv1_def, fderivWithin_of_isOpen hs hy]

/-- Smoothness on an open set $s$ is preserved by `pderiv2`. -/
theorem ContDiffOn.pderiv2 {f : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (pderiv2 f i j) s :=
  ContDiffOn.pderiv1 hs (ContDiffOn.pderiv1 hs hf i) j

/-- Smoothness on an open set $s$ is preserved by `pderiv3`. -/
theorem ContDiffOn.pderiv3 {f : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (i j k : Fin 4) :
    ContDiffOn ℝ ∞ (pderiv3 f i j k) s :=
  ContDiffOn.pderiv1 hs (ContDiffOn.pderiv2 hs hf i j) k

/-- Global smoothness is preserved by `pderiv1`. -/
theorem ContDiff.pderiv1 {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (pderiv1 f i) :=
  contDiffOn_univ.mp (ContDiffOn.pderiv1 isOpen_univ hf.contDiffOn i)

/-- Global smoothness is preserved by `pderiv2`. -/
theorem ContDiff.pderiv2 {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 4) :
    ContDiff ℝ ∞ (pderiv2 f i j) :=
  ContDiff.pderiv1 (ContDiff.pderiv1 hf i) j

/-- Global smoothness is preserved by `pderiv3`. -/
theorem ContDiff.pderiv3 {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (i j k : Fin 4) :
    ContDiff ℝ ∞ (pderiv3 f i j k) :=
  ContDiff.pderiv1 (ContDiff.pderiv2 hf i j) k

private theorem differentiableAt_of_contDiffOn {f : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : Fin 4 → ℝ} (hx : x ∈ s) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)

/-- First partial derivatives of a smooth function on an open set $s$ are differentiable on $s$. -/
theorem differentiableAt_pderiv1 {f : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : Fin 4 → ℝ} (hx : x ∈ s) (i : Fin 4) :
    DifferentiableAt ℝ (pderiv1 f i) x :=
  differentiableAt_of_contDiffOn hs (ContDiffOn.pderiv1 hs hf i) hx

/-- Second partial derivatives of a smooth function on an open set $s$ are differentiable on $s$. -/
theorem differentiableAt_pderiv2 {f : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : Fin 4 → ℝ} (hx : x ∈ s) (i j : Fin 4) :
    DifferentiableAt ℝ (pderiv2 f i j) x :=
  differentiableAt_of_contDiffOn hs (ContDiffOn.pderiv2 hs hf i j) hx

@[simp]
theorem pderiv1_const (c : ℝ) (i : Fin 4) (x : Fin 4 → ℝ) :
    pderiv1 (fun _ ↦ c) i x = 0 := by simp [pderiv1_def]

@[simp]
theorem pderiv1_zero (i : Fin 4) (x : Fin 4 → ℝ) :
    pderiv1 0 i x = 0 := by simp [pderiv1_def]

/-- Partial derivative of the $j$-th coordinate projection along direction $i$. -/
theorem pderiv1_coord (j i : Fin 4) (x : Fin 4 → ℝ) :
    pderiv1 (fun y : Fin 4 → ℝ ↦ y j) i x = (Pi.single i (1 : ℝ) : Fin 4 → ℝ) j := by
  have h : fderiv ℝ (fun y : Fin 4 → ℝ ↦ y j) x =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j).fderiv
  rw [pderiv1_def, h]
  rfl

@[simp]
theorem pderiv1_coord_self (i : Fin 4) (x : Fin 4 → ℝ) :
    pderiv1 (fun y : Fin 4 → ℝ ↦ y i) i x = 1 := by
  rw [pderiv1_coord, Pi.single_eq_same]

theorem pderiv1_coord_ne {j i : Fin 4} (h : j ≠ i) (x : Fin 4 → ℝ) :
    pderiv1 (fun y : Fin 4 → ℝ ↦ y j) i x = 0 := by
  rw [pderiv1_coord, Pi.single_eq_of_ne h]

theorem pderiv1_add {f g : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    pderiv1 (fun y ↦ f y + g y) i x = pderiv1 f i x + pderiv1 g i x := by
  rw [pderiv1_def, pderiv1_def, pderiv1_def]
  change fderiv ℝ (f + g) x (Pi.single i 1) = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

theorem pderiv1_sub {f g : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    pderiv1 (fun y ↦ f y - g y) i x = pderiv1 f i x - pderiv1 g i x := by
  rw [pderiv1_def, pderiv1_def, pderiv1_def]
  change fderiv ℝ (f - g) x (Pi.single i 1) = _
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  rfl

@[simp]
theorem pderiv1_neg (f : (Fin 4 → ℝ) → ℝ) (i : Fin 4) (x : Fin 4 → ℝ) :
    pderiv1 (fun y ↦ -f y) i x = -pderiv1 f i x := by
  change fderiv ℝ (-f) x (Pi.single i 1) = -fderiv ℝ f x (Pi.single i 1)
  rw [fderiv_neg, neg_apply]

@[simp]
theorem pderiv1_smul (c : ℝ) (f : (Fin 4 → ℝ) → ℝ) (i : Fin 4) (x : Fin 4 → ℝ) :
    pderiv1 (fun y ↦ c * f y) i x = c * pderiv1 f i x := by
  change fderiv ℝ (c • f) x (Pi.single i 1) = c * fderiv ℝ f x (Pi.single i 1)
  rw [fderiv_const_smul_field]
  rfl

theorem pderiv1_mul {f g : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    pderiv1 (fun y ↦ f y * g y) i x = pderiv1 f i x * g x + f x * pderiv1 g i x := by
  change fderiv ℝ (f * g) x (Pi.single i 1) = _
  rw [fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, pderiv1_def]
  ring

/-- Expansion of a Fréchet derivative on $\mathrm{Fin}\,4 \to \mathbb{R}$ in partial derivatives. -/
theorem fderiv_eq_sum_pderiv1 (f : (Fin 4 → ℝ) → ℝ) (x v : Fin 4 → ℝ) :
    fderiv ℝ f x v = ∑ i : Fin 4, v i * pderiv1 f i x := by
  have hv : v = ∑ i : Fin 4, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, pderiv1_def]

/-- **Schwarz's theorem for second partial derivatives**: mixed partials commute on an open set
where $f$ is smooth. -/
theorem pderiv2_comm {f : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : Fin 4 → ℝ} (hx : x ∈ s) (i j : Fin 4) :
    pderiv2 f i j x = pderiv2 f j i x := by
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hs.mem_nhds hx)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hfx.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hcomp (u v : Fin 4 → ℝ) :
      fderiv ℝ (fun y ↦ fderiv ℝ f y u) x v = fderiv ℝ (fderiv ℝ f) x v u := by
    have hL := (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x hdf.hasFDerivAt
    exact DFunLike.congr_fun hL.fderiv v
  rw [pderiv2_apply, pderiv1_def, pderiv2_apply, pderiv1_def]
  change fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single i 1)) x (Pi.single j 1) =
    fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1)
  rw [hcomp, hcomp]
  exact (hfx.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).isSymmSndFDerivAt (by simp) _ _

/-- Swapping the first two indices in a third partial derivative on an open set. -/
theorem pderiv3_swap_first_second {f : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : Fin 4 → ℝ} (hx : x ∈ s) (i j k : Fin 4) :
    pderiv3 f i j k x = pderiv3 f j i k x := by
  apply pderiv1_congr_of_eventuallyEq _ k
  filter_upwards [hs.mem_nhds hx] with y hy
  exact pderiv2_comm hs hf hy i j

/-- Swapping the last two indices in a third partial derivative on an open set. -/
theorem pderiv3_swap_second_third {f : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : Fin 4 → ℝ} (hx : x ∈ s) (i j k : Fin 4) :
    pderiv3 f i j k x = pderiv3 f i k j x :=
  pderiv2_comm hs (ContDiffOn.pderiv1 hs hf i) hx j k

/-- Swapping the first and third indices in a third partial derivative on an open set. -/
theorem pderiv3_swap_first_third {f : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : Fin 4 → ℝ} (hx : x ∈ s) (i j k : Fin 4) :
    pderiv3 f i j k x = pderiv3 f k j i x := by
  rw [pderiv3_swap_second_third hs hf hx i j k,
    pderiv3_swap_first_second hs hf hx i k j,
    pderiv3_swap_second_third hs hf hx k i j]

/-! ### 2. Walker metric $g_a$ and coordinate vector fields on open submanifolds -/

/-- The $4 \times 4$ Gram matrix of the Walker metric with parameter $r = a(x)$ in standard
coordinates $(x_1, x_2, x_3, x_4)$. -/
def walkerGramMatrix (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, r, 0], ![0, 1, 0, r]]

/-- The explicit $4 \times 4$ inverse matrix of `walkerGramMatrix r`. -/
def walkerInvMatrix (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-r, 0, 1, 0], ![0, -r, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]]

theorem walkerGramMatrix_def (r : ℝ) :
    walkerGramMatrix r =
      Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, r, 0], ![0, 1, 0, r]] := by rfl

theorem walkerInvMatrix_def (r : ℝ) :
    walkerInvMatrix r =
      Matrix.of ![![-r, 0, 1, 0], ![0, -r, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]] := by rfl

/-- `walkerGramMatrix r` is symmetric for every $r \in \mathbb{R}$. -/
theorem isSymm_walkerGramMatrix (r : ℝ) : (walkerGramMatrix r).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [walkerGramMatrix]

/-- `walkerInvMatrix r` is symmetric for every $r \in \mathbb{R}$. -/
theorem isSymm_walkerInvMatrix (r : ℝ) : (walkerInvMatrix r).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [walkerInvMatrix]

/-- Right-inverse identity `walkerGramMatrix r * walkerInvMatrix r = 1`. -/
@[simp]
theorem walkerGramMatrix_mul_walkerInvMatrix (r : ℝ) :
    walkerGramMatrix r * walkerInvMatrix r = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [walkerGramMatrix, walkerInvMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- Left-inverse identity `walkerInvMatrix r * walkerGramMatrix r = 1`. -/
@[simp]
theorem walkerInvMatrix_mul_walkerGramMatrix (r : ℝ) :
    walkerInvMatrix r * walkerGramMatrix r = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [walkerGramMatrix, walkerInvMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- `walkerGramMatrix r` has determinant $1$ for every $r \in \mathbb{R}$. -/
@[simp]
theorem det_walkerGramMatrix (r : ℝ) : (walkerGramMatrix r).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [walkerGramMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, zero_mul, zero_add, add_zero]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_three]
  simp [Matrix.det_fin_two, Fin.succAbove]

private def coordPairCLM (i j : Fin 4) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j)

/-- The continuous bilinear form on $\mathrm{Fin}\,4 \to \mathbb{R}$ corresponding to
`walkerGramMatrix r`. -/
def walkerBilinCLM (r : ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  coordPairCLM 0 2 + coordPairCLM 2 0 + coordPairCLM 1 3 + coordPairCLM 3 1 +
    r • (coordPairCLM 2 2 + coordPairCLM 3 3)

@[simp]
theorem walkerBilinCLM_apply (r : ℝ) (u v : Fin 4 → ℝ) :
    walkerBilinCLM r u v =
      u 0 * v 2 + u 2 * v 0 + u 1 * v 3 + u 3 * v 1 + r * (u 2 * v 2 + u 3 * v 3) := by
  simp only [walkerBilinCLM, coordPairCLM, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- On standard basis vectors, `walkerBilinCLM r` evaluates to `walkerGramMatrix r`. -/
theorem walkerBilinCLM_single (r : ℝ) (i j : Fin 4) :
    walkerBilinCLM r (Pi.single i 1) (Pi.single j 1) = walkerGramMatrix r i j := by
  fin_cases i <;> fin_cases j <;> simp [walkerBilinCLM_apply, walkerGramMatrix]

/-- `walkerBilinCLM r` is symmetric for every $r \in \mathbb{R}$. -/
theorem isSymm_walkerBilinCLM (r : ℝ) : (walkerBilinCLM r).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, walkerBilinCLM_apply]
    ring⟩

/-- `walkerBilinCLM r` is nondegenerate for every $r \in \mathbb{R}$. -/
theorem nondegenerate_walkerBilinCLM (r : ℝ) : (walkerBilinCLM r).toBilinForm.Nondegenerate := by
  have hleft : ∀ u : Fin 4 → ℝ, (∀ v, walkerBilinCLM r u v = 0) → u = 0 := by
    intro u hu
    have hu2 : u 2 = 0 := by simpa [walkerBilinCLM_apply] using hu (Pi.single 0 1)
    have hu3 : u 3 = 0 := by simpa [walkerBilinCLM_apply] using hu (Pi.single 1 1)
    have hu0 : u 0 = 0 := by simpa [walkerBilinCLM_apply, hu2, hu3] using hu (Pi.single 2 1)
    have hu1 : u 1 = 0 := by simpa [walkerBilinCLM_apply, hu2, hu3] using hu (Pi.single 3 1)
    ext i
    fin_cases i <;> assumption
  refine ⟨fun u hu ↦ hleft u fun v ↦ hu v, fun v hv ↦ hleft v fun u ↦ ?_⟩
  change (walkerBilinCLM r).toBilinForm v u = 0
  rw [(isSymm_walkerBilinCLM r).eq v u]
  exact hv u

private theorem contDiff_walkerBilinCLM : ContDiff ℝ ∞ walkerBilinCLM := by
  unfold walkerBilinCLM
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private def walkerAmbientBilinear (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ :=
  walkerBilinCLM (a x)

private theorem contMDiffAt_walkerAmbientBilinear {a : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (ha : ContDiffAt ℝ ∞ a x) :
    ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ)
      (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ)) ∞
      (fun y : Fin 4 → ℝ ↦ TotalSpace.mk' ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ) y
        (walkerAmbientBilinear a y)) x := by
  let E := Fin 4 → ℝ
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun y : E ↦ walkerBilinCLM (a y)) x :=
    (contDiff_walkerBilinCLM.contDiffAt.comp x ha).contMDiffAt
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  have hy : y ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) x).baseSet := by
    simp [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
  ext u v
  simp only [walkerAmbientBilinear, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, TangentBundle.symmL_model_space]
  let L : TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ := walkerBilinCLM (a y) u
  change ((trivializationAt (E →L[ℝ] ℝ)
      (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) x).continuousLinearMapAt ℝ y L) v = _
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hy]
  dsimp only
  rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  rfl

/-- The Walker metric $g_a$ on an open submanifold $O \subseteq (\mathrm{Fin}\,4 \to \mathbb{R})$
associated with a smooth defining function $a \in C^\infty(O)$. -/
def walkerMetric (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := O) where
  toContMDiffSection :=
    ⟨TauCeti.Manifold.restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, Fin 4 → ℝ))
        (walkerAmbientBilinear a) O,
      fun x ↦ TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear
        (contMDiffAt_walkerAmbientBilinear (ha.contDiffAt (O.isOpen.mem_nhds x.2)))⟩
  symm x := by
    have key : (TauCeti.Manifold.restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, Fin 4 → ℝ))
        (walkerAmbientBilinear a) O x).toBilinForm.IsSymm :=
      ⟨fun v w ↦ by
        simp only [ContinuousLinearMap.toBilinForm_apply,
          TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply, walkerAmbientBilinear]
        exact (isSymm_walkerBilinCLM (a x.1)).eq _ _⟩
    exact key
  nondegenerate x := by
    have key : (TauCeti.Manifold.restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, Fin 4 → ℝ))
        (walkerAmbientBilinear a) O x).toBilinForm.Nondegenerate := by
      convert (nondegenerate_walkerBilinCLM (a x.1)).congr
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm.toLinearEquiv
        using 1
      ext v w
      simp only [ContinuousLinearMap.toBilinForm_apply,
        TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply, walkerAmbientBilinear,
        ContinuousLinearEquiv.toLinearEquiv_symm]
      rfl
    exact key

/-- Pointwise evaluation of `walkerMetric O a ha` via `walkerBilinCLM`. -/
theorem walkerMetric_apply (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    walkerMetric O a ha x u v =
      walkerBilinCLM (a x.1)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x u)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v) :=
  TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply (walkerAmbientBilinear a) O x u v

/-- Ambient Walker metric on the whole model space $\mathrm{Fin}\,4 \to \mathbb{R}$ for a globally
smooth function $a$. -/
def walkerMetricSpace (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiff ℝ ∞ a) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := Fin 4 → ℝ) where
  toContMDiffSection := ⟨walkerAmbientBilinear a,
    fun x ↦ contMDiffAt_walkerAmbientBilinear (ha.contDiffAt (x := x))⟩
  symm x := isSymm_walkerBilinCLM (a x)
  nondegenerate x := nondegenerate_walkerBilinCLM (a x)

@[simp]
theorem walkerMetricSpace_apply (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiff ℝ ∞ a)
    (x : Fin 4 → ℝ) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    walkerMetricSpace a ha x u v = walkerBilinCLM (a x) u v := by rfl

/-- Restricting `walkerMetricSpace a ha` to an open submanifold $O$ recovers `walkerMetric`. -/
theorem walkerMetricSpace_restrictOpenTangentSpace (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiff ℝ ∞ a) :
    (walkerMetricSpace a ha).restrictOpenTangentSpace O = walkerMetric O a ha.contDiffOn := by
  ext x u v
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    walkerMetricSpace_apply, walkerMetric_apply]

/-- Global Walker metric on `⊤ : Opens (Fin 4 → ℝ)` for a globally smooth function $a$. -/
def walkerMetricUniv (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiff ℝ ∞ a) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := (⊤ : Opens (Fin 4 → ℝ))) :=
  walkerMetric ⊤ a ha.contDiffOn

theorem walkerMetricUniv_def (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiff ℝ ∞ a) :
    walkerMetricUniv a ha = walkerMetric ⊤ a ha.contDiffOn := by rfl

/-- Smoothness instance for the Levi-Civita connection of `walkerMetric O a ha`. -/
scoped instance instContMDiffCovariantDerivativeWalkerMetric
    (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) :
    ContMDiffCovariantDerivative (walkerMetric O a ha).leviCivitaConnection ∞ :=
  (walkerMetric O a ha).isLeviCivitaConnection_leviCivitaConnection
    |>.contMDiffCovariantDerivative le_rfl

/-- Map a tangent vector at $x \in O$ to the model space $\mathrm{Fin}\,4 \to \mathbb{R}$. -/
def openTangentToModel (O : Opens (Fin 4 → ℝ)) (x : O) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ≃L[ℝ] (Fin 4 → ℝ) :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1)

theorem openTangentToModel_eq (O : Opens (Fin 4 → ℝ)) (x : O)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    openTangentToModel O x v =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v :=
  NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x.1 _

/-- The $i$-th coordinate vector field $\partial_i$ on an open submanifold
$O \subseteq (\mathrm{Fin}\,4 \to \mathbb{R})$. -/
def coordField (O : Opens (Fin 4 → ℝ)) (i : Fin 4) (x : O) : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
  (openTangentToModel O x).symm (Pi.single i 1)

theorem coordField_def (O : Opens (Fin 4 → ℝ)) (i : Fin 4) (x : O) :
    coordField O i x = (openTangentToModel O x).symm (Pi.single i 1) := by rfl

@[simp]
theorem openTangentToModel_coordField (O : Opens (Fin 4 → ℝ)) (i : Fin 4) (x : O) :
    openTangentToModel O x (coordField O i x) = Pi.single i 1 :=
  (openTangentToModel O x).apply_symm_apply _

/-- `tangentSpaceOpenEquiv` maps `coordField O i x` to `Pi.single i 1`. -/
theorem tangentSpaceOpenEquiv_coordField (O : Opens (Fin 4 → ℝ)) (i : Fin 4) (x : O) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x (coordField O i x) =
      Pi.single i 1 := by
  rw [← openTangentToModel_eq, openTangentToModel_coordField]

/-- The coordinate basis $(\partial_1, \partial_2, \partial_3, \partial_4)$ of $T_x O$. -/
def coordBasis (O : Opens (Fin 4 → ℝ)) (x : O) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  (Pi.basisFun ℝ (Fin 4)).map (openTangentToModel O x).symm.toLinearEquiv

@[simp]
theorem coordBasis_apply (O : Opens (Fin 4 → ℝ)) (x : O) (i : Fin 4) :
    coordBasis O x i = coordField O i x := by
  rw [coordBasis, Basis.map_apply, Pi.basisFun_apply]
  rfl

@[simp]
theorem coordBasis_repr_coordField (O : Opens (Fin 4 → ℝ)) (x : O) (i : Fin 4) :
    (coordBasis O x).repr (coordField O i x) = Finsupp.single i 1 := by
  have h := (coordBasis O x).repr_self i
  rwa [coordBasis_apply] at h

/-- Coordinate expansion of any tangent vector in $T_x O$ along `coordField`. -/
theorem eq_sum_coordField (O : Opens (Fin 4 → ℝ)) (x : O)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    v = ∑ i : Fin 4, openTangentToModel O x v i • coordField O i x := by
  apply (openTangentToModel O x).injective
  rw [map_sum]
  simp only [map_smul, openTangentToModel_coordField]
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private theorem eventually_trivializationAt_open_snd_eq (O : Opens (Fin 4 → ℝ)) (x : O)
    (V : Π y : O, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y) :
    (fun y : O ↦ (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : O → Type _) x
        ⟨y, V y⟩).2) =ᶠ[𝓝 x]
      fun y : O ↦ openTangentToModel O y (V y) := by
  let E := Fin 4 → ℝ
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : O → Type _) x
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ x),
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := 𝓘(ℝ, E)) x] with y hy hsymm
  have h1 := hsymm (e ⟨y, V y⟩).2
  have h2 : e.symmL ℝ y (e ⟨y, V y⟩).2 = V y := by
    rw [e.symmL_apply hy]
    exact e.symm_apply_apply_mk hy (V y)
  rw [h2, TangentBundle.symmL_model_space] at h1
  exact (openTangentToModel_eq O y (V y)).trans h1 |>.symm

/-- Every coordinate vector field `coordField O i` is $C^\infty$ on $O$. -/
theorem contMDiff_coordField (O : Opens (Fin 4 → ℝ)) (i : Fin 4) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ)) ∞ (T% (coordField O i)) := by
  intro x
  rw [contMDiffAt_section_iff]
  refine (contMDiffAt_const (c := Pi.single i (1 : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_trivializationAt_open_snd_eq O x (coordField O i)] with y hy
  rw [hy, openTangentToModel_coordField]

/-- Every coordinate vector field `coordField O i` is differentiable at every point of $O$. -/
theorem mdifferentiableAt_coordField (O : Opens (Fin 4 → ℝ)) (i : Fin 4) (x : O) :
    MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ))
      (T% (coordField O i)) x :=
  ((contMDiff_coordField O i) x).mdifferentiableAt (by simp)

private theorem extChartAt_opens_apply (O : Opens (Fin 4 → ℝ)) (x y : O) :
    extChartAt 𝓘(ℝ, Fin 4 → ℝ) x y = y.1 := by
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

/-- Coordinate vector fields commute: $[\partial_i, \partial_j] = 0$ everywhere on $O$. -/
@[simp]
theorem mlieBracket_coordField (O : Opens (Fin 4 → ℝ)) (i j : Fin 4) (x : O) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (coordField O i) (coordField O j) x = 0 := by
  symm
  refine TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt
    (mdifferentiableAt_coordField O i x) (mdifferentiableAt_coordField O j x) ?_
  have hext : extChartAt 𝓘(ℝ, Fin 4 → ℝ) x = (Subtype.val : O → Fin 4 → ℝ) :=
    funext (extChartAt_opens_apply O x)
  have hconst (k : Fin 4) :
      (fun y : O ↦ mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x) y
        (coordField O k y)) = fun _ ↦ Pi.single k (1 : ℝ) := by
    funext y
    rw [hext, mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe]
    exact tangentSpaceOpenEquiv_coordField O k y
  rw [map_zero, hconst j, hconst i]
  simp [mvfderiv_const]

/-- Directional derivative of an ambient differentiable function $f$ along `coordField O i` equals
`pderiv1 f i`. -/
theorem mvfderiv_comp_subtype_coordField (O : Opens (Fin 4 → ℝ)) {f : (Fin 4 → ℝ) → ℝ}
    {x : O} (hf : DifferentiableAt ℝ f x.1) (i : Fin 4) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y : O ↦ f y.1) x (coordField O i x) = pderiv1 f i x.1 := by
  have hsub : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
      (Subtype.val : O → Fin 4 → ℝ) x :=
    (contMDiff_subtype_val x).mdifferentiableAt one_ne_zero
  change mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (f ∘ (Subtype.val : O → Fin 4 → ℝ)) x (coordField O i x) = _
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hf hsub,
    mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_coordField, pderiv1_def]

/-- Pairing coordinate vector fields under `walkerMetric` yields `walkerGramMatrix`. -/
@[simp]
theorem walkerMetric_coordField (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j : Fin 4) :
    walkerMetric O a ha x (coordField O i x) (coordField O j x) = walkerGramMatrix (a x.1) i j := by
  rw [walkerMetric_apply, tangentSpaceOpenEquiv_coordField, tangentSpaceOpenEquiv_coordField,
    walkerBilinCLM_single]

/-! ### 3. Levi-Civita connection components and frame covariant differentiation -/

/-- The Christoffel symbols $\Gamma^k_{ij}(x)$ of the Walker metric $g_a$, where $k$ is the
$\partial_k$-component of $\nabla_{\partial_i} \partial_j$. -/
def walkerChristoffel (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j k : Fin 4) : ℝ :=
  let a0 := pderiv1 a 0 x
  let a1 := pderiv1 a 1 x
  let a2 := pderiv1 a 2 x
  let a3 := pderiv1 a 3 x
  (![![![0, 0, 0, 0],
       ![0, 0, 0, 0],
       ![(1 / 2) * a0, 0, 0, 0],
       ![0, (1 / 2) * a0, 0, 0]],
     ![![0, 0, 0, 0],
       ![0, 0, 0, 0],
       ![(1 / 2) * a1, 0, 0, 0],
       ![0, (1 / 2) * a1, 0, 0]],
     ![![(1 / 2) * a0, 0, 0, 0],
       ![(1 / 2) * a1, 0, 0, 0],
       ![(1 / 2) * (a x * a0 + a2), (1 / 2) * (a x * a1 - a3), -(1 / 2) * a0, -(1 / 2) * a1],
       ![(1 / 2) * a3, (1 / 2) * a2, 0, 0]],
     ![![0, (1 / 2) * a0, 0, 0],
       ![0, (1 / 2) * a1, 0, 0],
       ![(1 / 2) * a3, (1 / 2) * a2, 0, 0],
       ![(1 / 2) * (a x * a0 - a2), (1 / 2) * (a x * a1 + a3), -(1 / 2) * a0, -(1 / 2) * a1]]]
    i j k)

/-- Symmetry of the Walker Christoffel symbols in their lower indices. -/
theorem walkerChristoffel_comm (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j k : Fin 4) :
    walkerChristoffel a x i j k = walkerChristoffel a x j i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- Smoothness of `walkerChristoffel` on any open set $s$ where $a$ is smooth. -/
theorem contDiffOn_walkerChristoffel {a : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (ha : ContDiffOn ℝ ∞ a s) (i j k : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ walkerChristoffel a x i j k) s := by
  have ha0 := ContDiffOn.pderiv1 hs ha 0
  have ha1 := ContDiffOn.pderiv1 hs ha 1
  have ha2 := ContDiffOn.pderiv1 hs ha 2
  have ha3 := ContDiffOn.pderiv1 hs ha 3
  fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp only [walkerChristoffel, Matrix.cons_val]
  all_goals
    first
    | exact contDiffOn_const
    | exact contDiffOn_const.mul ha0
    | exact contDiffOn_const.mul ha1
    | exact contDiffOn_const.mul ha2
    | exact contDiffOn_const.mul ha3
    | exact contDiffOn_const.mul ((ha.mul ha0).add ha2)
    | exact contDiffOn_const.mul ((ha.mul ha1).sub ha3)
    | exact contDiffOn_const.mul ((ha.mul ha0).sub ha2)
    | exact contDiffOn_const.mul ((ha.mul ha1).add ha3)

/-- Differentiability of `walkerChristoffel` at any point of an open set where $a$ is smooth. -/
theorem differentiableAt_walkerChristoffel {a : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (ha : ContDiffOn ℝ ∞ a s) {x : Fin 4 → ℝ} (hx : x ∈ s) (i j k : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ walkerChristoffel a y i j k) x :=
  differentiableAt_of_contDiffOn hs (contDiffOn_walkerChristoffel hs ha i j k) hx

private theorem eq_of_walkerMetric_coordField_eq (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) {u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x}
    (h : ∀ l : Fin 4, walkerMetric O a ha x u (coordField O l x) =
      walkerMetric O a ha x v (coordField O l x)) :
    u = v := by
  rw [← sub_eq_zero]
  refine ((walkerMetric O a ha).nondegenerate x).1 (u - v) fun w ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, eq_sum_coordField O x w, map_sum]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [map_smul, ContinuousLinearMap.map_sub, sub_apply, h l, sub_self, smul_zero]

private theorem mvfderiv_walkerGramMatrix_coordField (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O) (m p q : Fin 4) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y : O ↦ walkerGramMatrix (a y.1) p q) x (coordField O m x) =
      if (p = 2 ∧ q = 2) ∨ (p = 3 ∧ q = 3) then pderiv1 a m x.1 else 0 := by
  have had : DifferentiableAt ℝ a x.1 := differentiableAt_of_contDiffOn O.isOpen ha x.2
  have hc (c : ℝ) : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun _ : O ↦ c) x (coordField O m x) = 0 := by
    simp [mvfderiv_const]
  fin_cases p <;> fin_cases q <;>
    simp [walkerGramMatrix, hc, mvfderiv_comp_subtype_coordField O had m]

/-- **Levi-Civita connection of `walkerMetric` on the coordinate frame**:
$\nabla_{\partial_i} \partial_j = \sum_k \Gamma^k_{ij} \partial_k$. -/
theorem leviCivita_coordField (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O j) x (coordField O i x) =
      ∑ k : Fin 4, walkerChristoffel a x.1 i j k • coordField O k x := by
  refine eq_of_walkerMetric_coordField_eq O a ha x fun l ↦ ?_
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  have hkos := (walkerMetric O a ha).two_apply_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_coordField O i x) (mdifferentiableAt_coordField O j x)
    (mdifferentiableAt_coordField O l x)
  rw [hkos, TauCeti.Manifold.ContMDiffNondegenerateMetric.koszul_apply]
  simp only [walkerMetric_coordField, mlieBracket_coordField, map_zero, zero_apply,
    add_zero, sub_zero, mvfderiv_walkerGramMatrix_coordField O a ha x]
  simp only [map_sum, sum_apply, map_smul, smul_apply, walkerMetric_coordField, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [Fin.sum_univ_four, walkerChristoffel, walkerGramMatrix] <;> ring

/-- Symmetry $\nabla_{\partial_i} \partial_j = \nabla_{\partial_j} \partial_i$ of the Levi-Civita
connection on coordinate vector fields. -/
theorem leviCivita_coordField_comm (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O j) x (coordField O i x) =
      (walkerMetric O a ha).leviCivitaConnection (coordField O i) x (coordField O j x) := by
  rw [leviCivita_coordField, leviCivita_coordField]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [walkerChristoffel_comm]

@[simp]
theorem leviCivita_coordField_0_0 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O 0) x (coordField O 0 x) = 0 := by
  rw [leviCivita_coordField]; simp [Fin.sum_univ_four, walkerChristoffel]

@[simp]
theorem leviCivita_coordField_0_1 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O 1) x (coordField O 0 x) = 0 := by
  rw [leviCivita_coordField]; simp [Fin.sum_univ_four, walkerChristoffel]

@[simp]
theorem leviCivita_coordField_1_0 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O 0) x (coordField O 1 x) = 0 := by
  rw [leviCivita_coordField]; simp [Fin.sum_univ_four, walkerChristoffel]

@[simp]
theorem leviCivita_coordField_1_1 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O 1) x (coordField O 1 x) = 0 := by
  rw [leviCivita_coordField]; simp [Fin.sum_univ_four, walkerChristoffel]

/-- Component $\nabla_{\partial_1} \partial_3 = \frac{1}{2} a_1 \partial_1$. -/
theorem leviCivita_coordField_0_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O 2) x (coordField O 0 x) =
      ((1 / 2) * pderiv1 a 0 x.1) • coordField O 0 x := by
  rw [leviCivita_coordField]; simp [Fin.sum_univ_four, walkerChristoffel]

/-- Component $\nabla_{\partial_3} \partial_1 = \frac{1}{2} a_1 \partial_1$. -/
theorem leviCivita_coordField_2_0 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O 0) x (coordField O 2 x) =
      ((1 / 2) * pderiv1 a 0 x.1) • coordField O 0 x := by
  rw [leviCivita_coordField_comm, leviCivita_coordField_0_2]

/-- Component $\nabla_{\partial_1} \partial_4 = \frac{1}{2} a_1 \partial_2$. -/
theorem leviCivita_coordField_0_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O 3) x (coordField O 0 x) =
      ((1 / 2) * pderiv1 a 0 x.1) • coordField O 1 x := by
  rw [leviCivita_coordField]; simp [Fin.sum_univ_four, walkerChristoffel]

/-- Component $\nabla_{\partial_4} \partial_1 = \frac{1}{2} a_1 \partial_2$. -/
theorem leviCivita_coordField_3_0 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O 0) x (coordField O 3 x) =
      ((1 / 2) * pderiv1 a 0 x.1) • coordField O 1 x := by
  rw [leviCivita_coordField_comm, leviCivita_coordField_0_3]

/-- Component $\nabla_{\partial_2} \partial_3 = \frac{1}{2} a_2 \partial_1$. -/
theorem leviCivita_coordField_1_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O 2) x (coordField O 1 x) =
      ((1 / 2) * pderiv1 a 1 x.1) • coordField O 0 x := by
  rw [leviCivita_coordField]; simp [Fin.sum_univ_four, walkerChristoffel]

/-- Component $\nabla_{\partial_3} \partial_2 = \frac{1}{2} a_2 \partial_1$. -/
theorem leviCivita_coordField_2_1 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O 1) x (coordField O 2 x) =
      ((1 / 2) * pderiv1 a 1 x.1) • coordField O 0 x := by
  rw [leviCivita_coordField_comm, leviCivita_coordField_1_2]

/-- Component $\nabla_{\partial_2} \partial_4 = \frac{1}{2} a_2 \partial_2$. -/
theorem leviCivita_coordField_1_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O 3) x (coordField O 1 x) =
      ((1 / 2) * pderiv1 a 1 x.1) • coordField O 1 x := by
  rw [leviCivita_coordField]; simp [Fin.sum_univ_four, walkerChristoffel]

/-- Component $\nabla_{\partial_4} \partial_2 = \frac{1}{2} a_2 \partial_2$. -/
theorem leviCivita_coordField_3_1 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O 1) x (coordField O 3 x) =
      ((1 / 2) * pderiv1 a 1 x.1) • coordField O 1 x := by
  rw [leviCivita_coordField_comm, leviCivita_coordField_1_3]

/-- Component $\nabla_{\partial_3} \partial_3 = \frac{1}{2}(a a_1 + a_3)\partial_1 +
\frac{1}{2}(a a_2 - a_4)\partial_2 - \frac{1}{2} a_1 \partial_3 - \frac{1}{2} a_2 \partial_4$. -/
theorem leviCivita_coordField_2_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O 2) x (coordField O 2 x) =
      ((1 / 2) * (a x.1 * pderiv1 a 0 x.1 + pderiv1 a 2 x.1)) • coordField O 0 x +
        ((1 / 2) * (a x.1 * pderiv1 a 1 x.1 - pderiv1 a 3 x.1)) • coordField O 1 x -
        ((1 / 2) * pderiv1 a 0 x.1) • coordField O 2 x -
        ((1 / 2) * pderiv1 a 1 x.1) • coordField O 3 x := by
  rw [leviCivita_coordField]
  simp only [Fin.sum_univ_four, walkerChristoffel, Matrix.cons_val, neg_mul, neg_smul]
  abel

/-- Component $\nabla_{\partial_3} \partial_4 = \frac{1}{2} a_4 \partial_1 +
\frac{1}{2} a_3 \partial_2$. -/
theorem leviCivita_coordField_2_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O 3) x (coordField O 2 x) =
      ((1 / 2) * pderiv1 a 3 x.1) • coordField O 0 x +
        ((1 / 2) * pderiv1 a 2 x.1) • coordField O 1 x := by
  rw [leviCivita_coordField]; simp [Fin.sum_univ_four, walkerChristoffel]

/-- Component $\nabla_{\partial_4} \partial_3 = \frac{1}{2} a_4 \partial_1 +
\frac{1}{2} a_3 \partial_2$. -/
theorem leviCivita_coordField_3_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O 2) x (coordField O 3 x) =
      ((1 / 2) * pderiv1 a 3 x.1) • coordField O 0 x +
        ((1 / 2) * pderiv1 a 2 x.1) • coordField O 1 x := by
  rw [leviCivita_coordField_comm, leviCivita_coordField_2_3]

/-- Component $\nabla_{\partial_4} \partial_4 = \frac{1}{2}(a a_1 - a_3)\partial_1 +
\frac{1}{2}(a a_2 + a_4)\partial_2 - \frac{1}{2} a_1 \partial_3 - \frac{1}{2} a_2 \partial_4$. -/
theorem leviCivita_coordField_3_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O 3) x (coordField O 3 x) =
      ((1 / 2) * (a x.1 * pderiv1 a 0 x.1 - pderiv1 a 2 x.1)) • coordField O 0 x +
        ((1 / 2) * (a x.1 * pderiv1 a 1 x.1 + pderiv1 a 3 x.1)) • coordField O 1 x -
        ((1 / 2) * pderiv1 a 0 x.1) • coordField O 2 x -
        ((1 / 2) * pderiv1 a 1 x.1) • coordField O 3 x := by
  rw [leviCivita_coordField]
  simp only [Fin.sum_univ_four, walkerChristoffel, Matrix.cons_val, neg_mul, neg_smul]
  abel

/-- Differentiability of a coordinate linear combination $\sum_k c_k \partial_k$ at $x \in O$. -/
theorem mdifferentiableAt_sum_smul_coordField (O : Opens (Fin 4 → ℝ))
    {c : Fin 4 → (Fin 4 → ℝ) → ℝ} {x : O} (hc : ∀ k : Fin 4, DifferentiableAt ℝ (c k) x.1) :
    MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ))
      (T% (fun y : O ↦ ∑ k : Fin 4, c k y.1 • coordField O k y)) x := by
  have hsub : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
      (Subtype.val : O → Fin 4 → ℝ) x :=
    (contMDiff_subtype_val x).mdifferentiableAt one_ne_zero
  have hterm (k : Fin 4) :
      MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ))
        (T% ((fun y : O ↦ c k y.1) • coordField O k)) x := by
    have hck : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) (fun y : O ↦ c k y.1) x :=
      ((hc k).hasFDerivAt.hasMFDerivAt.mdifferentiableAt).comp x hsub
    exact hck.smul_section (mdifferentiableAt_coordField O k x)
  have hsum := MDifferentiableAt.sum_section (s := (Finset.univ : Finset (Fin 4))) fun k _ ↦ hterm k
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)

/-- Smoothness of a coordinate linear combination $\sum_k c_k \partial_k$ on $O$. -/
theorem contMDiff_sum_smul_coordField (O : Opens (Fin 4 → ℝ))
    {c : Fin 4 → (Fin 4 → ℝ) → ℝ} (hc : ∀ k : Fin 4, ContDiffOn ℝ ∞ (c k) O) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ)) ∞
      (T% (fun y : O ↦ ∑ k : Fin 4, c k y.1 • coordField O k y)) := by
  have hterm (k : Fin 4) :
      ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ)) ∞
        (T% ((fun y : O ↦ c k y.1) • coordField O k)) := by
    have hck : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) ∞ (fun y : O ↦ c k y.1) := fun x ↦
      ((hc k).contDiffAt (O.isOpen.mem_nhds x.2)).contMDiffAt.comp x (contMDiff_subtype_val x)
    exact hck.smul_section (contMDiff_coordField O k)
  have hsum := ContMDiff.sum_section (s := (Finset.univ : Finset (Fin 4))) fun k _ ↦ hterm k
  intro x
  exact (hsum x).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)

/-- **Coordinate covariant differentiation formula** for `walkerMetric`:
$\nabla_{\partial_i} \left(\sum_k c_k \partial_k\right) = \sum_m \left(\partial_i c_m +
\sum_k c_k \Gamma^m_{ik}\right) \partial_m$. -/
theorem leviCivita_sum_smul_coordField (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) {c : Fin 4 → (Fin 4 → ℝ) → ℝ} {x : O}
    (hc : ∀ k : Fin 4, DifferentiableAt ℝ (c k) x.1) (i : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection
        (fun y : O ↦ ∑ k : Fin 4, c k y.1 • coordField O k y) x (coordField O i x) =
      ∑ m : Fin 4,
        (pderiv1 (c m) i x.1 + ∑ k : Fin 4, c k x.1 * walkerChristoffel a x.1 i k m) •
          coordField O m x := by
  let cov := (walkerMetric O a ha).leviCivitaConnection
  have hsub : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
      (Subtype.val : O → Fin 4 → ℝ) x :=
    (contMDiff_subtype_val x).mdifferentiableAt one_ne_zero
  have hck (k : Fin 4) : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) (fun y : O ↦ c k y.1) x :=
    ((hc k).hasFDerivAt.hasMFDerivAt.mdifferentiableAt).comp x hsub
  have hterm (k : Fin 4) :
      MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ))
        (T% ((fun y : O ↦ c k y.1) • coordField O k)) x :=
    (hck k).smul_section (mdifferentiableAt_coordField O k x)
  have hfn : (fun y : O ↦ ∑ k : Fin 4, c k y.1 • coordField O k y) =
      ∑ k : Fin 4, (fun y : O ↦ c k y.1) • coordField O k := by
    ext y; simp [Finset.sum_apply]
  rw [hfn,
    TauCeti.Manifold.covariantDerivative_sum cov.isCovariantDerivativeOnUniv (mem_univ x)
      (fun k _ ↦ hterm k),
    sum_apply]
  have hleib (k : Fin 4) :
      cov ((fun y : O ↦ c k y.1) • coordField O k) x (coordField O i x) =
        pderiv1 (c k) i x.1 • coordField O k x +
          ∑ m : Fin 4, (c k x.1 * walkerChristoffel a x.1 i k m) • coordField O m x := by
    rw [cov.isCovariantDerivativeOnUniv.leibniz (mdifferentiableAt_coordField O k x) (hck k)
        (mem_univ x),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      mvfderiv_comp_subtype_coordField O (hc k) i, leviCivita_coordField, Finset.smul_sum]
    simp only [smul_smul]
    exact add_comm _ _
  simp only [hleib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k m ↦ (c k x.1 * walkerChristoffel a x.1 i k m) • coordField O m x)]
  simp only [← Finset.sum_smul, ← Finset.sum_add_distrib, ← add_smul]

/-- Iterated covariant derivative $\nabla_{\partial_i}(\nabla_{\partial_j} \partial_k)$ expanded
in the coordinate frame. -/
theorem leviCivita_leviCivita_coordField (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j k : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection
        (fun y : O ↦ (walkerMetric O a ha).leviCivitaConnection (coordField O k) y
          (coordField O j y)) x (coordField O i x) =
      ∑ m : Fin 4,
        (pderiv1 (fun z ↦ walkerChristoffel a z j k m) i x.1 +
          ∑ l : Fin 4, walkerChristoffel a x.1 j k l * walkerChristoffel a x.1 i l m) •
          coordField O m x := by
  have heq : (fun y : O ↦ (walkerMetric O a ha).leviCivitaConnection (coordField O k) y
      (coordField O j y)) =
      fun y : O ↦ ∑ l : Fin 4, walkerChristoffel a y.1 j k l • coordField O l y :=
    funext fun y ↦ leviCivita_coordField O a ha y j k
  rw [heq]
  exact leviCivita_sum_smul_coordField O a ha
    (fun l ↦ differentiableAt_walkerChristoffel O.isOpen ha x.2 j k l) i

/-! ### 4. Neutral signature $(2, 2)$ and parallel null two-plane (`IsWalkerMetric`) -/

section IntrinsicWalker

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth rank-$2$ tangent distribution $D$ on $(M, g)$ is a **Walker distribution** if it is
everywhere totally null (degenerate) and parallel with respect to the Levi-Civita connection of
$g$. -/
def IsWalkerDistribution (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : (x : M) → Submodule ℝ (TangentSpace I x)) : Prop :=
  TauCeti.IsContMDiffDistribution I ∞ 2 D ∧
    (∀ x : M, ∀ u ∈ D x, ∀ v ∈ D x, g x u v = 0) ∧
    (∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      MDifferentiableOn I (I.prod 𝓘(ℝ, E)) (T% Y) U → (∀ x ∈ U, Y x ∈ D x) →
      ∀ x ∈ U, g.leviCivitaConnection Y x (X x) ∈ D x)

theorem isWalkerDistribution_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : (x : M) → Submodule ℝ (TangentSpace I x)) :
    IsWalkerDistribution g D ↔
      TauCeti.IsContMDiffDistribution I ∞ 2 D ∧
        (∀ x : M, ∀ u ∈ D x, ∀ v ∈ D x, g x u v = 0) ∧
        (∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
          MDifferentiableOn I (I.prod 𝓘(ℝ, E)) (T% Y) U → (∀ x ∈ U, Y x ∈ D x) →
          ∀ x ∈ U, g.leviCivitaConnection Y x (X x) ∈ D x) := by rfl

/-- A smooth nondegenerate metric $g$ on a manifold $M$ is a **four-dimensional Walker metric** if
$g$ has neutral signature $(2, 2)$ everywhere and admits a smooth parallel null rank-$2$
distribution. -/
def IsWalkerMetric (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  (∀ x : M, g.signature x = (2, 2)) ∧ ∃ D, IsWalkerDistribution g D

theorem isWalkerMetric_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsWalkerMetric g ↔ (∀ x : M, g.signature x = (2, 2)) ∧ ∃ D, IsWalkerDistribution g D := by rfl

/-- At any point of a manifold carrying a Walker metric, the model space has dimension $4$. -/
theorem IsWalkerMetric.finrank_eq_four
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsWalkerMetric g) (x : M) :
    Module.finrank ℝ E = 4 := by
  have hnd : (g x).toBilinForm.toQuadraticMap.Nondegenerate :=
    (g.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x))
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
    (g x).toBilinForm.toQuadraticMap hnd
  have hsig := hg.1 x
  have hp : sigPos (g x).toBilinForm.toQuadraticMap = 2 := by simpa using congrArg Prod.fst hsig
  have hn : sigNeg (g x).toBilinForm.toQuadraticMap = 2 := by simpa using congrArg Prod.snd hsig
  change sigPos (g x).toBilinForm.toQuadraticMap + sigNeg (g x).toBilinForm.toQuadraticMap =
    Module.finrank ℝ E at hsum
  omega

end IntrinsicWalker

/-- Positive and negative inertia indices of `walkerBilinCLM r` are both $2$ for every
$r \in \mathbb{R}$. -/
theorem walkerBilinCLM_sigPos_sigNeg (r : ℝ) :
    sigPos (walkerBilinCLM r).toBilinForm.toQuadraticMap = 2 ∧
      sigNeg (walkerBilinCLM r).toBilinForm.toQuadraticMap = 2 := by
  set B := (walkerBilinCLM r).toBilinForm
  let vPos : Fin 2 → (Fin 4 → ℝ) := ![![(1 - r) / 2, 0, 1, 0], ![0, (1 - r) / 2, 0, 1]]
  let vNeg : Fin 2 → (Fin 4 → ℝ) := ![![(-1 - r) / 2, 0, 1, 0], ![0, (-1 - r) / 2, 0, 1]]
  have hoPos : B.iIsOrtho vPos := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [B, vPos] at hij ⊢
  have hpPos : ∀ i : Fin 2, 0 < B (vPos i) (vPos i) := by
    intro i; fin_cases i <;> simp [B, vPos]
  have hoNeg : B.iIsOrtho vNeg := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [B, vNeg] at hij ⊢
  have hpNeg : ∀ i : Fin 2, B (vNeg i) (vNeg i) < 0 := by
    intro i; fin_cases i <;> simp [B, vNeg]
  have hlePos : 2 ≤ sigPos B.toQuadraticMap := by
    simpa using B.card_le_sigPos_toQuadraticMap_of_iIsOrtho hoPos hpPos
  have hleNeg : 2 ≤ sigNeg B.toQuadraticMap := by
    simpa using B.card_le_sigNeg_toQuadraticMap_of_iIsOrtho hoNeg hpNeg
  have hnd : B.toQuadraticMap.Nondegenerate :=
    (nondegenerate_walkerBilinCLM r).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp (isSymm_walkerBilinCLM r))
  have hsum : sigPos B.toQuadraticMap + sigNeg B.toQuadraticMap = 4 := by
    have h := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap hnd
    rwa [Module.finrank_fin_fun] at h
  omega

/-- Every Walker metric `walkerMetric O a ha` has neutral signature $(2, 2)$ at every point of
$O$. -/
@[simp]
theorem walkerMetric_signature (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).signature x = (2, 2) := by
  have hequiv : QuadraticMap.Equivalent
      (walkerMetric O a ha x).toBilinForm.toQuadraticMap
      (walkerBilinCLM (a x.1)).toBilinForm.toQuadraticMap :=
    ⟨{ toLinearEquiv := (openTangentToModel O x).toLinearEquiv
       map_app' := fun v ↦ by
         simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
           walkerMetric_apply]
         rfl }⟩
  obtain ⟨hp, hn⟩ := walkerBilinCLM_sigPos_sigNeg (a x.1)
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst]
    exact hequiv.sigPos_eq.trans hp
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd]
    exact hequiv.sigNeg_eq.trans hn

/-- The canonical null two-plane distribution $\mathrm{span}\{\partial_1, \partial_2\}$ on $O$. -/
def walkerNullDist (O : Opens (Fin 4 → ℝ)) (x : O) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  Submodule.span ℝ {coordField O 0 x, coordField O 1 x}

theorem walkerNullDist_def (O : Opens (Fin 4 → ℝ)) (x : O) :
    walkerNullDist O x = Submodule.span ℝ {coordField O 0 x, coordField O 1 x} := by rfl

/-- A tangent vector belongs to `walkerNullDist O x` if and only if its $\partial_3$ and
$\partial_4$ coordinates vanish. -/
theorem mem_walkerNullDist_iff (O : Opens (Fin 4 → ℝ)) (x : O)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    v ∈ walkerNullDist O x ↔
      openTangentToModel O x v 2 = 0 ∧ openTangentToModel O x v 3 = 0 := by
  constructor
  · intro hv
    rw [walkerNullDist, Submodule.mem_span_pair] at hv
    obtain ⟨c0, c1, rfl⟩ := hv
    rw [map_add, map_smul, map_smul, openTangentToModel_coordField, openTangentToModel_coordField]
    simp
  · rintro ⟨hu2, hu3⟩
    rw [walkerNullDist, Submodule.mem_span_pair]
    refine ⟨openTangentToModel O x v 0, openTangentToModel O x v 1, ?_⟩
    have hv := eq_sum_coordField O x v
    rw [Fin.sum_univ_four, hu2, hu3, zero_smul, zero_smul, add_zero, add_zero] at hv
    exact hv.symm

private def walkerNullFrame (O : Opens (Fin 4 → ℝ)) :
    Fin 2 → Π x : O, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x
  | 0 => coordField O 0
  | 1 => coordField O 1

/-- `walkerNullDist O` is a smooth ($C^\infty$) distribution of rank $2$ on $O$. -/
theorem isContMDiffDistribution_walkerNullDist (O : Opens (Fin 4 → ℝ)) :
    TauCeti.IsContMDiffDistribution 𝓘(ℝ, Fin 4 → ℝ) ∞ 2 (walkerNullDist O) := by
  refine TauCeti.IsDistributionFrameOn.isContMDiffDistribution (X := walkerNullFrame O)
    ⟨fun i ↦ ?_, fun {x} _ ↦ ?_, fun {x} _ ↦ ?_⟩
  · fin_cases i <;> exact (contMDiff_coordField O _).contMDiffOn
  · have hfn : (walkerNullFrame O · x) = (coordBasis O x) ∘ ![0, 1] := by
      funext i; fin_cases i <;> simp [walkerNullFrame]
    rw [hfn]
    exact (coordBasis O x).linearIndependent.comp ![0, 1] (by decide)
  · have hrange : Set.range (walkerNullFrame O · x) = {coordField O 0 x, coordField O 1 x} := by
      ext v
      simp only [Set.mem_range, Fin.exists_fin_two, walkerNullFrame, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    rw [hrange, walkerNullDist]

/-- `walkerNullDist O` is totally null with respect to `walkerMetric O a ha`. -/
theorem walkerMetric_eq_zero_of_mem_walkerNullDist (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O)
    {u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x} (hu : u ∈ walkerNullDist O x)
    (hv : v ∈ walkerNullDist O x) :
    walkerMetric O a ha x u v = 0 := by
  obtain ⟨hu2, hu3⟩ := (mem_walkerNullDist_iff O x u).mp hu
  obtain ⟨hv2, hv3⟩ := (mem_walkerNullDist_iff O x v).mp hv
  have heq : walkerMetric O a ha x u v =
      walkerBilinCLM (a x.1) (openTangentToModel O x u) (openTangentToModel O x v) := by
    rw [walkerMetric_apply]; rfl
  rw [heq, walkerBilinCLM_apply, hu2, hu3, hv2, hv3]
  ring

private theorem leviCivita_coordField_zero_one_mem_walkerNullDist (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (walkerMetric O a ha).leviCivitaConnection (coordField O 0) x v ∈ walkerNullDist O x ∧
      (walkerMetric O a ha).leviCivitaConnection (coordField O 1) x v ∈ walkerNullDist O x := by
  have hm0 : coordField O 0 x ∈ walkerNullDist O x := Submodule.subset_span (by simp)
  have hm1 : coordField O 1 x ∈ walkerNullDist O x := Submodule.subset_span (by simp)
  have h0 (i : Fin 4) :
      (walkerMetric O a ha).leviCivitaConnection (coordField O 0) x (coordField O i x) ∈
        walkerNullDist O x := by
    fin_cases i
    · simp
    · simp
    · change (walkerMetric O a ha).leviCivitaConnection (coordField O 0) x (coordField O 2 x) ∈ _
      rw [leviCivita_coordField_2_0]; exact (walkerNullDist O x).smul_mem _ hm0
    · change (walkerMetric O a ha).leviCivitaConnection (coordField O 0) x (coordField O 3 x) ∈ _
      rw [leviCivita_coordField_3_0]; exact (walkerNullDist O x).smul_mem _ hm1
  have h1 (i : Fin 4) :
      (walkerMetric O a ha).leviCivitaConnection (coordField O 1) x (coordField O i x) ∈
        walkerNullDist O x := by
    fin_cases i
    · simp
    · simp
    · change (walkerMetric O a ha).leviCivitaConnection (coordField O 1) x (coordField O 2 x) ∈ _
      rw [leviCivita_coordField_2_1]; exact (walkerNullDist O x).smul_mem _ hm0
    · change (walkerMetric O a ha).leviCivitaConnection (coordField O 1) x (coordField O 3 x) ∈ _
      rw [leviCivita_coordField_3_1]; exact (walkerNullDist O x).smul_mem _ hm1
  rw [eq_sum_coordField O x v]
  refine ⟨?_, ?_⟩
  · rw [map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [map_smul]; exact (walkerNullDist O x).smul_mem _ (h0 i)
  · rw [map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [map_smul]; exact (walkerNullDist O x).smul_mem _ (h1 i)

/-- `walkerNullDist O` is parallel with respect to the Levi-Civita connection of
`walkerMetric O a ha`. -/
theorem leviCivita_mem_walkerNullDist (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) {U : Set O} (hU : IsOpen U)
    {X Y : Π x : O, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x}
    (hY : MDifferentiableOn 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ)) (T% Y) U)
    (hYD : ∀ x ∈ U, Y x ∈ walkerNullDist O x) {x : O} (hx : x ∈ U) :
    (walkerMetric O a ha).leviCivitaConnection Y x (X x) ∈ walkerNullDist O x := by
  let E := Fin 4 → ℝ
  let cov := (walkerMetric O a ha).leviCivitaConnection
  let u : O → E := fun y ↦ openTangentToModel O y (Y y)
  have hYx : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% Y) x :=
    (hY x hx).mdifferentiableAt (hU.mem_nhds hx)
  have htriv : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : O ↦
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : O → Type _) x ⟨y, Y y⟩).2) x :=
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : O → Type _) x)
      |>.mdifferentiableAt_section_iff 𝓘(ℝ, E) Y (mem_baseSet_trivializationAt _ _ x)).mp hYx
  have hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) u x :=
    htriv.congr_of_eventuallyEq (eventually_trivializationAt_open_snd_eq O x Y).symm
  let f0 : O → ℝ := fun y ↦ u y 0
  let f1 : O → ℝ := fun y ↦ u y 1
  have hf0 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f0 x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).mdifferentiableAt.comp x hu
  have hf1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f1 x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).mdifferentiableAt.comp x hu
  let Y' : Π y : O, TangentSpace 𝓘(ℝ, E) y := f0 • coordField O 0 + f1 • coordField O 1
  have hY'x : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% Y') x :=
    mdifferentiableAt_add_section (hf0.smul_section (mdifferentiableAt_coordField O 0 x))
      (hf1.smul_section (mdifferentiableAt_coordField O 1 x))
  have heq : ∀ᶠ y in 𝓝 x, Y y = Y' y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    obtain ⟨hy2, hy3⟩ := (mem_walkerNullDist_iff O y (Y y)).mp (hYD y hy)
    have hsum := eq_sum_coordField O y (Y y)
    rw [Fin.sum_univ_four, hy2, hy3, zero_smul, zero_smul, add_zero, add_zero] at hsum
    exact hsum
  rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hYx hY'x Filter.univ_mem heq]
  dsimp only [Y']
  rw [cov.isCovariantDerivativeOnUniv.add
      (hf0.smul_section (mdifferentiableAt_coordField O 0 x))
      (hf1.smul_section (mdifferentiableAt_coordField O 1 x)) (mem_univ x),
    cov.isCovariantDerivativeOnUniv.leibniz (mdifferentiableAt_coordField O 0 x) hf0 (mem_univ x),
    cov.isCovariantDerivativeOnUniv.leibniz (mdifferentiableAt_coordField O 1 x) hf1 (mem_univ x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  obtain ⟨hc0, hc1⟩ := leviCivita_coordField_zero_one_mem_walkerNullDist O a ha x (X x)
  have hm0 : coordField O 0 x ∈ walkerNullDist O x := Submodule.subset_span (by simp)
  have hm1 : coordField O 1 x ∈ walkerNullDist O x := Submodule.subset_span (by simp)
  exact (walkerNullDist O x).add_mem
    ((walkerNullDist O x).add_mem ((walkerNullDist O x).smul_mem _ hc0)
      ((walkerNullDist O x).smul_mem _ hm0))
    ((walkerNullDist O x).add_mem ((walkerNullDist O x).smul_mem _ hc1)
      ((walkerNullDist O x).smul_mem _ hm1))

/-- `walkerNullDist O` is a Walker distribution for `walkerMetric O a ha`. -/
theorem isWalkerDistribution_walkerNullDist (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) :
    IsWalkerDistribution (walkerMetric O a ha) (walkerNullDist O) :=
  ⟨isContMDiffDistribution_walkerNullDist O,
    fun x _ hu _ hv ↦ walkerMetric_eq_zero_of_mem_walkerNullDist O a ha x hu hv,
    fun _ hU _ _ hY hYD _ hx ↦ leviCivita_mem_walkerNullDist O a ha hU hY hYD hx⟩

/-- **Every `walkerMetric O a ha` is a genuine four-dimensional Walker metric** of neutral
signature $(2, 2)$ admitting the parallel null two-plane distribution `walkerNullDist O`. -/
theorem isWalkerMetric_walkerMetric (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) :
    IsWalkerMetric (walkerMetric O a ha) :=
  ⟨walkerMetric_signature O a ha, walkerNullDist O, isWalkerDistribution_walkerNullDist O a ha⟩

/-- Every global `walkerMetricUniv a ha` is a Walker metric. -/
theorem isWalkerMetric_walkerMetricUniv (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiff ℝ ∞ a) :
    IsWalkerMetric (walkerMetricUniv a ha) :=
  isWalkerMetric_walkerMetric ⊤ a ha.contDiffOn

/-! ### 5. Geodesic ODE system of the Walker metric -/

/-- The four-component second-order geodesic ODE system of the Walker metric $g_a$ at parameter
$t \in \mathbb{R}$ for an ambient curve $x : \mathbb{R} \to (\mathrm{Fin}\,4 \to \mathbb{R})$. -/
def IsWalkerGeodesicODE (a : (Fin 4 → ℝ) → ℝ) (x : ℝ → (Fin 4 → ℝ)) (t : ℝ) : Prop :=
  deriv (deriv (fun s ↦ x s 0)) t +
      pderiv1 a 0 (x t) * deriv (fun s ↦ x s 0) t * deriv (fun s ↦ x s 2) t +
      pderiv1 a 1 (x t) * deriv (fun s ↦ x s 1) t * deriv (fun s ↦ x s 2) t +
      (1 / 2) * (a (x t) * pderiv1 a 0 (x t) + pderiv1 a 2 (x t)) *
        deriv (fun s ↦ x s 2) t * deriv (fun s ↦ x s 2) t +
      pderiv1 a 3 (x t) * deriv (fun s ↦ x s 2) t * deriv (fun s ↦ x s 3) t +
      (1 / 2) * (a (x t) * pderiv1 a 0 (x t) - pderiv1 a 2 (x t)) *
        deriv (fun s ↦ x s 3) t * deriv (fun s ↦ x s 3) t = 0 ∧
    deriv (deriv (fun s ↦ x s 1)) t +
      pderiv1 a 0 (x t) * deriv (fun s ↦ x s 0) t * deriv (fun s ↦ x s 3) t +
      pderiv1 a 1 (x t) * deriv (fun s ↦ x s 1) t * deriv (fun s ↦ x s 3) t +
      (1 / 2) * (a (x t) * pderiv1 a 1 (x t) - pderiv1 a 3 (x t)) *
        deriv (fun s ↦ x s 2) t * deriv (fun s ↦ x s 2) t +
      pderiv1 a 2 (x t) * deriv (fun s ↦ x s 2) t * deriv (fun s ↦ x s 3) t +
      (1 / 2) * (a (x t) * pderiv1 a 1 (x t) + pderiv1 a 3 (x t)) *
        deriv (fun s ↦ x s 3) t * deriv (fun s ↦ x s 3) t = 0 ∧
    deriv (deriv (fun s ↦ x s 2)) t -
      (1 / 2) * pderiv1 a 0 (x t) * deriv (fun s ↦ x s 2) t * deriv (fun s ↦ x s 2) t -
      (1 / 2) * pderiv1 a 0 (x t) * deriv (fun s ↦ x s 3) t * deriv (fun s ↦ x s 3) t = 0 ∧
    deriv (deriv (fun s ↦ x s 3)) t -
      (1 / 2) * pderiv1 a 1 (x t) * deriv (fun s ↦ x s 2) t * deriv (fun s ↦ x s 2) t -
      (1 / 2) * pderiv1 a 1 (x t) * deriv (fun s ↦ x s 3) t * deriv (fun s ↦ x s 3) t = 0

theorem isWalkerGeodesicODE_def (a : (Fin 4 → ℝ) → ℝ) (x : ℝ → (Fin 4 → ℝ)) (t : ℝ) :
    IsWalkerGeodesicODE a x t ↔
      deriv (deriv (fun s ↦ x s 0)) t +
          pderiv1 a 0 (x t) * deriv (fun s ↦ x s 0) t * deriv (fun s ↦ x s 2) t +
          pderiv1 a 1 (x t) * deriv (fun s ↦ x s 1) t * deriv (fun s ↦ x s 2) t +
          (1 / 2) * (a (x t) * pderiv1 a 0 (x t) + pderiv1 a 2 (x t)) *
            deriv (fun s ↦ x s 2) t * deriv (fun s ↦ x s 2) t +
          pderiv1 a 3 (x t) * deriv (fun s ↦ x s 2) t * deriv (fun s ↦ x s 3) t +
          (1 / 2) * (a (x t) * pderiv1 a 0 (x t) - pderiv1 a 2 (x t)) *
            deriv (fun s ↦ x s 3) t * deriv (fun s ↦ x s 3) t = 0 ∧
        deriv (deriv (fun s ↦ x s 1)) t +
          pderiv1 a 0 (x t) * deriv (fun s ↦ x s 0) t * deriv (fun s ↦ x s 3) t +
          pderiv1 a 1 (x t) * deriv (fun s ↦ x s 1) t * deriv (fun s ↦ x s 3) t +
          (1 / 2) * (a (x t) * pderiv1 a 1 (x t) - pderiv1 a 3 (x t)) *
            deriv (fun s ↦ x s 2) t * deriv (fun s ↦ x s 2) t +
          pderiv1 a 2 (x t) * deriv (fun s ↦ x s 2) t * deriv (fun s ↦ x s 3) t +
          (1 / 2) * (a (x t) * pderiv1 a 1 (x t) + pderiv1 a 3 (x t)) *
            deriv (fun s ↦ x s 3) t * deriv (fun s ↦ x s 3) t = 0 ∧
        deriv (deriv (fun s ↦ x s 2)) t -
          (1 / 2) * pderiv1 a 0 (x t) * deriv (fun s ↦ x s 2) t * deriv (fun s ↦ x s 2) t -
          (1 / 2) * pderiv1 a 0 (x t) * deriv (fun s ↦ x s 3) t * deriv (fun s ↦ x s 3) t = 0 ∧
        deriv (deriv (fun s ↦ x s 3)) t -
          (1 / 2) * pderiv1 a 1 (x t) * deriv (fun s ↦ x s 2) t * deriv (fun s ↦ x s 2) t -
          (1 / 2) * pderiv1 a 1 (x t) * deriv (fun s ↦ x s 3) t * deriv (fun s ↦ x s 3) t = 0 := by
  rfl

private theorem contMDiffOn_opens_curve_iff (O : Opens (Fin 4 → ℝ)) (γ : ℝ → O) (s : Set ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 4 → ℝ) 2 γ s ↔ ContDiffOn ℝ 2 (Subtype.val ∘ γ) s := by
  constructor
  · intro hγ
    exact contMDiffOn_iff_contDiffOn.mp (contMDiff_subtype_val.comp_contMDiffOn hγ)
  · intro hγ t ht
    rw [contMDiffWithinAt_iff]
    refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr
      (hγ t ht).continuousWithinAt, ?_⟩
    have hext : extChartAt 𝓘(ℝ, Fin 4 → ℝ) (γ t) ∘ γ ∘ (extChartAt 𝓘(ℝ, ℝ) t).symm =
        Subtype.val ∘ γ := by
      funext r
      rw [Function.comp_apply, Function.comp_apply, extChartAt_opens_apply]; simp
    have hs' : (extChartAt 𝓘(ℝ, ℝ) t).symm ⁻¹' s ∩ range 𝓘(ℝ, ℝ) = s := by simp
    have ht' : extChartAt 𝓘(ℝ, ℝ) t t = t := by simp
    rw [hext, hs', ht']
    exact hγ t ht

private theorem christoffelMap_walkerMetric_apply (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (p : O) (v u : Fin 4 → ℝ) :
    TauCeti.Manifold.christoffelMap (finBasis ℝ (Fin 4 → ℝ))
        ((walkerMetric O a ha).leviCivitaConnection.isCovariantDerivativeOn
          (s := (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) p).baseSet))
        p v u =
      fun k : Fin 4 ↦ ∑ i : Fin 4, ∑ j : Fin 4, u i * v j * walkerChristoffel a p.1 i j k := by
  let E := Fin 4 → ℝ
  let cov := (walkerMetric O a ha).leviCivitaConnection
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : O → Type _) p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt E _ p
  have hsingle (i j : Fin 4) :
      TauCeti.Manifold.christoffelMap (finBasis ℝ E)
          (cov.isCovariantDerivativeOn (s := e.baseSet)) p (Pi.single j 1) (Pi.single i 1) =
        ∑ k : Fin 4, walkerChristoffel a p.1 i j k • Pi.single k 1 := by
    have hsym := TauCeti.Manifold.covariantDerivative_symm_apply_symm (I := 𝓘(ℝ, E))
      (finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet)) hp
      (Pi.single j 1) (Pi.single i 1)
    have heq : ∀ᶠ y in 𝓝 p, e.symm y (Pi.single j 1) = coordField O j y := by
      filter_upwards [e.open_baseSet.mem_nhds hp,
        TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
          (I := 𝓘(ℝ, E)) p] with y hy htriv
      apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) y).injective
      rw [← e.symmL_apply (R := ℝ) hy, htriv, TangentBundle.symmL_model_space,
        tangentSpaceOpenEquiv_coordField]
      rfl
    have h1 : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
        (T% (fun y ↦ e.symm y (Pi.single j 1))) p :=
      TangentBundle.mdifferentiableAt_trivializationAt_symm_apply p (Pi.single j 1)
    have h2 : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% (coordField O j)) p :=
      mdifferentiableAt_coordField O j p
    have hcongr := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq h1 h2 Filter.univ_mem heq
    have hself (w : E) : e.symm p w = (openTangentToModel O p).symm w := by
      apply (openTangentToModel O p).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, ← e.symmL_apply (R := ℝ) hp]
      have htriv :=
        (TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
          (I := 𝓘(ℝ, E)) p).self_of_nhds w
      rw [openTangentToModel_eq, htriv, TangentBundle.symmL_model_space]
      rfl
    rw [hcongr, hself (Pi.single i 1)] at hsym
    change cov (coordField O j) p (coordField O i p) = _ at hsym
    rw [leviCivita_coordField, hself] at hsym
    have hsym' := congrArg (openTangentToModel O p) hsym
    rw [ContinuousLinearEquiv.apply_symm_apply, map_sum] at hsym'
    rw [← hsym']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, openTangentToModel_coordField]
  have hv : v = ∑ j : Fin 4, v j • Pi.single j (1 : ℝ) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  have hu : u = ∑ i : Fin 4, u i • Pi.single i (1 : ℝ) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  let Γ := TauCeti.Manifold.christoffelMap (finBasis ℝ E)
    (cov.isCovariantDerivativeOn (s := e.baseSet)) p
  change Γ v u = _
  conv_lhs => rw [hv, hu]
  simp only [map_sum, sum_apply, map_smul, smul_apply, Γ, hsingle, Finset.smul_sum, smul_smul]
  dsimp only [E]
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [walkerChristoffel_comm]
  ring

private theorem deriv_coord_eq {x : ℝ → (Fin 4 → ℝ)} {s : Set ℝ} (hs : IsOpen s)
    (hx : ContDiffOn ℝ 2 x s) {t : ℝ} (ht : t ∈ s) (k : Fin 4) :
    (deriv x t) k = deriv (fun r ↦ x r k) t ∧
      (deriv (deriv x) t) k = deriv (deriv (fun r ↦ x r k)) t := by
  have hd_near : ∀ᶠ r in 𝓝 t, DifferentiableAt ℝ x r := by
    filter_upwards [hs.mem_nhds ht] with r hr
    exact ((hx.contDiffAt (hs.mem_nhds hr)).of_le one_le_two).differentiableAt one_ne_zero
  have hd1 (r : ℝ) (hr : DifferentiableAt ℝ x r) : (deriv x r) k = deriv (fun u ↦ x u k) r :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).hasFDerivAt.comp
      r hr.hasFDerivAt).hasDerivAt.deriv).symm
  have hdx : DifferentiableAt ℝ (deriv x) t :=
    ((hx.deriv_of_isOpen hs (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).contDiffAt
      (hs.mem_nhds ht)).differentiableAt one_ne_zero
  have h2a : (deriv (deriv x) t) k = deriv (fun r ↦ (deriv x r) k) t :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).hasFDerivAt.comp
      t hdx.hasFDerivAt).hasDerivAt.deriv).symm
  exact ⟨hd1 t hd_near.self_of_nhds,
    h2a.trans (Filter.EventuallyEq.deriv_eq (hd_near.mono hd1))⟩

private theorem walkerGeodesicODE_iff_sum (a : (Fin 4 → ℝ) → ℝ) (x : ℝ → (Fin 4 → ℝ)) (t : ℝ)
    (hc : ∀ k : Fin 4, deriv x t k = deriv (fun r ↦ x r k) t)
    (hcc : ∀ k : Fin 4, deriv (deriv x) t k = deriv (deriv (fun r ↦ x r k)) t) :
    (deriv (deriv x) t +
        (fun k : Fin 4 ↦ ∑ i : Fin 4, ∑ j : Fin 4,
          deriv x t i * deriv x t j * walkerChristoffel a (x t) i j k) = 0) ↔
      IsWalkerGeodesicODE a x t := by
  have hiff : (deriv (deriv x) t +
      (fun k : Fin 4 ↦ ∑ i : Fin 4, ∑ j : Fin 4,
        deriv x t i * deriv x t j * walkerChristoffel a (x t) i j k) = 0) ↔
      (deriv (deriv x) t 0 + ∑ i : Fin 4, ∑ j : Fin 4,
          deriv x t i * deriv x t j * walkerChristoffel a (x t) i j 0 = 0) ∧
      (deriv (deriv x) t 1 + ∑ i : Fin 4, ∑ j : Fin 4,
          deriv x t i * deriv x t j * walkerChristoffel a (x t) i j 1 = 0) ∧
      (deriv (deriv x) t 2 + ∑ i : Fin 4, ∑ j : Fin 4,
          deriv x t i * deriv x t j * walkerChristoffel a (x t) i j 2 = 0) ∧
      (deriv (deriv x) t 3 + ∑ i : Fin 4, ∑ j : Fin 4,
          deriv x t i * deriv x t j * walkerChristoffel a (x t) i j 3 = 0) :=
    ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩,
      fun ⟨h0, h1, h2, h3⟩ ↦ funext fun k ↦ by fin_cases k <;> assumption⟩
  rw [hiff, isWalkerGeodesicODE_def]
  simp only [Fin.sum_univ_four, hcc, hc, walkerChristoffel, Matrix.cons_val]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨by linear_combination h0, by linear_combination h1,
    by linear_combination h2, by linear_combination h3⟩,
    fun ⟨e0, e1, e2, e3⟩ ↦ ⟨by linear_combination e0, by linear_combination e1,
      by linear_combination e2, by linear_combination e3⟩⟩

/-- **Characterization of pseudo-Riemannian geodesics of $g_a$ on open intervals/sets.** A curve
$\gamma : \mathbb{R} \to O$ is a pseudo-Riemannian geodesic of `walkerMetric O a ha` on an open set
$s \subseteq \mathbb{R}$ if and only if its coordinate curve $\mathrm{Subtype.val} \circ \gamma$ is
$C^2$ on $s$ and satisfies `IsWalkerGeodesicODE` at every $t \in s$. -/
theorem isPseudoGeodesicCurveOn_walkerMetric_iff (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) {s : Set ℝ} (hs : IsOpen s) (γ : ℝ → O) :
    (walkerMetric O a ha).IsPseudoGeodesicCurveOn γ s ↔
      ContDiffOn ℝ 2 (Subtype.val ∘ γ) s ∧
        ∀ t ∈ s, IsWalkerGeodesicODE a (Subtype.val ∘ γ) t := by
  rw [(walkerMetric O a ha).isPseudoGeodesicCurveOn_iff_chart hs.uniqueDiffOn,
    contMDiffOn_opens_curve_iff]
  refine and_congr_right fun hγ ↦ forall₂_congr fun t ht ↦ ?_
  have hext : extChartAt 𝓘(ℝ, Fin 4 → ℝ) (γ t) ∘ γ = Subtype.val ∘ γ :=
    funext fun r ↦ extChartAt_opens_apply O (γ t) (γ r)
  have hd1 : derivWithin (Subtype.val ∘ γ) s =ᶠ[𝓝 t] deriv (Subtype.val ∘ γ) := by
    filter_upwards [hs.mem_nhds ht] with r hr
    exact derivWithin_of_mem_nhds (hs.mem_nhds hr)
  have hd2 : derivWithin (derivWithin (Subtype.val ∘ γ) s) s t =
      deriv (deriv (Subtype.val ∘ γ)) t := by
    rw [derivWithin_of_mem_nhds (hs.mem_nhds ht)]; exact hd1.deriv_eq
  rw [hext, hd2, hd1.self_of_nhds, christoffelMap_walkerMetric_apply]
  exact walkerGeodesicODE_iff_sum a (Subtype.val ∘ γ) t
    (fun k ↦ (deriv_coord_eq hs hγ ht k).1) (fun k ↦ (deriv_coord_eq hs hγ ht k).2)

/-- **All-time geodesic ODE characterization** for `walkerMetric O a ha`. -/
theorem isPseudoGeodesicCurve_walkerMetric_iff (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (γ : ℝ → O) :
    (walkerMetric O a ha).IsPseudoGeodesicCurve γ ↔
      ContDiff ℝ 2 (Subtype.val ∘ γ) ∧
        ∀ t : ℝ, IsWalkerGeodesicODE a (Subtype.val ∘ γ) t := by
  rw [← TauCeti.Manifold.ContMDiffNondegenerateMetric.isPseudoGeodesicCurveOn_univ,
    isPseudoGeodesicCurveOn_walkerMetric_iff O a ha isOpen_univ γ, contDiffOn_univ]
  simp

end Papers.arxiv_2410_06445

end
