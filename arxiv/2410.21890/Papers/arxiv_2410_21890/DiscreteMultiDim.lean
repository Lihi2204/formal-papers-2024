module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Kai Hinzmann, Siegfried
   Müller, and Ferdinand Thein, "Numerical Boundary Control of Multi-Dimensional Hyperbolic
   Equations", arXiv:2410.21890 (v1), https://arxiv.org/abs/2410.21890. Original paper copyright
   (c) 2024 Michael Herty, Kai Hinzmann, Siegfried Müller, and Ferdinand Thein, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2410_21890.ViscousDiffusion

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor

/-!
# Multi-Dimensional Dimensional-Splitting Discretization and Stage Residuals

Formalization of the multi-dimensional inviscid scalar IBVP on a rectangular box, uniform Cartesian
discretization, dimensional-splitting three-point finite-volume scheme, discrete monotonicity and
multi-step boundedness under CFL, separable exponential weights, Fubini slice Lyapunov
decomposition, and directional Taylor--Lagrange stage residuals of Herty, Hinzmann, Müller, and
Thein (`arXiv:2410.21890v1`, Sections 2.2 and 3.2). The directional dissipation recursion,
multi-dimensional decay theorems, counterexamples, and Section 4.2 quadrature / EoC identities live
in `Papers.arxiv_2410_21890.DiscreteMultiDimDecay` and
`Papers.arxiv_2410_21890.DiscreteMultiDimBenchmark`.

## Main declarations

* `Papers.arxiv_2410_21890.isScalarIBVPSolutionMD`,
  `Papers.arxiv_2410_21890.isScalarIBVPSolutionMD_traveling_wave`: classical solution predicate
  for the multi-dimensional inviscid scalar IBVP on `boxDomain` with inflow Dirichlet boundary
  control on `viscousInflowBoundary`, plus smooth traveling-wave solutions.
* `Papers.arxiv_2410_21890.meshWidthMD`, `Papers.arxiv_2410_21890.cellFaceCoord`,
  `Papers.arxiv_2410_21890.cellCenterCoord`, `Papers.arxiv_2410_21890.cellCenterPoint`,
  `Papers.arxiv_2410_21890.cellBox`, `Papers.arxiv_2410_21890.cellVol`,
  `Papers.arxiv_2410_21890.cellBox_subset_boxDomain`,
  `Papers.arxiv_2410_21890.sum_cellVol_eq_volume_boxDomain`: uniform mesh widths $\Delta x_k$,
  cell faces, cell centers, open grid cells $V_{\mathbf{j}}$, cell volume $|V|$, and volume
  partition of `boxDomain`.
* `Papers.arxiv_2410_21890.interiorBox`, `Papers.arxiv_2410_21890.extendedBox`,
  `Papers.arxiv_2410_21890.ghostLeft`, `Papers.arxiv_2410_21890.ghostRight`,
  `Papers.arxiv_2410_21890.cellAvgMD`: interior index box $\mathcal{J}$, ghost-extended index box
  $\mathcal{J}^+$, directional ghost sets $\mathcal{E}_L^k$ and $\mathcal{E}_R^k$, and cell-average
  initial projection.
* `Papers.arxiv_2410_21890.courantRatioMD`, `Papers.arxiv_2410_21890.satisfiesCFLMD`,
  `Papers.arxiv_2410_21890.one_sub_div_mul_pos`: directional mesh ratios
  $\lambda_k = \Delta t / \Delta x_k$, multi-dimensional CFL condition, and sub-step positivity
  $1 - (C_L / d)\Delta t > 0$.
* `Papers.arxiv_2410_21890.splitUpdate`, `Papers.arxiv_2410_21890.fillGhostDir`,
  `Papers.arxiv_2410_21890.wStage`, `Papers.arxiv_2410_21890.splitUpdate_mem_Icc_of_cfl`,
  `Papers.arxiv_2410_21890.wStage_mem_Icc_of_cfl`: directional three-point finite-volume update,
  ghost-cell boundary assignment, full executable dimensional-splitting stage sequence, and
  single-step and multi-step discrete maximum-minimum bounds under CFL.
* `Papers.arxiv_2410_21890.separableMu`, `Papers.arxiv_2410_21890.discLyapunovMD`,
  `Papers.arxiv_2410_21890.sliceLyapunovMD`,
  `Papers.arxiv_2410_21890.discLyapunovMD_eq_sum_slice`: separable Lyapunov weight
  $\mu(\mathbf{x}) = \sum_k \mu_k(x_k)$, multi-dimensional discrete Lyapunov functional
  $\mathcal{L}^{n,k}$, one-dimensional slice functional $\mathcal{L}^{n,k}_{\mathbf{j}|_k}$, and
  Fubini slice decomposition.
* `Papers.arxiv_2410_21890.taylorXiPlus`, `Papers.arxiv_2410_21890.taylorXiMinus`,
  `Papers.arxiv_2410_21890.stageResidualMDWithXi`,
  `Papers.arxiv_2410_21890.stageResidualMD`: canonical Lagrange remainder nodes and directional
  stage residuals $\mathcal{R}^{n,k}$.
* `Papers.arxiv_2410_21890.sep_mu_satisfies_continuous_pde`: separable directional weight
  derivatives $a_k \mu_k'(x_k) = -C_L / d$ imply $\sum_k a_k \partial_{x_k}\mu(\mathbf{x}) = -C_L$.

## Source correspondence

* Section 2.2, Scalar IBVP, `\label{eq:disc_Lyapunov-multid}`:
  `isScalarIBVPSolutionMD`, `isScalarIBVPSolutionMD_traveling_wave`, `meshWidthMD`,
  `cellCenterCoord`, `cellBox`, `cellVol`, `cellBox_subset_boxDomain`,
  `sum_cellVol_eq_volume_boxDomain`, `interiorBox`, `extendedBox`, `ghostLeft`, `ghostRight`,
  `cellAvgMD`, `satisfiesCFLMD`, `splitUpdate`, `fillGhostDir`, `wStage`, `discLyapunovMD`.
* Section 2.2 (`\label{eq:Bed_delta_t-multid}`,
  `\label{eq:discr_Bed_mu-multid}` with coordinate index $k = 1, \dots, d$ as used in Section
  3.2) and Section 3.2:
  `one_sub_div_mul_pos`, `separableMu`, `sliceLyapunovMD`, `discLyapunovMD_eq_sum_slice`,
  `taylorXiPlus`, `taylorXiMinus`, `stageResidualMDWithXi`, `stageResidualMD`.
* Section 2.2 remarks (boundedness under CFL and consistency of separable $\mu$, lines 776–787):
  `splitUpdate_mem_Icc_of_cfl`, `wStage_mem_Icc_of_cfl`, `sep_mu_satisfies_continuous_pde`.

## Formalization Notes

None in this module; see `DiscreteMultiDimDecay.lean` and `DiscreteMultiDimBenchmark.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2410_21890

open MeasureTheory Set
open scoped BigOperators

section MeshAndScheme

variable {d : ℕ}

/-- Classical solution predicate for the multi-dimensional inviscid scalar advection
initial-boundary value problem on $[0, T) \times \Omega$ ($\Omega = \prod_{k=1}^d
[\overline{a}_k, \overline{b}_k]$) with non-vanishing advection vector `∀ k, a k ≠ 0`, initial data
`w 0 x = w₀ x` on `boxDomain`, and inflow Dirichlet control `w t x = u t x` on
`viscousInflowBoundary`. -/
def isScalarIBVPSolutionMD (aBar bBar a : Fin d → ℝ) (T : ℝ)
    (w₀ : (Fin d → ℝ) → ℝ) (u w : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  (∀ k, aBar k < bBar k) ∧
    (∀ k, a k ≠ 0) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
      deriv (w · x) t + ∑ k : Fin d, a k * spatialPartial k (w t) x = 0) ∧
    (∀ x ∈ boxDomain aBar bBar, w 0 x = w₀ x) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ x ∈ viscousInflowBoundary aBar bBar a, w t x = u t x)

@[simp]
theorem isScalarIBVPSolutionMD_iff (aBar bBar a : Fin d → ℝ) (T : ℝ)
    (w₀ : (Fin d → ℝ) → ℝ) (u w : ℝ → (Fin d → ℝ) → ℝ) :
    isScalarIBVPSolutionMD aBar bBar a T w₀ u w ↔
      (∀ k, aBar k < bBar k) ∧
        (∀ k, a k ≠ 0) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
          deriv (w · x) t + ∑ k : Fin d, a k * spatialPartial k (w t) x = 0) ∧
        (∀ x ∈ boxDomain aBar bBar, w 0 x = w₀ x) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ x ∈ viscousInflowBoundary aBar bBar a, w t x = u t x) :=
  Iff.rfl

/-- Any differentiable profile `f : ℝ → ℝ` transported along coordinate `k₀` defines a classical
solution $w(t, \mathbf{x}) = f(x_{k_0} - a_{k_0} t)$ of `isScalarIBVPSolutionMD` when paired with
its inflow boundary trace. -/
theorem isScalarIBVPSolutionMD_traveling_wave {aBar bBar a : Fin d → ℝ}
    (hab : ∀ k, aBar k < bBar k) (ha : ∀ k, a k ≠ 0) (T : ℝ) (k₀ : Fin d)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    isScalarIBVPSolutionMD aBar bBar a T (fun x ↦ f (x k₀))
      (fun t x ↦ f (x k₀ - a k₀ * t)) (fun t x ↦ f (x k₀ - a k₀ * t)) := by
  refine ⟨hab, ha, fun t _ x _ ↦ ?_, fun x _ ↦ by simp, fun _ _ _ _ ↦ rfl⟩
  have hdt : HasDerivAt (fun s ↦ f (x k₀ - a k₀ * s)) (deriv f (x k₀ - a k₀ * t) * (-a k₀)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (-a k₀) * s + x k₀) (-a k₀) t := by
      have h := ((hasDerivAt_id t).const_mul (-a k₀)).add_const (x k₀)
      rwa [mul_one] at h
    have hlin : HasDerivAt (fun s ↦ x k₀ - a k₀ * s) (-a k₀) t :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by ring)
    exact (hf (x k₀ - a k₀ * t)).hasDerivAt.comp t hlin
  have hdx : ∀ k : Fin d,
      spatialPartial k (fun y : Fin d → ℝ ↦ f (y k₀ - a k₀ * t)) x =
        if k = k₀ then deriv f (x k₀ - a k₀ * t) else 0 := by
    intro k
    let pk₀ : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k₀
    have hlin : HasFDerivAt (fun y : Fin d → ℝ ↦ y k₀ - a k₀ * t) pk₀ x :=
      (pk₀.hasFDerivAt (x := x)).sub_const (a k₀ * t)
    have hcomp := ((hf (x k₀ - a k₀ * t)).hasDerivAt.comp_hasFDerivAt x hlin).fderiv
    have happ := DFunLike.congr_fun hcomp (Pi.single k 1)
    rw [spatialPartial_def]
    change (fderiv ℝ (f ∘ fun y : Fin d → ℝ ↦ y k₀ - a k₀ * t) x) (Pi.single k 1) = _
    rw [happ]
    by_cases hkk₀ : k = k₀
    · subst hkk₀
      simp [pk₀]
    · simp [pk₀, hkk₀]
  rw [hdt.deriv]
  simp only [hdx, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Uniform mesh width $\Delta x_k = (\bar{b}_k - \bar{a}_k) / M_k$ in coordinate direction $k$. -/
noncomputable def meshWidthMD (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (k : Fin d) : ℝ :=
  (bBar k - aBar k) / (M k : ℝ)

lemma meshWidthMD_def (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (k : Fin d) :
    meshWidthMD aBar bBar M k = (bBar k - aBar k) / (M k : ℝ) :=
  rfl

lemma meshWidthMD_pos {aBar bBar : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, aBar k < bBar k) (hM : ∀ k, 0 < M k) (k : Fin d) :
    0 < meshWidthMD aBar bBar M k :=
  div_pos (sub_pos.mpr (hab k)) (Nat.cast_pos.mpr (hM k))

/-- Cell interface coordinate $x_{j - 1/2}^k = \bar{a}_k + (j - 1)\Delta x_k$ along
direction $k$. -/
noncomputable def cellFaceCoord (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (k : Fin d) (j : ℕ) :
    ℝ :=
  aBar k + ((j : ℝ) - 1) * meshWidthMD aBar bBar M k

/-- Cell center coordinate $x_j^k = \bar{a}_k + (j - 1/2)\Delta x_k$ along direction $k$. -/
noncomputable def cellCenterCoord (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (k : Fin d)
    (j : ℕ) : ℝ :=
  aBar k + ((j : ℝ) - 1 / 2) * meshWidthMD aBar bBar M k

lemma cellCenterCoord_def (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (k : Fin d) (j : ℕ) :
    cellCenterCoord aBar bBar M k j = aBar k + ((j : ℝ) - 1 / 2) * meshWidthMD aBar bBar M k :=
  rfl

/-- Each cell center $x_j^k$ is the midpoint of the interfaces $x_{j-1/2}^k$ and $x_{j+1/2}^k$. -/
theorem cellCenterCoord_eq_midpoint (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (k : Fin d) (j : ℕ) :
    cellCenterCoord aBar bBar M k j =
      (cellFaceCoord aBar bBar M k j + cellFaceCoord aBar bBar M k (j + 1)) / 2 := by
  simp only [cellCenterCoord, cellFaceCoord, Nat.cast_add, Nat.cast_one]
  ring

lemma cellCenterCoord_succ (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (k : Fin d) (j : ℕ) :
    cellCenterCoord aBar bBar M k (j + 1) =
      cellCenterCoord aBar bBar M k j + meshWidthMD aBar bBar M k := by
  simp only [cellCenterCoord, Nat.cast_add, Nat.cast_one]
  ring

/-- Multi-dimensional cell center $\mathbf{x}_{\mathbf{j}} = (x_{j_1}^1, \dots, x_{j_d}^d)$. -/
noncomputable def cellCenterPoint (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ)
    (j : Fin d → ℕ) : Fin d → ℝ :=
  fun k ↦ cellCenterCoord aBar bBar M k (j k)

@[simp]
lemma cellCenterPoint_apply (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (j : Fin d → ℕ) (k : Fin d) :
    cellCenterPoint aBar bBar M j k = cellCenterCoord aBar bBar M k (j k) :=
  rfl

/-- Open Cartesian grid cell $V_{\mathbf{j}} = \prod_{k=1}^d (x_{j_k - 1/2}^k, x_{j_k + 1/2}^k)$. -/
noncomputable def cellBox (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (j : Fin d → ℕ) :
    Set (Fin d → ℝ) :=
  Set.pi Set.univ fun k ↦
    Set.Ioo (cellFaceCoord aBar bBar M k (j k)) (cellFaceCoord aBar bBar M k (j k + 1))

/-- Uniform Cartesian cell volume $|V| = \prod_{k=1}^d \Delta x_k$. -/
noncomputable def cellVol (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) : ℝ :=
  ∏ k : Fin d, meshWidthMD aBar bBar M k

lemma cellVol_def (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) :
    cellVol aBar bBar M = ∏ k : Fin d, meshWidthMD aBar bBar M k :=
  rfl

lemma cellVol_pos {aBar bBar : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, aBar k < bBar k) (hM : ∀ k, 0 < M k) :
    0 < cellVol aBar bBar M :=
  Finset.prod_pos fun k _ ↦ meshWidthMD_pos hab hM k

/-- The Lebesgue volume of every Cartesian grid cell $V_{\mathbf{j}}$ equals `cellVol`. -/
theorem volume_real_cellBox {aBar bBar : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, aBar k < bBar k) (hM : ∀ k, 0 < M k) (j : Fin d → ℕ) :
    volume.real (cellBox aBar bBar M j) = cellVol aBar bBar M := by
  have hle : (fun k ↦ cellFaceCoord aBar bBar M k (j k)) ≤
      fun k ↦ cellFaceCoord aBar bBar M k (j k + 1) := by
    intro k
    have hdx := (meshWidthMD_pos hab hM k).le
    simp only [cellFaceCoord, Nat.cast_add, Nat.cast_one]
    linarith
  rw [Measure.real, cellBox, Real.volume_pi_Ioo_toReal hle, cellVol]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [cellFaceCoord, Nat.cast_add, Nat.cast_one]
  ring

/-- Interior multi-index box $\mathcal{J} = \prod_{k=1}^d \{1, \dots, M_k\}$. -/
def interiorBox (M : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun k ↦ Finset.Icc 1 (M k)

@[simp]
lemma mem_interiorBox_iff {M : Fin d → ℕ} {j : Fin d → ℕ} :
    j ∈ interiorBox M ↔ ∀ k, 1 ≤ j k ∧ j k ≤ M k := by
  simp [interiorBox, Fintype.mem_piFinset]

/-- Every interior grid cell $V_{\mathbf{j}}$ ($\mathbf{j} \in \mathcal{J}$) lies inside the
closed domain `boxDomain aBar bBar`. -/
theorem cellBox_subset_boxDomain {aBar bBar : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, aBar k < bBar k) (hM : ∀ k, 0 < M k)
    {j : Fin d → ℕ} (hj : j ∈ interiorBox M) :
    cellBox aBar bBar M j ⊆ boxDomain aBar bBar := by
  intro x hx
  rw [mem_boxDomain]
  intro k
  rcases mem_interiorBox_iff.mp hj k with ⟨h1, hMk⟩
  have hdx : 0 < meshWidthMD aBar bBar M k := meshWidthMD_pos hab hM k
  have hxk := hx k trivial
  simp only [cellFaceCoord, Set.mem_Ioo] at hxk
  have h1r : (0 : ℝ) ≤ (j k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (j k : ℝ) := Nat.one_le_cast.mpr h1
    linarith
  have hMr : ((j k + 1 : ℕ) : ℝ) - 1 ≤ (M k : ℝ) := by
    have hcast : (j k : ℝ) ≤ (M k : ℝ) := Nat.cast_le.mpr hMk
    push_cast
    linarith
  have hMk_ne : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM k).ne'
  have htop : aBar k + (M k : ℝ) * meshWidthMD aBar bBar M k = bBar k := by
    rw [meshWidthMD, mul_div_cancel₀ _ hMk_ne]
    ring
  refine ⟨by nlinarith [hxk.1], ?_⟩
  have hmul : (((j k + 1 : ℕ) : ℝ) - 1) * meshWidthMD aBar bBar M k ≤
      (M k : ℝ) * meshWidthMD aBar bBar M k :=
    mul_le_mul_of_nonneg_right hMr hdx.le
  linarith [hxk.2, htop]

/-- The total Lebesgue volume of all interior cells $\mathcal{J}$ equals the volume of
`boxDomain aBar bBar`. -/
theorem sum_cellVol_eq_volume_boxDomain {aBar bBar : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, aBar k < bBar k) (hM : ∀ k, 0 < M k) :
    ∑ j ∈ interiorBox M, volume.real (cellBox aBar bBar M j) =
      volume.real (boxDomain aBar bBar) := by
  simp_rw [volume_real_cellBox hab hM]
  rw [Finset.sum_const, nsmul_eq_mul, interiorBox, Fintype.card_piFinset]
  simp only [Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_prod, cellVol, ← Finset.prod_mul_distrib]
  have hprod : (∏ k : Fin d, (M k : ℝ) * meshWidthMD aBar bBar M k) =
      ∏ k : Fin d, (bBar k - aBar k) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hMk_ne : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM k).ne'
    rw [meshWidthMD, mul_div_cancel₀ _ hMk_ne]
  rw [hprod, Measure.real, boxDomain_eq_Icc, Real.volume_Icc_pi,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hab k).le)]

/-- Extended multi-index box $\mathcal{J}^+ = \prod_{k=1}^d \{0, \dots, M_k + 1\}$ with ghosts. -/
def extendedBox (M : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun k ↦ Finset.Icc 0 (M k + 1)

@[simp]
lemma mem_extendedBox_iff {M : Fin d → ℕ} {j : Fin d → ℕ} :
    j ∈ extendedBox M ↔ ∀ k, j k ≤ M k + 1 := by
  simp [extendedBox, Fintype.mem_piFinset]

/-- Left ghost multi-index set $\mathcal{E}_L^k$ along coordinate direction $k$. -/
def ghostLeft (M : Fin d → ℕ) (k : Fin d) : Set (Fin d → ℕ) :=
  {j | j k = 0 ∧ ∀ l ≠ k, 1 ≤ j l ∧ j l ≤ M l}

@[simp]
lemma mem_ghostLeft_iff {M : Fin d → ℕ} {k : Fin d} {j : Fin d → ℕ} :
    j ∈ ghostLeft M k ↔ j k = 0 ∧ ∀ l ≠ k, 1 ≤ j l ∧ j l ≤ M l :=
  Iff.rfl

/-- Right ghost multi-index set $\mathcal{E}_R^k$ along coordinate direction $k$. -/
def ghostRight (M : Fin d → ℕ) (k : Fin d) : Set (Fin d → ℕ) :=
  {j | j k = M k + 1 ∧ ∀ l ≠ k, 1 ≤ j l ∧ j l ≤ M l}

@[simp]
lemma mem_ghostRight_iff {M : Fin d → ℕ} {k : Fin d} {j : Fin d → ℕ} :
    j ∈ ghostRight M k ↔ j k = M k + 1 ∧ ∀ l ≠ k, 1 ≤ j l ∧ j l ≤ M l :=
  Iff.rfl

/-- Cell-average initial projection $w_{\mathbf{j}}^0 = |V|^{-1} \int_{V_{\mathbf{j}}} w_0$. -/
noncomputable def cellAvgMD (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ)
    (w₀ : (Fin d → ℝ) → ℝ) (j : Fin d → ℕ) : ℝ :=
  (cellVol aBar bBar M)⁻¹ * ∫ x in cellBox aBar bBar M j, w₀ x

lemma cellAvgMD_def (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ)
    (w₀ : (Fin d → ℝ) → ℝ) (j : Fin d → ℕ) :
    cellAvgMD aBar bBar M w₀ j = (cellVol aBar bBar M)⁻¹ * ∫ x in cellBox aBar bBar M j, w₀ x :=
  rfl

/-- Cell average of a constant initial profile equals that constant on every cell. -/
theorem cellAvgMD_const {aBar bBar : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, aBar k < bBar k) (hM : ∀ k, 0 < M k) (c : ℝ) (j : Fin d → ℕ) :
    cellAvgMD aBar bBar M (fun _ ↦ c) j = c := by
  rw [cellAvgMD, MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_cellBox hab hM j,
    ← mul_assoc, inv_mul_cancel₀ (cellVol_pos hab hM).ne', one_mul]

/-- Directional mesh ratio $\lambda_k = \Delta t / \Delta x_k$. -/
noncomputable def courantRatioMD (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (dt : ℝ)
    (k : Fin d) : ℝ :=
  dt / meshWidthMD aBar bBar M k

@[simp]
lemma courantRatioMD_apply (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (dt : ℝ) (k : Fin d) :
    courantRatioMD aBar bBar M dt k = dt / meshWidthMD aBar bBar M k :=
  rfl

lemma courantRatioMD_def (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (dt : ℝ) (k : Fin d) :
    courantRatioMD aBar bBar M dt k = dt / meshWidthMD aBar bBar M k :=
  rfl

/-- Multi-dimensional CFL condition $\max_k (\Delta t / \Delta x_k) |a_k| \le 1$. -/
def satisfiesCFLMD (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (dt : ℝ) (a : Fin d → ℝ) : Prop :=
  ∀ k : Fin d, courantRatioMD aBar bBar M dt k * |a k| ≤ 1

@[simp]
lemma satisfiesCFLMD_iff (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (dt : ℝ) (a : Fin d → ℝ) :
    satisfiesCFLMD aBar bBar M dt a ↔
      ∀ k : Fin d, courantRatioMD aBar bBar M dt k * |a k| ≤ 1 :=
  Iff.rfl

/-- Positivity of $1 - C_L \Delta t$ implies positivity of the directional decay factor
$1 - (C_L / d)\Delta t$ for every positive spatial dimension $d \ge 1$. -/
theorem one_sub_div_mul_pos (hd : 0 < d) {C_L dt : ℝ} (hCL : 0 < C_L) (hdt : 0 < dt)
    (hStep : 0 < 1 - C_L * dt) :
    0 < 1 - C_L / (d : ℝ) * dt := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hdiv : C_L / (d : ℝ) ≤ C_L := div_le_self hCL.le hd1
  have hmul : C_L / (d : ℝ) * dt ≤ C_L * dt := mul_le_mul_of_nonneg_right hdiv hdt.le
  linarith

/-- Directional three-point finite-volume update in viscous form along coordinate $k$. -/
noncomputable def splitUpdate (k : Fin d) (lam a q : Fin d → ℝ)
    (w : (Fin d → ℕ) → ℝ) (j : Fin d → ℕ) : ℝ :=
  w j - a k * lam k / 2 *
      (w (Function.update j k (j k + 1)) - w (Function.update j k (j k - 1))) +
    q k / 2 *
      (w (Function.update j k (j k - 1)) - 2 * w j + w (Function.update j k (j k + 1)))

lemma splitUpdate_def (k : Fin d) (lam a q : Fin d → ℝ)
    (w : (Fin d → ℕ) → ℝ) (j : Fin d → ℕ) :
    splitUpdate k lam a q w j =
      w j - a k * lam k / 2 *
          (w (Function.update j k (j k + 1)) - w (Function.update j k (j k - 1))) +
        q k / 2 *
          (w (Function.update j k (j k - 1)) - 2 * w j + w (Function.update j k (j k + 1))) :=
  rfl

/-- Monotonicity / discrete maximum-minimum bound for the three-point finite-volume update when
$|a_k \lambda_k| \le q_k \le 1$ (in particular Lax--Friedrichs $q_k = 1$ under the CFL bound). -/
theorem splitUpdate_mem_Icc_of_cfl (k : Fin d) {lam a q : Fin d → ℝ}
    (hvisc : |a k * lam k| ≤ q k) (hq1 : q k ≤ 1)
    {w : (Fin d → ℕ) → ℝ} {j : Fin d → ℕ} {m B : ℝ}
    (hmL : m ≤ w (Function.update j k (j k - 1))) (hmC : m ≤ w j)
    (hmR : m ≤ w (Function.update j k (j k + 1)))
    (hBL : w (Function.update j k (j k - 1)) ≤ B) (hBC : w j ≤ B)
    (hBR : w (Function.update j k (j k + 1)) ≤ B) :
    splitUpdate k lam a q w j ∈ Set.Icc m B := by
  rcases abs_le.mp hvisc with ⟨hl, hr⟩
  have hcL : 0 ≤ (q k + a k * lam k) / 2 := by linarith
  have hcC : 0 ≤ 1 - q k := by linarith
  have hcR : 0 ≤ (q k - a k * lam k) / 2 := by linarith
  have hconv : splitUpdate k lam a q w j =
      ((q k + a k * lam k) / 2) * w (Function.update j k (j k - 1)) +
        (1 - q k) * w j +
        ((q k - a k * lam k) / 2) * w (Function.update j k (j k + 1)) := by
    rw [splitUpdate]
    ring
  rw [hconv]
  constructor <;> nlinarith

/-- Ghost-cell boundary extension along coordinate direction $k$, prescribing inflow control
values and constant zero-gradient outflow extrapolation on $j_k = 0$ and $j_k = M_k + 1$. -/
noncomputable def fillGhostDir (M : Fin d → ℕ) (a : Fin d → ℝ) (k : Fin d)
    (uDir w : (Fin d → ℕ) → ℝ) (j : Fin d → ℕ) : ℝ :=
  if j k = 0 then
    if 0 < a k then uDir j else w (Function.update j k 1)
  else if j k = M k + 1 then
    if a k < 0 then uDir j else w (Function.update j k (M k))
  else
    w j

lemma fillGhostDir_eq_of_mem_interiorBox {M : Fin d → ℕ} (a : Fin d → ℝ) (k : Fin d)
    (uDir w : (Fin d → ℕ) → ℝ) {j : Fin d → ℕ} (hj : j ∈ interiorBox M) :
    fillGhostDir M a k uDir w j = w j := by
  rcases mem_interiorBox_iff.mp hj k with ⟨h1, h2⟩
  have hne0 : j k ≠ 0 := by omega
  have hneM : j k ≠ M k + 1 := by omega
  simp [fillGhostDir, hne0, hneM]

lemma fillGhostDir_ghostLeft {M : Fin d → ℕ} (hM : ∀ l, 0 < M l) {a : Fin d → ℝ} (k : Fin d)
    (ha : a k ≠ 0) (uDir w : (Fin d → ℕ) → ℝ) {j : Fin d → ℕ} (hj : j ∈ ghostLeft M k) :
    (0 < a k → fillGhostDir M a k uDir w j = uDir j) ∧
      (a k < 0 → fillGhostDir M a k uDir w j =
        fillGhostDir M a k uDir w (Function.update j k 1)) := by
  let _ := ha
  rcases hj with ⟨hj0, hjrest⟩
  have hupd_int : Function.update j k 1 ∈ interiorBox M := by
    rw [mem_interiorBox_iff]
    intro l
    by_cases hlk : l = k
    · subst hlk
      simp [Nat.succ_le_of_lt (hM l)]
    · simpa [hlk] using hjrest l hlk
  rw [fillGhostDir_eq_of_mem_interiorBox a k uDir w hupd_int]
  constructor
  · intro hpos
    simp [fillGhostDir, hj0, hpos]
  · intro hneg
    have hnpos : ¬ 0 < a k := not_lt.mpr hneg.le
    simp [fillGhostDir, hj0, hnpos]

lemma fillGhostDir_ghostRight {M : Fin d → ℕ} (hM : ∀ l, 0 < M l) {a : Fin d → ℝ} (k : Fin d)
    (ha : a k ≠ 0) (uDir w : (Fin d → ℕ) → ℝ) {j : Fin d → ℕ} (hj : j ∈ ghostRight M k) :
    (a k < 0 → fillGhostDir M a k uDir w j = uDir j) ∧
      (0 < a k → fillGhostDir M a k uDir w j =
        fillGhostDir M a k uDir w (Function.update j k (M k))) := by
  let _ := ha
  rcases hj with ⟨hjM, hjrest⟩
  have hne0 : j k ≠ 0 := by omega
  have hupd_int : Function.update j k (M k) ∈ interiorBox M := by
    rw [mem_interiorBox_iff]
    intro l
    by_cases hlk : l = k
    · subst hlk
      simp [Nat.succ_le_of_lt (hM l)]
    · simpa [hlk] using hjrest l hlk
  rw [fillGhostDir_eq_of_mem_interiorBox a k uDir w hupd_int]
  constructor
  · intro hneg
    simp [fillGhostDir, hjM, hneg]
  · intro hpos
    have hnneg : ¬ a k < 0 := not_lt.mpr hpos.le
    simp [fillGhostDir, hjM, hnneg]

/-- Internal raw directional stage sweep before attaching the next direction's ghost cells. -/
noncomputable def stageRawAux (M : Fin d → ℕ) (lam a q : Fin d → ℝ)
    (w₀ : (Fin d → ℕ) → ℝ) (uStep : Fin d → (Fin d → ℕ) → ℝ) :
    ℕ → (Fin d → ℕ) → ℝ
  | 0 => w₀
  | s + 1 =>
    if hs : s < d then
      splitUpdate ⟨s, hs⟩ lam a q
        (fillGhostDir M a ⟨s, hs⟩ (uStep ⟨s, hs⟩) (stageRawAux M lam a q w₀ uStep s))
    else
      stageRawAux M lam a q w₀ uStep s

/-- Internal start-of-step interior grid sequence generated across time steps $n \in \mathbb{N}$. -/
noncomputable def timeRaw (M : Fin d → ℕ) (lam a q : Fin d → ℝ)
    (wInit : (Fin d → ℕ) → ℝ) (u : ℕ → Fin d → (Fin d → ℕ) → ℝ) :
    ℕ → (Fin d → ℕ) → ℝ
  | 0 => wInit
  | n + 1 => stageRawAux M lam a q (timeRaw M lam a q wInit u n) (u n) d

/-- Full multi-dimensional dimensional-splitting stage sequence $w^{n,s}_{\mathbf{j}}$ for
$n \in \mathbb{N}$ and stage $s \in \{0, \dots, d\}$, with directional ghost cells filled prior
to each sweep $k$ and $w^{n,d} = w^{n+1,0}$. -/
noncomputable def wStage (M : Fin d → ℕ) (lam a q : Fin d → ℝ)
    (wInit : (Fin d → ℕ) → ℝ) (u : ℕ → Fin d → (Fin d → ℕ) → ℝ)
    (n : ℕ) (s : Fin (d + 1)) : (Fin d → ℕ) → ℝ :=
  if hs : (s : ℕ) < d then
    fillGhostDir M a ⟨s, hs⟩ (u n ⟨s, hs⟩)
      (stageRawAux M lam a q (timeRaw M lam a q wInit u n) (u n) s)
  else if hd : 0 < d then
    fillGhostDir M a ⟨0, hd⟩ (u (n + 1) ⟨0, hd⟩)
      (timeRaw M lam a q wInit u (n + 1))
  else
    timeRaw M lam a q wInit u (n + 1)

private lemma wStage_castSucc_eq (M : Fin d → ℕ) (lam a q : Fin d → ℝ)
    (wInit : (Fin d → ℕ) → ℝ) (u : ℕ → Fin d → (Fin d → ℕ) → ℝ)
    (n : ℕ) (k : Fin d) :
    wStage M lam a q wInit u n k.castSucc =
      fillGhostDir M a k (u n k)
        (stageRawAux M lam a q (timeRaw M lam a q wInit u n) (u n) k.1) := by
  have hklt : ((k.castSucc : Fin (d + 1)) : ℕ) < d := k.isLt
  unfold wStage
  rw [dite_eq_left hklt]
  rfl

/-- At $n = 0$ and stage $0$, `wStage` coincides with `wInit` on all interior cells. -/
theorem wStage_zero_zero_interior {M : Fin d → ℕ} (lam a q : Fin d → ℝ)
    (wInit : (Fin d → ℕ) → ℝ) (u : ℕ → Fin d → (Fin d → ℕ) → ℝ)
    {j : Fin d → ℕ} (hj : j ∈ interiorBox M) :
    wStage M lam a q wInit u 0 0 j = wInit j := by
  unfold wStage
  split_ifs with hs hd
  · rw [fillGhostDir_eq_of_mem_interiorBox _ _ _ _ hj]
    rfl
  · simp only [Fin.val_zero] at hs
    omega
  · have hd0 : d = 0 := by omega
    subst hd0
    rfl

/-- End-of-step stage `Fin.last d` equals next-step initial stage `0` everywhere. -/
@[simp]
theorem wStage_succ_zero (M : Fin d → ℕ) (lam a q : Fin d → ℝ)
    (wInit : (Fin d → ℕ) → ℝ) (u : ℕ → Fin d → (Fin d → ℕ) → ℝ) (n : ℕ) :
    wStage M lam a q wInit u (n + 1) 0 = wStage M lam a q wInit u n (Fin.last d) := by
  ext j
  unfold wStage
  by_cases hd : 0 < d
  · simp [hd, timeRaw, stageRawAux]
  · have hd0 : d = 0 := by omega
    subst hd0
    simp [timeRaw, stageRawAux]

/-- Each directional sweep of `wStage` satisfies the three-point update on all interior cells. -/
theorem wStage_succ_eq_splitUpdate {M : Fin d → ℕ} (lam a q : Fin d → ℝ)
    (wInit : (Fin d → ℕ) → ℝ) (u : ℕ → Fin d → (Fin d → ℕ) → ℝ)
    (n : ℕ) (k : Fin d) {j : Fin d → ℕ} (hj : j ∈ interiorBox M) :
    wStage M lam a q wInit u n k.succ j =
      splitUpdate k lam a q (wStage M lam a q wInit u n k.castSucc) j := by
  rw [wStage_castSucc_eq]
  unfold wStage
  split_ifs with hsucc hd
  · rw [fillGhostDir_eq_of_mem_interiorBox _ _ _ _ hj]
    simp only [Fin.val_succ, stageRawAux, k.isLt, dite_true, Fin.eta]
  · have hd_eq : d = k.1 + 1 := by
      have hk1 : k.1 + 1 ≤ d := k.isLt
      have hk2 : ¬ (k.1 + 1 < d) := by simpa using hsucc
      omega
    have hs_eq :
        stageRawAux M lam a q (timeRaw M lam a q wInit u n) (u n) d =
          stageRawAux M lam a q (timeRaw M lam a q wInit u n) (u n) (k.1 + 1) :=
      congrArg (stageRawAux M lam a q (timeRaw M lam a q wInit u n) (u n)) hd_eq
    rw [fillGhostDir_eq_of_mem_interiorBox _ _ _ _ hj, timeRaw, hs_eq]
    simp only [stageRawAux, k.isLt, dite_true, Fin.eta]
  · exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt) hd

/-- Pre-sweep stage `k.castSucc` of `wStage` satisfies the left ghost boundary condition. -/
theorem wStage_ghostLeft {M : Fin d → ℕ} (hM : ∀ l, 0 < M l) (lam : Fin d → ℝ)
    {a : Fin d → ℝ} (q : Fin d → ℝ) (wInit : (Fin d → ℕ) → ℝ)
    (u : ℕ → Fin d → (Fin d → ℕ) → ℝ) (n : ℕ) (k : Fin d) (ha : a k ≠ 0)
    {j : Fin d → ℕ} (hj : j ∈ ghostLeft M k) :
    (0 < a k → wStage M lam a q wInit u n k.castSucc j = u n k j) ∧
      (a k < 0 → wStage M lam a q wInit u n k.castSucc j =
        wStage M lam a q wInit u n k.castSucc (Function.update j k 1)) := by
  rw [wStage_castSucc_eq]
  exact fillGhostDir_ghostLeft hM k ha _ _ hj

/-- Pre-sweep stage `k.castSucc` of `wStage` satisfies the right ghost boundary condition. -/
theorem wStage_ghostRight {M : Fin d → ℕ} (hM : ∀ l, 0 < M l) (lam : Fin d → ℝ)
    {a : Fin d → ℝ} (q : Fin d → ℝ) (wInit : (Fin d → ℕ) → ℝ)
    (u : ℕ → Fin d → (Fin d → ℕ) → ℝ) (n : ℕ) (k : Fin d) (ha : a k ≠ 0)
    {j : Fin d → ℕ} (hj : j ∈ ghostRight M k) :
    (a k < 0 → wStage M lam a q wInit u n k.castSucc j = u n k j) ∧
      (0 < a k → wStage M lam a q wInit u n k.castSucc j =
        wStage M lam a q wInit u n k.castSucc (Function.update j k (M k))) := by
  rw [wStage_castSucc_eq]
  exact fillGhostDir_ghostRight hM k ha _ _ hj

private lemma fillGhostDir_mem_Icc_on_stencil {M : Fin d → ℕ} (hM : ∀ l, 0 < M l)
    (a : Fin d → ℝ) (k : Fin d) {uDir w : (Fin d → ℕ) → ℝ} {m B : ℝ}
    (hw : ∀ j ∈ interiorBox M, w j ∈ Set.Icc m B)
    (hu : ∀ j, uDir j ∈ Set.Icc m B)
    {j : Fin d → ℕ} (hj : j ∈ interiorBox M ∧ True ∨ j ∈ ghostLeft M k ∨ j ∈ ghostRight M k) :
    fillGhostDir M a k uDir w j ∈ Set.Icc m B := by
  rcases hj with ⟨hjI, _⟩ | hjL | hjR
  · rw [fillGhostDir_eq_of_mem_interiorBox a k uDir w hjI]
    exact hw j hjI
  · rcases hjL with ⟨hj0, hjrest⟩
    have h1 : Function.update j k 1 ∈ interiorBox M := by
      rw [mem_interiorBox_iff]
      intro l
      by_cases hlk : l = k
      · subst hlk; simp [Nat.succ_le_of_lt (hM l)]
      · simpa [hlk] using hjrest l hlk
    simp only [fillGhostDir, hj0, ↓reduceIte]
    split_ifs
    · exact hu j
    · exact hw _ h1
  · rcases hjR with ⟨hjM, hjrest⟩
    have hMk : Function.update j k (M k) ∈ interiorBox M := by
      rw [mem_interiorBox_iff]
      intro l
      by_cases hlk : l = k
      · subst hlk; simp [Nat.succ_le_of_lt (hM l)]
      · simpa [hlk] using hjrest l hlk
    simp only [fillGhostDir, hjM, Nat.succ_ne_zero, ↓reduceIte]
    split_ifs
    · exact hu j
    · exact hw _ hMk

/-- Multi-step discrete maximum-minimum bound for the dimensional-splitting trajectory `wStage`:
when $|a_k \lambda_k| \le q_k \le 1$ in every coordinate direction and both initial cell data and
inflow controls lie in $[m, B]$, every interior state $w^{n,s}_{\mathbf{j}}$ ($\mathbf{j} \in
\mathcal{J}$) remains in $[m, B]$ for all $n \in \mathbb{N}$ and all stages $s \in \{0, \dots, d\}$.
-/
theorem wStage_mem_Icc_of_cfl {M : Fin d → ℕ} (hM : ∀ l, 0 < M l)
    {lam a q : Fin d → ℝ} (hvisc : ∀ k, |a k * lam k| ≤ q k) (hq1 : ∀ k, q k ≤ 1)
    {wInit : (Fin d → ℕ) → ℝ} {u : ℕ → Fin d → (Fin d → ℕ) → ℝ} {m B : ℝ}
    (hw₀ : ∀ j ∈ interiorBox M, wInit j ∈ Set.Icc m B)
    (hu : ∀ n k j, u n k j ∈ Set.Icc m B)
    (n : ℕ) (s : Fin (d + 1)) {j : Fin d → ℕ} (hj : j ∈ interiorBox M) :
    wStage M lam a q wInit u n s j ∈ Set.Icc m B := by
  have hraw : ∀ (wStart : (Fin d → ℕ) → ℝ) (uStep : Fin d → (Fin d → ℕ) → ℝ),
      (∀ idx ∈ interiorBox M, wStart idx ∈ Set.Icc m B) →
      (∀ k idx, uStep k idx ∈ Set.Icc m B) →
      ∀ r idx, idx ∈ interiorBox M →
        stageRawAux M lam a q wStart uStep r idx ∈ Set.Icc m B := by
    intro wStart uStep hwS huS r
    induction r with
    | zero => exact hwS
    | succ r ihr =>
      intro idx hidx
      unfold stageRawAux
      split_ifs with hr
      · let k : Fin d := ⟨r, hr⟩
        have hidx_k := mem_interiorBox_iff.mp hidx
        have hL_mem : Function.update idx k (idx k - 1) ∈ interiorBox M ∧ True ∨
            Function.update idx k (idx k - 1) ∈ ghostLeft M k ∨
            Function.update idx k (idx k - 1) ∈ ghostRight M k := by
          by_cases hk1 : idx k = 1
          · refine Or.inr (Or.inl ⟨by simp [hk1], fun l hl ↦ by simpa [hl] using hidx_k l⟩)
          · refine Or.inl ⟨mem_interiorBox_iff.mpr fun l ↦ ?_, trivial⟩
            by_cases hlk : l = k
            · subst hlk
              have := hidx_k k
              simp only [Function.update_self]
              omega
            · simpa [hlk] using hidx_k l
        have hR_mem : Function.update idx k (idx k + 1) ∈ interiorBox M ∧ True ∨
            Function.update idx k (idx k + 1) ∈ ghostLeft M k ∨
            Function.update idx k (idx k + 1) ∈ ghostRight M k := by
          by_cases hkM : idx k = M k
          · refine Or.inr (Or.inr ⟨by simp [hkM], fun l hl ↦ by simpa [hl] using hidx_k l⟩)
          · refine Or.inl ⟨mem_interiorBox_iff.mpr fun l ↦ ?_, trivial⟩
            by_cases hlk : l = k
            · subst hlk
              have := hidx_k k
              simp only [Function.update_self]
              omega
            · simpa [hlk] using hidx_k l
        have hL := fillGhostDir_mem_Icc_on_stencil hM a k ihr (huS k) hL_mem
        have hC := fillGhostDir_mem_Icc_on_stencil hM a k ihr (huS k) (Or.inl ⟨hidx, trivial⟩)
        have hR := fillGhostDir_mem_Icc_on_stencil hM a k ihr (huS k) hR_mem
        exact splitUpdate_mem_Icc_of_cfl k (hvisc k) (hq1 k) hL.1 hC.1 hR.1 hL.2 hC.2 hR.2
      · exact ihr idx hidx
  have htime : ∀ p idx, idx ∈ interiorBox M →
      timeRaw M lam a q wInit u p idx ∈ Set.Icc m B := by
    intro p
    induction p with
    | zero => exact hw₀
    | succ p ihp => exact hraw _ _ ihp (hu p) d
  unfold wStage
  split_ifs with hs hd
  · rw [fillGhostDir_eq_of_mem_interiorBox _ _ _ _ hj]
    exact hraw _ _ (htime n) (hu n) s j hj
  · rw [fillGhostDir_eq_of_mem_interiorBox _ _ _ _ hj]
    exact htime (n + 1) j hj
  · exact htime (n + 1) j hj

end MeshAndScheme

section LyapunovAndResiduals

variable {d : ℕ}

/-- Separable exponential-weight exponent $\mu(\mathbf{x}) = \sum_{k=1}^d \mu_k(x_k)$. -/
def separableMu (μComp : Fin d → ℝ → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, μComp k (x k)

@[simp]
lemma separableMu_apply (μComp : Fin d → ℝ → ℝ) (x : Fin d → ℝ) :
    separableMu μComp x = ∑ k : Fin d, μComp k (x k) :=
  rfl

/-- Separable directional weight derivatives $a_k \mu_k'(x_k) = -C_L / d$ imply the multi-D
continuous Lyapunov PDE $\sum_{k=1}^d a_k \partial_{x_k}\mu(\mathbf{x}) = -C_L$. -/
theorem sep_mu_satisfies_continuous_pde (hd : 0 < d) {μ : (Fin d → ℝ) → ℝ}
    {μComp : Fin d → ℝ → ℝ} {a : Fin d → ℝ} {C_L : ℝ}
    (hMu : ∀ y, μ y = separableMu μComp y)
    (hDiff : ∀ k, Differentiable ℝ (μComp k))
    (hMuDeriv : ∀ k s, a k * deriv (μComp k) s = -(C_L / (d : ℝ)))
    (x : Fin d → ℝ) :
    ∑ k : Fin d, a k * deriv (fun s ↦ μ (Function.update x k s)) (x k) = -C_L := by
  have hcoord : ∀ k : Fin d,
      deriv (fun s ↦ μ (Function.update x k s)) (x k) = deriv (μComp k) (x k) := by
    intro k
    have hfun : (fun s ↦ μ (Function.update x k s)) =
        fun s ↦ μComp k s + ∑ l ∈ Finset.univ.erase k, μComp l (x l) := by
      ext s
      rw [hMu, separableMu, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [Function.update_self, add_right_inj]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [hfun]
    exact ((hDiff k (x k)).hasDerivAt.add_const _).deriv
  simp_rw [hcoord, hMuDeriv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd0]

/-- Multi-dimensional midpoint-rule discrete Lyapunov functional
$\mathcal{L}(w) = \sum_{\mathbf{j} \in \mathcal{J}} w_{\mathbf{j}}^2
\exp(\mu(\mathbf{x}_{\mathbf{j}})) |V|$. -/
noncomputable def discLyapunovMD (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ)
    (μ : (Fin d → ℝ) → ℝ) (w : (Fin d → ℕ) → ℝ) : ℝ :=
  ∑ j ∈ interiorBox M,
    w j ^ 2 * Real.exp (μ (cellCenterPoint aBar bBar M j)) * cellVol aBar bBar M

lemma discLyapunovMD_def (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ)
    (μ : (Fin d → ℝ) → ℝ) (w : (Fin d → ℕ) → ℝ) :
    discLyapunovMD aBar bBar M μ w =
      ∑ j ∈ interiorBox M,
        w j ^ 2 * Real.exp (μ (cellCenterPoint aBar bBar M j)) * cellVol aBar bBar M :=
  rfl

lemma discLyapunovMD_nonneg {aBar bBar : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, aBar k < bBar k) (hM : ∀ k, 0 < M k)
    (μ : (Fin d → ℝ) → ℝ) (w : (Fin d → ℕ) → ℝ) :
    0 ≤ discLyapunovMD aBar bBar M μ w := by
  refine Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (cellVol_pos hab hM).le

lemma discLyapunovMD_congr_interior (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ)
    (μ : (Fin d → ℝ) → ℝ) {w₁ w₂ : (Fin d → ℕ) → ℝ}
    (hw : ∀ j ∈ interiorBox M, w₁ j = w₂ j) :
    discLyapunovMD aBar bBar M μ w₁ = discLyapunovMD aBar bBar M μ w₂ := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hw j hj]

/-- Transverse index box $\mathcal{J}|_k = \prod_{l \ne k} \{1, \dots, M_l\}$. -/
def sliceBox (M : Fin d → ℕ) (k : Fin d) : Finset ({l : Fin d // l ≠ k} → ℕ) :=
  Fintype.piFinset fun l ↦ Finset.Icc 1 (M l.val)

/-- Reconstructs a $d$-dimensional multi-index from a transverse index `jRest` and coordinate `i`
at direction `k`. -/
def insertCoord (k : Fin d) (jRest : {l : Fin d // l ≠ k} → ℕ) (i : ℕ) : Fin d → ℕ :=
  fun l ↦ if h : l = k then i else jRest ⟨l, h⟩

@[simp]
lemma insertCoord_self (k : Fin d) (jRest : {l : Fin d // l ≠ k} → ℕ) (i : ℕ) :
    insertCoord k jRest i k = i := by
  simp [insertCoord]

@[simp]
lemma insertCoord_of_ne {k l : Fin d} (hl : l ≠ k)
    (jRest : {l : Fin d // l ≠ k} → ℕ) (i : ℕ) :
    insertCoord k jRest i l = jRest ⟨l, hl⟩ := by
  simp [insertCoord, hl]

@[simp]
lemma update_insertCoord (k : Fin d) (jRest : {l : Fin d // l ≠ k} → ℕ) (i m : ℕ) :
    Function.update (insertCoord k jRest i) k m = insertCoord k jRest m := by
  ext l
  by_cases hl : l = k
  · subst hl
    simp
  · simp [hl]

/-- One-dimensional discrete Lyapunov functional along the slice `jRest` in direction `k`. -/
noncomputable def sliceLyapunovMD (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ)
    (μComp : Fin d → ℝ → ℝ) (k : Fin d) (w : (Fin d → ℕ) → ℝ)
    (jRest : {l : Fin d // l ≠ k} → ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (M k),
    w (insertCoord k jRest i) ^ 2 *
      Real.exp (μComp k (cellCenterCoord aBar bBar M k i)) *
      meshWidthMD aBar bBar M k

/-- Transverse exponential weight product $\prod_{l \ne k} \exp(\mu_l(x_{j_l}^l))$. -/
noncomputable def transverseWeight (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ)
    (μComp : Fin d → ℝ → ℝ) (k : Fin d) (jRest : {l : Fin d // l ≠ k} → ℕ) : ℝ :=
  ∏ l : {l : Fin d // l ≠ k},
    Real.exp (μComp l.val (cellCenterCoord aBar bBar M l.val (jRest l)))

lemma transverseWeight_pos (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ)
    (μComp : Fin d → ℝ → ℝ) (k : Fin d) (jRest : {l : Fin d // l ≠ k} → ℕ) :
    0 < transverseWeight aBar bBar M μComp k jRest :=
  Finset.prod_pos fun _ _ ↦ Real.exp_pos _

lemma exp_separableMu_insertCoord (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ)
    (μComp : Fin d → ℝ → ℝ) (k : Fin d) (jRest : {l : Fin d // l ≠ k} → ℕ) (i : ℕ) :
    Real.exp (separableMu μComp (cellCenterPoint aBar bBar M (insertCoord k jRest i))) =
      transverseWeight aBar bBar M μComp k jRest *
        Real.exp (μComp k (cellCenterCoord aBar bBar M k i)) := by
  rw [separableMu, Real.exp_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), mul_comm]
  simp only [cellCenterPoint_apply, insertCoord_self]
  congr 1
  symm
  refine Finset.prod_bij (fun (l : {l : Fin d // l ≠ k}) _ ↦ l.1) ?_ ?_ ?_ ?_
  · intro l _
    exact Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩
  · intro l₁ _ l₂ _ h
    exact Subtype.ext h
  · intro l hl
    exact ⟨⟨l, (Finset.mem_erase.mp hl).1⟩, Finset.mem_univ _, rfl⟩
  · intro l _
    simp [l.2]

/-- Line-decomposition identity rewriting $\mathcal{L}(w)$ as a weighted sum of 1D slice Lyapunov
functionals along coordinate direction $k$. -/
theorem discLyapunovMD_eq_sum_slice {aBar bBar : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ l, aBar l < bBar l) (hM : ∀ l, 0 < M l)
    {μ : (Fin d → ℝ) → ℝ} {μComp : Fin d → ℝ → ℝ}
    (hMu : ∀ x, μ x = separableMu μComp x) (k : Fin d) (w : (Fin d → ℕ) → ℝ) :
    discLyapunovMD aBar bBar M μ w =
      ∑ jRest ∈ sliceBox M k,
        cellVol aBar bBar M / meshWidthMD aBar bBar M k *
          transverseWeight aBar bBar M μComp k jRest *
          sliceLyapunovMD aBar bBar M μComp k w jRest := by
  have hdx : meshWidthMD aBar bBar M k ≠ 0 := (meshWidthMD_pos hab hM k).ne'
  rw [discLyapunovMD]
  have hbij : ∑ j ∈ interiorBox M,
        w j ^ 2 * Real.exp (μ (cellCenterPoint aBar bBar M j)) * cellVol aBar bBar M =
      ∑ p ∈ sliceBox M k ×ˢ Finset.Icc 1 (M k),
        w (insertCoord k p.1 p.2) ^ 2 *
          Real.exp (μ (cellCenterPoint aBar bBar M (insertCoord k p.1 p.2))) *
          cellVol aBar bBar M := by
    symm
    refine Finset.sum_bij (fun p _ ↦ insertCoord k p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rw [mem_interiorBox_iff]
      intro l
      by_cases hlk : l = k
      · subst hlk
        simpa using Finset.mem_Icc.mp hp2
      · simp only [sliceBox, Fintype.mem_piFinset, Finset.mem_Icc] at hp1
        simpa [hlk] using hp1 ⟨l, hlk⟩
    · intro p₁ _ p₂ _ heq
      ext1
      · ext l
        have := congr_fun heq l.1
        simpa [l.2] using this
      · have := congr_fun heq k
        simpa using this
    · intro j hj
      refine ⟨(fun l ↦ j l.1, j k), ?_, ?_⟩
      · rw [Finset.mem_product]
        refine ⟨?_, Finset.mem_Icc.mpr (mem_interiorBox_iff.mp hj k)⟩
        simp only [sliceBox, Fintype.mem_piFinset, Finset.mem_Icc]
        intro l
        exact mem_interiorBox_iff.mp hj l.1
      · ext l
        by_cases hlk : l = k
        · subst hlk
          simp
        · simp [hlk]
    · intro _ _
      rfl
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun jRest _ ↦ ?_
  rw [sliceLyapunovMD, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hMu, exp_separableMu_insertCoord]
  field_simp [hdx]

/-- Smoothness and iterated derivatives of $s \mapsto \exp(\mu_k(s))$ when $\mu_k$ has constant
derivative $c$. -/
private lemma exp_comp_const_deriv_props {f : ℝ → ℝ} {c : ℝ}
    (hf : Differentiable ℝ f) (hderiv : ∀ s, deriv f s = c) :
    ContDiff ℝ 3 (fun s ↦ Real.exp (f s)) ∧
      (∀ s, deriv (fun t ↦ Real.exp (f t)) s = c * Real.exp (f s)) ∧
      (∀ s, iteratedDeriv 2 (fun t ↦ Real.exp (f t)) s = c ^ 2 * Real.exp (f s)) ∧
      (∀ s, iteratedDeriv 3 (fun t ↦ Real.exp (f t)) s = c ^ 3 * Real.exp (f s)) := by
  let E : ℝ → ℝ := fun s ↦ Real.exp (f s)
  have hE1 : ∀ s, HasDerivAt E (c * E s) s := by
    intro s
    have hfs : HasDerivAt f c s := hderiv s ▸ (hf s).hasDerivAt
    simpa [E, mul_comm] using hfs.exp
  have hd1 : deriv E = fun s ↦ c * E s := funext fun s ↦ (hE1 s).deriv
  have hE2 : ∀ s, HasDerivAt (deriv E) (c ^ 2 * E s) s := by
    intro s
    rw [hd1]
    convert (hE1 s).const_mul c using 1
    ring
  have hd2 : iteratedDeriv 2 E = fun s ↦ c ^ 2 * E s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact funext fun s ↦ (hE2 s).deriv
  have hE3 : ∀ s, HasDerivAt (iteratedDeriv 2 E) (c ^ 3 * E s) s := by
    intro s
    rw [hd2]
    convert (hE1 s).const_mul (c ^ 2) using 1
    ring
  have hd3 : iteratedDeriv 3 E = fun s ↦ c ^ 3 * E s := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
    exact funext fun s ↦ (hE3 s).deriv
  have hf_aff : f = fun s ↦ f 0 + c * s := by
    ext s
    let g : ℝ → ℝ := f - fun t ↦ c * t
    have hg_diff : Differentiable ℝ g := fun t ↦ (hf t).sub (differentiableAt_id.const_mul c)
    have hg_deriv : ∀ t, deriv g t = 0 := fun t ↦ by
      have h1 : HasDerivAt g (deriv f t - c * 1) t :=
        (hf t).hasDerivAt.sub ((hasDerivAt_id t).const_mul c)
      rw [h1.deriv, hderiv t]
      ring
    have hconst : g s = g 0 := is_const_of_deriv_eq_zero hg_diff hg_deriv s 0
    simp only [g, Pi.sub_apply, mul_zero, sub_zero] at hconst
    linarith
  have hcd_f : ContDiff ℝ ⊤ f := by
    rw [hf_aff]
    fun_prop
  exact ⟨(hcd_f.exp).of_le le_top, fun s ↦ congr_fun hd1 s, fun s ↦ congr_fun hd2 s,
    fun s ↦ congr_fun hd3 s⟩

/-- Second-order Taylor expansion with Lagrange remainder on `ℝ`. -/
private lemma lagrange_taylor_two {E : ℝ → ℝ} (hE : ContDiff ℝ 3 E) {x₀ x : ℝ} (hx : x₀ ≠ x) :
    ∃ ξ ∈ Set.uIoo x₀ x,
      E x = E x₀ + deriv E x₀ * (x - x₀) + iteratedDeriv 2 E x₀ * (x - x₀) ^ 2 / 2 +
        iteratedDeriv 3 E ξ * (x - x₀) ^ 3 / 6 := by
  have hcd : ContDiffOn ℝ (2 + 1 : ℕ) E (Set.uIcc x₀ x) := hE.contDiffOn
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hx hcd
  have hu : UniqueDiffOn ℝ (Set.uIcc x₀ x) := uniqueDiffOn_uIcc hx
  have hx₀ : x₀ ∈ Set.uIcc x₀ x := Set.left_mem_uIcc
  have hid1 : iteratedDerivWithin 1 E (Set.uIcc x₀ x) x₀ = deriv E x₀ := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, ← iteratedDeriv_one,
      iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hE.of_le (by norm_num)).contDiffAt hx₀]
  have hid2 : iteratedDerivWithin 2 E (Set.uIcc x₀ x) x₀ = iteratedDeriv 2 E x₀ := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hE.of_le (by norm_num)).contDiffAt hx₀]
  refine ⟨ξ, hξ, ?_⟩
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial, Nat.cast_one,
    smul_eq_mul, hid1, hid2] at hrem
  linarith

/-- Forward difference Lagrange existence for $E(x_{i+1}) - E(x_i)$. -/
lemma exists_forward_taylor_node {aBar bBar : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ l, aBar l < bBar l) (hM : ∀ l, 0 < M l)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) {c : ℝ} (hderiv : ∀ s, deriv f s = c)
    (k : Fin d) (i : ℕ) :
    ∃ ξ ∈ Set.Ioo (cellCenterCoord aBar bBar M k i) (cellCenterCoord aBar bBar M k (i + 1)),
      Real.exp (f (cellCenterCoord aBar bBar M k (i + 1))) -
          Real.exp (f (cellCenterCoord aBar bBar M k i)) =
        c * Real.exp (f (cellCenterCoord aBar bBar M k (i + 1))) * meshWidthMD aBar bBar M k -
          c ^ 2 * Real.exp (f (cellCenterCoord aBar bBar M k (i + 1))) *
            meshWidthMD aBar bBar M k ^ 2 / 2 +
          c ^ 3 * Real.exp (f ξ) * meshWidthMD aBar bBar M k ^ 3 / 6 := by
  rcases exp_comp_const_deriv_props hf hderiv with ⟨hcd, hd1, hd2, hd3⟩
  have hdx := meshWidthMD_pos hab hM k
  have hsucc := cellCenterCoord_succ aBar bBar M k i
  have hlt : cellCenterCoord aBar bBar M k i < cellCenterCoord aBar bBar M k (i + 1) := by
    linarith
  obtain ⟨ξ, hξ, hEq⟩ := lagrange_taylor_two hcd hlt.ne'
  rw [Set.uIoo_of_gt hlt] at hξ
  refine ⟨ξ, hξ, ?_⟩
  rw [hd1, hd2, hd3 ξ] at hEq
  have hsub : cellCenterCoord aBar bBar M k i - cellCenterCoord aBar bBar M k (i + 1) =
      -meshWidthMD aBar bBar M k := by linarith
  rw [hsub] at hEq
  linarith [show (-meshWidthMD aBar bBar M k) ^ 2 = meshWidthMD aBar bBar M k ^ 2 by ring,
    show (-meshWidthMD aBar bBar M k) ^ 3 = -(meshWidthMD aBar bBar M k ^ 3) by ring]

/-- Backward difference Lagrange existence for $E(x_i) - E(x_{i-1})$ when $i \ge 1$. -/
lemma exists_backward_taylor_node {aBar bBar : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ l, aBar l < bBar l) (hM : ∀ l, 0 < M l)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) {c : ℝ} (hderiv : ∀ s, deriv f s = c)
    (k : Fin d) {i : ℕ} (hi : 1 ≤ i) :
    ∃ ξ ∈ Set.Ioo (cellCenterCoord aBar bBar M k (i - 1)) (cellCenterCoord aBar bBar M k i),
      Real.exp (f (cellCenterCoord aBar bBar M k i)) -
          Real.exp (f (cellCenterCoord aBar bBar M k (i - 1))) =
        c * Real.exp (f (cellCenterCoord aBar bBar M k (i - 1))) * meshWidthMD aBar bBar M k +
          c ^ 2 * Real.exp (f (cellCenterCoord aBar bBar M k (i - 1))) *
            meshWidthMD aBar bBar M k ^ 2 / 2 +
          c ^ 3 * Real.exp (f ξ) * meshWidthMD aBar bBar M k ^ 3 / 6 := by
  rcases exp_comp_const_deriv_props hf hderiv with ⟨hcd, hd1, hd2, hd3⟩
  have hdx := meshWidthMD_pos hab hM k
  have hsucc : cellCenterCoord aBar bBar M k i =
      cellCenterCoord aBar bBar M k (i - 1) + meshWidthMD aBar bBar M k := by
    have := cellCenterCoord_succ aBar bBar M k (i - 1)
    rwa [Nat.sub_add_cancel hi] at this
  have hlt : cellCenterCoord aBar bBar M k (i - 1) < cellCenterCoord aBar bBar M k i := by
    linarith
  obtain ⟨ξ, hξ, hEq⟩ := lagrange_taylor_two hcd hlt.ne
  rw [Set.uIoo_of_lt hlt] at hξ
  refine ⟨ξ, hξ, ?_⟩
  rw [hd1, hd2, hd3 ξ] at hEq
  have hsub : cellCenterCoord aBar bBar M k i - cellCenterCoord aBar bBar M k (i - 1) =
      meshWidthMD aBar bBar M k := by linarith
  rw [hsub] at hEq
  linarith

/-- Canonical forward Taylor--Lagrange node $\xi_i^+ \in (x_i^k, x_{i+1}^k)$ for direction $k$. -/
noncomputable def taylorXiPlus (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ)
    (a : Fin d → ℝ) (C_L : ℝ) (μComp : Fin d → ℝ → ℝ) (k : Fin d) (i : ℕ) : ℝ :=
  by
    classical
    exact
      if h : (∀ l, aBar l < bBar l) ∧ (∀ l, 0 < M l) ∧ Differentiable ℝ (μComp k) ∧
          ∀ s, deriv (μComp k) s = -(C_L / (d : ℝ)) / a k then
        (exists_forward_taylor_node h.1 h.2.1 h.2.2.1 h.2.2.2 k i).choose
      else
        cellCenterCoord aBar bBar M k i

/-- Canonical backward Taylor--Lagrange node $\xi_i^- \in (x_{i-1}^k, x_i^k)$ for direction $k$. -/
noncomputable def taylorXiMinus (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ)
    (a : Fin d → ℝ) (C_L : ℝ) (μComp : Fin d → ℝ → ℝ) (k : Fin d) (i : ℕ) : ℝ :=
  by
    classical
    exact
      if h : (∀ l, aBar l < bBar l) ∧ (∀ l, 0 < M l) ∧ Differentiable ℝ (μComp k) ∧
          (∀ s, deriv (μComp k) s = -(C_L / (d : ℝ)) / a k) ∧ 1 ≤ i then
        (exists_backward_taylor_node h.1 h.2.1 h.2.2.1 h.2.2.2.1 k h.2.2.2.2).choose
      else
        cellCenterCoord aBar bBar M k (i - 1)

/-- `taylorXiPlus` lies strictly between $x_i^k$ and $x_{i+1}^k$ and satisfies the exact
third-order forward Taylor--Lagrange identity. -/
theorem taylorXiPlus_spec {aBar bBar : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ l, aBar l < bBar l) (hM : ∀ l, 0 < M l) {a : Fin d → ℝ} {C_L : ℝ}
    {μComp : Fin d → ℝ → ℝ} (k : Fin d) (ha : a k ≠ 0)
    (hDiff : Differentiable ℝ (μComp k))
    (hMuDeriv : ∀ s, a k * deriv (μComp k) s = -(C_L / (d : ℝ))) (i : ℕ) :
    taylorXiPlus aBar bBar M a C_L μComp k i ∈
        Set.Ioo (cellCenterCoord aBar bBar M k i) (cellCenterCoord aBar bBar M k (i + 1)) ∧
      Real.exp (μComp k (cellCenterCoord aBar bBar M k (i + 1))) -
          Real.exp (μComp k (cellCenterCoord aBar bBar M k i)) =
        -(C_L / (d : ℝ)) / a k *
            Real.exp (μComp k (cellCenterCoord aBar bBar M k (i + 1))) *
            meshWidthMD aBar bBar M k -
          (-(C_L / (d : ℝ)) / a k) ^ 2 *
            Real.exp (μComp k (cellCenterCoord aBar bBar M k (i + 1))) *
            meshWidthMD aBar bBar M k ^ 2 / 2 +
          (-(C_L / (d : ℝ)) / a k) ^ 3 *
            Real.exp (μComp k (taylorXiPlus aBar bBar M a C_L μComp k i)) *
            meshWidthMD aBar bBar M k ^ 3 / 6 := by
  have hderiv : ∀ s, deriv (μComp k) s = -(C_L / (d : ℝ)) / a k := by
    intro s
    exact eq_div_of_mul_eq ha (by linarith [hMuDeriv s])
  have hcond : (∀ l, aBar l < bBar l) ∧ (∀ l, 0 < M l) ∧ Differentiable ℝ (μComp k) ∧
      ∀ s, deriv (μComp k) s = -(C_L / (d : ℝ)) / a k :=
    ⟨hab, hM, hDiff, hderiv⟩
  unfold taylorXiPlus
  rw [dite_eq_left hcond]
  exact (exists_forward_taylor_node hab hM hDiff hderiv k i).choose_spec

/-- `taylorXiMinus` lies strictly between $x_{i-1}^k$ and $x_i^k$ for $i \ge 1$ and satisfies the
exact third-order backward Taylor--Lagrange identity. -/
theorem taylorXiMinus_spec {aBar bBar : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ l, aBar l < bBar l) (hM : ∀ l, 0 < M l) {a : Fin d → ℝ} {C_L : ℝ}
    {μComp : Fin d → ℝ → ℝ} (k : Fin d) (ha : a k ≠ 0)
    (hDiff : Differentiable ℝ (μComp k))
    (hMuDeriv : ∀ s, a k * deriv (μComp k) s = -(C_L / (d : ℝ))) {i : ℕ} (hi : 1 ≤ i) :
    taylorXiMinus aBar bBar M a C_L μComp k i ∈
        Set.Ioo (cellCenterCoord aBar bBar M k (i - 1)) (cellCenterCoord aBar bBar M k i) ∧
      Real.exp (μComp k (cellCenterCoord aBar bBar M k i)) -
          Real.exp (μComp k (cellCenterCoord aBar bBar M k (i - 1))) =
        -(C_L / (d : ℝ)) / a k *
            Real.exp (μComp k (cellCenterCoord aBar bBar M k (i - 1))) *
            meshWidthMD aBar bBar M k +
          (-(C_L / (d : ℝ)) / a k) ^ 2 *
            Real.exp (μComp k (cellCenterCoord aBar bBar M k (i - 1))) *
            meshWidthMD aBar bBar M k ^ 2 / 2 +
          (-(C_L / (d : ℝ)) / a k) ^ 3 *
            Real.exp (μComp k (taylorXiMinus aBar bBar M a C_L μComp k i)) *
            meshWidthMD aBar bBar M k ^ 3 / 6 := by
  have hderiv : ∀ s, deriv (μComp k) s = -(C_L / (d : ℝ)) / a k := by
    intro s
    exact eq_div_of_mul_eq ha (by linarith [hMuDeriv s])
  have hcond : (∀ l, aBar l < bBar l) ∧ (∀ l, 0 < M l) ∧ Differentiable ℝ (μComp k) ∧
      (∀ s, deriv (μComp k) s = -(C_L / (d : ℝ)) / a k) ∧ 1 ≤ i :=
    ⟨hab, hM, hDiff, hderiv, hi⟩
  unfold taylorXiMinus
  rw [dite_eq_left hcond]
  exact (exists_backward_taylor_node hab hM hDiff hderiv k hi).choose_spec

/-- First-order boundary shift residual $R_{\mathbf{j}|_k, 0}$ along a 1D slice in direction $k$. -/
noncomputable def sliceR0 (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (C_L : ℝ)
    (μComp : Fin d → ℝ → ℝ) (k : Fin d) (wS : ℕ → ℝ) : ℝ :=
  let E := fun j ↦ Real.exp (μComp k (cellCenterCoord aBar bBar M k j))
  (-(1 / 2) * (C_L / (d : ℝ))) *
    (wS 0 ^ 2 * E 0 - wS 1 ^ 2 * E 1 - wS (M k) ^ 2 * E (M k) + wS (M k + 1) ^ 2 * E (M k + 1))

/-- Second-order weight-curvature boundary residual $R_{\mathbf{j}|_k, \mathcal{E}, 1}$ along a 1D
slice in direction $k$. -/
noncomputable def sliceRE1 (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (a : Fin d → ℝ) (C_L : ℝ)
    (μComp : Fin d → ℝ → ℝ) (k : Fin d) (wS : ℕ → ℝ) : ℝ :=
  let E := fun j ↦ Real.exp (μComp k (cellCenterCoord aBar bBar M k j))
  (C_L / (d : ℝ)) ^ 2 / (4 * a k) *
    (wS 0 ^ 2 * E 0 + wS 1 ^ 2 * E 1 - wS (M k) ^ 2 * E (M k) - wS (M k + 1) ^ 2 * E (M k + 1))

/-- Third-order Lagrange-remainder residual $R_{\mathbf{j}|_k, \mathcal{E}, 2}$ evaluated at nodes
`ξPlus` and `ξMinus`. -/
noncomputable def sliceRE2 (M : Fin d → ℕ) (a : Fin d → ℝ) (C_L : ℝ)
    (μComp : Fin d → ℝ → ℝ) (k : Fin d) (ξPlus ξMinus : ℕ → ℝ) (wS : ℕ → ℝ) : ℝ :=
  -(1 / 12) * (C_L / (d : ℝ)) ^ 3 / a k ^ 2 *
    ∑ i ∈ Finset.Icc 1 (M k),
      (wS (i + 1) ^ 2 * Real.exp (μComp k (ξPlus i)) +
        wS (i - 1) ^ 2 * Real.exp (μComp k (ξMinus i)))

/-- Boundary control mismatch residual $R_{\mathbf{j}|_k, u}$ along a 1D slice in direction $k$. -/
noncomputable def sliceRu (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (a : Fin d → ℝ)
    (μComp : Fin d → ℝ → ℝ) (k : Fin d) (wS : ℕ → ℝ) (uS : ℝ) : ℝ :=
  let E := fun j ↦ Real.exp (μComp k (cellCenterCoord aBar bBar M k j))
  a k / 2 *
    if 0 < a k then
      (wS 1 ^ 2 - uS ^ 2) * E 1
    else
      (uS ^ 2 - wS (M k) ^ 2) * E (M k)

/-- Central-difference quadratic residual $R_{\mathbf{j}|_k, 2}$ along a 1D slice in
direction $k$. -/
noncomputable def sliceR2 (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (a : Fin d → ℝ)
    (μComp : Fin d → ℝ → ℝ) (k : Fin d) (wS : ℕ → ℝ) : ℝ :=
  let E := fun j ↦ Real.exp (μComp k (cellCenterCoord aBar bBar M k j))
  a k / 2 *
    ∑ i ∈ Finset.Icc 1 (M k),
      E i * (wS (i + 1) - wS (i - 1)) * (wS (i + 1) - 2 * wS i + wS (i - 1))

/-- Numerical-viscosity residual $R_{\mathbf{j}|_k, 1}$ along a 1D slice in direction $k$. -/
noncomputable def sliceR1 (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (dt : ℝ)
    (a q : Fin d → ℝ) (μComp : Fin d → ℝ → ℝ) (k : Fin d) (wS : ℕ → ℝ) : ℝ :=
  let E := fun j ↦ Real.exp (μComp k (cellCenterCoord aBar bBar M k j))
  let lam := courantRatioMD aBar bBar M dt k
  1 / lam * ∑ i ∈ Finset.Icc 1 (M k), q k * wS i * (wS (i + 1) - 2 * wS i + wS (i - 1)) * E i +
    1 / lam * ∑ i ∈ Finset.Icc 1 (M k),
      (-(lam * a k / 2) * (wS (i + 1) - wS (i - 1)) +
        q k / 2 * (wS (i + 1) - 2 * wS i + wS (i - 1))) ^ 2 * E i

/-- Total 1D slice residual $\mathcal{R}^{n,k}_{\mathbf{j}|_k}$ parameterized by Taylor nodes
`ξPlus` and `ξMinus`. -/
noncomputable def sliceResidualWithXi (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (dt : ℝ)
    (a q : Fin d → ℝ) (C_L : ℝ) (μComp : Fin d → ℝ → ℝ) (k : Fin d)
    (ξPlus ξMinus : ℕ → ℝ) (w : (Fin d → ℕ) → ℝ) (uDir : (Fin d → ℕ) → ℝ)
    (jRest : {l : Fin d // l ≠ k} → ℕ) : ℝ :=
  let dx := meshWidthMD aBar bBar M k
  let wS := fun i ↦ w (insertCoord k jRest i)
  let uS := if 0 < a k then uDir (insertCoord k jRest 0) else uDir (insertCoord k jRest (M k + 1))
  sliceR0 aBar bBar M C_L μComp k wS * dx +
    sliceRE1 aBar bBar M a C_L μComp k wS * dx ^ 2 +
    sliceRE2 M a C_L μComp k ξPlus ξMinus wS * dx ^ 3 +
    sliceRu aBar bBar M a μComp k wS uS +
    sliceR2 aBar bBar M a μComp k wS +
    sliceR1 aBar bBar M dt a q μComp k wS

/-- Multi-dimensional directional stage residual $\mathcal{R}^{n,k}$ parameterized by Taylor nodes
`ξPlus` and `ξMinus`. -/
noncomputable def stageResidualMDWithXi (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (dt : ℝ)
    (a q : Fin d → ℝ) (C_L : ℝ) (μComp : Fin d → ℝ → ℝ)
    (ξPlus ξMinus : ℕ → ℝ) (w uDir : (Fin d → ℕ) → ℝ) (k : Fin d) : ℝ :=
  ∑ jRest ∈ sliceBox M k,
    cellVol aBar bBar M / meshWidthMD aBar bBar M k *
      transverseWeight aBar bBar M μComp k jRest *
      sliceResidualWithXi aBar bBar M dt a q C_L μComp k ξPlus ξMinus w uDir jRest

/-- Canonical multi-dimensional directional stage residual $\mathcal{R}^{n,k}$ evaluated at the
Lagrange remainder nodes `taylorXiPlus` and `taylorXiMinus`. -/
noncomputable def stageResidualMD (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (dt : ℝ)
    (a q : Fin d → ℝ) (C_L : ℝ) (μComp : Fin d → ℝ → ℝ)
    (w uDir : (Fin d → ℕ) → ℝ) (k : Fin d) : ℝ :=
  stageResidualMDWithXi aBar bBar M dt a q C_L μComp
    (taylorXiPlus aBar bBar M a C_L μComp k)
    (taylorXiMinus aBar bBar M a C_L μComp k) w uDir k

lemma stageResidualMD_def (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (dt : ℝ)
    (a q : Fin d → ℝ) (C_L : ℝ) (μComp : Fin d → ℝ → ℝ)
    (w uDir : (Fin d → ℕ) → ℝ) (k : Fin d) :
    stageResidualMD aBar bBar M dt a q C_L μComp w uDir k =
      stageResidualMDWithXi aBar bBar M dt a q C_L μComp
        (taylorXiPlus aBar bBar M a C_L μComp k)
        (taylorXiMinus aBar bBar M a C_L μComp k) w uDir k :=
  rfl

@[simp]
lemma mem_sliceBox_iff {M : Fin d → ℕ} {k : Fin d} {jRest : {l : Fin d // l ≠ k} → ℕ} :
    jRest ∈ sliceBox M k ↔ ∀ l : {l : Fin d // l ≠ k}, 1 ≤ jRest l ∧ jRest l ≤ M l.1 := by
  simp [sliceBox, Fintype.mem_piFinset]

lemma sliceBox_def (M : Fin d → ℕ) (k : Fin d) :
    sliceBox M k = Fintype.piFinset fun l ↦ Finset.Icc 1 (M l.val) :=
  rfl

lemma insertCoord_def (k : Fin d) (jRest : {l : Fin d // l ≠ k} → ℕ) (i : ℕ) :
    insertCoord k jRest i = fun l ↦ if h : l = k then i else jRest ⟨l, h⟩ :=
  rfl

lemma sliceLyapunovMD_def (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ)
    (μComp : Fin d → ℝ → ℝ) (k : Fin d) (w : (Fin d → ℕ) → ℝ)
    (jRest : {l : Fin d // l ≠ k} → ℕ) :
    sliceLyapunovMD aBar bBar M μComp k w jRest =
      ∑ i ∈ Finset.Icc 1 (M k),
        w (insertCoord k jRest i) ^ 2 *
          Real.exp (μComp k (cellCenterCoord aBar bBar M k i)) *
          meshWidthMD aBar bBar M k :=
  rfl

lemma transverseWeight_def (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ)
    (μComp : Fin d → ℝ → ℝ) (k : Fin d) (jRest : {l : Fin d // l ≠ k} → ℕ) :
    transverseWeight aBar bBar M μComp k jRest =
      ∏ l : {l : Fin d // l ≠ k},
        Real.exp (μComp l.val (cellCenterCoord aBar bBar M l.val (jRest l))) :=
  rfl

lemma sliceR0_def (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (C_L : ℝ)
    (μComp : Fin d → ℝ → ℝ) (k : Fin d) (wS : ℕ → ℝ) :
    sliceR0 aBar bBar M C_L μComp k wS =
      let E := fun j ↦ Real.exp (μComp k (cellCenterCoord aBar bBar M k j))
      (-(1 / 2) * (C_L / (d : ℝ))) *
        (wS 0 ^ 2 * E 0 - wS 1 ^ 2 * E 1 - wS (M k) ^ 2 * E (M k) +
          wS (M k + 1) ^ 2 * E (M k + 1)) :=
  rfl

lemma sliceRE1_def (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (a : Fin d → ℝ) (C_L : ℝ)
    (μComp : Fin d → ℝ → ℝ) (k : Fin d) (wS : ℕ → ℝ) :
    sliceRE1 aBar bBar M a C_L μComp k wS =
      let E := fun j ↦ Real.exp (μComp k (cellCenterCoord aBar bBar M k j))
      (C_L / (d : ℝ)) ^ 2 / (4 * a k) *
        (wS 0 ^ 2 * E 0 + wS 1 ^ 2 * E 1 - wS (M k) ^ 2 * E (M k) -
          wS (M k + 1) ^ 2 * E (M k + 1)) :=
  rfl

lemma sliceRE2_def (M : Fin d → ℕ) (a : Fin d → ℝ) (C_L : ℝ)
    (μComp : Fin d → ℝ → ℝ) (k : Fin d) (ξPlus ξMinus : ℕ → ℝ) (wS : ℕ → ℝ) :
    sliceRE2 M a C_L μComp k ξPlus ξMinus wS =
      -(1 / 12) * (C_L / (d : ℝ)) ^ 3 / a k ^ 2 *
        ∑ i ∈ Finset.Icc 1 (M k),
          (wS (i + 1) ^ 2 * Real.exp (μComp k (ξPlus i)) +
            wS (i - 1) ^ 2 * Real.exp (μComp k (ξMinus i))) :=
  rfl

lemma sliceRu_def (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (a : Fin d → ℝ)
    (μComp : Fin d → ℝ → ℝ) (k : Fin d) (wS : ℕ → ℝ) (uS : ℝ) :
    sliceRu aBar bBar M a μComp k wS uS =
      let E := fun j ↦ Real.exp (μComp k (cellCenterCoord aBar bBar M k j))
      a k / 2 *
        if 0 < a k then
          (wS 1 ^ 2 - uS ^ 2) * E 1
        else
          (uS ^ 2 - wS (M k) ^ 2) * E (M k) :=
  rfl

lemma sliceR2_def (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (a : Fin d → ℝ)
    (μComp : Fin d → ℝ → ℝ) (k : Fin d) (wS : ℕ → ℝ) :
    sliceR2 aBar bBar M a μComp k wS =
      let E := fun j ↦ Real.exp (μComp k (cellCenterCoord aBar bBar M k j))
      a k / 2 *
        ∑ i ∈ Finset.Icc 1 (M k),
          E i * (wS (i + 1) - wS (i - 1)) * (wS (i + 1) - 2 * wS i + wS (i - 1)) :=
  rfl

lemma sliceR1_def (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (dt : ℝ)
    (a q : Fin d → ℝ) (μComp : Fin d → ℝ → ℝ) (k : Fin d) (wS : ℕ → ℝ) :
    sliceR1 aBar bBar M dt a q μComp k wS =
      let E := fun j ↦ Real.exp (μComp k (cellCenterCoord aBar bBar M k j))
      let lam := courantRatioMD aBar bBar M dt k
      1 / lam * ∑ i ∈ Finset.Icc 1 (M k), q k * wS i * (wS (i + 1) - 2 * wS i + wS (i - 1)) * E i +
        1 / lam * ∑ i ∈ Finset.Icc 1 (M k),
          (-(lam * a k / 2) * (wS (i + 1) - wS (i - 1)) +
            q k / 2 * (wS (i + 1) - 2 * wS i + wS (i - 1))) ^ 2 * E i :=
  rfl

lemma sliceResidualWithXi_def (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (dt : ℝ)
    (a q : Fin d → ℝ) (C_L : ℝ) (μComp : Fin d → ℝ → ℝ) (k : Fin d)
    (ξPlus ξMinus : ℕ → ℝ) (w : (Fin d → ℕ) → ℝ) (uDir : (Fin d → ℕ) → ℝ)
    (jRest : {l : Fin d // l ≠ k} → ℕ) :
    sliceResidualWithXi aBar bBar M dt a q C_L μComp k ξPlus ξMinus w uDir jRest =
      let dx := meshWidthMD aBar bBar M k
      let wS := fun i ↦ w (insertCoord k jRest i)
      let uS := if 0 < a k then uDir (insertCoord k jRest 0)
        else uDir (insertCoord k jRest (M k + 1))
      sliceR0 aBar bBar M C_L μComp k wS * dx +
        sliceRE1 aBar bBar M a C_L μComp k wS * dx ^ 2 +
        sliceRE2 M a C_L μComp k ξPlus ξMinus wS * dx ^ 3 +
        sliceRu aBar bBar M a μComp k wS uS +
        sliceR2 aBar bBar M a μComp k wS +
        sliceR1 aBar bBar M dt a q μComp k wS :=
  rfl

lemma stageResidualMDWithXi_def (aBar bBar : Fin d → ℝ) (M : Fin d → ℕ) (dt : ℝ)
    (a q : Fin d → ℝ) (C_L : ℝ) (μComp : Fin d → ℝ → ℝ)
    (ξPlus ξMinus : ℕ → ℝ) (w uDir : (Fin d → ℕ) → ℝ) (k : Fin d) :
    stageResidualMDWithXi aBar bBar M dt a q C_L μComp ξPlus ξMinus w uDir k =
      ∑ jRest ∈ sliceBox M k,
        cellVol aBar bBar M / meshWidthMD aBar bBar M k *
          transverseWeight aBar bBar M μComp k jRest *
          sliceResidualWithXi aBar bBar M dt a q C_L μComp k ξPlus ξMinus w uDir jRest :=
  rfl

lemma separableMu_def (μComp : Fin d → ℝ → ℝ) (x : Fin d → ℝ) :
    separableMu μComp x = ∑ k : Fin d, μComp k (x k) :=
  rfl

@[simp]
lemma stageRawAux_zero (M : Fin d → ℕ) (lam a q : Fin d → ℝ)
    (w₀ : (Fin d → ℕ) → ℝ) (uStep : Fin d → (Fin d → ℕ) → ℝ) :
    stageRawAux M lam a q w₀ uStep 0 = w₀ :=
  rfl

lemma stageRawAux_succ_of_lt (M : Fin d → ℕ) (lam a q : Fin d → ℝ)
    (w₀ : (Fin d → ℕ) → ℝ) (uStep : Fin d → (Fin d → ℕ) → ℝ) {s : ℕ} (hs : s < d) :
    stageRawAux M lam a q w₀ uStep (s + 1) =
      splitUpdate ⟨s, hs⟩ lam a q
        (fillGhostDir M a ⟨s, hs⟩ (uStep ⟨s, hs⟩) (stageRawAux M lam a q w₀ uStep s)) := by
  simp [stageRawAux, hs]

lemma wStage_castSucc_eq_fillGhostDir (M : Fin d → ℕ) (lam a q : Fin d → ℝ)
    (wInit : (Fin d → ℕ) → ℝ) (u : ℕ → Fin d → (Fin d → ℕ) → ℝ)
    (n : ℕ) (k : Fin d) :
    wStage M lam a q wInit u n k.castSucc =
      fillGhostDir M a k (u n k)
        (stageRawAux M lam a q (timeRaw M lam a q wInit u n) (u n) k.1) :=
  wStage_castSucc_eq M lam a q wInit u n k

end LyapunovAndResiduals

end Papers.arxiv_2410_21890
