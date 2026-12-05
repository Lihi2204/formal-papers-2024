module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Egger, Idoia Cortes Garcia,
   Vsevolod Shashkov, and Michael Wiesheu, "A magnetic oriented approach to the systematic
   coupling of field and circuit equations", arXiv:2404.15438 (2024-04-23),
   https://arxiv.org/abs/2404.15438. Original paper copyright (c) 2024 Herbert Egger,
   Idoia Cortes Garcia, Vsevolod Shashkov, and Michael Wiesheu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Three-Dimensional Eddy-Current PDE and Finite-Element Galerkin Matrices

This module formalizes the continuous three-dimensional magneto-quasistatic eddy-current partial
differential equation in the modified vector potential ($A^*$) gauge and its spatial finite-element
Galerkin assembly into finite-dimensional conductivity, curl-curl, and winding coupling matrices.

## Main declarations

* `Papers.arxiv_2404_15438.Space3D`: three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2404_15438.basisVec3D`, `Papers.arxiv_2404_15438.coordDeriv3D`,
  `Papers.arxiv_2404_15438.curl3D`: orthonormal basis vectors, directional coordinate derivatives
  via Fréchet derivatives, and the three-dimensional curl operator, with linearity lemmas
  `Papers.arxiv_2404_15438.curl3D_add` and `Papers.arxiv_2404_15438.curl3D_smul`.
* `Papers.arxiv_2404_15438.electricField3D`, `Papers.arxiv_2404_15438.magneticFlux3D`,
  `Papers.arxiv_2404_15438.strandedCurrent3D`: electric field $\mathbf{e} = -\partial_t
  \mathbf{a}$, magnetic flux density $\mathbf{b} = \mathrm{curl}\,\mathbf{a}$, and
  stranded-conductor source current density $\mathbf{j} = \sum_m i_{M,m}\,\boldsymbol{\chi}_m$.
* `Papers.arxiv_2404_15438.IsEddyCurrentFieldAt`: pointwise strong $A^*$-formulation
  eddy-current equation together with
  `Papers.arxiv_2404_15438.smul_electricField3D_eq_of_isEddyCurrentFieldAt`.
* `Papers.arxiv_2404_15438.uniformFluxPotential3D`: linear rotational vector potential producing a
  uniform axial magnetic flux density, with
  `Papers.arxiv_2404_15438.differentiable_uniformFluxPotential3D`,
  `Papers.arxiv_2404_15438.curl3D_uniformFluxPotential3D`, and
  `Papers.arxiv_2404_15438.isEddyCurrentFieldAt_uniformFluxPotential3D`.
* `Papers.arxiv_2404_15438.feMassMatrix`, `Papers.arxiv_2404_15438.feCurlMatrix`,
  `Papers.arxiv_2404_15438.feCurl3DMatrix`, `Papers.arxiv_2404_15438.feWindingMatrix`:
  finite-element Galerkin conductivity mass matrix $M_\sigma$, reluctivity curl-curl matrix
  $K_\nu$, and winding coupling matrix $X$.
* `Papers.arxiv_2404_15438.isSymm_feMassMatrix`, `Papers.arxiv_2404_15438.isSymm_feCurlMatrix`,
  `Papers.arxiv_2404_15438.posSemidef_feMassMatrix`,
  `Papers.arxiv_2404_15438.posSemidef_feCurlMatrix`: symmetry and positive semidefiniteness of
  $M_\sigma$ and $K_\nu$.
* `Papers.arxiv_2404_15438.feGalerkin_iff_matrixEq`,
  `Papers.arxiv_2404_15438.feGalerkin3D_iff_matrixEq`: equivalence between the spatial Galerkin
  weak formulation and the semi-discrete matrix equation $M_\sigma a' + K_\nu a = X i_M$.

## Source correspondence

* Section `shashkov:sec:model` ("Magnetic device model"):
  * `\label{shashkov:eq:1}` ($A^*$-formulation $\sigma \partial_t \mathbf{a} +
    \mathrm{curl}(\nu\,\mathrm{curl}\,\mathbf{a}) = \mathbf{j}$ with $\mathbf{e} = -\partial_t
    \mathbf{a}$, $\mathbf{b} = \mathrm{curl}\,\mathbf{a}$, and $\mathbf{j} = \boldsymbol{\chi}
    i_M$): `Papers.arxiv_2404_15438.IsEddyCurrentFieldAt`,
    `Papers.arxiv_2404_15438.electricField3D`, `Papers.arxiv_2404_15438.magneticFlux3D`,
    `Papers.arxiv_2404_15438.strandedCurrent3D`,
    `Papers.arxiv_2404_15438.smul_electricField3D_eq_of_isEddyCurrentFieldAt`,
    `Papers.arxiv_2404_15438.isEddyCurrentFieldAt_uniformFluxPotential3D`.
  * `\label{shashkov:eq:2}` (finite-element spatial discretization
    $M_\sigma \partial_t a + K_\nu a = X i_M$): `Papers.arxiv_2404_15438.feMassMatrix`,
    `Papers.arxiv_2404_15438.feCurlMatrix`, `Papers.arxiv_2404_15438.feCurl3DMatrix`,
    `Papers.arxiv_2404_15438.feWindingMatrix`,
    `Papers.arxiv_2404_15438.posSemidef_feMassMatrix`,
    `Papers.arxiv_2404_15438.posSemidef_feCurlMatrix`,
    `Papers.arxiv_2404_15438.feGalerkin_iff_matrixEq`,
    `Papers.arxiv_2404_15438.feGalerkin3D_iff_matrixEq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_15438

open Matrix MeasureTheory
open scoped InnerProductSpace

/-! ### Three-dimensional vector calculus and modified vector potential gauge -/

/-- Three-dimensional Euclidean space $\mathbb{R}^3$ equipped with its standard $L^2$ inner product
and norm. -/
abbrev Space3D : Type := EuclideanSpace ℝ (Fin 3)

/-- The $i$-th standard orthonormal basis vector of three-dimensional Euclidean space. -/
noncomputable def basisVec3D (i : Fin 3) : Space3D :=
  EuclideanSpace.single i 1

lemma basisVec3D_def (i : Fin 3) : basisVec3D i = EuclideanSpace.single i 1 := rfl

@[simp, grind =]
lemma basisVec3D_ofLp (i j : Fin 3) : (basisVec3D i).ofLp j = if j = i then 1 else 0 := by
  simp [basisVec3D]

/-- The $j$-th Cartesian component $\partial_{x_i} F_j(x)$ of the directional Fréchet derivative of
a three-dimensional vector field $F$ at $x$ along the $i$-th standard basis direction. -/
noncomputable def coordDeriv3D (i : Fin 3) (F : Space3D → Space3D) (x : Space3D) (j : Fin 3) :
    ℝ :=
  (fderiv ℝ F x (basisVec3D i)).ofLp j

lemma coordDeriv3D_def (i : Fin 3) (F : Space3D → Space3D) (x : Space3D) (j : Fin 3) :
    coordDeriv3D i F x j = (fderiv ℝ F x (basisVec3D i)).ofLp j := rfl

@[simp, grind =]
lemma coordDeriv3D_zero (i : Fin 3) (x : Space3D) (j : Fin 3) :
    coordDeriv3D i (0 : Space3D → Space3D) x j = 0 := by
  simp [coordDeriv3D]

@[simp]
lemma coordDeriv3D_const (i : Fin 3) (c x : Space3D) (j : Fin 3) :
    coordDeriv3D i (fun _ ↦ c) x j = 0 := by
  simp [coordDeriv3D]

private lemma coordDeriv3D_add {F G : Space3D → Space3D} {x : Space3D}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (i j : Fin 3) :
    coordDeriv3D i (F + G) x j = coordDeriv3D i F x j + coordDeriv3D i G x j := by
  simp [coordDeriv3D, fderiv_add hF hG]

private lemma coordDeriv3D_smul {F : Space3D → Space3D} {x : Space3D} (c : ℝ)
    (hF : DifferentiableAt ℝ F x) (i j : Fin 3) :
    coordDeriv3D i (c • F) x j = c * coordDeriv3D i F x j := by
  simp [coordDeriv3D, fderiv_const_smul hF]

/-- Three-dimensional curl operator $\mathrm{curl}\,F(x)$ of a vector field
$F : \mathbb{R}^3 \to \mathbb{R}^3$ at $x$, defined in Cartesian coordinates via directional
Fréchet derivatives. -/
noncomputable def curl3D (F : Space3D → Space3D) (x : Space3D) : Space3D :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![coordDeriv3D 1 F x 2 - coordDeriv3D 2 F x 1,
      coordDeriv3D 2 F x 0 - coordDeriv3D 0 F x 2,
      coordDeriv3D 0 F x 1 - coordDeriv3D 1 F x 0]

lemma curl3D_def (F : Space3D → Space3D) (x : Space3D) :
    curl3D F x =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![coordDeriv3D 1 F x 2 - coordDeriv3D 2 F x 1,
          coordDeriv3D 2 F x 0 - coordDeriv3D 0 F x 2,
          coordDeriv3D 0 F x 1 - coordDeriv3D 1 F x 0] := rfl

@[simp, grind =]
lemma curl3D_ofLp (F : Space3D → Space3D) (x : Space3D) :
    (curl3D F x).ofLp =
      ![coordDeriv3D 1 F x 2 - coordDeriv3D 2 F x 1,
        coordDeriv3D 2 F x 0 - coordDeriv3D 0 F x 2,
        coordDeriv3D 0 F x 1 - coordDeriv3D 1 F x 0] := rfl

@[simp, grind =]
lemma curl3D_zero (x : Space3D) : curl3D 0 x = 0 := by
  ext k
  fin_cases k <;> simp

@[simp]
lemma curl3D_const (c x : Space3D) : curl3D (fun _ ↦ c) x = 0 := by
  ext k
  fin_cases k <;> simp

/-- The three-dimensional curl operator is additive at $x$ for vector fields $F$ and $G$ that are
Fréchet differentiable at $x$. -/
theorem curl3D_add {F G : Space3D → Space3D} {x : Space3D} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    curl3D (F + G) x = curl3D F x + curl3D G x := by
  ext k
  fin_cases k
  · change coordDeriv3D 1 (F + G) x 2 - coordDeriv3D 2 (F + G) x 1 =
      (coordDeriv3D 1 F x 2 - coordDeriv3D 2 F x 1) +
        (coordDeriv3D 1 G x 2 - coordDeriv3D 2 G x 1)
    rw [coordDeriv3D_add hF hG, coordDeriv3D_add hF hG]
    ring
  · change coordDeriv3D 2 (F + G) x 0 - coordDeriv3D 0 (F + G) x 2 =
      (coordDeriv3D 2 F x 0 - coordDeriv3D 0 F x 2) +
        (coordDeriv3D 2 G x 0 - coordDeriv3D 0 G x 2)
    rw [coordDeriv3D_add hF hG, coordDeriv3D_add hF hG]
    ring
  · change coordDeriv3D 0 (F + G) x 1 - coordDeriv3D 1 (F + G) x 0 =
      (coordDeriv3D 0 F x 1 - coordDeriv3D 1 F x 0) +
        (coordDeriv3D 0 G x 1 - coordDeriv3D 1 G x 0)
    rw [coordDeriv3D_add hF hG, coordDeriv3D_add hF hG]
    ring

/-- The three-dimensional curl operator commutes with constant real scalar multiplication at $x$ for
a vector field $F$ that is Fréchet differentiable at $x$. -/
theorem curl3D_smul {F : Space3D → Space3D} {x : Space3D} (c : ℝ) (hF : DifferentiableAt ℝ F x) :
    curl3D (c • F) x = c • curl3D F x := by
  ext k
  fin_cases k
  · change coordDeriv3D 1 (c • F) x 2 - coordDeriv3D 2 (c • F) x 1 =
      c * (coordDeriv3D 1 F x 2 - coordDeriv3D 2 F x 1)
    rw [coordDeriv3D_smul c hF, coordDeriv3D_smul c hF]
    ring
  · change coordDeriv3D 2 (c • F) x 0 - coordDeriv3D 0 (c • F) x 2 =
      c * (coordDeriv3D 2 F x 0 - coordDeriv3D 0 F x 2)
    rw [coordDeriv3D_smul c hF, coordDeriv3D_smul c hF]
    ring
  · change coordDeriv3D 0 (c • F) x 1 - coordDeriv3D 1 (c • F) x 0 =
      c * (coordDeriv3D 0 F x 1 - coordDeriv3D 1 F x 0)
    rw [coordDeriv3D_smul c hF, coordDeriv3D_smul c hF]
    ring

/-- Electric field $\mathbf{e}(t, x) = -\partial_t \mathbf{a}(t, x)$ in the modified vector
potential ($A^*$) gauge. -/
noncomputable def electricField3D (a : ℝ → Space3D → Space3D) (t : ℝ) (x : Space3D) : Space3D :=
  -deriv (fun s ↦ a s x) t

lemma electricField3D_def (a : ℝ → Space3D → Space3D) (t : ℝ) (x : Space3D) :
    electricField3D a t x = -deriv (fun s ↦ a s x) t := rfl

/-- When $s \mapsto \mathbf{a}(s, x)$ has time derivative $\mathbf{v}$ at $t$, the electric field in
the $A^*$ gauge equals $-\mathbf{v}$. -/
theorem electricField3D_eq_neg_of_hasDerivAt {a : ℝ → Space3D → Space3D} {v : Space3D} {t : ℝ}
    {x : Space3D} (ha : HasDerivAt (fun s ↦ a s x) v t) :
    electricField3D a t x = -v := by
  rw [electricField3D_def, ha.deriv]

/-- Magnetic flux density $\mathbf{b}(t, x) = \mathrm{curl}\,\mathbf{a}(t, x)$ associated with a
time-dependent magnetic vector potential $\mathbf{a}$. -/
noncomputable def magneticFlux3D (a : ℝ → Space3D → Space3D) (t : ℝ) (x : Space3D) : Space3D :=
  curl3D (a t) x

lemma magneticFlux3D_def (a : ℝ → Space3D → Space3D) (t : ℝ) (x : Space3D) :
    magneticFlux3D a t x = curl3D (a t) x := rfl

@[simp, grind =]
lemma magneticFlux3D_zero (t : ℝ) (x : Space3D) : magneticFlux3D 0 t x = 0 := by
  simp [magneticFlux3D]

/-- Source current density $\mathbf{j}(x) = \sum_m i_{M,m}\,\boldsymbol{\chi}_m(x)$ in stranded
conductors, determined by winding vector fields $\boldsymbol{\chi}_m$ and driving currents $i_M$. -/
def strandedCurrent3D {nM : Type*} [Fintype nM] (χ : nM → Space3D → Space3D) (iM : nM → ℝ)
    (x : Space3D) : Space3D :=
  ∑ m, iM m • χ m x

lemma strandedCurrent3D_def {nM : Type*} [Fintype nM] (χ : nM → Space3D → Space3D) (iM : nM → ℝ)
    (x : Space3D) :
    strandedCurrent3D χ iM x = ∑ m, iM m • χ m x := rfl

@[simp, grind =]
lemma strandedCurrent3D_zero_right {nM : Type*} [Fintype nM] (χ : nM → Space3D → Space3D)
    (x : Space3D) :
    strandedCurrent3D χ 0 x = 0 := by
  simp [strandedCurrent3D]

/-- Stranded-conductor source current density is additive in the circuit current vector $i_M$. -/
theorem strandedCurrent3D_add_right {nM : Type*} [Fintype nM] (χ : nM → Space3D → Space3D)
    (i₁ i₂ : nM → ℝ) (x : Space3D) :
    strandedCurrent3D χ (i₁ + i₂) x = strandedCurrent3D χ i₁ x + strandedCurrent3D χ i₂ x := by
  simp [strandedCurrent3D, add_smul, Finset.sum_add_distrib]

/-- Stranded-conductor source current density is homogeneous with respect to real scaling of the
circuit current vector $i_M$. -/
theorem strandedCurrent3D_smul_right {nM : Type*} [Fintype nM] (χ : nM → Space3D → Space3D)
    (c : ℝ) (iM : nM → ℝ) (x : Space3D) :
    strandedCurrent3D χ (c • iM) x = c • strandedCurrent3D χ iM x := by
  simp [strandedCurrent3D, mul_smul, Finset.smul_sum]

/-- Pointwise strong form of the magneto-quasistatic eddy-current partial differential equation in
the modified vector potential ($A^*$) formulation at $(t, x)$: $s \mapsto \mathbf{a}(s, x)$ has
time derivative $\mathbf{a}_t(x)$ at $t$, both $\mathbf{a}(t, \cdot)$ and
$y \mapsto \nu(y)\,\mathrm{curl}\,\mathbf{a}(t, y)$ are spatially Fréchet differentiable at $x$,
and $\sigma(x)\,\mathbf{a}_t(x) + \mathrm{curl}(\nu\,\mathrm{curl}\,\mathbf{a}(t, \cdot))(x) =
\sum_m i_{M,m}\,\boldsymbol{\chi}_m(x)$. -/
def IsEddyCurrentFieldAt {nM : Type*} [Fintype nM] (σ ν : Space3D → ℝ)
    (χ : nM → Space3D → Space3D) (a : ℝ → Space3D → Space3D) (a_t : Space3D → Space3D)
    (iM : nM → ℝ) (t : ℝ) (x : Space3D) : Prop :=
  HasDerivAt (fun s ↦ a s x) (a_t x) t ∧
    DifferentiableAt ℝ (a t) x ∧
    DifferentiableAt ℝ (fun y ↦ ν y • curl3D (a t) y) x ∧
    σ x • a_t x + curl3D (fun y ↦ ν y • curl3D (a t) y) x = strandedCurrent3D χ iM x

lemma isEddyCurrentFieldAt_def {nM : Type*} [Fintype nM] (σ ν : Space3D → ℝ)
    (χ : nM → Space3D → Space3D) (a : ℝ → Space3D → Space3D) (a_t : Space3D → Space3D)
    (iM : nM → ℝ) (t : ℝ) (x : Space3D) :
    IsEddyCurrentFieldAt σ ν χ a a_t iM t x =
      (HasDerivAt (fun s ↦ a s x) (a_t x) t ∧
        DifferentiableAt ℝ (a t) x ∧
        DifferentiableAt ℝ (fun y ↦ ν y • curl3D (a t) y) x ∧
        σ x • a_t x + curl3D (fun y ↦ ν y • curl3D (a t) y) x = strandedCurrent3D χ iM x) := rfl

@[simp, grind =]
lemma isEddyCurrentFieldAt_iff {nM : Type*} [Fintype nM] (σ ν : Space3D → ℝ)
    (χ : nM → Space3D → Space3D) (a : ℝ → Space3D → Space3D) (a_t : Space3D → Space3D)
    (iM : nM → ℝ) (t : ℝ) (x : Space3D) :
    IsEddyCurrentFieldAt σ ν χ a a_t iM t x ↔
      HasDerivAt (fun s ↦ a s x) (a_t x) t ∧
        DifferentiableAt ℝ (a t) x ∧
        DifferentiableAt ℝ (fun y ↦ ν y • curl3D (a t) y) x ∧
        σ x • a_t x + curl3D (fun y ↦ ν y • curl3D (a t) y) x = strandedCurrent3D χ iM x :=
  Iff.rfl

/-- For any solution of the pointwise strong $A^*$ eddy-current equation at $(t, x)$, the induced
eddy-current density $\sigma(x)\,\mathbf{e}(t, x)$ satisfies the magneto-quasistatic Ampère balance
$\sigma(x)\,\mathbf{e}(t, x) = \mathrm{curl}(\nu\,\mathbf{b}(t, \cdot))(x) -
\mathbf{j}(x)$. -/
theorem smul_electricField3D_eq_of_isEddyCurrentFieldAt {nM : Type*} [Fintype nM]
    {σ ν : Space3D → ℝ} {χ : nM → Space3D → Space3D} {a : ℝ → Space3D → Space3D}
    {a_t : Space3D → Space3D} {iM : nM → ℝ} {t : ℝ} {x : Space3D}
    (h : IsEddyCurrentFieldAt σ ν χ a a_t iM t x) :
    σ x • electricField3D a t x =
      curl3D (fun y ↦ ν y • magneticFlux3D a t y) x - strandedCurrent3D χ iM x := by
  rw [electricField3D_eq_neg_of_hasDerivAt h.1, smul_neg]
  simp only [magneticFlux3D_def]
  rw [← h.2.2.2, sub_add_eq_sub_sub_swap, sub_self, zero_sub]

/-! ### Concrete three-dimensional rotational vector potential benchmark -/

/-- Linear rotational vector potential $\mathbf{a}_{B_0}(x) =
\bigl(-\tfrac{1}{2} B_0 x_2, \tfrac{1}{2} B_0 x_1, 0\bigr)^\top$ whose curl is the uniform axial
magnetic flux density $(0, 0, B_0)^\top$. -/
noncomputable def uniformFluxPotential3D (B₀ : ℝ) (x : Space3D) : Space3D :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-(B₀ / 2) * x.ofLp 1, (B₀ / 2) * x.ofLp 0, 0]

lemma uniformFluxPotential3D_def (B₀ : ℝ) (x : Space3D) :
    uniformFluxPotential3D B₀ x =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-(B₀ / 2) * x.ofLp 1, (B₀ / 2) * x.ofLp 0, 0] := rfl

private noncomputable def uniformFluxPotential3DCLM (B₀ : ℝ) : Space3D →L[ℝ] Space3D :=
  LinearMap.toContinuousLinearMap
    { toFun := uniformFluxPotential3D B₀
      map_add' := fun x y ↦ by
        ext k
        fin_cases k <;> simp [uniformFluxPotential3D, mul_add]
      map_smul' := fun c x ↦ by
        ext k
        fin_cases k <;> simp [uniformFluxPotential3D, mul_left_comm] }

private lemma eq_uniformFluxPotential3DCLM (B₀ : ℝ) :
    uniformFluxPotential3D B₀ = ⇑(uniformFluxPotential3DCLM B₀) := rfl

/-- The linear rotational vector potential `uniformFluxPotential3D B₀` is everywhere Fréchet
differentiable on $\mathbb{R}^3$. -/
theorem differentiable_uniformFluxPotential3D (B₀ : ℝ) :
    Differentiable ℝ (uniformFluxPotential3D B₀) := by
  rw [eq_uniformFluxPotential3DCLM]
  exact (uniformFluxPotential3DCLM B₀).differentiable

/-- The curl of `uniformFluxPotential3D B₀` at every point $x \in \mathbb{R}^3$ is the uniform
axial magnetic flux density $(0, 0, B_0)^\top$. -/
theorem curl3D_uniformFluxPotential3D (B₀ : ℝ) (x : Space3D) :
    curl3D (uniformFluxPotential3D B₀) x = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, B₀] := by
  have hfderiv : fderiv ℝ (uniformFluxPotential3D B₀) x = uniformFluxPotential3DCLM B₀ := by
    rw [eq_uniformFluxPotential3DCLM]
    exact (uniformFluxPotential3DCLM B₀).fderiv
  ext k
  fin_cases k <;>
    simp [curl3D, coordDeriv3D, hfderiv, uniformFluxPotential3DCLM, uniformFluxPotential3D,
      basisVec3D]

/-- Time-varying scaling $b(t)\,\mathbf{a}_1(x)$ of the unit rotational vector potential solves the
pointwise strong $A^*$ eddy-current equation for uniform reluctivity $\nu_0$ whenever $b$ has
derivative $b'$ at $t$ and the stranded-conductor current matches
$(\sigma(x)\,b')\,\mathbf{a}_1(x)$. -/
theorem isEddyCurrentFieldAt_uniformFluxPotential3D {nM : Type*} [Fintype nM]
    (σ : Space3D → ℝ) (ν₀ : ℝ) (χ : nM → Space3D → Space3D) {b : ℝ → ℝ} {b' : ℝ}
    {iM : nM → ℝ} {t : ℝ} {x : Space3D} (hb : HasDerivAt b b' t)
    (hj : strandedCurrent3D χ iM x = (σ x * b') • uniformFluxPotential3D 1 x) :
    IsEddyCurrentFieldAt σ (fun _ ↦ ν₀) χ (fun s y ↦ b s • uniformFluxPotential3D 1 y)
      (fun y ↦ b' • uniformFluxPotential3D 1 y) iM t x := by
  have hcurl :
      (fun y ↦ ν₀ • curl3D (fun z ↦ b t • uniformFluxPotential3D 1 z) y) =
        fun _ ↦ ν₀ • (b t • (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1]) := by
    ext y k
    have hd : DifferentiableAt ℝ (uniformFluxPotential3D 1) y :=
      differentiable_uniformFluxPotential3D 1 y
    change (ν₀ • curl3D ((b t) • uniformFluxPotential3D 1) y).ofLp k = _
    rw [curl3D_smul (b t) hd, curl3D_uniformFluxPotential3D]
  refine ⟨hb.smul_const (uniformFluxPotential3D 1 x),
    (differentiable_uniformFluxPotential3D 1 x).const_smul (b t), ?_, ?_⟩
  · rw [hcurl]
    exact differentiableAt_const _
  · rw [hcurl, curl3D_const, add_zero, smul_smul, hj]

/-! ### Finite-element Galerkin matrices and semi-discrete weak-form equivalence -/

/-- Finite-element conductivity mass matrix $M_\sigma$ with entries
$(M_\sigma)_{j,k} = \int_\Omega \sigma(x)\,\langle \boldsymbol{\varphi}_j(x),
\boldsymbol{\varphi}_k(x)\rangle\,d\mu(x)$. -/
noncomputable def feMassMatrix {Ω nA : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (σ : Ω → ℝ) (φ : nA → Ω → Space3D) : Matrix nA nA ℝ :=
  Matrix.of fun j k ↦ ∫ x, σ x * ⟪φ j x, φ k x⟫_ℝ ∂μ

lemma feMassMatrix_def {Ω nA : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (σ : Ω → ℝ) (φ : nA → Ω → Space3D) :
    feMassMatrix μ σ φ = Matrix.of fun j k ↦ ∫ x, σ x * ⟪φ j x, φ k x⟫_ℝ ∂μ := rfl

@[simp, grind =]
lemma feMassMatrix_apply {Ω nA : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (σ : Ω → ℝ) (φ : nA → Ω → Space3D) (j k : nA) :
    feMassMatrix μ σ φ j k = ∫ x, σ x * ⟪φ j x, φ k x⟫_ℝ ∂μ := rfl

/-- Finite-element reluctivity curl-curl stiffness matrix $K_\nu$ with entries
$(K_\nu)_{j,k} = \int_\Omega \nu(x)\,\langle \mathbf{c}_j(x), \mathbf{c}_k(x)\rangle\,d\mu(x)$
for basis curl fields $\mathbf{c}_j$. -/
noncomputable def feCurlMatrix {Ω nA : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν : Ω → ℝ) (curlφ : nA → Ω → Space3D) : Matrix nA nA ℝ :=
  Matrix.of fun j k ↦ ∫ x, ν x * ⟪curlφ j x, curlφ k x⟫_ℝ ∂μ

lemma feCurlMatrix_def {Ω nA : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν : Ω → ℝ) (curlφ : nA → Ω → Space3D) :
    feCurlMatrix μ ν curlφ = Matrix.of fun j k ↦ ∫ x, ν x * ⟪curlφ j x, curlφ k x⟫_ℝ ∂μ := rfl

@[simp, grind =]
lemma feCurlMatrix_apply {Ω nA : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν : Ω → ℝ) (curlφ : nA → Ω → Space3D) (j k : nA) :
    feCurlMatrix μ ν curlφ j k = ∫ x, ν x * ⟪curlφ j x, curlφ k x⟫_ℝ ∂μ := rfl

/-- Three-dimensional finite-element reluctivity curl-curl stiffness matrix $K_\nu$ assembled from
spatial vector basis functions $\boldsymbol{\varphi}_j : \mathbb{R}^3 \to \mathbb{R}^3$ via
`curl3D`. -/
noncomputable def feCurl3DMatrix {nA : Type*} (μ : Measure Space3D) (ν : Space3D → ℝ)
    (φ : nA → Space3D → Space3D) : Matrix nA nA ℝ :=
  feCurlMatrix μ ν (fun j x ↦ curl3D (φ j) x)

lemma feCurl3DMatrix_def {nA : Type*} (μ : Measure Space3D) (ν : Space3D → ℝ)
    (φ : nA → Space3D → Space3D) :
    feCurl3DMatrix μ ν φ = feCurlMatrix μ ν (fun j x ↦ curl3D (φ j) x) := rfl

@[simp, grind =]
lemma feCurl3DMatrix_apply {nA : Type*} (μ : Measure Space3D) (ν : Space3D → ℝ)
    (φ : nA → Space3D → Space3D) (j k : nA) :
    feCurl3DMatrix μ ν φ j k = ∫ x, ν x * ⟪curl3D (φ j) x, curl3D (φ k) x⟫_ℝ ∂μ := rfl

/-- Finite-element winding coupling matrix $X$ with entries
$X_{j,m} = \int_\Omega \langle \boldsymbol{\varphi}_j(x),
\boldsymbol{\chi}_m(x)\rangle\,d\mu(x)$. -/
noncomputable def feWindingMatrix {Ω nA nM : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : nA → Ω → Space3D) (χ : nM → Ω → Space3D) : Matrix nA nM ℝ :=
  Matrix.of fun j m ↦ ∫ x, ⟪φ j x, χ m x⟫_ℝ ∂μ

lemma feWindingMatrix_def {Ω nA nM : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : nA → Ω → Space3D) (χ : nM → Ω → Space3D) :
    feWindingMatrix μ φ χ = Matrix.of fun j m ↦ ∫ x, ⟪φ j x, χ m x⟫_ℝ ∂μ := rfl

@[simp, grind =]
lemma feWindingMatrix_apply {Ω nA nM : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : nA → Ω → Space3D) (χ : nM → Ω → Space3D) (j : nA) (m : nM) :
    feWindingMatrix μ φ χ j m = ∫ x, ⟪φ j x, χ m x⟫_ℝ ∂μ := rfl

/-- The finite-element conductivity mass matrix $M_\sigma$ is symmetric. -/
theorem isSymm_feMassMatrix {Ω nA : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (σ : Ω → ℝ) (φ : nA → Ω → Space3D) :
    (feMassMatrix μ σ φ).IsSymm := by
  ext j k
  simp only [transpose_apply, feMassMatrix_apply, real_inner_comm]

/-- The finite-element reluctivity curl-curl matrix $K_\nu$ is symmetric. -/
theorem isSymm_feCurlMatrix {Ω nA : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν : Ω → ℝ) (curlφ : nA → Ω → Space3D) :
    (feCurlMatrix μ ν curlφ).IsSymm :=
  isSymm_feMassMatrix μ ν curlφ

/-- The three-dimensional finite-element reluctivity curl-curl matrix `feCurl3DMatrix` is
symmetric. -/
theorem isSymm_feCurl3DMatrix {nA : Type*} (μ : Measure Space3D) (ν : Space3D → ℝ)
    (φ : nA → Space3D → Space3D) :
    (feCurl3DMatrix μ ν φ).IsSymm :=
  isSymm_feCurlMatrix μ ν (fun j x ↦ curl3D (φ j) x)

private lemma sum_weighted_inner_integral {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {w : Ω → ℝ} {ψ : ι → Ω → Space3D}
    (hint : ∀ j k, Integrable (fun x ↦ w x * ⟪ψ j x, ψ k x⟫_ℝ) μ)
    (s : Finset ι) (v : ι → ℝ) :
    (∑ j ∈ s, ∑ k ∈ s, v j * (∫ x, w x * ⟪ψ j x, ψ k x⟫_ℝ ∂μ) * v k) =
      ∫ x, w x * ‖∑ j ∈ s, v j • ψ j x‖ ^ 2 ∂μ := by
  have h1 :
      (∑ j ∈ s, ∑ k ∈ s, v j * (∫ x, w x * ⟪ψ j x, ψ k x⟫_ℝ ∂μ) * v k) =
        ∑ j ∈ s, ∑ k ∈ s, ∫ x, v j * (w x * ⟪ψ j x, ψ k x⟫_ℝ) * v k ∂μ := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← integral_const_mul, ← integral_mul_const]
  rw [h1]
  have hint_jk : ∀ j k, Integrable (fun x ↦ v j * (w x * ⟪ψ j x, ψ k x⟫_ℝ) * v k) μ :=
    fun j k ↦ ((hint j k).const_mul (v j)).mul_const (v k)
  have h2 :
      (∑ j ∈ s, ∑ k ∈ s, ∫ x, v j * (w x * ⟪ψ j x, ψ k x⟫_ℝ) * v k ∂μ) =
        ∫ x, ∑ j ∈ s, ∑ k ∈ s, v j * (w x * ⟪ψ j x, ψ k x⟫_ℝ) * v k ∂μ := by
    trans ∑ j ∈ s, ∫ x, ∑ k ∈ s, v j * (w x * ⟪ψ j x, ψ k x⟫_ℝ) * v k ∂μ
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (integral_finsetSum s fun k _ ↦ hint_jk j k).symm
    · exact (integral_finsetSum s fun j _ ↦
        integrable_finsetSum s fun k _ ↦ hint_jk j k).symm
  rw [h2]
  congr 1
  ext x
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Quadratic form identity for the finite-element conductivity mass matrix:
$v^\top M_\sigma v = \int_\Omega \sigma(x)\,\bigl\|\sum_j v_j\,\boldsymbol{\varphi}_j(x)\bigr\|^2
\,d\mu(x)$. -/
theorem dotProduct_feMassMatrix_mulVec {Ω nA : Type*} [MeasurableSpace Ω] [Fintype nA]
    {μ : Measure Ω} {σ : Ω → ℝ} {φ : nA → Ω → Space3D}
    (hint : ∀ j k, Integrable (fun x ↦ σ x * ⟪φ j x, φ k x⟫_ℝ) μ) (v : nA → ℝ) :
    v ⬝ᵥ (feMassMatrix μ σ φ *ᵥ v) = ∫ x, σ x * ‖∑ j, v j • φ j x‖ ^ 2 ∂μ := by
  simp only [dotProduct, mulVec, feMassMatrix_apply, Finset.mul_sum, ← mul_assoc]
  exact sum_weighted_inner_integral μ hint Finset.univ v

/-- Quadratic form identity for the finite-element reluctivity curl-curl matrix:
$v^\top K_\nu v = \int_\Omega \nu(x)\,\bigl\|\sum_j v_j\,\mathbf{c}_j(x)\bigr\|^2\,d\mu(x)$. -/
theorem dotProduct_feCurlMatrix_mulVec {Ω nA : Type*} [MeasurableSpace Ω] [Fintype nA]
    {μ : Measure Ω} {ν : Ω → ℝ} {curlφ : nA → Ω → Space3D}
    (hint : ∀ j k, Integrable (fun x ↦ ν x * ⟪curlφ j x, curlφ k x⟫_ℝ) μ) (v : nA → ℝ) :
    v ⬝ᵥ (feCurlMatrix μ ν curlφ *ᵥ v) = ∫ x, ν x * ‖∑ j, v j • curlφ j x‖ ^ 2 ∂μ :=
  dotProduct_feMassMatrix_mulVec hint v

/-- Under pointwise nonnegative conductivity $\sigma \ge 0$ and pairwise integrability of the
weighted basis inner products, the finite-element mass matrix $M_\sigma$ is positive
semidefinite. -/
theorem posSemidef_feMassMatrix {Ω nA : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : Ω → ℝ} {φ : nA → Ω → Space3D} (hσ : ∀ x, 0 ≤ σ x)
    (hint : ∀ j k, Integrable (fun x ↦ σ x * ⟪φ j x, φ k x⟫_ℝ) μ) :
    (feMassMatrix μ σ φ).PosSemidef := by
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [isHermitian_iff_isSymm]
    exact isSymm_feMassMatrix μ σ φ
  · simp only [Finsupp.sum, star_trivial, feMassMatrix_apply]
    rw [sum_weighted_inner_integral μ hint v.support v]
    exact integral_nonneg fun x ↦ mul_nonneg (hσ x) (sq_nonneg _)

/-- Under pointwise nonnegative reluctivity $\nu \ge 0$ and pairwise integrability of the weighted
curl-basis inner products, the finite-element curl-curl matrix $K_\nu$ is positive semidefinite. -/
theorem posSemidef_feCurlMatrix {Ω nA : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Ω → ℝ} {curlφ : nA → Ω → Space3D} (hν : ∀ x, 0 ≤ ν x)
    (hint : ∀ j k, Integrable (fun x ↦ ν x * ⟪curlφ j x, curlφ k x⟫_ℝ) μ) :
    (feCurlMatrix μ ν curlφ).PosSemidef :=
  posSemidef_feMassMatrix hν hint

/-- Under pointwise nonnegative reluctivity $\nu \ge 0$ and pairwise integrability of the weighted
3D curl inner products, `feCurl3DMatrix` is positive semidefinite. -/
theorem posSemidef_feCurl3DMatrix {nA : Type*} {μ : Measure Space3D} {ν : Space3D → ℝ}
    {φ : nA → Space3D → Space3D} (hν : ∀ x, 0 ≤ ν x)
    (hint : ∀ j k, Integrable (fun x ↦ ν x * ⟪curl3D (φ j) x, curl3D (φ k) x⟫_ℝ) μ) :
    (feCurl3DMatrix μ ν φ).PosSemidef :=
  posSemidef_feCurlMatrix hν hint

private lemma weighted_sum_inner_eq {Ω ι : Type*} [Fintype ι]
    (w : Ω → ℝ) (ψ : ι → Ω → Space3D) (c : ι → ℝ) (j : ι) :
    (fun x ↦ w x * ⟪∑ k, c k • ψ k x, ψ j x⟫_ℝ) =
      fun x ↦ ∑ k, c k * (w x * ⟪ψ j x, ψ k x⟫_ℝ) := by
  ext x
  rw [sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_left, real_inner_comm]
  ring

private lemma integrable_weighted_sum_inner {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {w : Ω → ℝ} {ψ : ι → Ω → Space3D}
    (hint : ∀ j k, Integrable (fun x ↦ w x * ⟪ψ j x, ψ k x⟫_ℝ) μ) (c : ι → ℝ) (j : ι) :
    Integrable (fun x ↦ w x * ⟪∑ k, c k • ψ k x, ψ j x⟫_ℝ) μ := by
  rw [weighted_sum_inner_eq]
  exact integrable_finsetSum Finset.univ fun k _ ↦ (hint j k).const_mul (c k)

private lemma integral_weighted_sum_inner {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {w : Ω → ℝ} {ψ : ι → Ω → Space3D}
    (hint : ∀ j k, Integrable (fun x ↦ w x * ⟪ψ j x, ψ k x⟫_ℝ) μ) (c : ι → ℝ) (j : ι) :
    (∫ x, w x * ⟪∑ k, c k • ψ k x, ψ j x⟫_ℝ ∂μ) = (feMassMatrix μ w ψ *ᵥ c) j := by
  rw [weighted_sum_inner_eq,
    integral_finsetSum Finset.univ fun k _ ↦ (hint j k).const_mul (c k)]
  simp only [mulVec, dotProduct, feMassMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, mul_comm]

/-- Spatial Galerkin weak-form equivalence: under pairwise integrability of the basis inner
products, testing the expanded fields $\sum_k a'_k \boldsymbol{\varphi}_k$,
$\sum_k a_k \mathbf{c}_k$, and $\sum_m i_{M,m} \boldsymbol{\chi}_m$ against every basis test
function $\boldsymbol{\varphi}_j$ (and curl test field $\mathbf{c}_j$) is equivalent to the
matrix-vector system $M_\sigma a' + K_\nu a = X i_M$. -/
theorem feGalerkin_iff_matrixEq {Ω nA nM : Type*} [MeasurableSpace Ω] [Fintype nA] [Fintype nM]
    {μ : Measure Ω} {σ ν : Ω → ℝ} {φ curlφ : nA → Ω → Space3D} {χ : nM → Ω → Space3D}
    (hintσ : ∀ j k, Integrable (fun x ↦ σ x * ⟪φ j x, φ k x⟫_ℝ) μ)
    (hintν : ∀ j k, Integrable (fun x ↦ ν x * ⟪curlφ j x, curlφ k x⟫_ℝ) μ)
    (hintχ : ∀ j m, Integrable (fun x ↦ ⟪φ j x, χ m x⟫_ℝ) μ)
    (a a' : nA → ℝ) (iM : nM → ℝ) :
    (∀ j : nA,
      ∫ x, (σ x * ⟪∑ k, a' k • φ k x, φ j x⟫_ℝ +
        ν x * ⟪∑ k, a k • curlφ k x, curlφ j x⟫_ℝ) ∂μ =
      ∫ x, ⟪∑ m, iM m • χ m x, φ j x⟫_ℝ ∂μ) ↔
      feMassMatrix μ σ φ *ᵥ a' + feCurlMatrix μ ν curlφ *ᵥ a =
        feWindingMatrix μ φ χ *ᵥ iM := by
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  have hL :
      (∫ x, (σ x * ⟪∑ k, a' k • φ k x, φ j x⟫_ℝ +
        ν x * ⟪∑ k, a k • curlφ k x, curlφ j x⟫_ℝ) ∂μ) =
        (feMassMatrix μ σ φ *ᵥ a' + feCurlMatrix μ ν curlφ *ᵥ a) j := by
    rw [integral_add (integrable_weighted_sum_inner hintσ a' j)
        (integrable_weighted_sum_inner hintν a j),
      integral_weighted_sum_inner hintσ a' j, integral_weighted_sum_inner hintν a j]
    rfl
  have hR :
      (∫ x, ⟪∑ m, iM m • χ m x, φ j x⟫_ℝ ∂μ) = (feWindingMatrix μ φ χ *ᵥ iM) j := by
    have hpt : (fun x ↦ ⟪∑ m, iM m • χ m x, φ j x⟫_ℝ) =
        fun x ↦ ∑ m, iM m * ⟪φ j x, χ m x⟫_ℝ := by
      ext x
      rw [sum_inner]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [real_inner_smul_left, real_inner_comm]
    rw [hpt, integral_finsetSum Finset.univ fun m _ ↦ (hintχ j m).const_mul (iM m)]
    simp only [mulVec, dotProduct, feWindingMatrix_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, mul_comm]
  rw [hL, hR]

/-- Three-dimensional specialization of `feGalerkin_iff_matrixEq` on $\mathbb{R}^3$ relating the
Galerkin weak form with `curl3D` and `strandedCurrent3D` to `feMassMatrix`, `feCurl3DMatrix`, and
`feWindingMatrix`. -/
theorem feGalerkin3D_iff_matrixEq {nA nM : Type*} [Fintype nA] [Fintype nM]
    {μ : Measure Space3D} {σ ν : Space3D → ℝ} {φ : nA → Space3D → Space3D}
    {χ : nM → Space3D → Space3D}
    (hintσ : ∀ j k, Integrable (fun x ↦ σ x * ⟪φ j x, φ k x⟫_ℝ) μ)
    (hintν : ∀ j k, Integrable (fun x ↦ ν x * ⟪curl3D (φ j) x, curl3D (φ k) x⟫_ℝ) μ)
    (hintχ : ∀ j m, Integrable (fun x ↦ ⟪φ j x, χ m x⟫_ℝ) μ)
    (a a' : nA → ℝ) (iM : nM → ℝ) :
    (∀ j : nA,
      ∫ x, (σ x * ⟪∑ k, a' k • φ k x, φ j x⟫_ℝ +
        ν x * ⟪∑ k, a k • curl3D (φ k) x, curl3D (φ j) x⟫_ℝ) ∂μ =
      ∫ x, ⟪strandedCurrent3D χ iM x, φ j x⟫_ℝ ∂μ) ↔
      feMassMatrix μ σ φ *ᵥ a' + feCurl3DMatrix μ ν φ *ᵥ a =
        feWindingMatrix μ φ χ *ᵥ iM :=
  feGalerkin_iff_matrixEq hintσ hintν hintχ a a' iM

end Papers.arxiv_2404_15438
