module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, David J. W. Simpson,
   "Robust chaos in $\mathbb{R}^n$", arXiv:2410.22563 (v1), https://arxiv.org/abs/2410.22563.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Definitions for the `n`-Dimensional Border-Collision Normal Form

This module formalizes the geometric and dynamical objects of the `n`-dimensional
border-collision normal form (BCNF) studied by Ghosh and Simpson (`arXiv:2410.22563v1`),
including the companion-matrix affine pieces `f_L` and `f_R`, the switching manifold `Σ`,
the fixed points `Y` and `X`, the one-direction-of-expansion eigenvalue assumption,
the one-dimensional skew tent map limit, forward-invariant sets and trapping regions,
invariant and expanding cones, the polytope `Ω` with vertices `C`, `P^{(s)}` and
switching-manifold intersections `Q^{(s)}`, and the cone `Ψ`.

## Main declarations

* `matVec`, `matVecCLM`: action of an `n × n` real matrix on `EuclideanSpace ℝ (Fin n)`
  and its bundled continuous linear map.
* `firstCoord`: the first coordinate `x₁` of `x ∈ EuclideanSpace ℝ (Fin n)`.
* `bcnfMatrix`, `bcnfVec`, `bcnfLeft`, `bcnfRight`, `bcnfMap`: the companion matrices `A_L, A_R`,
  shift vector `b`, affine pieces `f_L, f_R`, and two-piece BCNF map `f`.
* `switchingManifold`, `leftHalfSpace`, `rightHalfSpace`: the switching hyperplane `Σ` and
  open half-spaces.
* `bcnfCharPoly`, `bcnfDelta`, `fixedPointY`, `fixedPointX`: characteristic polynomial formula,
  determinant `Δ = det(I - A)`, and fixed points `Y` and `X` of `f_L` and `f_R`.
* `IsSingleUnstableEigenvalue`, `IsOneDirectionExpanding`, `HasOneUnstableDirection`:
  one-direction-of-expansion eigenvalue condition.
* `skewTentMap`, `skewTentFixedPoint`, `skewTentPreimage`: the one-dimensional skew tent map
  and its invariant interval.
* `IsForwardInvariant`, `IsTrappingRegion`, `trappingAttractor`: forward invariance,
  trapping regions, and maximal invariant set intersection.
* `IsCone`, `IsInvariantCone`, `IsContractingInvariantCone`, `IsExpandingCone`: cone
  invariance, contracting-invariance, and expansion under a family of matrices.
* `leftEigenvectorU`, `stableHyperplaneE`, `boundM`, `slabH`, `leftBoundaryK`,
  `vertexC1`, `vertexC`, `polytopeOmega`, `vertexP`, `intersectionQ`: geometric components
  of the candidate forward-invariant polytope `Ω`.
* `boundN`, `coneSlicePsi1`, `conePsi`: the cross-section bounds `N_i`, unit-first-coordinate
  slice, and cone `Ψ`.

## Source correspondence

* `\label{eq:bcnf}`, `\label{eq:bcnfALARb}`, `\label{eq:fLfR}`, `\label{eq:Sigma}`:
  `bcnfMatrix`, `bcnfVec`, `bcnfLeft`, `bcnfRight`, `bcnfMap`, `switchingManifold`,
  `leftHalfSpace`, `rightHalfSpace`.
* `\label{eq:charPolys}`, `\label{eq:Y}`, `\label{eq:X}`, `\label{as:main}`, `\label{eq:Y2}`,
  `\label{eq:Delta}`: `bcnfCharPoly`, `bcnfDelta`, `fixedPointY`, `fixedPointX`,
  `bcnfLeft_fixedPointY`, `bcnfRight_fixedPointX`, `IsSingleUnstableEigenvalue`,
  `IsOneDirectionExpanding`, `HasOneUnstableDirection`.
* `\label{eq:skewTentMap}`, `\label{eq:fixedPoint}`, `\label{eq:preimage}`:
  `skewTentMap`, `skewTentFixedPoint`, `skewTentPreimage`, `skewTentMap_mapsTo_Icc`.
* `\label{df:trappingRegion}`, `\label{df:iec}`: `IsForwardInvariant`, `IsTrappingRegion`,
  `trappingAttractor`, `IsCone`, `IsInvariantCone`, `IsContractingInvariantCone`,
  `IsExpandingCone`.
* `\label{eq:Mi}`, `\label{eq:H}`, `\label{eq:K}`, `\label{eq:Omega}`, `\label{eq:Ni}`,
  `\label{eq:Psi}`, `\label{eq:u}`, `\label{eq:E}`, `\label{eq:C1}`, `\label{eq:P1}`,
  `\label{eq:Q}`: `boundM`, `slabH`, `leftBoundaryK`, `polytopeOmega`, `boundN`,
  `coneSlicePsi1`, `conePsi`, `leftEigenvectorU`, `stableHyperplaneE`, `vertexC1`,
  `vertexC`, `vertexP`, `intersectionQ`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_22563

/-! ### Vector/Matrix Action and First Coordinate on `EuclideanSpace ℝ (Fin n)` -/

/-- Left multiplication of a vector in `EuclideanSpace ℝ (Fin n)` by an `n × n` real matrix. -/
def matVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A.mulVec x.ofLp)

lemma matVec_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matVec A x = WithLp.toLp 2 (A.mulVec x.ofLp) := by
  rfl

@[simp]
lemma matVec_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    matVec A x i = ∑ j : Fin n, A i j * x j := by
  rfl

@[simp]
lemma matVec_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matVec A 0 = 0 := by
  ext i
  simp

@[simp]
lemma matVec_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    matVec A (x + y) = matVec A x + matVec A y := by
  ext i
  simp [mul_add, Finset.sum_add_distrib]

@[simp]
lemma matVec_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    matVec A (x - y) = matVec A x - matVec A y := by
  ext i
  simp [mul_sub, Finset.sum_sub_distrib]

@[simp]
lemma matVec_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matVec A (c • x) = c • matVec A x := by
  ext i
  simp [Finset.mul_sum, mul_left_comm]

@[simp]
lemma matVec_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matVec A (-x) = -matVec A x := by
  ext i
  simp

@[simp]
lemma matVec_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matVec 1 x = x := by
  ext i
  simp [Matrix.one_apply]

lemma matVec_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matVec (A * B) x = matVec A (matVec B x) := by
  ext i
  change ((A * B).mulVec x.ofLp) i = (A.mulVec (B.mulVec x.ofLp)) i
  rw [← Matrix.mulVec_mulVec]

lemma continuous_matVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (matVec A) := by
  have h : matVec A = fun x ↦ WithLp.toLp 2 (A.mulVec x.ofLp) := rfl
  rw [h]
  fun_prop

/-- The action of an `n × n` real matrix on `EuclideanSpace ℝ (Fin n)` as a continuous
linear map. -/
def matVecCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  { toFun := matVec A
    map_add' := matVec_add A
    map_smul' := matVec_smul A
    cont := continuous_matVec A }

lemma matVecCLM_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matVecCLM A =
      { toFun := matVec A
        map_add' := matVec_add A
        map_smul' := matVec_smul A
        cont := continuous_matVec A } := by
  rfl

@[simp]
lemma matVecCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matVecCLM A x = matVec A x := by
  rfl

/-- The first coordinate `x₁` of a vector `x ∈ EuclideanSpace ℝ (Fin n)`
(equal to `0` when `n = 0`). -/
def firstCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 0 < n then x ⟨0, h⟩ else 0

lemma firstCoord_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    firstCoord x = if h : 0 < n then x ⟨0, h⟩ else 0 := by
  rfl

@[simp]
lemma firstCoord_eq_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (h : 0 < n) :
    firstCoord x = x ⟨0, h⟩ := by
  simp [firstCoord, h]

@[simp]
lemma firstCoord_zero (n : ℕ) :
    firstCoord (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [firstCoord]

@[simp]
lemma firstCoord_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    firstCoord (x + y) = firstCoord x + firstCoord y := by
  by_cases h : 0 < n <;> simp [firstCoord, h]

@[simp]
lemma firstCoord_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    firstCoord (x - y) = firstCoord x - firstCoord y := by
  by_cases h : 0 < n <;> simp [firstCoord, h]

@[simp]
lemma firstCoord_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    firstCoord (c • x) = c * firstCoord x := by
  by_cases h : 0 < n <;> simp [firstCoord, h]

@[simp]
lemma firstCoord_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    firstCoord (-x) = -firstCoord x := by
  by_cases h : 0 < n <;> simp [firstCoord, h]

lemma continuous_firstCoord (n : ℕ) :
    Continuous (firstCoord : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have hdef : (firstCoord : EuclideanSpace ℝ (Fin n) → ℝ) =
      fun x ↦ if h : 0 < n then x ⟨0, h⟩ else 0 := rfl
  rw [hdef]
  by_cases h : 0 < n
  · simp only [h, ↓reduceDIte]
    exact PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, h⟩
  · simp only [h, ↓reduceDIte]
    exact continuous_const

/-! ### BCNF Matrices, Pieces, and Switching Manifold -/

/-- Companion matrix of the `n`-dimensional border-collision normal form with first column
`-a` and superdiagonal `1` (`\label{eq:bcnfALARb}`). -/
def bcnfMatrix {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j.val = 0 then -a i else if i.val + 1 = j.val then 1 else 0

lemma bcnfMatrix_def {n : ℕ} (a : Fin n → ℝ) :
    bcnfMatrix a =
      Matrix.of fun i j ↦ if j.val = 0 then -a i else if i.val + 1 = j.val then 1 else 0 := by
  rfl

@[simp]
lemma bcnfMatrix_apply {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) :
    bcnfMatrix a i j = if j.val = 0 then -a i else if i.val + 1 = j.val then 1 else 0 := by
  rfl

/-- Constant shift vector `b = (1, 0, …, 0)ᵀ` of the border-collision normal form
(`\label{eq:bcnfALARb}`). -/
def bcnfVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if i.val = 0 then 1 else 0

lemma bcnfVec_def (n : ℕ) :
    bcnfVec n = WithLp.toLp 2 fun i ↦ if i.val = 0 then 1 else 0 := by
  rfl

@[simp]
lemma bcnfVec_apply {n : ℕ} (i : Fin n) :
    bcnfVec n i = if i.val = 0 then 1 else 0 := by
  rfl

/-- For `0 < n`, the first coordinate of `bcnfVec n` is `1`. -/
lemma firstCoord_bcnfVec {n : ℕ} (h : 0 < n) :
    firstCoord (bcnfVec n) = 1 := by
  simp [h]

/-- Left affine piece `f_L(x) = A_L x + b` of the border-collision normal form
(`\label{eq:fLfR}`). -/
def bcnfLeft {n : ℕ} (aL : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  matVec (bcnfMatrix aL) x + bcnfVec n

lemma bcnfLeft_def {n : ℕ} (aL : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    bcnfLeft aL x = matVec (bcnfMatrix aL) x + bcnfVec n := by
  rfl

@[simp]
lemma bcnfLeft_apply {n : ℕ} (aL : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    bcnfLeft aL x i = matVec (bcnfMatrix aL) x i + bcnfVec n i := by
  rfl

/-- Right affine piece `f_R(x) = A_R x + b` of the border-collision normal form
(`\label{eq:fLfR}`). -/
def bcnfRight {n : ℕ} (aR : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  matVec (bcnfMatrix aR) x + bcnfVec n

lemma bcnfRight_def {n : ℕ} (aR : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    bcnfRight aR x = matVec (bcnfMatrix aR) x + bcnfVec n := by
  rfl

@[simp]
lemma bcnfRight_apply {n : ℕ} (aR : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    bcnfRight aR x i = matVec (bcnfMatrix aR) x i + bcnfVec n i := by
  rfl

/-- The two-piece `n`-dimensional border-collision normal form map `f` (`\label{eq:bcnf}`). -/
noncomputable def bcnfMap {n : ℕ} (aL aR : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if firstCoord x ≤ 0 then bcnfLeft aL x else bcnfRight aR x

lemma bcnfMap_def {n : ℕ} (aL aR : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    bcnfMap aL aR x = if firstCoord x ≤ 0 then bcnfLeft aL x else bcnfRight aR x := by
  rfl

/-- The switching manifold `Σ = {x ∈ ℝ^n | x₁ = 0}` (`\label{eq:Sigma}`). -/
def switchingManifold (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | firstCoord x = 0}

lemma switchingManifold_def (n : ℕ) :
    switchingManifold n = {x | firstCoord x = 0} := by
  rfl

@[simp]
lemma mem_switchingManifold_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ switchingManifold n ↔ firstCoord x = 0 := by
  rfl

/-- The open left half-space `{x ∈ ℝ^n | x₁ < 0}`. -/
def leftHalfSpace (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | firstCoord x < 0}

lemma leftHalfSpace_def (n : ℕ) :
    leftHalfSpace n = {x | firstCoord x < 0} := by
  rfl

@[simp]
lemma mem_leftHalfSpace_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ leftHalfSpace n ↔ firstCoord x < 0 := by
  rfl

/-- The open right half-space `{x ∈ ℝ^n | 0 < x₁}`. -/
def rightHalfSpace (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 < firstCoord x}

lemma rightHalfSpace_def (n : ℕ) :
    rightHalfSpace n = {x | 0 < firstCoord x} := by
  rfl

@[simp]
lemma mem_rightHalfSpace_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rightHalfSpace n ↔ 0 < firstCoord x := by
  rfl

/-- On the switching manifold `x₁ = 0`, the left and right affine pieces coincide. -/
lemma bcnfLeft_eq_bcnfRight_of_firstCoord_eq_zero {n : ℕ} (aL aR : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : firstCoord x = 0) :
    bcnfLeft aL x = bcnfRight aR x := by
  ext i
  simp only [bcnfLeft_apply, bcnfRight_apply, add_left_inj, matVec_apply, bcnfMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.val = 0
  · have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
    rw [hj0]
    have hx0 : x ⟨0, hn⟩ = 0 := by simpa [hn] using hx
    simp [hx0]
  · simp [hj]

lemma bcnfMap_of_firstCoord_le_zero {n : ℕ} (aL aR : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : firstCoord x ≤ 0) :
    bcnfMap aL aR x = bcnfLeft aL x := by
  simp [bcnfMap, hx]

lemma bcnfMap_of_firstCoord_nonneg {n : ℕ} (aL aR : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 ≤ firstCoord x) :
    bcnfMap aL aR x = bcnfRight aR x := by
  rcases hx.eq_or_lt with h0 | hpos
  · rw [bcnfMap_of_firstCoord_le_zero aL aR h0.symm.le]
    exact bcnfLeft_eq_bcnfRight_of_firstCoord_eq_zero aL aR h0.symm
  · have hnot : ¬ (firstCoord x ≤ 0) := not_le.mpr hpos
    simp [bcnfMap, hnot]

lemma continuous_bcnfLeft {n : ℕ} (aL : Fin n → ℝ) :
    Continuous (bcnfLeft aL) :=
  (continuous_matVec (bcnfMatrix aL)).add continuous_const

lemma continuous_bcnfRight {n : ℕ} (aR : Fin n → ℝ) :
    Continuous (bcnfRight aR) :=
  (continuous_matVec (bcnfMatrix aR)).add continuous_const

/-- The border-collision normal form map `f` is continuous on `ℝ^n`. -/
lemma continuous_bcnfMap {n : ℕ} (aL aR : Fin n → ℝ) :
    Continuous (bcnfMap aL aR) :=
  Continuous.if_le (continuous_bcnfLeft aL) (continuous_bcnfRight aR)
    (continuous_firstCoord n) continuous_const
    (fun _ hx ↦ bcnfLeft_eq_bcnfRight_of_firstCoord_eq_zero aL aR hx)

/-! ### Characteristic Polynomial, Fixed Points `Y` and `X`, and Assumption 2.1 -/

/-- Characteristic polynomial `λ^n + ∑_{i=1}^n a_i λ^{n-i}` of a BCNF companion matrix
(`\label{eq:charPolys}`). -/
noncomputable def bcnfCharPoly {n : ℕ} (a : Fin n → ℝ) : Polynomial ℝ :=
  Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (n - 1 - i.val)

lemma bcnfCharPoly_def {n : ℕ} (a : Fin n → ℝ) :
    bcnfCharPoly a =
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (n - 1 - i.val) := by
  rfl

/-- Determinant `Δ = 1 + ∑_{j=1}^n a_j` of `I - A` for a BCNF companion matrix `A`
(`\label{eq:Delta}`). -/
def bcnfDelta {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  1 + ∑ j : Fin n, a j

lemma bcnfDelta_def {n : ℕ} (a : Fin n → ℝ) :
    bcnfDelta a = 1 + ∑ j : Fin n, a j := by
  rfl

/-- Fixed point `Y = (I - A_L)⁻¹ b` of the left affine piece `f_L` (`\label{eq:Y}`,
`\label{eq:Y2}`). -/
noncomputable def fixedPointY {n : ℕ} (aL : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    if i.val = 0 then 1 / bcnfDelta aL
    else -(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j) / bcnfDelta aL

lemma fixedPointY_def {n : ℕ} (aL : Fin n → ℝ) :
    fixedPointY aL =
      WithLp.toLp 2 fun i ↦
        if i.val = 0 then 1 / bcnfDelta aL
        else -(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j) / bcnfDelta aL := by
  rfl

@[simp]
lemma fixedPointY_apply {n : ℕ} (aL : Fin n → ℝ) (i : Fin n) :
    fixedPointY aL i =
      if i.val = 0 then 1 / bcnfDelta aL
      else -(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j) / bcnfDelta aL := by
  rfl

/-- Fixed point `X = (I - A_R)⁻¹ b` of the right affine piece `f_R` (`\label{eq:X}`). -/
noncomputable def fixedPointX {n : ℕ} (aR : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  fixedPointY aR

lemma fixedPointX_def {n : ℕ} (aR : Fin n → ℝ) :
    fixedPointX aR = fixedPointY aR := by
  rfl

@[simp]
lemma fixedPointX_apply {n : ℕ} (aR : Fin n → ℝ) (i : Fin n) :
    fixedPointX aR i =
      if i.val = 0 then 1 / bcnfDelta aR
      else -(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aR j) / bcnfDelta aR := by
  rfl

/-- Coordinatewise action of a BCNF companion matrix on a vector in `ℝ^n`. -/
lemma matVec_bcnfMatrix_apply {n : ℕ} (a : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hn : 0 < n) (i : Fin n) :
    matVec (bcnfMatrix a) x i =
      -a i * x ⟨0, hn⟩ + if h : i.val + 1 < n then x ⟨i.val + 1, h⟩ else 0 := by
  rw [matVec_apply]
  have h0 : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ h0]
  have hfirst : bcnfMatrix a i ⟨0, hn⟩ * x ⟨0, hn⟩ = -a i * x ⟨0, hn⟩ := by
    simp [bcnfMatrix_apply]
  rw [hfirst]
  congr 1
  by_cases hi : i.val + 1 < n
  · simp only [hi, ↓reduceDIte]
    let j₁ : Fin n := ⟨i.val + 1, hi⟩
    have hj₁_ne : j₁ ≠ ⟨0, hn⟩ := by
      intro h
      have : i.val + 1 = 0 := congrArg Fin.val h
      omega
    have hj₁_mem : j₁ ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n) :=
      Finset.mem_erase.mpr ⟨hj₁_ne, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hj₁_mem]
    have hterm : bcnfMatrix a i j₁ * x j₁ = x j₁ := by
      simp [bcnfMatrix_apply, j₁]
    have hrest :
        ∑ j ∈ (Finset.univ.erase ⟨0, hn⟩).erase j₁, bcnfMatrix a i j * x j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_ne1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
      have hj_ne0 : j ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hj0_val : j.val ≠ 0 := fun h ↦ hj_ne0 (Fin.ext h)
      have hj1_val : i.val + 1 ≠ j.val := fun h ↦ hj_ne1 (Fin.ext h.symm)
      simp [bcnfMatrix_apply, hj0_val, hj1_val]
    rw [hterm, hrest, add_zero]
  · simp only [hi, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_ne0 : j ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hj).1
    have hj0_val : j.val ≠ 0 := fun h ↦ hj_ne0 (Fin.ext h)
    have hj1_val : i.val + 1 ≠ j.val := by
      have := j.isLt
      omega
    simp [bcnfMatrix_apply, hj0_val, hj1_val]

/-- Splits the tail sum `∑_{j ≥ i} a_j` into `a_i` plus the remaining tail sum. -/
lemma sum_filter_ge_split {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), a j =
      a i + if h : i.val + 1 < n then
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (⟨i.val + 1, h⟩ : Fin n) ≤ j), a j
      else 0 := by
  have hi_mem : i ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j) := by
    simp
  rw [← Finset.add_sum_erase _ _ hi_mem]
  congr 1
  by_cases h : i.val + 1 < n
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.le_iff_val_le_val]
    constructor
    · rintro ⟨hne, hle⟩
      have hne_val : j.val ≠ i.val := fun hval ↦ hne (Fin.ext hval)
      omega
    · intro hle
      refine ⟨fun hjeq ↦ ?_, by omega⟩
      subst hjeq
      omega
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.le_iff_val_le_val] at hj
    have hne_val : j.val ≠ i.val := fun hval ↦ hj.1 (Fin.ext hval)
    have := j.isLt
    omega

/-- The vector `Y` satisfies `(I - A_L) Y = b` whenever `0 < n` and `Δ ≠ 0`
(`\label{eq:Y}`, `\label{eq:Y2}`). -/
lemma matVec_one_sub_bcnfMatrix_fixedPointY {n : ℕ} {aL : Fin n → ℝ}
    (hn : 0 < n) (hΔ : bcnfDelta aL ≠ 0) :
    matVec (1 - bcnfMatrix aL) (fixedPointY aL) = bcnfVec n := by
  ext i
  have hsub :
      matVec (1 - bcnfMatrix aL) (fixedPointY aL) i =
        fixedPointY aL i - matVec (bcnfMatrix aL) (fixedPointY aL) i := by
    simp only [matVec_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    congr 1
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (matVec_one (fixedPointY aL))
  rw [hsub, matVec_bcnfMatrix_apply aL (fixedPointY aL) hn i]
  have hY0 : fixedPointY aL ⟨0, hn⟩ = 1 / bcnfDelta aL := by simp
  rw [hY0]
  have htail :
      (if h : i.val + 1 < n then fixedPointY aL ⟨i.val + 1, h⟩ else 0) =
        -(if h : i.val + 1 < n then
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (⟨i.val + 1, h⟩ : Fin n) ≤ j), aL j
          else 0) / bcnfDelta aL := by
    by_cases h : i.val + 1 < n
    · simp [h]
    · simp [h]
  rw [htail]
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
    subst hi_eq
    have hall :
        Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn⟩ : Fin n) ≤ j) = Finset.univ := by
      ext j
      simp [Fin.le_iff_val_le_val]
    have hsplit := sum_filter_ge_split aL ⟨0, hn⟩
    rw [hall] at hsplit
    simp only [fixedPointY_apply, bcnfVec_apply, ↓reduceIte]
    have hΔ_eq : 1 + ∑ j : Fin n, aL j = bcnfDelta aL := rfl
    calc
      1 / bcnfDelta aL -
          (-aL ⟨0, hn⟩ * (1 / bcnfDelta aL) +
            -(if h : (0 : ℕ) + 1 < n then
                ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (⟨0 + 1, h⟩ : Fin n) ≤ j), aL j
              else 0) / bcnfDelta aL)
        = (1 + (aL ⟨0, hn⟩ +
            if h : (0 : ℕ) + 1 < n then
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (⟨0 + 1, h⟩ : Fin n) ≤ j), aL j
            else 0)) / bcnfDelta aL := by ring
      _ = (1 + ∑ j : Fin n, aL j) / bcnfDelta aL := by rw [← hsplit]
      _ = bcnfDelta aL / bcnfDelta aL := by rw [hΔ_eq]
      _ = 1 := div_self hΔ
  · have hsplit := sum_filter_ge_split aL i
    simp only [fixedPointY_apply, bcnfVec_apply, hi0, ↓reduceIte]
    rw [hsplit]
    ring

/-- The point `Y` is a fixed point of the left piece `f_L` (`\label{eq:Y}`). -/
lemma bcnfLeft_fixedPointY {n : ℕ} {aL : Fin n → ℝ}
    (hn : 0 < n) (hΔ : bcnfDelta aL ≠ 0) :
    bcnfLeft aL (fixedPointY aL) = fixedPointY aL := by
  have h := matVec_one_sub_bcnfMatrix_fixedPointY hn hΔ
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h
  have hsub :
      matVec (1 - bcnfMatrix aL) (fixedPointY aL) i =
        fixedPointY aL i - matVec (bcnfMatrix aL) (fixedPointY aL) i := by
    simp only [matVec_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    congr 1
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (matVec_one (fixedPointY aL))
  rw [hsub] at hi
  simp only [bcnfLeft_apply]
  linarith

/-- The point `X` is a fixed point of the right piece `f_R` (`\label{eq:X}`). -/
lemma bcnfRight_fixedPointX {n : ℕ} {aR : Fin n → ℝ}
    (hn : 0 < n) (hΔ : bcnfDelta aR ≠ 0) :
    bcnfRight aR (fixedPointX aR) = fixedPointX aR :=
  bcnfLeft_fixedPointY hn hΔ

/-- A real `n × n` matrix `A` has a simple real eigenvalue `μ` and `n - 1` remaining complex
eigenvalues `lam` each of modulus at most `r` (`\label{as:main}`). -/
def IsSingleUnstableEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (μ r : ℝ) (lam : Fin (n - 1) → ℂ) : Prop :=
  (A.map (algebraMap ℝ ℂ)).charpoly =
    (Polynomial.X - Polynomial.C (μ : ℂ)) *
      ∏ j : Fin (n - 1), (Polynomial.X - Polynomial.C (lam j)) ∧
  ∀ j : Fin (n - 1), ‖lam j‖ ≤ r

lemma isSingleUnstableEigenvalue_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (μ r : ℝ) (lam : Fin (n - 1) → ℂ) :
    IsSingleUnstableEigenvalue A μ r lam ↔
      (A.map (algebraMap ℝ ℂ)).charpoly =
        (Polynomial.X - Polynomial.C (μ : ℂ)) *
          ∏ j : Fin (n - 1), (Polynomial.X - Polynomial.C (lam j)) ∧
      ∀ j : Fin (n - 1), ‖lam j‖ ≤ r := by
  rfl

/-- The one-direction-of-expansion condition on BCNF parameters `aL, aR` with unstable
eigenvalues `α > 1` and `-β < -1` and stable eigenvalue witnesses `lamL, lamR` bounded by
`0 < r < 1` (`\label{as:main}`). -/
def IsOneDirectionExpanding {n : ℕ} (aL aR : Fin n → ℝ)
    (α β r : ℝ) (lamL lamR : Fin (n - 1) → ℂ) : Prop :=
  2 ≤ n ∧ 1 < α ∧ 1 < β ∧ 0 < r ∧ r < 1 ∧
  IsSingleUnstableEigenvalue (bcnfMatrix aL) α r lamL ∧
  IsSingleUnstableEigenvalue (bcnfMatrix aR) (-β) r lamR

lemma isOneDirectionExpanding_def {n : ℕ} (aL aR : Fin n → ℝ)
    (α β r : ℝ) (lamL lamR : Fin (n - 1) → ℂ) :
    IsOneDirectionExpanding aL aR α β r lamL lamR ↔
      2 ≤ n ∧ 1 < α ∧ 1 < β ∧ 0 < r ∧ r < 1 ∧
      IsSingleUnstableEigenvalue (bcnfMatrix aL) α r lamL ∧
      IsSingleUnstableEigenvalue (bcnfMatrix aR) (-β) r lamR := by
  rfl

/-- Existential form of the one-direction-of-expansion condition for a pair of matrices
`AL, AR` (`\label{as:main}`). -/
def HasOneUnstableDirection {n : ℕ} (AL AR : Matrix (Fin n) (Fin n) ℝ)
    (α β r : ℝ) : Prop :=
  2 ≤ n ∧ 1 < α ∧ 1 < β ∧ 0 < r ∧ r < 1 ∧
  (∃ lamL : Fin (n - 1) → ℂ, IsSingleUnstableEigenvalue AL α r lamL) ∧
  (∃ lamR : Fin (n - 1) → ℂ, IsSingleUnstableEigenvalue AR (-β) r lamR)

lemma hasOneUnstableDirection_def {n : ℕ} (AL AR : Matrix (Fin n) (Fin n) ℝ)
    (α β r : ℝ) :
    HasOneUnstableDirection AL AR α β r ↔
      2 ≤ n ∧ 1 < α ∧ 1 < β ∧ 0 < r ∧ r < 1 ∧
      (∃ lamL : Fin (n - 1) → ℂ, IsSingleUnstableEigenvalue AL α r lamL) ∧
      (∃ lamR : Fin (n - 1) → ℂ, IsSingleUnstableEigenvalue AR (-β) r lamR) := by
  rfl

lemma hasOneUnstableDirection_bcnf_iff {n : ℕ} (aL aR : Fin n → ℝ) (α β r : ℝ) :
    HasOneUnstableDirection (bcnfMatrix aL) (bcnfMatrix aR) α β r ↔
      ∃ (lamL lamR : Fin (n - 1) → ℂ), IsOneDirectionExpanding aL aR α β r lamL lamR := by
  constructor
  · rintro ⟨hn, hα, hβ, hr0, hr1, ⟨lamL, hL⟩, ⟨lamR, hR⟩⟩
    exact ⟨lamL, lamR, hn, hα, hβ, hr0, hr1, hL, hR⟩
  · rintro ⟨lamL, lamR, hn, hα, hβ, hr0, hr1, hL, hR⟩
    exact ⟨hn, hα, hβ, hr0, hr1, ⟨lamL, hL⟩, ⟨lamR, hR⟩⟩

/-! ### Skew Tent Map (§2.2) -/

/-- The one-dimensional skew tent map (`\label{eq:skewTentMap}`). -/
noncomputable def skewTentMap (α β x : ℝ) : ℝ :=
  if x ≤ 0 then 1 + α * x else 1 - β * x

lemma skewTentMap_def (α β x : ℝ) :
    skewTentMap α β x = if x ≤ 0 then 1 + α * x else 1 - β * x := by
  rfl

/-- Fixed point `w = -1 / (α - 1)` of the left piece of the skew tent map
(`\label{eq:fixedPoint}`). -/
noncomputable def skewTentFixedPoint (α : ℝ) : ℝ :=
  -1 / (α - 1)

lemma skewTentFixedPoint_def (α : ℝ) :
    skewTentFixedPoint α = -1 / (α - 1) := by
  rfl

/-- Preimage `z = α / ((α - 1) β)` of `w` under the right piece of the skew tent map
(`\label{eq:preimage}`). -/
noncomputable def skewTentPreimage (α β : ℝ) : ℝ :=
  α / ((α - 1) * β)

lemma skewTentPreimage_def (α β : ℝ) :
    skewTentPreimage α β = α / ((α - 1) * β) := by
  rfl

/-- For `α > 1`, `w = -1 / (α - 1)` is a fixed point of the skew tent map
(`\label{eq:fixedPoint}`). -/
lemma skewTentMap_fixedPoint {α β : ℝ} (hα : 1 < α) :
    skewTentMap α β (skewTentFixedPoint α) = skewTentFixedPoint α := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hw : skewTentFixedPoint α ≤ 0 := by
    rw [skewTentFixedPoint]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hα1.le
  simp only [skewTentMap, hw, ↓reduceIte]
  rw [skewTentFixedPoint]
  have hne : α - 1 ≠ 0 := hα1.ne'
  field_simp
  ring

/-- For `α > 1` and `β > 0`, the point `z = α / ((α - 1) β)` maps to `w` under the skew tent map
(`\label{eq:preimage}`). -/
lemma skewTentMap_preimage {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    skewTentMap α β (skewTentPreimage α β) = skewTentFixedPoint α := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hα0 : 0 < α := by linarith
  have hz : 0 < skewTentPreimage α β := by
    rw [skewTentPreimage]
    positivity
  have hnot : ¬ (skewTentPreimage α β ≤ 0) := not_le.mpr hz
  simp only [skewTentMap, hnot, ↓reduceIte]
  rw [skewTentPreimage, skewTentFixedPoint]
  have hne1 : α - 1 ≠ 0 := hα1.ne'
  have hne2 : β ≠ 0 := hβ.ne'
  field_simp
  ring

/-- For `α > 1` and `β > 0`, the condition `z > 1` is equivalent to `1 / α + 1 / β > 1`. -/
lemma one_lt_skewTentPreimage_iff {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    1 < skewTentPreimage α β ↔ 1 < 1 / α + 1 / β := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hα0 : 0 < α := by linarith
  have hden1 : 0 < (α - 1) * β := mul_pos hα1 hβ
  have hden2 : 0 < α * β := mul_pos hα0 hβ
  rw [skewTentPreimage, lt_div_iff₀ hden1]
  have hfrac : 1 / α + 1 / β = (α + β) / (α * β) := by
    have : α ≠ 0 := hα0.ne'
    have : β ≠ 0 := hβ.ne'
    field_simp
    ring
  rw [hfrac, lt_div_iff₀ hden2]
  constructor <;> intro h <;> linarith

/-- When `α > 1`, `β > 1`, and `1 / α + 1 / β > 1`, the interval `[w, z]` is forward invariant
under the skew tent map. -/
lemma skewTentMap_mapsTo_Icc {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (hφ : 1 < 1 / α + 1 / β) :
    Set.MapsTo (skewTentMap α β)
      (Set.Icc (skewTentFixedPoint α) (skewTentPreimage α β))
      (Set.Icc (skewTentFixedPoint α) (skewTentPreimage α β)) := by
  intro x hx
  rcases hx with ⟨hxw, hxz⟩
  have hβ0 : 0 < β := by linarith
  have hα0 : 0 < α := by linarith
  have hz1 : 1 < skewTentPreimage α β :=
    (one_lt_skewTentPreimage_iff hα hβ0).mpr hφ
  by_cases hx0 : x ≤ 0
  · have hfx : skewTentMap α β x = 1 + α * x := by simp [skewTentMap, hx0]
    have hfw : skewTentMap α β (skewTentFixedPoint α) = 1 + α * skewTentFixedPoint α := by
      have hw0 : skewTentFixedPoint α ≤ 0 := hxw.trans hx0
      simp [skewTentMap, hw0]
    rw [hfx]
    refine ⟨?_, ?_⟩
    · calc
        skewTentFixedPoint α = skewTentMap α β (skewTentFixedPoint α) :=
          (skewTentMap_fixedPoint hα).symm
        _ = 1 + α * skewTentFixedPoint α := hfw
        _ ≤ 1 + α * x := by nlinarith
    · linarith [mul_nonpos_of_nonneg_of_nonpos hα0.le hx0]
  · push Not at hx0
    have hnot : ¬ (x ≤ 0) := not_le.mpr hx0
    have hfx : skewTentMap α β x = 1 - β * x := by simp [skewTentMap, hnot]
    have hfz : skewTentMap α β (skewTentPreimage α β) = 1 - β * skewTentPreimage α β := by
      have hz0 : 0 < skewTentPreimage α β := hx0.trans_le hxz
      have hznot : ¬ (skewTentPreimage α β ≤ 0) := not_le.mpr hz0
      simp [skewTentMap, hznot]
    rw [hfx]
    refine ⟨?_, ?_⟩
    · calc
        skewTentFixedPoint α = skewTentMap α β (skewTentPreimage α β) :=
          (skewTentMap_preimage hα hβ0).symm
        _ = 1 - β * skewTentPreimage α β := hfz
        _ ≤ 1 - β * x := by nlinarith
    · linarith [mul_pos hβ0 hx0]

/-! ### Dynamical Definitions (§3.1) -/

/-- A set `S ⊆ ℝ^n` is forward invariant under `F` if `F(S) ⊆ S`
(`\label{df:trappingRegion}`). -/
def IsForwardInvariant {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  F '' S ⊆ S

lemma isForwardInvariant_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsForwardInvariant F S ↔ F '' S ⊆ S := by
  rfl

/-- A set `S ⊆ ℝ^n` is a trapping region for `F` if `S` is nonempty, compact, and
`F(S) ⊆ int(S)` (`\label{df:trappingRegion}`). -/
def IsTrappingRegion {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  S.Nonempty ∧ IsCompact S ∧ F '' S ⊆ interior S

lemma isTrappingRegion_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsTrappingRegion F S ↔ S.Nonempty ∧ IsCompact S ∧ F '' S ⊆ interior S := by
  rfl

/-- The intersection `⋂_{k ≥ 0} F^k(S)` associated with a trapping region `S`
(`\label{df:trappingRegion}`). -/
def trappingAttractor {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ k : ℕ, (F^[k]) '' S

lemma trappingAttractor_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    trappingAttractor F S = ⋂ k : ℕ, (F^[k]) '' S := by
  rfl

private lemma iterate_image_antitone {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hFS : F '' S ⊆ S) :
    Antitone (fun k : ℕ ↦ (F^[k]) '' S) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [Function.iterate_succ, Set.image_comp]
  exact Set.image_mono hFS

/-- The attractor `⋂_{k ≥ 0} F^k(S)` of a trapping region `S` under a continuous map `F`
is compact. -/
lemma isCompact_trappingAttractor {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hF : Continuous F) (hS : IsTrappingRegion F S) :
    IsCompact (trappingAttractor F S) := by
  refine hS.2.1.of_isClosed_subset ?_ ?_
  · exact isClosed_iInter fun k ↦ (hS.2.1.image (hF.iterate k)).isClosed
  · intro x hx
    have h0 := Set.mem_iInter.mp hx 0
    simpa using h0

/-- The attractor `⋂_{k ≥ 0} F^k(S)` of a trapping region `S` under a continuous map `F`
is nonempty (`\label{df:trappingRegion}`). -/
lemma trappingAttractor_nonempty {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hF : Continuous F) (hS : IsTrappingRegion F S) :
    (trappingAttractor F S).Nonempty := by
  have hFS : F '' S ⊆ S := hS.2.2.trans interior_subset
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k : ℕ ↦ (F^[k]) '' S)
    (fun k ↦ iterate_image_antitone hFS (Nat.le_succ k))
    (fun k ↦ hS.1.image _)
    (by simpa using hS.2.1)
    (fun k ↦ (hS.2.1.image (hF.iterate k)).isClosed)

/-- The attractor `⋂_{k ≥ 0} F^k(S)` of a trapping region `S` is contained in `int(S)`. -/
lemma trappingAttractor_subset_interior {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsTrappingRegion F S) :
    trappingAttractor F S ⊆ interior S := by
  intro x hx
  have h1 := Set.mem_iInter.mp hx 1
  simp only [Function.iterate_one] at h1
  exact hS.2.2 h1

/-- The attractor `⋂_{k ≥ 0} F^k(S)` of a trapping region `S` under a continuous map `F`
is strictly invariant: `F(⋂_{k ≥ 0} F^k(S)) = ⋂_{k ≥ 0} F^k(S)`
(`\label{df:trappingRegion}`). -/
lemma image_trappingAttractor {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hF : Continuous F) (hS : IsTrappingRegion F S) :
    F '' trappingAttractor F S = trappingAttractor F S := by
  have hFS : F '' S ⊆ S := hS.2.2.trans interior_subset
  refine Set.Subset.antisymm ?_ ?_
  · rintro y ⟨x, hx, rfl⟩
    rw [trappingAttractor, Set.mem_iInter] at hx ⊢
    intro k
    cases k with
    | zero =>
      have hx0 : x ∈ S := by simpa using hx 0
      simpa using hFS (Set.mem_image_of_mem F hx0)
    | succ k =>
      rw [Function.iterate_succ', Set.image_comp]
      exact Set.mem_image_of_mem F (hx k)
  · intro y hy
    rw [trappingAttractor, Set.mem_iInter] at hy
    let K : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
      fun k ↦ ((F^[k]) '' S) ∩ F ⁻¹' {y}
    have hK_anti : ∀ k, K (k + 1) ⊆ K k := fun k ↦
      Set.inter_subset_inter_left _ (iterate_image_antitone hFS (Nat.le_succ k))
    have hK_nonempty : ∀ k, (K k).Nonempty := by
      intro k
      have hyk := hy (k + 1)
      rw [Function.iterate_succ', Set.image_comp] at hyk
      rcases hyk with ⟨x, hx, hxy⟩
      exact ⟨x, hx, hxy⟩
    have hK_closed : ∀ k, IsClosed (K k) := fun k ↦
      (hS.2.1.image (hF.iterate k)).isClosed.inter (isClosed_singleton.preimage hF)
    have hK0_compact : IsCompact (K 0) :=
      hS.2.1.of_isClosed_subset (hK_closed 0) (by simp [K])
    rcases IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        K hK_anti hK_nonempty hK0_compact hK_closed with ⟨x, hx⟩
    rw [Set.mem_iInter] at hx
    refine ⟨x, ?_, ?_⟩
    · rw [trappingAttractor, Set.mem_iInter]
      exact fun k ↦ (hx k).1
    · exact (hx 0).2

/-- A subset `Ψ ⊆ ℝ^n` is a cone if it is nonempty and closed under arbitrary real scalar
multiples (`\label{df:iec}`). -/
def IsCone {n : ℕ} (Ψ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Ψ.Nonempty ∧ ∀ v ∈ Ψ, ∀ t : ℝ, t • v ∈ Ψ

lemma isCone_def {n : ℕ} (Ψ : Set (EuclideanSpace ℝ (Fin n))) :
    IsCone Ψ ↔ Ψ.Nonempty ∧ ∀ v ∈ Ψ, ∀ t : ℝ, t • v ∈ Ψ := by
  rfl

/-- A cone `Ψ ⊆ ℝ^n` is invariant for a set `U` of `n × n` real matrices if `A v ∈ Ψ` for all
`A ∈ U` and `v ∈ Ψ` (`\label{df:iec}`). -/
def IsInvariantCone {n : ℕ}
    (U : Set (Matrix (Fin n) (Fin n) ℝ)) (Ψ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCone Ψ ∧ ∀ A ∈ U, ∀ v ∈ Ψ, matVec A v ∈ Ψ

lemma isInvariantCone_def {n : ℕ}
    (U : Set (Matrix (Fin n) (Fin n) ℝ)) (Ψ : Set (EuclideanSpace ℝ (Fin n))) :
    IsInvariantCone U Ψ ↔ IsCone Ψ ∧ ∀ A ∈ U, ∀ v ∈ Ψ, matVec A v ∈ Ψ := by
  rfl

/-- A cone `Ψ ⊆ ℝ^n` is contracting-invariant for `U` if `A v ∈ int(Ψ) ∪ {0}` for all
`A ∈ U` and `v ∈ Ψ` (`\label{df:iec}`). -/
def IsContractingInvariantCone {n : ℕ}
    (U : Set (Matrix (Fin n) (Fin n) ℝ)) (Ψ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCone Ψ ∧ ∀ A ∈ U, ∀ v ∈ Ψ, matVec A v ∈ interior Ψ ∪ {0}

lemma isContractingInvariantCone_def {n : ℕ}
    (U : Set (Matrix (Fin n) (Fin n) ℝ)) (Ψ : Set (EuclideanSpace ℝ (Fin n))) :
    IsContractingInvariantCone U Ψ ↔
      IsCone Ψ ∧ ∀ A ∈ U, ∀ v ∈ Ψ, matVec A v ∈ interior Ψ ∪ {0} := by
  rfl

/-- A cone `Ψ ⊆ ℝ^n` is expanding for `U` if there exists `c > 1` such that `‖A v‖ ≥ c ‖v‖`
for all `A ∈ U` and `v ∈ Ψ` (`\label{df:iec}`). -/
def IsExpandingCone {n : ℕ}
    (U : Set (Matrix (Fin n) (Fin n) ℝ)) (Ψ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCone Ψ ∧ ∃ c > 1, ∀ A ∈ U, ∀ v ∈ Ψ, c * ‖v‖ ≤ ‖matVec A v‖

lemma isExpandingCone_def {n : ℕ}
    (U : Set (Matrix (Fin n) (Fin n) ℝ)) (Ψ : Set (EuclideanSpace ℝ (Fin n))) :
    IsExpandingCone U Ψ ↔
      IsCone Ψ ∧ ∃ c > 1, ∀ A ∈ U, ∀ v ∈ Ψ, c * ‖v‖ ≤ ‖matVec A v‖ := by
  rfl

/-- Every contracting-invariant cone is an invariant cone (`\label{df:iec}`). -/
lemma IsContractingInvariantCone.isInvariantCone {n : ℕ}
    {U : Set (Matrix (Fin n) (Fin n) ℝ)} {Ψ : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsContractingInvariantCone U Ψ) :
    IsInvariantCone U Ψ := by
  refine ⟨h.1, fun A hA v hv ↦ ?_⟩
  rcases h.2 A hA v hv with hint | hzero
  · exact interior_subset hint
  · rw [Set.mem_singleton_iff] at hzero
    rcases h.1.1 with ⟨v₀, hv₀⟩
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ψ := by
      simpa using h.1.2 v₀ hv₀ 0
    rwa [hzero]

/-! ### Polytope `Ω`, Points `P^{(s)}, C, Q^{(s)}`, and Cone `Ψ` (§3.2, §3.3, §4.1) -/

/-- Left eigenvector `u = (α^{n-1}, α^{n-2}, …, 1)ᵀ` of `A_L` corresponding to eigenvalue `α`
(`\label{eq:u}`). -/
def leftEigenvectorU (n : ℕ) (α : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ α ^ (n - 1 - i.val)

lemma leftEigenvectorU_def (n : ℕ) (α : ℝ) :
    leftEigenvectorU n α = WithLp.toLp 2 fun i ↦ α ^ (n - 1 - i.val) := by
  rfl

@[simp]
lemma leftEigenvectorU_apply {n : ℕ} (α : ℝ) (i : Fin n) :
    leftEigenvectorU n α i = α ^ (n - 1 - i.val) := by
  rfl

/-- The stable hyperplane `E = {x ∈ ℝ^n | uᵀ (x - Y) = 0}` through the fixed point `Y`
(`\label{eq:E}`). -/
noncomputable def stableHyperplaneE {n : ℕ} (aL : Fin n → ℝ) (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∑ i : Fin n, leftEigenvectorU n α i * (x i - fixedPointY aL i) = 0}

lemma stableHyperplaneE_def {n : ℕ} (aL : Fin n → ℝ) (α : ℝ) :
    stableHyperplaneE aL α =
      {x | ∑ i : Fin n, leftEigenvectorU n α i * (x i - fixedPointY aL i) = 0} := by
  rfl

@[simp]
lemma mem_stableHyperplaneE_iff {n : ℕ} {aL : Fin n → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ stableHyperplaneE aL α ↔
      ∑ i : Fin n, leftEigenvectorU n α i * (x i - fixedPointY aL i) = 0 := by
  rfl

/-- Coordinate width coefficients `M_{k+1} = (2 α / (α - 1)) * C(n - 1, k)` of the slab `H`
(`\label{eq:Mi}`). -/
noncomputable def boundM (n : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  (2 * α / (α - 1)) * (n - 1).choose k

lemma boundM_def (n : ℕ) (α : ℝ) (k : ℕ) :
    boundM n α k = (2 * α / (α - 1)) * (n - 1).choose k := by
  rfl

/-- The coordinate slab `H = {x ∈ ℝ^n | ∀ i ≥ 2, |x_i| ≤ M_i r^{i-1}}` (`\label{eq:H}`). -/
def slabH (n : ℕ) (α r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, 1 ≤ i.val → |x i| ≤ boundM n α i.val * r ^ i.val}

lemma slabH_def (n : ℕ) (α r : ℝ) :
    slabH n α r = {x | ∀ i : Fin n, 1 ≤ i.val → |x i| ≤ boundM n α i.val * r ^ i.val} := by
  rfl

@[simp]
lemma mem_slabH_iff {n : ℕ} {α r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ slabH n α r ↔ ∀ i : Fin n, 1 ≤ i.val → |x i| ≤ boundM n α i.val * r ^ i.val := by
  rfl

/-- The left boundary facet `K = E ∩ H` of the polytope `Ω` (`\label{eq:K}`). -/
noncomputable def leftBoundaryK {n : ℕ} (aL : Fin n → ℝ) (α r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  stableHyperplaneE aL α ∩ slabH n α r

lemma leftBoundaryK_def {n : ℕ} (aL : Fin n → ℝ) (α r : ℝ) :
    leftBoundaryK aL α r = stableHyperplaneE aL α ∩ slabH n α r := by
  rfl

@[simp]
lemma mem_leftBoundaryK_iff {n : ℕ} {aL : Fin n → ℝ} {α r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ leftBoundaryK aL α r ↔ x ∈ stableHyperplaneE aL α ∧ x ∈ slabH n α r := by
  rfl

/-- First coordinate `C₁` of the apex `C = (C₁, 0, …, 0)ᵀ` of `Ω` (`\label{eq:C1}`). -/
noncomputable def vertexC1 {n : ℕ} (aL aR : Fin n → ℝ) (α : ℝ) : ℝ :=
  (1 - 1 / bcnfDelta aL +
    (1 / bcnfDelta aL) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
        (α ^ i.val)⁻¹ * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j)) /
    (∑ i : Fin n, (α ^ i.val)⁻¹ * aR i)

lemma vertexC1_def {n : ℕ} (aL aR : Fin n → ℝ) (α : ℝ) :
    vertexC1 aL aR α =
      (1 - 1 / bcnfDelta aL +
        (1 / bcnfDelta aL) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
            (α ^ i.val)⁻¹ * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j)) /
        (∑ i : Fin n, (α ^ i.val)⁻¹ * aR i) := by
  rfl

/-- The apex vertex `C = C₁ b = (C₁, 0, …, 0)ᵀ` on the `x₁`-axis (`\label{eq:C1}`). -/
noncomputable def vertexC {n : ℕ} (aL aR : Fin n → ℝ) (α : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  vertexC1 aL aR α • bcnfVec n

lemma vertexC_def {n : ℕ} (aL aR : Fin n → ℝ) (α : ℝ) :
    vertexC aL aR α = vertexC1 aL aR α • bcnfVec n := by
  rfl

@[simp]
lemma vertexC_apply {n : ℕ} (aL aR : Fin n → ℝ) (α : ℝ) (i : Fin n) :
    vertexC aL aR α i = if i.val = 0 then vertexC1 aL aR α else 0 := by
  simp [vertexC, bcnfVec_apply]

/-- The candidate forward-invariant polytope `Ω = Conv(C, K)` (`\label{eq:Omega}`). -/
noncomputable def polytopeOmega {n : ℕ} (aL aR : Fin n → ℝ) (α r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (insert (vertexC aL aR α) (leftBoundaryK aL α r))

lemma polytopeOmega_def {n : ℕ} (aL aR : Fin n → ℝ) (α r : ℝ) :
    polytopeOmega aL aR α r =
      convexHull ℝ (insert (vertexC aL aR α) (leftBoundaryK aL α r)) := by
  rfl

/-- A vertex `P^{(s)}` of `K = E ∩ H` indexed by a sign choice `s : Fin n → Bool`
(`\label{eq:absValuePsi}`, `\label{eq:P1}`). -/
noncomputable def vertexP {n : ℕ} (aL : Fin n → ℝ) (α r : ℝ) (s : Fin n → Bool) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    if i.val = 0 then
      1 / bcnfDelta aL -
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.val),
          (α ^ k.val)⁻¹ *
            ((if s k then 1 else -1) * boundM n α k.val * r ^ k.val +
              (1 / bcnfDelta aL) *
                ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j), aL j)
    else
      (if s i then 1 else -1) * boundM n α i.val * r ^ i.val

lemma vertexP_def {n : ℕ} (aL : Fin n → ℝ) (α r : ℝ) (s : Fin n → Bool) :
    vertexP aL α r s =
      WithLp.toLp 2 fun i ↦
        if i.val = 0 then
          1 / bcnfDelta aL -
            ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.val),
              (α ^ k.val)⁻¹ *
                ((if s k then 1 else -1) * boundM n α k.val * r ^ k.val +
                  (1 / bcnfDelta aL) *
                    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j), aL j)
        else
          (if s i then 1 else -1) * boundM n α i.val * r ^ i.val := by
  rfl

@[simp]
lemma vertexP_apply {n : ℕ} (aL : Fin n → ℝ) (α r : ℝ) (s : Fin n → Bool) (i : Fin n) :
    vertexP aL α r s i =
      if i.val = 0 then
        1 / bcnfDelta aL -
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.val),
            (α ^ k.val)⁻¹ *
              ((if s k then 1 else -1) * boundM n α k.val * r ^ k.val +
                (1 / bcnfDelta aL) *
                  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j), aL j)
      else
        (if s i then 1 else -1) * boundM n α i.val * r ^ i.val := by
  rfl

/-- Intersection point `Q^{(s)}` of the line through `P^{(s)}` and `C` with the switching
manifold `Σ` (`\label{eq:Q}`). -/
noncomputable def intersectionQ {n : ℕ} (aL aR : Fin n → ℝ) (α r : ℝ)
    (s : Fin n → Bool) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    if i.val = 0 then 0
    else
      (vertexC1 aL aR α / (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) *
        vertexP aL α r s i

lemma intersectionQ_def {n : ℕ} (aL aR : Fin n → ℝ) (α r : ℝ) (s : Fin n → Bool) :
    intersectionQ aL aR α r s =
      WithLp.toLp 2 fun i ↦
        if i.val = 0 then 0
        else
          (vertexC1 aL aR α / (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) *
            vertexP aL α r s i := by
  rfl

@[simp]
lemma intersectionQ_apply {n : ℕ} (aL aR : Fin n → ℝ) (α r : ℝ)
    (s : Fin n → Bool) (i : Fin n) :
    intersectionQ aL aR α r s i =
      if i.val = 0 then 0
      else
        (vertexC1 aL aR α / (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) *
          vertexP aL α r s i := by
  rfl

/-- Cross-section width coefficients `N_i = ((min(α, β) - 1) / 2) * C(n - 1, i - 1)` of the
cone `Ψ` (`\label{eq:Ni}`). -/
noncomputable def boundN (n : ℕ) (α β : ℝ) (i : ℕ) : ℝ :=
  ((min α β - 1) / 2) * (n - 1).choose (i - 1)

lemma boundN_def (n : ℕ) (α β : ℝ) (i : ℕ) :
    boundN n α β i = ((min α β - 1) / 2) * (n - 1).choose (i - 1) := by
  rfl

/-- The cross-section slice `{v ∈ ℝ^n | v₁ = 1 ∧ ∀ i ≥ 1, |v_{i+1}| ≤ N_i r^{i-1}}`
generating the cone `Ψ` (`\label{eq:Psi}`, `\label{eq:v}`). -/
def coneSlicePsi1 (n : ℕ) (α β r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | firstCoord v = 1 ∧ ∀ i : Fin n, 1 ≤ i.val → |v i| ≤ boundN n α β i.val * r ^ (i.val - 1)}

lemma coneSlicePsi1_def (n : ℕ) (α β r : ℝ) :
    coneSlicePsi1 n α β r =
      {v | firstCoord v = 1 ∧
        ∀ i : Fin n, 1 ≤ i.val → |v i| ≤ boundN n α β i.val * r ^ (i.val - 1)} := by
  rfl

@[simp]
lemma mem_coneSlicePsi1_iff {n : ℕ} {α β r : ℝ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ coneSlicePsi1 n α β r ↔
      firstCoord v = 1 ∧
        ∀ i : Fin n, 1 ≤ i.val → |v i| ≤ boundN n α β i.val * r ^ (i.val - 1) := by
  rfl

/-- The candidate invariant expanding cone `Ψ = {γ v | γ ∈ ℝ, v ∈ coneSlicePsi1}`
(`\label{eq:Psi}`). -/
def conePsi (n : ℕ) (α β r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∃ γ : ℝ, ∃ v ∈ coneSlicePsi1 n α β r, w = γ • v}

lemma conePsi_def (n : ℕ) (α β r : ℝ) :
    conePsi n α β r = {w | ∃ γ : ℝ, ∃ v ∈ coneSlicePsi1 n α β r, w = γ • v} := by
  rfl

@[simp]
lemma mem_conePsi_iff {n : ℕ} {α β r : ℝ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ conePsi n α β r ↔ ∃ γ : ℝ, ∃ v ∈ coneSlicePsi1 n α β r, w = γ • v := by
  rfl

/-- For `n > 0`, `α ≥ 1`, `β ≥ 1`, and `r ≥ 0`, the set `Ψ` is a cone (`\label{eq:Psi}`). -/
lemma isCone_conePsi {n : ℕ} {α β r : ℝ}
    (hn : 0 < n) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hr : 0 ≤ r) :
    IsCone (conePsi n α β r) := by
  refine ⟨⟨bcnfVec n, 1, bcnfVec n, ?_, (one_smul ℝ _).symm⟩, ?_⟩
  · refine ⟨firstCoord_bcnfVec hn, fun i hi ↦ ?_⟩
    have hi0 : i.val ≠ 0 := by omega
    simp only [bcnfVec_apply, hi0, ↓reduceIte, abs_zero, boundN]
    have hmin : 0 ≤ min α β - 1 := sub_nonneg.mpr (le_min hα hβ)
    positivity
  · rintro _ ⟨γ, v, hv, rfl⟩ t
    exact ⟨t * γ, v, hv, (mul_smul t γ v).symm⟩

end Papers.arxiv_2410_22563
