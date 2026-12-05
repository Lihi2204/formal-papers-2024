module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haim Bar, Vladimir Pozdnyakov, "High
   Dimensional Space Oddity", arXiv:2409.13046 (v1), https://arxiv.org/abs/2409.13046. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Shared Geometric and Probabilistic Definitions for `arXiv:2409.13046v1`

This module defines the Euclidean cube-vertex ball arrangements, hyperspherical caps, ray and
line shadows on the circumscribing hypersphere, random-line distance and angle functionals, and
hypercube latitude sets studied in Bar and Pozdnyakov, *High Dimensional Space Oddity*
(`arXiv:2409.13046v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_13046.cubeVertices`: the $2^n$ vertices $\{-1, 1\}^n$ in $\mathbb{R}^n$.
* `Papers.arxiv_2409_13046.unitCube`, `Papers.arxiv_2409_13046.outerCube`: the cubes
  $[-1, 1]^n$ and $[-2, 2]^n$ in $\mathbb{R}^n$.
* `Papers.arxiv_2409_13046.vertexBallArrangement`, `Papers.arxiv_2409_13046.innerTangentBall`:
  the union of radius-$r$ closed balls at cube vertices and the origin-centered tangent ball of
  radius $\sqrt{n} - 1$.
* `Papers.arxiv_2409_13046.sphereDotCap`, `Papers.arxiv_2409_13046.sphereChordCap`,
  `Papers.arxiv_2409_13046.sphereAngleCap`: inner-product, chord-radius, and angular
  descriptions of a spherical cap on $S^{n-1}(R)$.
* `Papers.arxiv_2409_13046.hypersphereArea`, `Papers.arxiv_2409_13046.smallCapArea`:
  $(n-1)$-dimensional Euclidean Hausdorff area of $S^{n-1}(R)$ and of a spherical cap.
* `Papers.arxiv_2409_13046.ballRayShadow`, `Papers.arxiv_2409_13046.totalShadow`,
  `Papers.arxiv_2409_13046.singleBallShadowFraction`,
  `Papers.arxiv_2409_13046.blockedLightFraction`: single-ball and total shadows on
  $S^{n-1}(\sqrt{n})$ and their Hausdorff area ratios.
* `Papers.arxiv_2409_13046.signVertex`, `Papers.arxiv_2409_13046.nearestVertexDist`,
  `Papers.arxiv_2409_13046.nearestVertexAngle`, `Papers.arxiv_2409_13046.lineHitProb`:
  sign vertex, minimum vertex-to-line distance $d$, minimum vertex-to-line angle $\theta$, and
  random-line ball-intersection probability $p(r)$.
* `Papers.arxiv_2409_13046.cubeLatitude`, `Papers.arxiv_2409_13046.cubeDisagreementCount`,
  `Papers.arxiv_2409_13046.uniformCubeMeasure`: discrete hypercube latitudes $L_k$, coordinate
  disagreement count $K$, and uniform measure on $\{-1, 1\}^n$.

## Source correspondence

* `SpaceOddityArxiv1.tex` Section 1: `cubeVertices`, `outerCube`, `vertexBallArrangement`,
  `innerTangentBall`, `innerTangentSphere`.
* `SpaceOddityArxiv1.tex` Section 2: `circumscribingSphere`, `originLine`, `originRay`,
  `totalShadow`, `blockedLightFraction`.
* `SpaceOddityArxiv1.tex` Section 3: `sphereDotCap`, `sphereChordCap`, `sphereAngleCap`,
  `hypersphereArea`, `smallCapArea`, `ballRayShadow`, `singleBallShadowFraction`.
* `SpaceOddityArxiv1.tex` Section 4: `signVertex`, `nearestVertexDist`, `nearestVertexAngle`,
  `ratioAsymptoticVar`, `lineHitProb`, `stdNormalCdf`.
* `SpaceOddityArxiv1.tex` Section 5: `cubeLatitude`, `cubeDisagreementCount`, `uniformCubeMeasure`.

## Formalization notes

* In `SpaceOddityArxiv1.tex` Section 3 (`arXiv:2409.13046v1`), `sphereDotCap` and `sphereAngleCap`
  normalize the pole $\mathbf{v} \in S^{n-1}(R)$ by $R$ and $R^2$ so all three cap descriptions
  coincide for general radius $R > 0$; see `Papers/arxiv_2409_13046/README.md`.
-/

public section

namespace Papers.arxiv_2409_13046

open MeasureTheory ProbabilityTheory
open scoped Real InnerProductSpace ENNReal

/-- Coordinate map from `Fin n → ℝ` into `EuclideanSpace ℝ (Fin n)`. -/
def euclideanOfCoords {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 x

theorem euclideanOfCoords_def {n : ℕ} :
    (euclideanOfCoords : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 := by
  rfl

@[simp, grind =]
theorem euclideanOfCoords_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    euclideanOfCoords x i = x i := by
  rfl

/-- `euclideanOfCoords` is continuous as an identification with `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_euclideanOfCoords (n : ℕ) :
    Continuous (euclideanOfCoords : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
  exact PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)

/-- `euclideanOfCoords` is Borel-measurable. -/
theorem measurable_euclideanOfCoords (n : ℕ) :
    Measurable (euclideanOfCoords : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
  exact (continuous_euclideanOfCoords n).measurable

/-- The all-ones vertex $(1, \dots, 1)$ in `EuclideanSpace ℝ (Fin n)`. -/
def onesVertex (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  euclideanOfCoords (fun _ ↦ 1)

theorem onesVertex_def (n : ℕ) : onesVertex n = euclideanOfCoords (fun _ ↦ 1) := by
  rfl

@[simp, grind =]
theorem onesVertex_apply (n : ℕ) (i : Fin n) : onesVertex n i = 1 := by
  rfl

/-- The set $\{-1, 1\}^n$ of vertices of the cube $[-1, 1]^n$ in $\mathbb{R}^n$. -/
def cubeVertices (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∀ i : Fin n, v i = 1 ∨ v i = -1}

theorem cubeVertices_def (n : ℕ) :
    cubeVertices n = {v | ∀ i : Fin n, v i = 1 ∨ v i = -1} := by
  rfl

@[simp, grind =]
theorem mem_cubeVertices_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ cubeVertices n ↔ ∀ i : Fin n, v i = 1 ∨ v i = -1 := by
  rfl

/-- The all-ones vector $(1, \dots, 1)$ belongs to `cubeVertices n`. -/
theorem onesVertex_mem_cubeVertices (n : ℕ) : onesVertex n ∈ cubeVertices n := by
  intro _
  exact Or.inl rfl

/-- The vertex set `cubeVertices n` is nonempty in every dimension. -/
theorem cubeVertices_nonempty (n : ℕ) : (cubeVertices n).Nonempty := by
  exact ⟨onesVertex n, onesVertex_mem_cubeVertices n⟩

/-- The vertex set `cubeVertices n` is symmetric under negation. -/
theorem neg_mem_cubeVertices_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    -v ∈ cubeVertices n ↔ v ∈ cubeVertices n := by
  constructor
  · intro hv i
    rcases hv i with h | h
    · right
      have h' : -(v i) = 1 := h
      linarith
    · left
      have h' : -(v i) = -1 := h
      linarith
  · intro hv i
    rcases hv i with h | h
    · right
      change -(v i) = -1
      linarith
    · left
      change -(v i) = 1
      linarith

/-- The axis-aligned cube $[-1, 1]^n$ in `EuclideanSpace ℝ (Fin n)`. -/
def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1}

theorem unitCube_def (n : ℕ) :
    unitCube n = {x | ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl

@[simp, grind =]
theorem mem_unitCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCube n ↔ ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1 := by
  rfl

/-- The bounding axis-aligned cube $[-2, 2]^n$ in `EuclideanSpace ℝ (Fin n)`. -/
def outerCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (-2 : ℝ) 2}

theorem outerCube_def (n : ℕ) :
    outerCube n = {x | ∀ i : Fin n, x i ∈ Set.Icc (-2 : ℝ) 2} := by
  rfl

@[simp, grind =]
theorem mem_outerCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ outerCube n ↔ ∀ i : Fin n, x i ∈ Set.Icc (-2 : ℝ) 2 := by
  rfl

/-- Union of closed balls of radius `r` centered at the $2^n$ vertices of $\{-1, 1\}^n$. -/
noncomputable def vertexBallArrangement (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ v ∈ cubeVertices n, Metric.closedBall v r

theorem vertexBallArrangement_def (n : ℕ) (r : ℝ) :
    vertexBallArrangement n r = ⋃ v ∈ cubeVertices n, Metric.closedBall v r := by
  rfl

@[simp, grind =]
theorem mem_vertexBallArrangement_iff {n : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ vertexBallArrangement n r ↔ ∃ v ∈ cubeVertices n, x ∈ Metric.closedBall v r := by
  simp [vertexBallArrangement]

/-- The origin-centered closed ball of radius $\sqrt{n} - 1$ tangent to the unit vertex balls. -/
noncomputable def innerTangentBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall 0 (Real.sqrt n - 1)

theorem innerTangentBall_def (n : ℕ) :
    innerTangentBall n = Metric.closedBall 0 (Real.sqrt n - 1) := by
  rfl

@[simp, grind =]
theorem mem_innerTangentBall_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ innerTangentBall n ↔ ‖x‖ ≤ Real.sqrt n - 1 := by
  simp [innerTangentBall]

/-- The origin-centered sphere of radius $\sqrt{n} - 1$ tangent to the unit vertex spheres. -/
noncomputable def innerTangentSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere 0 (Real.sqrt n - 1)

theorem innerTangentSphere_def (n : ℕ) :
    innerTangentSphere n = Metric.sphere 0 (Real.sqrt n - 1) := by
  rfl

@[simp, grind =]
theorem mem_innerTangentSphere_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ innerTangentSphere n ↔ ‖x‖ = Real.sqrt n - 1 := by
  simp [innerTangentSphere]

/-- The $(n-1)$-dimensional hypersphere $S^{n-1}(\sqrt{n})$ circumscribing $[-1, 1]^n$. -/
noncomputable def circumscribingSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere 0 (Real.sqrt n)

theorem circumscribingSphere_def (n : ℕ) :
    circumscribingSphere n = Metric.sphere 0 (Real.sqrt n) := by
  rfl

@[simp, grind =]
theorem mem_circumscribingSphere_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ circumscribingSphere n ↔ ‖x‖ = Real.sqrt n := by
  simp [circumscribingSphere]

/-- Spherical cap on $S^{n-1}(R)$ specified by inner-product height `ε` along the unit pole
direction `R⁻¹ • v`. -/
noncomputable def sphereDotCap {n : ℕ} (R ε : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Metric.sphere 0 R | ε ≤ ⟪x, R⁻¹ • v⟫_ℝ}

theorem sphereDotCap_def {n : ℕ} (R ε : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    sphereDotCap R ε v = {x ∈ Metric.sphere 0 R | ε ≤ ⟪x, R⁻¹ • v⟫_ℝ} := by
  rfl

@[simp, grind =]
theorem mem_sphereDotCap_iff {n : ℕ} {R ε : ℝ} {v x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sphereDotCap R ε v ↔ x ∈ Metric.sphere 0 R ∧ ε ≤ ⟪x, R⁻¹ • v⟫_ℝ := by
  rfl

/-- Spherical cap on $S^{n-1}(R)$ specified by Euclidean chord distance `r` to `v`. -/
noncomputable def sphereChordCap {n : ℕ} (R r : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Metric.sphere 0 R | ‖x - v‖ ≤ r}

theorem sphereChordCap_def {n : ℕ} (R r : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    sphereChordCap R r v = {x ∈ Metric.sphere 0 R | ‖x - v‖ ≤ r} := by
  rfl

@[simp, grind =]
theorem mem_sphereChordCap_iff {n : ℕ} {R r : ℝ} {v x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sphereChordCap R r v ↔ x ∈ Metric.sphere 0 R ∧ ‖x - v‖ ≤ r := by
  rfl

/-- Spherical cap on $S^{n-1}(R)$ specified by polar half-angle `θ` relative to `v`. -/
noncomputable def sphereAngleCap {n : ℕ} (R θ : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Metric.sphere 0 R | Real.arccos (⟪x, v⟫_ℝ / R ^ 2) ≤ θ}

theorem sphereAngleCap_def {n : ℕ} (R θ : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    sphereAngleCap R θ v = {x ∈ Metric.sphere 0 R | Real.arccos (⟪x, v⟫_ℝ / R ^ 2) ≤ θ} := by
  rfl

@[simp, grind =]
theorem mem_sphereAngleCap_iff {n : ℕ} {R θ : ℝ} {v x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sphereAngleCap R θ v ↔
      x ∈ Metric.sphere 0 R ∧ Real.arccos (⟪x, v⟫_ℝ / R ^ 2) ≤ θ := by
  rfl

/-- The $(n-1)$-dimensional Euclidean Hausdorff surface area $A_n(R)$ of $S^{n-1}(R)$. -/
noncomputable def hypersphereArea (n : ℕ) (R : ℝ) : ℝ :=
  (μHE[n - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R)).toReal

theorem hypersphereArea_def (n : ℕ) (R : ℝ) :
    hypersphereArea n R =
      (μHE[n - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
  rfl

/-- The $(n-1)$-dimensional Euclidean Hausdorff surface area $A_n(R, \theta)$ of the spherical cap
`sphereAngleCap R θ v`. -/
noncomputable def smallCapArea {n : ℕ} (R θ : ℝ) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (μHE[n - 1] (sphereAngleCap R θ v)).toReal

theorem smallCapArea_def {n : ℕ} (R θ : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    smallCapArea R θ v = (μHE[n - 1] (sphereAngleCap R θ v)).toReal := by
  rfl

/-- The line $\{t \mathbf{y} : t \in \mathbb{R}\}$ through the origin spanned by `y`. -/
def originLine {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (Submodule.span ℝ {y} : Set (EuclideanSpace ℝ (Fin n)))

theorem originLine_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    originLine y = (Submodule.span ℝ {y} : Set (EuclideanSpace ℝ (Fin n))) := by
  rfl

@[simp, grind =]
theorem mem_originLine_iff {n : ℕ} {y z : EuclideanSpace ℝ (Fin n)} :
    z ∈ originLine y ↔ ∃ t : ℝ, t • y = z := by
  exact Submodule.mem_span_singleton

/-- The closed ray $\{t \mathbf{y} : t \ge 0\}$ emanating from the origin in direction `y`. -/
def originRay {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ t • y = z}

theorem originRay_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    originRay y = {z | ∃ t : ℝ, 0 ≤ t ∧ t • y = z} := by
  rfl

@[simp, grind =]
theorem mem_originRay_iff {n : ℕ} {y z : EuclideanSpace ℝ (Fin n)} :
    z ∈ originRay y ↔ ∃ t : ℝ, 0 ≤ t ∧ t • y = z := by
  rfl

/-- Outward-ray shadow on $S^{n-1}(\sqrt{n})$ cast by a closed ball $\overline{B}(v, r)$ under a
light source at the origin. -/
noncomputable def ballRayShadow {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ circumscribingSphere n | (originRay x ∩ Metric.closedBall v r).Nonempty}

theorem ballRayShadow_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ballRayShadow v r =
      {x ∈ circumscribingSphere n | (originRay x ∩ Metric.closedBall v r).Nonempty} := by
  rfl

@[simp, grind =]
theorem mem_ballRayShadow_iff {n : ℕ} {v x : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    x ∈ ballRayShadow v r ↔
      x ∈ circumscribingSphere n ∧ (originRay x ∩ Metric.closedBall v r).Nonempty := by
  rfl

/-- Ratio $P_n(r)$ of the $(n-1)$-dimensional Hausdorff area of the shadow of
$\overline{B}(\mathbf{1}, r)$ on $S^{n-1}(\sqrt{n})$ to the area of $S^{n-1}(\sqrt{n})$. -/
noncomputable def singleBallShadowFraction (n : ℕ) (r : ℝ) : ℝ :=
  (μHE[n - 1] (ballRayShadow (onesVertex n) r)).toReal / hypersphereArea n (Real.sqrt n)

theorem singleBallShadowFraction_def (n : ℕ) (r : ℝ) :
    singleBallShadowFraction n r =
      (μHE[n - 1] (ballRayShadow (onesVertex n) r)).toReal / hypersphereArea n (Real.sqrt n) := by
  rfl

/-- Total shadow on $S^{n-1}(\sqrt{n})$ formed by all lines through the origin meeting at least one
radius-`r` ball centered at a vertex of $\{-1, 1\}^n$. -/
noncomputable def totalShadow (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ circumscribingSphere n | (originLine x ∩ vertexBallArrangement n r).Nonempty}

theorem totalShadow_def (n : ℕ) (r : ℝ) :
    totalShadow n r =
      {x ∈ circumscribingSphere n | (originLine x ∩ vertexBallArrangement n r).Nonempty} := by
  rfl

@[simp, grind =]
theorem mem_totalShadow_iff {n : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ totalShadow n r ↔
      x ∈ circumscribingSphere n ∧ (originLine x ∩ vertexBallArrangement n r).Nonempty := by
  rfl

/-- Ratio of the $(n-1)$-dimensional Hausdorff area of `totalShadow n r` to the area of
$S^{n-1}(\sqrt{n})$. -/
noncomputable def blockedLightFraction (n : ℕ) (r : ℝ) : ℝ :=
  (μHE[n - 1] (totalShadow n r)).toReal / hypersphereArea n (Real.sqrt n)

theorem blockedLightFraction_def (n : ℕ) (r : ℝ) :
    blockedLightFraction n r =
      (μHE[n - 1] (totalShadow n r)).toReal / hypersphereArea n (Real.sqrt n) := by
  rfl

/-- Coordinatewise sign vector $(\mathrm{sign}(y_1), \dots, \mathrm{sign}(y_n))$ in
$\mathbb{R}^n$. -/
noncomputable def signVertex {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  euclideanOfCoords (fun i ↦ Real.sign (y i))

theorem signVertex_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    signVertex y = euclideanOfCoords (fun i ↦ Real.sign (y i)) := by
  rfl

@[simp, grind =]
theorem signVertex_apply {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    signVertex y i = Real.sign (y i) := by
  rfl

/-- Euclidean distance $d$ between `originLine y` and the nearest vertex of $\{-1, 1\}^n$. -/
noncomputable def nearestVertexDist {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun v ↦ Metric.infDist v (originLine y)) '' cubeVertices n)

theorem nearestVertexDist_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    nearestVertexDist y =
      sInf ((fun v ↦ Metric.infDist v (originLine y)) '' cubeVertices n) := by
  rfl

/-- Acute angle in $[0, \pi/2]$ between the line `originLine y` and a vector `v`. -/
noncomputable def lineVertexAngle {n : ℕ} (v y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.arccos (|⟪v, y⟫_ℝ| / (‖v‖ * ‖y‖))

theorem lineVertexAngle_def {n : ℕ} (v y : EuclideanSpace ℝ (Fin n)) :
    lineVertexAngle v y = Real.arccos (|⟪v, y⟫_ℝ| / (‖v‖ * ‖y‖)) := by
  rfl

/-- Angle $\theta$ between the line `originLine y` and the nearest vertex of $\{-1, 1\}^n$. -/
noncomputable def nearestVertexAngle {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun v ↦ lineVertexAngle v y) '' cubeVertices n)

theorem nearestVertexAngle_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    nearestVertexAngle y = sInf ((fun v ↦ lineVertexAngle v y) '' cubeVertices n) := by
  rfl

/-- Asymptotic variance $\sigma^2 = \mu^4 b + 4\mu^2 - 4\mu^3 a - \mu^4$ of
$\sqrt{n}(s^2/(nt) - \mu^2)$. -/
def ratioAsymptoticVar (μ a b : ℝ) : ℝ :=
  μ ^ 4 * b + 4 * μ ^ 2 - 4 * μ ^ 3 * a - μ ^ 4

theorem ratioAsymptoticVar_def (μ a b : ℝ) :
    ratioAsymptoticVar μ a b = μ ^ 4 * b + 4 * μ ^ 2 - 4 * μ ^ 3 * a - μ ^ 4 := by
  rfl

/-- Probability $p(r)$ that the random line spanned by $(Y_1, \dots, Y_n)$ intersects at least
one radius-`r` closed ball centered at a vertex of $\{-1, 1\}^n$. -/
noncomputable def lineHitProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (Y : Fin n → Ω → ℝ) (r : ℝ) : ℝ :=
  P.real {ω | ∃ v ∈ cubeVertices n,
    (originLine (euclideanOfCoords (fun i ↦ Y i ω)) ∩ Metric.closedBall v r).Nonempty}

theorem lineHitProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (Y : Fin n → Ω → ℝ) (r : ℝ) :
    lineHitProb P Y r = P.real {ω | ∃ v ∈ cubeVertices n,
      (originLine (euclideanOfCoords (fun i ↦ Y i ω)) ∩ Metric.closedBall v r).Nonempty} := by
  rfl

/-- Cumulative distribution function $\Phi$ of the standard normal distribution $N(0, 1)$. -/
noncomputable def stdNormalCdf (z : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) z

theorem stdNormalCdf_def : stdNormalCdf = fun z ↦ cdf (gaussianReal 0 1) z := by
  rfl

@[simp, grind =]
theorem stdNormalCdf_apply (z : ℝ) : stdNormalCdf z = cdf (gaussianReal 0 1) z := by
  rfl

/-- The $k$-th latitude $L_k = \{\mathbf{x} \in \{-1, 1\}^n : \|\mathbf{x} - \mathbf{p}\|^2 = 4k\}$
relative to a pole `p`. -/
noncomputable def cubeLatitude {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ cubeVertices n | ‖x - p‖ ^ 2 = 4 * (k : ℝ)}

theorem cubeLatitude_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    cubeLatitude p k = {x ∈ cubeVertices n | ‖x - p‖ ^ 2 = 4 * (k : ℝ)} := by
  rfl

@[simp, grind =]
theorem mem_cubeLatitude_iff {n : ℕ} {p x : EuclideanSpace ℝ (Fin n)} {k : ℕ} :
    x ∈ cubeLatitude p k ↔ x ∈ cubeVertices n ∧ ‖x - p‖ ^ 2 = 4 * (k : ℝ) := by
  rfl

/-- Number of coordinates in which `x` disagrees with a pole `p`. -/
noncomputable def cubeDisagreementCount {n : ℕ} (p x : EuclideanSpace ℝ (Fin n)) : ℕ :=
  {i : Fin n | x i ≠ p i}.ncard

theorem cubeDisagreementCount_def {n : ℕ} (p x : EuclideanSpace ℝ (Fin n)) :
    cubeDisagreementCount p x = {i : Fin n | x i ≠ p i}.ncard := by
  rfl

/-- Uniform probability distribution on the $2^n$ vertices of
$\{-1, 1\}^n \subseteq \mathbb{R}^n$. -/
noncomputable def uniformCubeMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).map euclideanOfCoords

theorem uniformCubeMeasure_def (n : ℕ) :
    uniformCubeMeasure n =
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).map
        euclideanOfCoords := by
  rfl

end Papers.arxiv_2409_13046
