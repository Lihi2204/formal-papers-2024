module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarissa Astuto, "High order multiscale
   methods for advection-diffusion equation in highly oscillatory regimes: application to
   surfactant diffusion and generalization to arbitrary domains", arXiv:2401.12226 (v2),
   https://arxiv.org/abs/2401.12226. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12226.SpatialDiscretization
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Level-Set Geometry, Grid Partitions, and 16-Point Ghost Interpolation

This module formalizes the level-set representation of irregular domains, the Cartesian
classification into internal, ghost, and inactive grid points, the closest boundary projection,
and the 16-point upwind tensor-product cubic Lagrange boundary interpolation under standard Lean
axioms (`arXiv:2401.12226v2`). Coupled active-grid bounded linear operators and arbitrary-domain
level sets reside in `Papers.arxiv_2401_12226.GhostPointOperators`.

## Main declarations

- **Level-set geometry and boundary derivative combinations**: `bubbleRegion`, `bubbleInterface`,
  `fluidDomain`, `euclDist`, `tangentVec`, `directionalDerivComb`, `secondTangentDerivComb`,
  `circularBubbleLevelSet`, `circularBubbleNormal`.
- **Cartesian grid partition**: `IsAxialNeighbor`, `internalGridFinset`, `bubbleGridFinset`,
  `hasInternalNeighbor`, `ghostGridFinset`, `activeGridFinset`, `inactiveGridFinset`,
  `disjoint_internalGridFinset_ghostGridFinset`, `card_activeGridFinset_eq`.
- **Closest circle projection**: `closestCirclePoint`, `paperAntipodalCirclePoint`,
  `closestCirclePoint_mem_bubbleInterface`, `euclDist_closestCirclePoint_le`,
  `paperAntipodalCirclePoint_errata_counterexample`.
- **Upwind 16-point cubic Lagrange interpolation**: `cubicLagrangeBasis`, `cubicLagrangeDeriv1`,
  `cubicLagrangeDeriv2`, `paperCubicBasisWeights`,
  `paperRescaledCubicBasis_errata_counterexample`, `paperCubicDeriv1Weights`,
  `paperRescaledCubicDeriv1_errata_counterexample`, `interp16Val`, `interp16DerivX`,
  `interp16DerivY`, `interp16DerivXX`, `interp16DerivYY`, `interp16DerivXY`, bicubic polynomial
  exactness, and `ghostRobinExpr`.

## Source correspondence

- Section 2.2.1 (`arXiv:2401.12226v2`, lines 408–427): `bubbleRegion`, `bubbleInterface`,
  `fluidDomain`, `circularBubbleLevelSet`, `internalGridFinset`, `bubbleGridFinset`,
  `ghostGridFinset`, `activeGridFinset`, `inactiveGridFinset`, `card_activeGridFinset_eq`.
- Section 2.2.1 (`arXiv:2401.12226v2`, lines 481–562):
  `closestCirclePoint`, `cubicLagrangeBasis`, `cubicLagrangeDeriv1`, `cubicLagrangeDeriv2`,
  `interp16Val`, `interp16DerivX`, `interp16DerivY`, `interp16DerivXX`, `interp16DerivYY`,
  `interp16DerivXY`, `ghostRobinExpr`.

## Formalization Notes

- In Section 2.2.1 (`arXiv:2401.12226v2`, line 483), the displayed formula
  `B = O + R_B (O - G) / |O - G|` points toward the antipodal point of `G` across `O`. The closest
  point on `Γ_B` to `G ≠ O` is `O + R_B (G - O) / |G - O|` (`closestCirclePoint`), as confirmed
  for every ghost point `0 < |G - O| < R_B` by `paperAntipodalCirclePoint_errata_counterexample`.
- In Section 2.2.1 (`arXiv:2401.12226v2`, lines 534–535), the displayed 1D basis vector `l(ϑ_α)`
  and first-derivative vector `l'(ϑ_α)` introduce rescaled `(3/2) ϑ_α` and `(1/2) ϑ_α` factors:
  all four entries of `l(2 / 3)` vanish simultaneously
  (`paperRescaledCubicBasis_errata_counterexample`), and `l'(1 / 3)` fails linear/quadratic
  derivative reproduction on `P(x) = x^2` (`paperRescaledCubicDeriv1_errata_counterexample`),
  whereas the displayed second derivative `l''(ϑ_α)` on line 536 is the exact second derivative
  of the standard `{0, 1, 2, 3}` cubic Lagrange basis (`cubicLagrangeDeriv2_formulas`).
-/

public section

namespace Papers.arxiv_2401_12226

/-! ### Level-Set Geometry and Boundary Derivative Combinations -/

/-- Interior of the obstacle or bubble `ℬ = {(x, y) | φ(x, y) > 0}`. -/
def bubbleRegion (φ : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) := {p | 0 < φ p}
theorem bubbleRegion_def : bubbleRegion = fun (φ : ℝ × ℝ → ℝ) ↦ {p | 0 < φ p} := by rfl
@[simp] theorem mem_bubbleRegion_iff (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    p ∈ bubbleRegion φ ↔ 0 < φ p := by rfl

/-- Zero level-set interface `Γ_ℬ = {(x, y) | φ(x, y) = 0}`. -/
def bubbleInterface (φ : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) := {p | φ p = 0}
theorem bubbleInterface_def : bubbleInterface = fun (φ : ℝ × ℝ → ℝ) ↦ {p | φ p = 0} := by rfl
@[simp] theorem mem_bubbleInterface_iff (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    p ∈ bubbleInterface φ ↔ φ p = 0 := by rfl

/-- Perforated fluid domain `Ω = {p ∈ S | φ(p) < 0}` inside an ambient box `S`. -/
def fluidDomain (S : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) := {p ∈ S | φ p < 0}
theorem fluidDomain_def :
    fluidDomain = fun (S : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) ↦ {p ∈ S | φ p < 0} := by rfl
@[simp] theorem mem_fluidDomain_iff (S : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    p ∈ fluidDomain S φ ↔ p ∈ S ∧ φ p < 0 := by rfl

/-- Disjointness of the bubble interior and the bubble interface. -/
theorem disjoint_bubbleRegion_bubbleInterface (φ : ℝ × ℝ → ℝ) :
    Disjoint (bubbleRegion φ) (bubbleInterface φ) :=
  Set.disjoint_left.mpr fun _ hp hq ↦ ne_of_gt hp hq

/-- Disjointness of the fluid domain and the bubble interior. -/
theorem disjoint_fluidDomain_bubbleRegion (S : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) :
    Disjoint (fluidDomain S φ) (bubbleRegion φ) :=
  Set.disjoint_left.mpr fun _ hp hq ↦ lt_asymm hp.2 hq

/-- Disjointness of the fluid domain and the bubble interface. -/
theorem disjoint_fluidDomain_bubbleInterface (S : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) :
    Disjoint (fluidDomain S φ) (bubbleInterface φ) :=
  Set.disjoint_left.mpr fun _ hp hq ↦ ne_of_lt hp.2 hq

/-- Counterclockwise tangential vector `τ = (-n_y, n_x)` associated with `n = (n_x, n_y)`. -/
def tangentVec (n : ℝ × ℝ) : ℝ × ℝ := (-n.2, n.1)
theorem tangentVec_def : tangentVec = fun (n : ℝ × ℝ) ↦ (-n.2, n.1) := by rfl
@[simp] theorem tangentVec_apply (n : ℝ × ℝ) : tangentVec n = (-n.2, n.1) := by rfl

/-- Orthogonality of `n` and `tangentVec n`. -/
theorem tangentVec_dot_eq_zero (n : ℝ × ℝ) :
    n.1 * (tangentVec n).1 + n.2 * (tangentVec n).2 = 0 := by simp only [tangentVec_apply]; ring

/-- Squared Euclidean length preservation under `tangentVec`. -/
theorem tangentVec_norm_sq (n : ℝ × ℝ) :
    (tangentVec n).1 ^ 2 + (tangentVec n).2 ^ 2 = n.1 ^ 2 + n.2 ^ 2 := by
  simp only [tangentVec_apply]; ring

/-- Unit-length preservation under `tangentVec`. -/
theorem tangentVec_unit {n : ℝ × ℝ} (hn : n.1 ^ 2 + n.2 ^ 2 = 1) :
    (tangentVec n).1 ^ 2 + (tangentVec n).2 ^ 2 = 1 := by rw [tangentVec_norm_sq]; exact hn

/-- First-order directional derivative combination `v_x ∂_x + v_y ∂_y`. -/
def directionalDerivComb (v : ℝ × ℝ) (dx dy : ℝ) : ℝ := v.1 * dx + v.2 * dy
theorem directionalDerivComb_def :
    directionalDerivComb = fun (v : ℝ × ℝ) (dx dy : ℝ) ↦ v.1 * dx + v.2 * dy := by rfl
@[simp] theorem directionalDerivComb_apply (v : ℝ × ℝ) (dx dy : ℝ) :
    directionalDerivComb v dx dy = v.1 * dx + v.2 * dy := by rfl

/-- Second-order tangential derivative combination
`τ_x^2 ∂_{xx} + 2 τ_x τ_y ∂_{xy} + τ_y^2 ∂_{yy}` with `τ = tangentVec n`. -/
def secondTangentDerivComb (n : ℝ × ℝ) (dxx dxy dyy : ℝ) : ℝ :=
  (tangentVec n).1 ^ 2 * dxx + 2 * (tangentVec n).1 * (tangentVec n).2 * dxy +
    (tangentVec n).2 ^ 2 * dyy
theorem secondTangentDerivComb_def :
    secondTangentDerivComb = fun n dxx dxy dyy ↦
      (tangentVec n).1 ^ 2 * dxx + 2 * (tangentVec n).1 * (tangentVec n).2 * dxy +
        (tangentVec n).2 ^ 2 * dyy := by rfl
@[simp] theorem secondTangentDerivComb_apply (n : ℝ × ℝ) (dxx dxy dyy : ℝ) :
    secondTangentDerivComb n dxx dxy dyy =
      (tangentVec n).1 ^ 2 * dxx + 2 * (tangentVec n).1 * (tangentVec n).2 * dxy +
        (tangentVec n).2 ^ 2 * dyy := by rfl

/-- Rotational trace identity `∂_n^2 + ∂_τ^2 = (n_x^2 + n_y^2) (∂_{xx} + ∂_{yy})`. -/
theorem secondTangentDerivComb_add_normal (n : ℝ × ℝ) (dxx dxy dyy : ℝ) :
    secondTangentDerivComb (tangentVec n) dxx dxy dyy + secondTangentDerivComb n dxx dxy dyy =
      (n.1 ^ 2 + n.2 ^ 2) * (dxx + dyy) := by
  simp only [secondTangentDerivComb_apply, tangentVec_apply]; ring

/-- Planar Euclidean distance `√((P_x - Q_x)^2 + (P_y - Q_y)^2)` on `ℝ × ℝ`. -/
noncomputable def euclDist (P Q : ℝ × ℝ) : ℝ := Real.sqrt ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2)
theorem euclDist_def :
    euclDist = fun (P Q : ℝ × ℝ) ↦ Real.sqrt ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) := by rfl
@[simp] theorem euclDist_apply (P Q : ℝ × ℝ) :
    euclDist P Q = Real.sqrt ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) := by rfl
theorem euclDist_nonneg (P Q : ℝ × ℝ) : 0 ≤ euclDist P Q := Real.sqrt_nonneg _
theorem euclDist_comm (P Q : ℝ × ℝ) : euclDist P Q = euclDist Q P := by
  simp only [euclDist_apply]; congr 1; ring
theorem euclDist_self (P : ℝ × ℝ) : euclDist P P = 0 := by simp [euclDist_apply]
theorem euclDist_sq (P Q : ℝ × ℝ) : euclDist P Q ^ 2 = (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem euclDist_eq_zero_iff (P Q : ℝ × ℝ) : euclDist P Q = 0 ↔ P = Q := by
  rw [euclDist_apply, Real.sqrt_eq_zero (by positivity)]
  refine ⟨fun h ↦ Prod.ext ?_ ?_, ?_⟩
  · nlinarith [sq_nonneg (P.1 - Q.1), sq_nonneg (P.2 - Q.2)]
  · nlinarith [sq_nonneg (P.1 - Q.1), sq_nonneg (P.2 - Q.2)]
  · rintro rfl; ring

theorem euclDist_pos_iff (P Q : ℝ × ℝ) : 0 < euclDist P Q ↔ P ≠ Q :=
  ⟨fun h hPQ ↦ by subst hPQ; simp at h,
    fun h ↦ lt_of_le_of_ne (euclDist_nonneg P Q) fun h0 ↦ h ((euclDist_eq_zero_iff P Q).mp h0.symm)⟩

/-- Triangle inequality for planar Euclidean distance `euclDist`. -/
theorem euclDist_triangle (P Q R : ℝ × ℝ) : euclDist P R ≤ euclDist P Q + euclDist Q R := by
  set a₁ := P.1 - Q.1; set a₂ := P.2 - Q.2; set b₁ := Q.1 - R.1; set b₂ := Q.2 - R.2
  rw [euclDist_apply, euclDist_apply, euclDist_apply,
    show P.1 - R.1 = a₁ + b₁ by simp [a₁, b₁], show P.2 - R.2 = a₂ + b₂ by simp [a₂, b₂]]
  set rA := Real.sqrt (a₁ ^ 2 + a₂ ^ 2); set rB := Real.sqrt (b₁ ^ 2 + b₂ ^ 2)
  have hrA : 0 ≤ rA := Real.sqrt_nonneg _; have hrB : 0 ≤ rB := Real.sqrt_nonneg _
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  have hsqA : rA ^ 2 = a₁ ^ 2 + a₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hsqB : rB ^ 2 = b₁ ^ 2 + b₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : a₁ * b₁ + a₂ * b₂ ≤ rA * rB := by
    by_cases hneg : a₁ * b₁ + a₂ * b₂ ≤ 0
    · exact hneg.trans (mul_nonneg hrA hrB)
    · have hsq : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (rA * rB) ^ 2 := by
        rw [mul_pow, hsqA, hsqB]; nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
      nlinarith [mul_nonneg hrA hrB]
  nlinarith

/-- Signed-distance level-set function `φ(p) = R_B - √((p_x - O_x)^2 + (p_y - O_y)^2)` for a
circular bubble of center `O` and radius `R_B`. -/
noncomputable def circularBubbleLevelSet (O : ℝ × ℝ) (R_B : ℝ) (p : ℝ × ℝ) : ℝ :=
  R_B - Real.sqrt ((p.1 - O.1) ^ 2 + (p.2 - O.2) ^ 2)
theorem circularBubbleLevelSet_def :
    circularBubbleLevelSet = fun (O : ℝ × ℝ) (R_B : ℝ) (p : ℝ × ℝ) ↦
      R_B - Real.sqrt ((p.1 - O.1) ^ 2 + (p.2 - O.2) ^ 2) := by rfl
@[simp] theorem circularBubbleLevelSet_apply (O : ℝ × ℝ) (R_B : ℝ) (p : ℝ × ℝ) :
    circularBubbleLevelSet O R_B p = R_B - Real.sqrt ((p.1 - O.1) ^ 2 + (p.2 - O.2) ^ 2) := by rfl
theorem circularBubbleLevelSet_eq_sub_euclDist (O : ℝ × ℝ) (R_B : ℝ) (p : ℝ × ℝ) :
    circularBubbleLevelSet O R_B p = R_B - euclDist p O := by rfl

/-- Characterization of the circular bubble interior `{p | dist(p, O) < R_B}`. -/
theorem mem_bubbleRegion_circularBubbleLevelSet_iff (O : ℝ × ℝ) (R_B : ℝ) (p : ℝ × ℝ) :
    p ∈ bubbleRegion (circularBubbleLevelSet O R_B) ↔
      Real.sqrt ((p.1 - O.1) ^ 2 + (p.2 - O.2) ^ 2) < R_B := by
  rw [mem_bubbleRegion_iff, circularBubbleLevelSet_apply, sub_pos]

/-- Characterization of the circular bubble interface `{p | dist(p, O) = R_B}`. -/
theorem mem_bubbleInterface_circularBubbleLevelSet_iff (O : ℝ × ℝ) (R_B : ℝ) (p : ℝ × ℝ) :
    p ∈ bubbleInterface (circularBubbleLevelSet O R_B) ↔
      Real.sqrt ((p.1 - O.1) ^ 2 + (p.2 - O.2) ^ 2) = R_B := by
  rw [mem_bubbleInterface_iff, circularBubbleLevelSet_apply, sub_eq_zero, eq_comm]

/-- Outgoing unit normal `(O - G) / |O - G|` from the fluid domain into a circular bubble. -/
noncomputable def circularBubbleNormal (O G : ℝ × ℝ) : ℝ × ℝ :=
  ((O.1 - G.1) / euclDist O G, (O.2 - G.2) / euclDist O G)
theorem circularBubbleNormal_def :
    circularBubbleNormal = fun O G ↦ ((O.1 - G.1) / euclDist O G, (O.2 - G.2) / euclDist O G) := by
  rfl
@[simp] theorem circularBubbleNormal_apply (O G : ℝ × ℝ) :
    circularBubbleNormal O G = ((O.1 - G.1) / euclDist O G, (O.2 - G.2) / euclDist O G) := by rfl

/-- Unit Euclidean norm of `circularBubbleNormal O G` for `G ≠ O`. -/
theorem circularBubbleNormal_norm_sq {O G : ℝ × ℝ} (hGO : G ≠ O) :
    (circularBubbleNormal O G).1 ^ 2 + (circularBubbleNormal O G).2 ^ 2 = 1 := by
  have hr : euclDist O G ≠ 0 := ne_of_gt ((euclDist_pos_iff O G).mpr hGO.symm)
  have hsq := euclDist_sq O G
  simp only [circularBubbleNormal_apply]; field_simp; linarith

/-! ### Cartesian Grid Partition into Internal, Ghost, and Inactive Points -/

/-- Axial four-neighbor relation `(i ± 1, j)` or `(i, j ± 1)` on `GridIdx N`. -/
def IsAxialNeighbor {N : ℕ} (p q : GridIdx N) : Prop :=
  ((q.1.1 : ℤ) = (p.1.1 : ℤ) + 1 ∧ q.2 = p.2) ∨ ((q.1.1 : ℤ) = (p.1.1 : ℤ) - 1 ∧ q.2 = p.2) ∨
    (q.1 = p.1 ∧ (q.2.1 : ℤ) = (p.2.1 : ℤ) + 1) ∨ (q.1 = p.1 ∧ (q.2.1 : ℤ) = (p.2.1 : ℤ) - 1)
theorem isAxialNeighbor_def (N : ℕ) :
    IsAxialNeighbor (N := N) = fun p q ↦
      ((q.1.1 : ℤ) = (p.1.1 : ℤ) + 1 ∧ q.2 = p.2) ∨ ((q.1.1 : ℤ) = (p.1.1 : ℤ) - 1 ∧ q.2 = p.2) ∨
        (q.1 = p.1 ∧ (q.2.1 : ℤ) = (p.2.1 : ℤ) + 1) ∨
        (q.1 = p.1 ∧ (q.2.1 : ℤ) = (p.2.1 : ℤ) - 1) := by rfl
@[simp] theorem isAxialNeighbor_iff {N : ℕ} (p q : GridIdx N) :
    IsAxialNeighbor p q ↔
      ((q.1.1 : ℤ) = (p.1.1 : ℤ) + 1 ∧ q.2 = p.2) ∨ ((q.1.1 : ℤ) = (p.1.1 : ℤ) - 1 ∧ q.2 = p.2) ∨
        (q.1 = p.1 ∧ (q.2.1 : ℤ) = (p.2.1 : ℤ) + 1) ∨
        (q.1 = p.1 ∧ (q.2.1 : ℤ) = (p.2.1 : ℤ) - 1) := by rfl

/-- Decidability of `IsAxialNeighbor`. -/
instance instDecidableIsAxialNeighbor {N : ℕ} (p q : GridIdx N) :
    Decidable (IsAxialNeighbor p q) := by rw [isAxialNeighbor_iff]; infer_instance

/-- Symmetry of the axial neighbor relation. -/
theorem isAxialNeighbor_symm {N : ℕ} {p q : GridIdx N} (h : IsAxialNeighbor p q) :
    IsAxialNeighbor q p := by
  rw [isAxialNeighbor_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨by omega, h2.symm⟩)
  · exact Or.inl ⟨by omega, h2.symm⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, by omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, by omega⟩))

/-- Equivalence between `IsAxialNeighbor p q` and physical coordinate shifts
`{(x_i ± h, y_j), (x_i, y_j ± h)}` when `h ≠ 0`. -/
theorem isAxialNeighbor_coord_iff {a h : ℝ} (hh : h ≠ 0) {N : ℕ} (p q : GridIdx N) :
    IsAxialNeighbor p q ↔
      gridCoord a h q = ((gridCoord a h p).1 + h, (gridCoord a h p).2) ∨
        gridCoord a h q = ((gridCoord a h p).1 - h, (gridCoord a h p).2) ∨
        gridCoord a h q = ((gridCoord a h p).1, (gridCoord a h p).2 + h) ∨
        gridCoord a h q = ((gridCoord a h p).1, (gridCoord a h p).2 - h) := by
  have hc1 : ∀ m n : ℕ, (m : ℤ) = (n : ℤ) + 1 ↔ (m : ℝ) = (n : ℝ) + 1 :=
    fun m n ↦ by exact_mod_cast Iff.rfl
  have hc2 : ∀ m n : ℕ, (m : ℤ) = (n : ℤ) - 1 ↔ (m : ℝ) = (n : ℝ) - 1 := fun m n ↦ by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]; exact_mod_cast Iff.rfl
  have hf : ∀ u v : Fin (N + 1), u = v ↔ (u.1 : ℝ) = (v.1 : ℝ) := fun u v ↦ by
    rw [Fin.ext_iff]; exact_mod_cast Iff.rfl
  simp only [isAxialNeighbor_iff, gridCoord_apply, Prod.mk.injEq, hc1, hc2, hf]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by rw [h1]; ring, by rw [h2]⟩
    · exact Or.inr (Or.inl ⟨by rw [h1]; ring, by rw [h2]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [h1], by rw [h2]; ring⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by rw [h1], by rw [h2]; ring⟩))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨mul_right_cancel₀ hh (by linarith), mul_right_cancel₀ hh (by linarith)⟩
    · exact Or.inr (Or.inl ⟨mul_right_cancel₀ hh (by linarith),
        mul_right_cancel₀ hh (by linarith)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨mul_right_cancel₀ hh (by linarith),
        mul_right_cancel₀ hh (by linarith)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨mul_right_cancel₀ hh (by linarith),
        mul_right_cancel₀ hh (by linarith)⟩))

/-- Finite set `Ω_h` of internal fluid grid nodes where `φ(x_i, y_j) < 0`. -/
noncomputable def internalGridFinset (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) : Finset (GridIdx N) :=
  let _ := Classical.decPred fun p : GridIdx N ↦ φ (gridCoord a h p) < 0
  Finset.univ.filter fun p ↦ φ (gridCoord a h p) < 0
theorem internalGridFinset_def (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    internalGridFinset a h N φ =
      (let _ := Classical.decPred fun p : GridIdx N ↦ φ (gridCoord a h p) < 0
      Finset.univ.filter fun p ↦ φ (gridCoord a h p) < 0) := by rfl
@[simp] theorem mem_internalGridFinset_iff (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) (p : GridIdx N) :
    p ∈ internalGridFinset a h N φ ↔ φ (gridCoord a h p) < 0 := by simp [internalGridFinset]

/-- Finite set `ℬ_h` of bubble grid nodes where `0 < φ(x_i, y_j)`. -/
noncomputable def bubbleGridFinset (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) : Finset (GridIdx N) :=
  let _ := Classical.decPred fun p : GridIdx N ↦ 0 < φ (gridCoord a h p)
  Finset.univ.filter fun p ↦ 0 < φ (gridCoord a h p)
theorem bubbleGridFinset_def (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    bubbleGridFinset a h N φ =
      (let _ := Classical.decPred fun p : GridIdx N ↦ 0 < φ (gridCoord a h p)
      Finset.univ.filter fun p ↦ 0 < φ (gridCoord a h p)) := by rfl
@[simp] theorem mem_bubbleGridFinset_iff (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) (p : GridIdx N) :
    p ∈ bubbleGridFinset a h N φ ↔ 0 < φ (gridCoord a h p) := by simp [bubbleGridFinset]

/-- Predicate expressing that `p` has at least one axial grid neighbor belonging to `Ω_h`. -/
def hasInternalNeighbor (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) (p : GridIdx N) : Prop :=
  ∃ q ∈ internalGridFinset a h N φ, IsAxialNeighbor p q
theorem hasInternalNeighbor_def (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    hasInternalNeighbor a h N φ = fun p ↦
      ∃ q ∈ internalGridFinset a h N φ, IsAxialNeighbor p q := by rfl
@[simp] theorem hasInternalNeighbor_iff (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) (p : GridIdx N) :
    hasInternalNeighbor a h N φ p ↔ ∃ q ∈ internalGridFinset a h N φ, IsAxialNeighbor p q := by rfl

/-- Finite set `𝒢_h` of ghost nodes inside `ℬ_h` having at least one axial neighbor in `Ω_h`. -/
noncomputable def ghostGridFinset (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) : Finset (GridIdx N) :=
  let _ := Classical.decPred fun p : GridIdx N ↦
    p ∈ bubbleGridFinset a h N φ ∧ hasInternalNeighbor a h N φ p
  Finset.univ.filter fun p ↦ p ∈ bubbleGridFinset a h N φ ∧ hasInternalNeighbor a h N φ p
theorem ghostGridFinset_def (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    ghostGridFinset a h N φ =
      (let _ := Classical.decPred fun p : GridIdx N ↦
        p ∈ bubbleGridFinset a h N φ ∧ hasInternalNeighbor a h N φ p
      Finset.univ.filter fun p ↦
        p ∈ bubbleGridFinset a h N φ ∧ hasInternalNeighbor a h N φ p) := by rfl
@[simp] theorem mem_ghostGridFinset_iff (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) (p : GridIdx N) :
    p ∈ ghostGridFinset a h N φ ↔
      p ∈ bubbleGridFinset a h N φ ∧ hasInternalNeighbor a h N φ p := by simp [ghostGridFinset]

/-- Coordinate characterization of ghost points matching
`{(x_i ± h, y_j), (x_i, y_j ± h)} ∩ Ω_h ≠ ∅` when `h ≠ 0`. -/
theorem mem_ghostGridFinset_coord_iff {a h : ℝ} (hh : h ≠ 0) (N : ℕ) (φ : ℝ × ℝ → ℝ)
    (p : GridIdx N) :
    p ∈ ghostGridFinset a h N φ ↔
      p ∈ bubbleGridFinset a h N φ ∧
        ∃ q ∈ internalGridFinset a h N φ,
          gridCoord a h q = ((gridCoord a h p).1 + h, (gridCoord a h p).2) ∨
            gridCoord a h q = ((gridCoord a h p).1 - h, (gridCoord a h p).2) ∨
            gridCoord a h q = ((gridCoord a h p).1, (gridCoord a h p).2 + h) ∨
            gridCoord a h q = ((gridCoord a h p).1, (gridCoord a h p).2 - h) := by
  rw [mem_ghostGridFinset_iff, hasInternalNeighbor_iff]
  exact and_congr_right fun _ ↦
    exists_congr fun q ↦ and_congr_right fun _ ↦ isAxialNeighbor_coord_iff hh p q

/-- Finite set `Ω_h ∪ 𝒢_h` of active grid nodes coupled in the `𝒩 × 𝒩` linear system. -/
noncomputable def activeGridFinset (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) : Finset (GridIdx N) :=
  internalGridFinset a h N φ ∪ ghostGridFinset a h N φ
theorem activeGridFinset_def (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    activeGridFinset a h N φ = internalGridFinset a h N φ ∪ ghostGridFinset a h N φ := by rfl
@[simp] theorem mem_activeGridFinset_iff (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) (p : GridIdx N) :
    p ∈ activeGridFinset a h N φ ↔
      p ∈ internalGridFinset a h N φ ∨ p ∈ ghostGridFinset a h N φ := by simp [activeGridFinset]

/-- Finite set `𝒮_h \ (Ω_h ∪ 𝒢_h)` of inactive grid nodes decoupled from the PDE system. -/
noncomputable def inactiveGridFinset (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) : Finset (GridIdx N) :=
  Finset.univ \ activeGridFinset a h N φ
theorem inactiveGridFinset_def (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    inactiveGridFinset a h N φ = Finset.univ \ activeGridFinset a h N φ := by rfl
@[simp] theorem mem_inactiveGridFinset_iff (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) (p : GridIdx N) :
    p ∈ inactiveGridFinset a h N φ ↔ p ∉ activeGridFinset a h N φ := by simp [inactiveGridFinset]

/-- Disjointness of internal grid nodes `Ω_h` and bubble grid nodes `ℬ_h`. -/
theorem disjoint_internalGridFinset_bubbleGridFinset (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    Disjoint (internalGridFinset a h N φ) (bubbleGridFinset a h N φ) :=
  Finset.disjoint_left.mpr fun _ hp hq ↦
    lt_asymm ((mem_internalGridFinset_iff a h N φ _).mp hp)
      ((mem_bubbleGridFinset_iff a h N φ _).mp hq)

/-- Disjointness of internal grid nodes `Ω_h` and ghost grid nodes `𝒢_h`. -/
theorem disjoint_internalGridFinset_ghostGridFinset (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    Disjoint (internalGridFinset a h N φ) (ghostGridFinset a h N φ) :=
  Finset.disjoint_left.mpr fun p hp hq ↦
    Finset.disjoint_left.mp (disjoint_internalGridFinset_bubbleGridFinset a h N φ) hp
      ((mem_ghostGridFinset_iff a h N φ p).mp hq).1

/-- Active point count formula `𝒩 = N_I + N_G`. -/
theorem card_activeGridFinset_eq (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    (activeGridFinset a h N φ).card =
      (internalGridFinset a h N φ).card + (ghostGridFinset a h N φ).card :=
  Finset.card_union_of_disjoint (disjoint_internalGridFinset_ghostGridFinset a h N φ)

/-- Total grid cardinality decomposition `|Ω_h ∪ 𝒢_h| + |𝒮_h \ (Ω_h ∪ 𝒢_h)| = (N + 1)^2`. -/
theorem card_activeGridFinset_add_inactiveGridFinset (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    (activeGridFinset a h N φ).card + (inactiveGridFinset a h N φ).card = (N + 1) ^ 2 := by
  rw [inactiveGridFinset_def, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
  simp [sq]

/-! ### Closest Circle Boundary Projection and Antipodal Sign Erratum -/

/-- Closest boundary point `B = O + R_B (G - O) / |G - O|` on the circle `Γ_ℬ(O, R_B)` to `G`. -/
noncomputable def closestCirclePoint (O : ℝ × ℝ) (R_B : ℝ) (G : ℝ × ℝ) : ℝ × ℝ :=
  (O.1 + R_B * (G.1 - O.1) / euclDist G O, O.2 + R_B * (G.2 - O.2) / euclDist G O)

theorem closestCirclePoint_def :
    closestCirclePoint = fun O R_B G ↦
      (O.1 + R_B * (G.1 - O.1) / euclDist G O, O.2 + R_B * (G.2 - O.2) / euclDist G O) := by rfl

@[simp] theorem closestCirclePoint_apply (O : ℝ × ℝ) (R_B : ℝ) (G : ℝ × ℝ) :
    closestCirclePoint O R_B G =
      (O.1 + R_B * (G.1 - O.1) / euclDist G O, O.2 + R_B * (G.2 - O.2) / euclDist G O) := by rfl

/-- Antipodal circle point formula `O + R_B (O - G) / |O - G|`, which projects `G` across the
center `O` to the opposite side of `Γ_ℬ(O, R_B)`. -/
noncomputable def paperAntipodalCirclePoint (O : ℝ × ℝ) (R_B : ℝ) (G : ℝ × ℝ) : ℝ × ℝ :=
  (O.1 + R_B * (O.1 - G.1) / euclDist O G, O.2 + R_B * (O.2 - G.2) / euclDist O G)

theorem paperAntipodalCirclePoint_def :
    paperAntipodalCirclePoint = fun O R_B G ↦
      (O.1 + R_B * (O.1 - G.1) / euclDist O G, O.2 + R_B * (O.2 - G.2) / euclDist O G) := by rfl

@[simp] theorem paperAntipodalCirclePoint_apply (O : ℝ × ℝ) (R_B : ℝ) (G : ℝ × ℝ) :
    paperAntipodalCirclePoint O R_B G =
      (O.1 + R_B * (O.1 - G.1) / euclDist O G, O.2 + R_B * (O.2 - G.2) / euclDist O G) := by rfl

/-- Membership of `closestCirclePoint O R_B G` in `bubbleInterface (circularBubbleLevelSet O R_B)`
for `0 ≤ R_B` and `G ≠ O`. -/
theorem closestCirclePoint_mem_bubbleInterface {O G : ℝ × ℝ} {R_B : ℝ}
    (hR : 0 ≤ R_B) (hGO : G ≠ O) :
    closestCirclePoint O R_B G ∈ bubbleInterface (circularBubbleLevelSet O R_B) := by
  have hr : euclDist G O ≠ 0 := ne_of_gt ((euclDist_pos_iff G O).mpr hGO)
  have hsq := euclDist_sq G O
  rw [mem_bubbleInterface_circularBubbleLevelSet_iff, closestCirclePoint_apply]
  have hid : (O.1 + R_B * (G.1 - O.1) / euclDist G O - O.1) ^ 2 +
      (O.2 + R_B * (G.2 - O.2) / euclDist G O - O.2) ^ 2 = R_B ^ 2 := by field_simp; nlinarith
  rw [hid, Real.sqrt_sq hR]

/-- Membership of `paperAntipodalCirclePoint O R_B G` in
`bubbleInterface (circularBubbleLevelSet O R_B)` for `0 ≤ R_B` and `G ≠ O`. -/
theorem paperAntipodalCirclePoint_mem_bubbleInterface {O G : ℝ × ℝ} {R_B : ℝ}
    (hR : 0 ≤ R_B) (hGO : G ≠ O) :
    paperAntipodalCirclePoint O R_B G ∈ bubbleInterface (circularBubbleLevelSet O R_B) := by
  have hr : euclDist O G ≠ 0 := ne_of_gt ((euclDist_pos_iff O G).mpr hGO.symm)
  have hsq := euclDist_sq O G
  rw [mem_bubbleInterface_circularBubbleLevelSet_iff, paperAntipodalCirclePoint_apply]
  have hid : (O.1 + R_B * (O.1 - G.1) / euclDist O G - O.1) ^ 2 +
      (O.2 + R_B * (O.2 - G.2) / euclDist O G - O.2) ^ 2 = R_B ^ 2 := by field_simp; nlinarith
  rw [hid, Real.sqrt_sq hR]

/-- Exact radial distance `euclDist G (closestCirclePoint O R_B G) = |R_B - euclDist G O|`. -/
theorem euclDist_closestCirclePoint {O G : ℝ × ℝ} (R_B : ℝ) (hGO : G ≠ O) :
    euclDist G (closestCirclePoint O R_B G) = |R_B - euclDist G O| := by
  set r := euclDist G O
  have hr : r ≠ 0 := ne_of_gt ((euclDist_pos_iff G O).mpr hGO)
  have hsq : r ^ 2 = (G.1 - O.1) ^ 2 + (G.2 - O.2) ^ 2 := euclDist_sq G O
  rw [euclDist_apply, closestCirclePoint_apply]
  have hid : (G.1 - (O.1 + R_B * (G.1 - O.1) / r)) ^ 2 +
      (G.2 - (O.2 + R_B * (G.2 - O.2) / r)) ^ 2 = (R_B - r) ^ 2 := by field_simp; nlinarith
  rw [hid, Real.sqrt_sq_eq_abs]

/-- Global distance minimality of `closestCirclePoint O R_B G` over every point
`X ∈ bubbleInterface (circularBubbleLevelSet O R_B)`. -/
theorem euclDist_closestCirclePoint_le {O G X : ℝ × ℝ} {R_B : ℝ} (hGO : G ≠ O)
    (hX : X ∈ bubbleInterface (circularBubbleLevelSet O R_B)) :
    euclDist G (closestCirclePoint O R_B G) ≤ euclDist G X := by
  have hXO : euclDist X O = R_B := by rwa [mem_bubbleInterface_circularBubbleLevelSet_iff] at hX
  rw [euclDist_closestCirclePoint R_B hGO, abs_le]
  have ht1 := euclDist_triangle X G O; have ht2 := euclDist_triangle G X O
  rw [euclDist_comm X G] at ht1
  constructor <;> linarith

/-- Counterexample to the antipodal sign in the displayed projection formula: for every ghost point
`G` strictly inside the bubble (`0 < euclDist G O` and `euclDist G O < R_B`),
`closestCirclePoint` has distance `R_B - euclDist G O` whereas `paperAntipodalCirclePoint` has
strictly larger distance `R_B + euclDist G O`. -/
theorem paperAntipodalCirclePoint_errata_counterexample {O G : ℝ × ℝ} {R_B : ℝ}
    (hGO : 0 < euclDist G O) (hGR : euclDist G O < R_B) :
    euclDist G (closestCirclePoint O R_B G) = R_B - euclDist G O ∧
      euclDist G (paperAntipodalCirclePoint O R_B G) = R_B + euclDist G O ∧
      euclDist G (closestCirclePoint O R_B G) < euclDist G (paperAntipodalCirclePoint O R_B G) := by
  have hne : G ≠ O := (euclDist_pos_iff G O).mp hGO
  have hc : euclDist G (closestCirclePoint O R_B G) = R_B - euclDist G O := by
    rw [euclDist_closestCirclePoint R_B hne, abs_of_pos (sub_pos.mpr hGR)]
  set r := euclDist G O
  have hr_ne : r ≠ 0 := ne_of_gt hGO
  have hsq : r ^ 2 = (G.1 - O.1) ^ 2 + (G.2 - O.2) ^ 2 := euclDist_sq G O
  have ha : euclDist G (paperAntipodalCirclePoint O R_B G) = R_B + r := by
    rw [euclDist_apply, paperAntipodalCirclePoint_apply, euclDist_comm O G]
    have hid : (G.1 - (O.1 + R_B * (O.1 - G.1) / r)) ^ 2 +
        (G.2 - (O.2 + R_B * (O.2 - G.2) / r)) ^ 2 = (R_B + r) ^ 2 := by field_simp; nlinarith
    rw [hid, Real.sqrt_sq (by linarith)]
  exact ⟨hc, ha, by linarith⟩

/-! ### 1D Four-Node Cubic Lagrange Basis and Rescaled-Basis Erratum -/

private theorem cubicNode_injOn :
    Set.InjOn (fun k : Fin 4 ↦ (k.1 : ℝ)) (Finset.univ : Finset (Fin 4)) :=
  fun _ _ _ _ hij ↦ Fin.ext (Nat.cast_injective hij)

/-- Evaluation of the 1D four-node cubic Lagrange basis polynomial `L_m(θ)` on `{0, 1, 2, 3}`,
defined directly via `Lagrange.basis`. -/
noncomputable def cubicLagrangeBasis (m : Fin 4) (θ : ℝ) : ℝ :=
  (Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) m).eval θ

theorem cubicLagrangeBasis_def :
    cubicLagrangeBasis = fun m θ ↦
      (Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) m).eval θ := by rfl

@[simp] theorem cubicLagrangeBasis_apply (m : Fin 4) (θ : ℝ) :
    cubicLagrangeBasis m θ =
      (Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) m).eval θ := by rfl

/-- Direct bridge identity connecting `cubicLagrangeBasis` to `Lagrange.basis`. -/
theorem cubicLagrangeBasis_eq_lagrange_eval (m : Fin 4) (θ : ℝ) :
    cubicLagrangeBasis m θ =
      (Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) m).eval θ := by rfl

/-- Partition of unity `∑_{m=0}^3 L_m(θ) = 1` for the cubic Lagrange basis. -/
theorem sum_cubicLagrangeBasis (θ : ℝ) : ∑ m : Fin 4, cubicLagrangeBasis m θ = 1 := by
  have hsum := Lagrange.sum_basis cubicNode_injOn
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
  simpa [Polynomial.eval_finsetSum, cubicLagrangeBasis_apply] using
    congrArg (Polynomial.eval θ) hsum

private theorem lagrange_basis_eq_of_eval (m : Fin 4) (P : Polynomial ℝ) (hdeg : P.degree < 4)
    (heval : ∀ k : Fin 4, P.eval (k.1 : ℝ) = if m = k then 1 else 0) :
    Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) m = P := by
  have hcard : ((Finset.univ : Finset (Fin 4)).card : WithBot ℕ) = 4 := by decide
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ cubicNode_injOn ?_ ?_ ?_
  · rw [Lagrange.degree_basis cubicNode_injOn (Finset.mem_univ m)]; decide
  · rwa [hcard]
  · intro k hk
    rw [heval k]
    by_cases hmk : m = k
    · subst hmk; simp [Lagrange.eval_basis_self cubicNode_injOn hk]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmk]
      exact Lagrange.eval_basis_of_ne (v := fun k : Fin 4 ↦ (k.1 : ℝ)) hmk hk

private theorem lagrange_basis_zero_poly :
    Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) 0 =
      Polynomial.C (-1 / 6 : ℝ) * (Polynomial.X - Polynomial.C 1) *
        (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 3) := by
  refine lagrange_basis_eq_of_eval 0 _ (by compute_degree!) fun k ↦ ?_
  fin_cases k <;> simp; norm_num

private theorem lagrange_basis_one_poly :
    Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) 1 =
      Polynomial.C (1 / 2 : ℝ) * Polynomial.X *
        (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 3) := by
  refine lagrange_basis_eq_of_eval 1 _ (by compute_degree!) fun k ↦ ?_
  fin_cases k <;> simp; norm_num

private theorem lagrange_basis_two_poly :
    Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) 2 =
      Polynomial.C (-1 / 2 : ℝ) * Polynomial.X *
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) := by
  refine lagrange_basis_eq_of_eval 2 _ (by compute_degree!) fun k ↦ ?_
  fin_cases k <;> simp; norm_num

private theorem lagrange_basis_three_poly :
    Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) 3 =
      Polynomial.C (1 / 6 : ℝ) * Polynomial.X *
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 2) := by
  refine lagrange_basis_eq_of_eval 3 _ (by compute_degree!) fun k ↦ ?_
  fin_cases k <;> simp; norm_num

/-- Closed-form polynomial expressions for `cubicLagrangeBasis m θ` on `{0, 1, 2, 3}`. -/
theorem cubicLagrangeBasis_formulas (θ : ℝ) :
    cubicLagrangeBasis 0 θ = -1 / 6 * (θ - 1) * (θ - 2) * (θ - 3) ∧
      cubicLagrangeBasis 1 θ = 1 / 2 * θ * (θ - 2) * (θ - 3) ∧
      cubicLagrangeBasis 2 θ = -1 / 2 * θ * (θ - 1) * (θ - 3) ∧
      cubicLagrangeBasis 3 θ = 1 / 6 * θ * (θ - 1) * (θ - 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cubicLagrangeBasis_apply, lagrange_basis_zero_poly]; simp
  · rw [cubicLagrangeBasis_apply, lagrange_basis_one_poly]; simp
  · rw [cubicLagrangeBasis_apply, lagrange_basis_two_poly]; simp
  · rw [cubicLagrangeBasis_apply, lagrange_basis_three_poly]; simp

/-- First derivative weights `L_m'(θ) / h` of the four-node cubic Lagrange basis. -/
noncomputable def cubicLagrangeDeriv1 (h θ : ℝ) (m : Fin 4) : ℝ :=
  (Polynomial.derivative (Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) m)).eval θ / h
theorem cubicLagrangeDeriv1_def :
    cubicLagrangeDeriv1 = fun h θ m ↦
      (Polynomial.derivative
        (Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) m)).eval θ / h := by rfl
@[simp] theorem cubicLagrangeDeriv1_apply (h θ : ℝ) (m : Fin 4) :
    cubicLagrangeDeriv1 h θ m =
      (Polynomial.derivative
        (Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) m)).eval θ / h := by rfl

/-- Closed-form expressions for `cubicLagrangeDeriv1 h θ m`. -/
theorem cubicLagrangeDeriv1_formulas (h θ : ℝ) :
    cubicLagrangeDeriv1 h θ 0 = (-(3 * θ ^ 2 - 12 * θ + 11) / 6) / h ∧
      cubicLagrangeDeriv1 h θ 1 = ((3 * θ ^ 2 - 10 * θ + 6) / 2) / h ∧
      cubicLagrangeDeriv1 h θ 2 = (-(3 * θ ^ 2 - 8 * θ + 3) / 2) / h ∧
      cubicLagrangeDeriv1 h θ 3 = ((3 * θ ^ 2 - 6 * θ + 2) / 6) / h := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cubicLagrangeDeriv1_apply, lagrange_basis_zero_poly]; simp; ring
  · rw [cubicLagrangeDeriv1_apply, lagrange_basis_one_poly]; simp; ring
  · rw [cubicLagrangeDeriv1_apply, lagrange_basis_two_poly]; simp; ring
  · rw [cubicLagrangeDeriv1_apply, lagrange_basis_three_poly]; simp; ring

/-- Second derivative weights `L_m''(θ) / h^2` of the four-node cubic Lagrange basis. -/
noncomputable def cubicLagrangeDeriv2 (h θ : ℝ) (m : Fin 4) : ℝ :=
  (Polynomial.derivative^[2]
    (Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) m)).eval θ / h ^ 2
theorem cubicLagrangeDeriv2_def :
    cubicLagrangeDeriv2 = fun h θ m ↦
      (Polynomial.derivative^[2]
        (Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) m)).eval θ / h ^ 2 := by rfl
@[simp] theorem cubicLagrangeDeriv2_apply (h θ : ℝ) (m : Fin 4) :
    cubicLagrangeDeriv2 h θ m =
      (Polynomial.derivative^[2]
        (Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) m)).eval θ / h ^ 2 := by rfl

/-- Closed-form expressions `(-2 * (θ / 2 - 1)) / h^2`, `(3 * θ - 5) / h^2`,
`(-2 * (3 * θ / 2 - 2)) / h^2`, and `(θ - 1) / h^2` for `cubicLagrangeDeriv2 h θ`. -/
theorem cubicLagrangeDeriv2_formulas (h θ : ℝ) :
    cubicLagrangeDeriv2 h θ 0 = (-2 * (θ / 2 - 1)) / h ^ 2 ∧
      cubicLagrangeDeriv2 h θ 1 = (3 * θ - 5) / h ^ 2 ∧
      cubicLagrangeDeriv2 h θ 2 = (-2 * (3 * θ / 2 - 2)) / h ^ 2 ∧
      cubicLagrangeDeriv2 h θ 3 = (θ - 1) / h ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cubicLagrangeDeriv2_apply, lagrange_basis_zero_poly]; simp [Function.iterate_succ]; ring
  · rw [cubicLagrangeDeriv2_apply, lagrange_basis_one_poly]; simp [Function.iterate_succ]; ring
  · rw [cubicLagrangeDeriv2_apply, lagrange_basis_two_poly]; simp [Function.iterate_succ]; ring
  · rw [cubicLagrangeDeriv2_apply, lagrange_basis_three_poly]; simp [Function.iterate_succ]; ring

/-- Rescaled four-component 1D cubic weight tuple with factors `(3 / 2) * θ - 1` and
`(1 / 2) * θ - 1`. -/
noncomputable def paperCubicBasisWeights (θ : ℝ) : Fin 4 → ℝ
  | 0 => (1 / 2) * (1 - (1 / 2) * θ) * ((3 / 2) * θ - 1) * ((3 / 2) * θ - 2)
  | 1 => (9 / 4) * θ * ((3 / 2) * θ - 2) * ((3 / 2) * θ - 1)
  | 2 => (9 / 4) * θ * (1 - (3 / 2) * θ) * ((1 / 2) * θ - 1)
  | 3 => (1 / 4) * θ * ((3 / 2) * θ - 1) * ((3 / 2) * θ - 2)
theorem paperCubicBasisWeights_def :
    paperCubicBasisWeights = fun (θ : ℝ) (m : Fin 4) ↦ match m with
      | 0 => (1 / 2) * (1 - (1 / 2) * θ) * ((3 / 2) * θ - 1) * ((3 / 2) * θ - 2)
      | 1 => (9 / 4) * θ * ((3 / 2) * θ - 2) * ((3 / 2) * θ - 1)
      | 2 => (9 / 4) * θ * (1 - (3 / 2) * θ) * ((1 / 2) * θ - 1)
      | 3 => (1 / 4) * θ * ((3 / 2) * θ - 1) * ((3 / 2) * θ - 2) := by rfl
@[simp] theorem paperCubicBasisWeights_zero (θ : ℝ) :
    paperCubicBasisWeights θ 0 =
      (1 / 2) * (1 - (1 / 2) * θ) * ((3 / 2) * θ - 1) * ((3 / 2) * θ - 2) := by rfl
@[simp] theorem paperCubicBasisWeights_one (θ : ℝ) :
    paperCubicBasisWeights θ 1 = (9 / 4) * θ * ((3 / 2) * θ - 2) * ((3 / 2) * θ - 1) := by rfl
@[simp] theorem paperCubicBasisWeights_two (θ : ℝ) :
    paperCubicBasisWeights θ 2 = (9 / 4) * θ * (1 - (3 / 2) * θ) * ((1 / 2) * θ - 1) := by rfl
@[simp] theorem paperCubicBasisWeights_three (θ : ℝ) :
    paperCubicBasisWeights θ 3 = (1 / 4) * θ * ((3 / 2) * θ - 1) * ((3 / 2) * θ - 2) := by rfl

/-- Counterexample to the displayed weight formula `paperCubicBasisWeights`: at
`θ = 2 / 3 ∈ [0, 1)`, every entry vanishes simultaneously and the weights sum to `0 ≠ 1`,
violating constant reproduction. -/
theorem paperRescaledCubicBasis_errata_counterexample :
    (2 / 3 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
      (∀ m : Fin 4, paperCubicBasisWeights (2 / 3) m = 0) ∧
      (∑ m : Fin 4, paperCubicBasisWeights (2 / 3) m) = 0 ∧
      (∑ m : Fin 4, paperCubicBasisWeights (2 / 3) m) ≠ 1 := by
  have hmem : (2 / 3 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by simp [Set.mem_Ico]; norm_num
  have hzero : ∀ m : Fin 4, paperCubicBasisWeights (2 / 3) m = 0 := fun m ↦ by fin_cases m <;> simp
  have hsum : (∑ m : Fin 4, paperCubicBasisWeights (2 / 3) m) = 0 := by simp [hzero]
  exact ⟨hmem, hzero, hsum, by rw [hsum]; norm_num⟩

/-- Displayed rescaled four-component 1D cubic first-derivative weight tuple `l'(ϑ_α)`
(`paper_final.tex:535`). -/
noncomputable def paperCubicDeriv1Weights (h θ : ℝ) : Fin 4 → ℝ
  | 0 => (-(1 / 6 : ℝ) * ((27 / 4) * θ ^ 2 - 18 * θ + 11)) / h
  | 1 => ((3 / 2 : ℝ) * ((9 / 4) * θ ^ 2 - 5 * θ + 2)) / h
  | 2 => (-(3 / 2 : ℝ) * ((9 / 4) * θ ^ 2 - 4 * θ + 1)) / h
  | 3 => ((1 / 6 : ℝ) * ((27 / 4) * θ ^ 2 - 9 * θ + 2)) / h
theorem paperCubicDeriv1Weights_def :
    paperCubicDeriv1Weights = fun (h θ : ℝ) (m : Fin 4) ↦ match m with
      | 0 => (-(1 / 6 : ℝ) * ((27 / 4) * θ ^ 2 - 18 * θ + 11)) / h
      | 1 => ((3 / 2 : ℝ) * ((9 / 4) * θ ^ 2 - 5 * θ + 2)) / h
      | 2 => (-(3 / 2 : ℝ) * ((9 / 4) * θ ^ 2 - 4 * θ + 1)) / h
      | 3 => ((1 / 6 : ℝ) * ((27 / 4) * θ ^ 2 - 9 * θ + 2)) / h := by rfl
@[simp] theorem paperCubicDeriv1Weights_zero (h θ : ℝ) :
    paperCubicDeriv1Weights h θ 0 =
      (-(1 / 6 : ℝ) * ((27 / 4) * θ ^ 2 - 18 * θ + 11)) / h := by rfl
@[simp] theorem paperCubicDeriv1Weights_one (h θ : ℝ) :
    paperCubicDeriv1Weights h θ 1 =
      ((3 / 2 : ℝ) * ((9 / 4) * θ ^ 2 - 5 * θ + 2)) / h := by rfl
@[simp] theorem paperCubicDeriv1Weights_two (h θ : ℝ) :
    paperCubicDeriv1Weights h θ 2 =
      (-(3 / 2 : ℝ) * ((9 / 4) * θ ^ 2 - 4 * θ + 1)) / h := by rfl
@[simp] theorem paperCubicDeriv1Weights_three (h θ : ℝ) :
    paperCubicDeriv1Weights h θ 3 =
      ((1 / 6 : ℝ) * ((27 / 4) * θ ^ 2 - 9 * θ + 2)) / h := by rfl

/-- Counterexample to the displayed first-derivative weight formula `paperCubicDeriv1Weights`:
because `paperCubicDeriv1Weights h θ = cubicLagrangeDeriv1 h ((3 / 2) * θ)`, it preserves
derivatives of degree `≤ 1` polynomials but fails for quadratic polynomials: on `P(x) = x^2`
(`natDegree ≤ 3`) at `θ = 1 / 3 ∈ [0, 1)` with `h = 1`, the weighted sum evaluates to `1`
instead of `P'(1 / 3) = 2 / 3`. -/
theorem paperRescaledCubicDeriv1_errata_counterexample :
    (1 / 3 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
      (Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 3 ∧
      (∑ m : Fin 4, paperCubicDeriv1Weights 1 (1 / 3) m *
        (Polynomial.X ^ 2 : Polynomial ℝ).eval (m.1 : ℝ)) = 1 ∧
      ((Polynomial.X ^ 2 : Polynomial ℝ).derivative).eval (1 / 3) = 2 / 3 ∧
      (∑ m : Fin 4, paperCubicDeriv1Weights 1 (1 / 3) m *
        (Polynomial.X ^ 2 : Polynomial ℝ).eval (m.1 : ℝ)) ≠
        ((Polynomial.X ^ 2 : Polynomial ℝ).derivative).eval (1 / 3) := by
  have hmem : (1 / 3 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by simp [Set.mem_Ico]; norm_num
  have hdeg : (Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 3 := by
    rw [Polynomial.natDegree_X_pow]; norm_num
  have hsum : (∑ m : Fin 4, paperCubicDeriv1Weights 1 (1 / 3) m *
      (Polynomial.X ^ 2 : Polynomial ℝ).eval (m.1 : ℝ)) = 1 := by
    rw [Fin.sum_univ_four]; simp; norm_num
  have hderiv : ((Polynomial.X ^ 2 : Polynomial ℝ).derivative).eval (1 / 3) = 2 / 3 := by
    simp; ring
  refine ⟨hmem, hdeg, hsum, hderiv, ?_⟩
  rw [hsum, hderiv]; norm_num

private theorem poly_eq_cubic_of_natDegree_le_three {P : Polynomial ℝ} (hP : P.natDegree ≤ 3) :
    P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X +
      Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (P.coeff 3) * Polynomial.X ^ 3 := by
  ext n
  rcases n with _ | _ | _ | _ | n
  · simp
  · simp
  · simp
  · simp
  · have hlt : P.natDegree < n + 4 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

private theorem poly_eval_cubic {P : Polynomial ℝ} (hP : P.natDegree ≤ 3) (x : ℝ) :
    P.eval x = P.coeff 0 + P.coeff 1 * x + P.coeff 2 * x ^ 2 + P.coeff 3 * x ^ 3 := by
  conv_lhs => rw [poly_eq_cubic_of_natDegree_le_three hP]
  simp

private theorem poly_deriv1_eval_cubic {P : Polynomial ℝ} (hP : P.natDegree ≤ 3) (x : ℝ) :
    P.derivative.eval x = P.coeff 1 + 2 * P.coeff 2 * x + 3 * P.coeff 3 * x ^ 2 := by
  conv_lhs => rw [poly_eq_cubic_of_natDegree_le_three hP]
  simp; ring

private theorem poly_deriv2_eval_cubic {P : Polynomial ℝ} (hP : P.natDegree ≤ 3) (x : ℝ) :
    (Polynomial.derivative^[2] P).eval x = 2 * P.coeff 2 + 6 * P.coeff 3 * x := by
  conv_lhs => rw [poly_eq_cubic_of_natDegree_le_three hP]
  simp [Function.iterate_succ]; ring

/-- Exact 1D cubic polynomial reproduction for `cubicLagrangeBasis` along any step `δ`. -/
theorem cubicLagrangeBasis_exact_poly {P : Polynomial ℝ} (hP : P.natDegree ≤ 3) (x₀ δ θ : ℝ) :
    (∑ m : Fin 4, cubicLagrangeBasis m θ * P.eval (x₀ + (m.1 : ℝ) * δ)) = P.eval (x₀ + θ * δ) := by
  simp_rw [poly_eval_cubic hP]; rw [Fin.sum_univ_four]
  rcases cubicLagrangeBasis_formulas θ with ⟨h0, h1, h2, h3⟩
  rw [h0, h1, h2, h3]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.reduceMod,
    Nat.mod_succ, CharP.cast_eq_zero, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Exact 1D cubic polynomial first-derivative reproduction for `cubicLagrangeDeriv1` with unit
upwind sign `s^2 = 1` and `h ≠ 0`. -/
theorem cubicLagrangeDeriv1_exact_poly {P : Polynomial ℝ} (hP : P.natDegree ≤ 3)
    {s h : ℝ} (hs : s ^ 2 = 1) (hh : h ≠ 0) (x₀ θ : ℝ) :
    s * (∑ m : Fin 4, cubicLagrangeDeriv1 h θ m * P.eval (x₀ + s * (m.1 : ℝ) * h)) =
      P.derivative.eval (x₀ + s * θ * h) := by
  simp_rw [poly_eval_cubic hP, poly_deriv1_eval_cubic hP]; rw [Fin.sum_univ_four]
  rcases cubicLagrangeDeriv1_formulas h θ with ⟨h0, h1, h2, h3⟩
  rw [h0, h1, h2, h3]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.reduceMod,
    Nat.mod_succ, CharP.cast_eq_zero, Nat.cast_one, Nat.cast_ofNat]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> { field_simp; ring }

/-- Exact 1D cubic polynomial second-derivative reproduction for `cubicLagrangeDeriv2` with unit
upwind sign `s^2 = 1` and `h ≠ 0`. -/
theorem cubicLagrangeDeriv2_exact_poly {P : Polynomial ℝ} (hP : P.natDegree ≤ 3)
    {s h : ℝ} (hs : s ^ 2 = 1) (hh : h ≠ 0) (x₀ θ : ℝ) :
    (∑ m : Fin 4, cubicLagrangeDeriv2 h θ m * P.eval (x₀ + s * (m.1 : ℝ) * h)) =
      (Polynomial.derivative^[2] P).eval (x₀ + s * θ * h) := by
  simp_rw [poly_eval_cubic hP, poly_deriv2_eval_cubic hP]; rw [Fin.sum_univ_four]
  rcases cubicLagrangeDeriv2_formulas h θ with ⟨h0, h1, h2, h3⟩
  rw [h0, h1, h2, h3]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.reduceMod,
    Nat.mod_succ, CharP.cast_eq_zero, Nat.cast_one, Nat.cast_ofNat]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> { field_simp; ring }

/-! ### 2D Sixteen-Point Tensor-Product Upwind Interpolation and Ghost Robin Stencil -/

/-- Unit upwind lattice direction `upwindSign d ∈ {-1, 1}` matching `sign(x_B - x_G)` on nonzero
displacements and `+1` at `d = 0` so the 16-point stencil remains non-degenerate on axes. -/
noncomputable def upwindSign (d : ℝ) : ℤ := if 0 ≤ d then 1 else -1

theorem upwindSign_def : upwindSign = fun (d : ℝ) ↦ if 0 ≤ d then 1 else -1 := by rfl

@[simp] theorem upwindSign_apply (d : ℝ) : upwindSign d = if 0 ≤ d then 1 else -1 := by rfl

theorem upwindSign_sq (d : ℝ) : ((upwindSign d : ℤ) : ℝ) ^ 2 = 1 := by
  rw [upwindSign_apply]; split_ifs <;> norm_num

theorem upwindSign_mul_self (d : ℝ) : ((upwindSign d : ℤ) : ℝ) * d = |d| := by
  rw [upwindSign_apply]
  split_ifs with hd
  · simp [abs_of_nonneg hd]
  · push Not at hd; simp [abs_of_neg hd]

/-- Dimensionless upwind offset `ϑ = s (x_B - x_G) / h` between a ghost node and boundary point. -/
noncomputable def upwindOffset (h gCoord bCoord : ℝ) : ℝ :=
  ((upwindSign (bCoord - gCoord) : ℤ) : ℝ) * (bCoord - gCoord) / h

theorem upwindOffset_def :
    upwindOffset = fun h gCoord bCoord ↦
      ((upwindSign (bCoord - gCoord) : ℤ) : ℝ) * (bCoord - gCoord) / h := by rfl

@[simp] theorem upwindOffset_apply (h gCoord bCoord : ℝ) :
    upwindOffset h gCoord bCoord =
      ((upwindSign (bCoord - gCoord) : ℤ) : ℝ) * (bCoord - gCoord) / h := by rfl

/-- Exact coordinate reconstruction `x_G + s_x ϑ_x h = x_B` whenever `h ≠ 0`. -/
theorem upwindOffset_reconstruct {h : ℝ} (hh : h ≠ 0) (gCoord bCoord : ℝ) :
    gCoord + ((upwindSign (bCoord - gCoord) : ℤ) : ℝ) * upwindOffset h gCoord bCoord * h =
      bCoord := by
  rw [upwindOffset_apply]
  have hmul : ((upwindSign (bCoord - gCoord) : ℤ) : ℝ) *
      (((upwindSign (bCoord - gCoord) : ℤ) : ℝ) * (bCoord - gCoord) / h) * h =
      ((upwindSign (bCoord - gCoord) : ℤ) : ℝ) ^ 2 * (bCoord - gCoord) := by field_simp
  rw [hmul, upwindSign_sq]; ring

/-- Range bound `0 ≤ ϑ < 1` whenever `0 < h` and `|x_B - x_G| < h`. -/
theorem upwindOffset_mem_Ico {h gCoord bCoord : ℝ} (hh : 0 < h) (hd : |bCoord - gCoord| < h) :
    upwindOffset h gCoord bCoord ∈ Set.Ico (0 : ℝ) 1 := by
  rw [upwindOffset_apply, upwindSign_mul_self, Set.mem_Ico]
  exact ⟨div_nonneg (abs_nonneg _) hh.le, (div_lt_one hh).mpr hd⟩

/-- Sixteen-point tensor-product value interpolant `\widehat{c}(B)` at `(p.1, p.2) ∈ ℤ × ℤ`. -/
noncomputable def interp16Val (sx sy : ℤ) (θx θy : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  ∑ mx : Fin 4, ∑ my : Fin 4,
    cubicLagrangeBasis mx θx * cubicLagrangeBasis my θy *
      c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ))
theorem interp16Val_def :
    interp16Val = fun (sx sy : ℤ) θx θy c p ↦ ∑ mx : Fin 4, ∑ my : Fin 4,
      cubicLagrangeBasis mx θx * cubicLagrangeBasis my θy *
        c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ)) := by rfl
@[simp] theorem interp16Val_apply (sx sy : ℤ) (θx θy : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    interp16Val sx sy θx θy c p = ∑ mx : Fin 4, ∑ my : Fin 4,
      cubicLagrangeBasis mx θx * cubicLagrangeBasis my θy *
        c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ)) := by rfl

/-- Sixteen-point tensor-product horizontal first-derivative interpolant `∂_x \widehat{c}(B)`. -/
noncomputable def interp16DerivX (sx sy : ℤ) (h θx θy : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  (sx : ℝ) * ∑ mx : Fin 4, ∑ my : Fin 4,
    cubicLagrangeDeriv1 h θx mx * cubicLagrangeBasis my θy *
      c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ))
theorem interp16DerivX_def :
    interp16DerivX = fun (sx sy : ℤ) h θx θy c p ↦ (sx : ℝ) * ∑ mx : Fin 4, ∑ my : Fin 4,
      cubicLagrangeDeriv1 h θx mx * cubicLagrangeBasis my θy *
        c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ)) := by rfl
@[simp] theorem interp16DerivX_apply (sx sy : ℤ) (h θx θy : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    interp16DerivX sx sy h θx θy c p = (sx : ℝ) * ∑ mx : Fin 4, ∑ my : Fin 4,
      cubicLagrangeDeriv1 h θx mx * cubicLagrangeBasis my θy *
        c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ)) := by rfl

/-- Sixteen-point tensor-product vertical first-derivative interpolant `∂_y \widehat{c}(B)`. -/
noncomputable def interp16DerivY (sx sy : ℤ) (h θx θy : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  (sy : ℝ) * ∑ mx : Fin 4, ∑ my : Fin 4,
    cubicLagrangeBasis mx θx * cubicLagrangeDeriv1 h θy my *
      c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ))
theorem interp16DerivY_def :
    interp16DerivY = fun (sx sy : ℤ) h θx θy c p ↦ (sy : ℝ) * ∑ mx : Fin 4, ∑ my : Fin 4,
      cubicLagrangeBasis mx θx * cubicLagrangeDeriv1 h θy my *
        c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ)) := by rfl
@[simp] theorem interp16DerivY_apply (sx sy : ℤ) (h θx θy : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    interp16DerivY sx sy h θx θy c p = (sy : ℝ) * ∑ mx : Fin 4, ∑ my : Fin 4,
      cubicLagrangeBasis mx θx * cubicLagrangeDeriv1 h θy my *
        c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ)) := by rfl

/-- Sixteen-point tensor-product second horizontal derivative interpolant
`∂_{xx} \widehat{c}(B)`. -/
noncomputable def interp16DerivXX (sx sy : ℤ) (h θx θy : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  ∑ mx : Fin 4, ∑ my : Fin 4,
    cubicLagrangeDeriv2 h θx mx * cubicLagrangeBasis my θy *
      c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ))
theorem interp16DerivXX_def :
    interp16DerivXX = fun (sx sy : ℤ) h θx θy c p ↦ ∑ mx : Fin 4, ∑ my : Fin 4,
      cubicLagrangeDeriv2 h θx mx * cubicLagrangeBasis my θy *
        c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ)) := by rfl
@[simp] theorem interp16DerivXX_apply (sx sy : ℤ) (h θx θy : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    interp16DerivXX sx sy h θx θy c p = ∑ mx : Fin 4, ∑ my : Fin 4,
      cubicLagrangeDeriv2 h θx mx * cubicLagrangeBasis my θy *
        c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ)) := by rfl

/-- Sixteen-point tensor-product second vertical derivative interpolant `∂_{yy} \widehat{c}(B)`. -/
noncomputable def interp16DerivYY (sx sy : ℤ) (h θx θy : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  ∑ mx : Fin 4, ∑ my : Fin 4,
    cubicLagrangeBasis mx θx * cubicLagrangeDeriv2 h θy my *
      c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ))
theorem interp16DerivYY_def :
    interp16DerivYY = fun (sx sy : ℤ) h θx θy c p ↦ ∑ mx : Fin 4, ∑ my : Fin 4,
      cubicLagrangeBasis mx θx * cubicLagrangeDeriv2 h θy my *
        c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ)) := by rfl
@[simp] theorem interp16DerivYY_apply (sx sy : ℤ) (h θx θy : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    interp16DerivYY sx sy h θx θy c p = ∑ mx : Fin 4, ∑ my : Fin 4,
      cubicLagrangeBasis mx θx * cubicLagrangeDeriv2 h θy my *
        c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ)) := by rfl

/-- Sixteen-point tensor-product mixed derivative interpolant `∂_{xy} \widehat{c}(B)`. -/
noncomputable def interp16DerivXY (sx sy : ℤ) (h θx θy : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  (sx : ℝ) * (sy : ℝ) * ∑ mx : Fin 4, ∑ my : Fin 4,
    cubicLagrangeDeriv1 h θx mx * cubicLagrangeDeriv1 h θy my *
      c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ))
theorem interp16DerivXY_def :
    interp16DerivXY = fun (sx sy : ℤ) h θx θy c p ↦
      (sx : ℝ) * (sy : ℝ) * ∑ mx : Fin 4, ∑ my : Fin 4,
        cubicLagrangeDeriv1 h θx mx * cubicLagrangeDeriv1 h θy my *
          c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ)) := by rfl
@[simp] theorem interp16DerivXY_apply (sx sy : ℤ) (h θx θy : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    interp16DerivXY sx sy h θx θy c p = (sx : ℝ) * (sy : ℝ) * ∑ mx : Fin 4, ∑ my : Fin 4,
      cubicLagrangeDeriv1 h θx mx * cubicLagrangeDeriv1 h θy my *
        c (p.1 + sx * (mx.1 : ℤ), p.2 + sy * (my.1 : ℤ)) := by rfl

private theorem sum4_tensor_mul (wx wy gx gy : Fin 4 → ℝ) :
    (∑ mx : Fin 4, ∑ my : Fin 4, wx mx * wy my * (gx mx * gy my)) =
      (∑ mx : Fin 4, wx mx * gx mx) * (∑ my : Fin 4, wy my * gy my) := by
  rw [Fintype.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem lattice_shift_coord (a h : ℝ) (i s : ℤ) (m : Fin 4) :
    a + ((i + s * (m.1 : ℤ) : ℤ) : ℝ) * h = (a + (i : ℝ) * h) + (m.1 : ℝ) * ((s : ℝ) * h) := by
  push_cast; ring

private theorem lattice_shift_coord_sign (a h : ℝ) (i s : ℤ) (m : Fin 4) :
    a + ((i + s * (m.1 : ℤ) : ℤ) : ℝ) * h = (a + (i : ℝ) * h) + (s : ℝ) * (m.1 : ℝ) * h := by
  push_cast; ring

/-- Exactness of `interp16Val` on every separable bicubic polynomial `P_x(x) P_y(y)`. -/
theorem interp16Val_bicubic_exact {Px Py : Polynomial ℝ}
    (hPx : Px.natDegree ≤ 3) (hPy : Py.natDegree ≤ 3) (sx sy : ℤ) (a h θx θy : ℝ) (p : ℤ × ℤ) :
    interp16Val sx sy θx θy (fun q ↦ Px.eval (a + q.1 * h) * Py.eval (a + q.2 * h)) p =
      Px.eval (a + p.1 * h + sx * θx * h) * Py.eval (a + p.2 * h + sy * θy * h) := by
  rw [interp16Val_apply]; dsimp only
  rw [sum4_tensor_mul]
  simp_rw [lattice_shift_coord a h p.1 sx, lattice_shift_coord a h p.2 sy]
  rw [cubicLagrangeBasis_exact_poly hPx, cubicLagrangeBasis_exact_poly hPy]; ring_nf

/-- Exactness of `interp16Val` on arbitrary finite linear combinations of bicubic polynomials. -/
theorem interp16Val_sum_bicubic_exact {ι : Type*} (I : Finset ι) {Px Py : ι → Polynomial ℝ}
    (hPx : ∀ k ∈ I, (Px k).natDegree ≤ 3) (hPy : ∀ k ∈ I, (Py k).natDegree ≤ 3)
    (sx sy : ℤ) (a h θx θy : ℝ) (p : ℤ × ℤ) :
    interp16Val sx sy θx θy
        (fun q ↦ ∑ k ∈ I, (Px k).eval (a + q.1 * h) * (Py k).eval (a + q.2 * h)) p =
      ∑ k ∈ I, (Px k).eval (a + p.1 * h + sx * θx * h) *
        (Py k).eval (a + p.2 * h + sy * θy * h) := by
  have hlin : interp16Val sx sy θx θy
        (fun q ↦ ∑ k ∈ I, (Px k).eval (a + q.1 * h) * (Py k).eval (a + q.2 * h)) p =
      ∑ k ∈ I, interp16Val sx sy θx θy
        (fun q ↦ (Px k).eval (a + q.1 * h) * (Py k).eval (a + q.2 * h)) p := by
    simp only [interp16Val_apply, Finset.mul_sum]
    trans (∑ mx : Fin 4, ∑ k ∈ I, ∑ my : Fin 4,
      cubicLagrangeBasis mx θx * cubicLagrangeBasis my θy *
        ((Px k).eval (a + ((p.1 + sx * (mx.1 : ℤ) : ℤ) : ℝ) * h) *
          (Py k).eval (a + ((p.2 + sy * (my.1 : ℤ) : ℤ) : ℝ) * h)))
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  rw [hlin]
  exact Finset.sum_congr rfl fun k hk ↦
    interp16Val_bicubic_exact (hPx k hk) (hPy k hk) sx sy a h θx θy p

/-- Exactness of `interp16DerivX` on every separable bicubic polynomial `P_x(x) P_y(y)`. -/
theorem interp16DerivX_bicubic_exact {Px Py : Polynomial ℝ}
    (hPx : Px.natDegree ≤ 3) (hPy : Py.natDegree ≤ 3)
    {sx : ℤ} (sy : ℤ) (hsx : (sx : ℝ) ^ 2 = 1) {h : ℝ} (hh : h ≠ 0) (a θx θy : ℝ) (p : ℤ × ℤ) :
    interp16DerivX sx sy h θx θy (fun q ↦ Px.eval (a + q.1 * h) * Py.eval (a + q.2 * h)) p =
      Px.derivative.eval (a + p.1 * h + sx * θx * h) * Py.eval (a + p.2 * h + sy * θy * h) := by
  rw [interp16DerivX_apply]; dsimp only
  rw [sum4_tensor_mul, ← mul_assoc]
  simp_rw [lattice_shift_coord_sign a h p.1 sx, lattice_shift_coord a h p.2 sy]
  rw [cubicLagrangeDeriv1_exact_poly hPx hsx hh, cubicLagrangeBasis_exact_poly hPy]; ring_nf

/-- Exactness of `interp16DerivY` on every separable bicubic polynomial `P_x(x) P_y(y)`. -/
theorem interp16DerivY_bicubic_exact {Px Py : Polynomial ℝ}
    (hPx : Px.natDegree ≤ 3) (hPy : Py.natDegree ≤ 3)
    (sx : ℤ) {sy : ℤ} (hsy : (sy : ℝ) ^ 2 = 1) {h : ℝ} (hh : h ≠ 0) (a θx θy : ℝ) (p : ℤ × ℤ) :
    interp16DerivY sx sy h θx θy (fun q ↦ Px.eval (a + q.1 * h) * Py.eval (a + q.2 * h)) p =
      Px.eval (a + p.1 * h + sx * θx * h) * Py.derivative.eval (a + p.2 * h + sy * θy * h) := by
  rw [interp16DerivY_apply]; dsimp only
  rw [sum4_tensor_mul]
  have hcomm : ∀ A B : ℝ, (sy : ℝ) * (A * B) = A * ((sy : ℝ) * B) := fun A B ↦ by ring
  rw [hcomm]
  simp_rw [lattice_shift_coord a h p.1 sx, lattice_shift_coord_sign a h p.2 sy]
  rw [cubicLagrangeBasis_exact_poly hPx, cubicLagrangeDeriv1_exact_poly hPy hsy hh]; ring_nf

/-- Exactness of `interp16DerivXX` on every separable bicubic polynomial `P_x(x) P_y(y)`. -/
theorem interp16DerivXX_bicubic_exact {Px Py : Polynomial ℝ}
    (hPx : Px.natDegree ≤ 3) (hPy : Py.natDegree ≤ 3)
    {sx : ℤ} (sy : ℤ) (hsx : (sx : ℝ) ^ 2 = 1) {h : ℝ} (hh : h ≠ 0) (a θx θy : ℝ) (p : ℤ × ℤ) :
    interp16DerivXX sx sy h θx θy (fun q ↦ Px.eval (a + q.1 * h) * Py.eval (a + q.2 * h)) p =
      (Polynomial.derivative^[2] Px).eval (a + p.1 * h + sx * θx * h) *
        Py.eval (a + p.2 * h + sy * θy * h) := by
  rw [interp16DerivXX_apply]; dsimp only
  rw [sum4_tensor_mul]
  simp_rw [lattice_shift_coord_sign a h p.1 sx, lattice_shift_coord a h p.2 sy]
  rw [cubicLagrangeDeriv2_exact_poly hPx hsx hh, cubicLagrangeBasis_exact_poly hPy]; ring_nf

/-- Exactness of `interp16DerivYY` on every separable bicubic polynomial `P_x(x) P_y(y)`. -/
theorem interp16DerivYY_bicubic_exact {Px Py : Polynomial ℝ}
    (hPx : Px.natDegree ≤ 3) (hPy : Py.natDegree ≤ 3)
    (sx : ℤ) {sy : ℤ} (hsy : (sy : ℝ) ^ 2 = 1) {h : ℝ} (hh : h ≠ 0) (a θx θy : ℝ) (p : ℤ × ℤ) :
    interp16DerivYY sx sy h θx θy (fun q ↦ Px.eval (a + q.1 * h) * Py.eval (a + q.2 * h)) p =
      Px.eval (a + p.1 * h + sx * θx * h) *
        (Polynomial.derivative^[2] Py).eval (a + p.2 * h + sy * θy * h) := by
  rw [interp16DerivYY_apply]; dsimp only
  rw [sum4_tensor_mul]
  simp_rw [lattice_shift_coord a h p.1 sx, lattice_shift_coord_sign a h p.2 sy]
  rw [cubicLagrangeBasis_exact_poly hPx, cubicLagrangeDeriv2_exact_poly hPy hsy hh]; ring_nf

/-- Exactness of `interp16DerivXY` on every separable bicubic polynomial `P_x(x) P_y(y)`. -/
theorem interp16DerivXY_bicubic_exact {Px Py : Polynomial ℝ}
    (hPx : Px.natDegree ≤ 3) (hPy : Py.natDegree ≤ 3)
    {sx sy : ℤ} (hsx : (sx : ℝ) ^ 2 = 1) (hsy : (sy : ℝ) ^ 2 = 1) {h : ℝ} (hh : h ≠ 0)
    (a θx θy : ℝ) (p : ℤ × ℤ) :
    interp16DerivXY sx sy h θx θy (fun q ↦ Px.eval (a + q.1 * h) * Py.eval (a + q.2 * h)) p =
      Px.derivative.eval (a + p.1 * h + sx * θx * h) *
        Py.derivative.eval (a + p.2 * h + sy * θy * h) := by
  rw [interp16DerivXY_apply]; dsimp only
  rw [sum4_tensor_mul]
  have hcomm : ∀ A B : ℝ, (sx : ℝ) * (sy : ℝ) * (A * B) = ((sx : ℝ) * A) * ((sy : ℝ) * B) :=
    fun A B ↦ by ring
  rw [hcomm]
  simp_rw [lattice_shift_coord_sign a h p.1 sx, lattice_shift_coord_sign a h p.2 sy]
  rw [cubicLagrangeDeriv1_exact_poly hPx hsx hh, cubicLagrangeDeriv1_exact_poly hPy hsy hh]

/-- Ghost-point Laplace-Beltrami / normal-flux boundary operator
`D ∂_τ^2 \widehat{c}|_B - (D / ℳ) ∂_n \widehat{c}|_B`. -/
noncomputable def ghostRobinExpr (D M : ℝ) (n : ℝ × ℝ) (dx dy dxx dxy dyy : ℝ) : ℝ :=
  D * secondTangentDerivComb n dxx dxy dyy - (D / M) * directionalDerivComb n dx dy

theorem ghostRobinExpr_def :
    ghostRobinExpr = fun D M n dx dy dxx dxy dyy ↦
      D * secondTangentDerivComb n dxx dxy dyy - (D / M) * directionalDerivComb n dx dy := by rfl

@[simp] theorem ghostRobinExpr_apply (D M : ℝ) (n : ℝ × ℝ) (dx dy dxx dxy dyy : ℝ) :
    ghostRobinExpr D M n dx dy dxx dxy dyy =
      D * secondTangentDerivComb n dxx dxy dyy - (D / M) * directionalDerivComb n dx dy := by rfl

/-- Exactness of the 16-point interpolated `ghostRobinExpr` on every separable bicubic polynomial
`P_x(x) P_y(y)`. -/
theorem ghostRobinExpr_interp16_bicubic_exact {Px Py : Polynomial ℝ}
    (hPx : Px.natDegree ≤ 3) (hPy : Py.natDegree ≤ 3)
    {sx sy : ℤ} (hsx : (sx : ℝ) ^ 2 = 1) (hsy : (sy : ℝ) ^ 2 = 1) {h : ℝ} (hh : h ≠ 0)
    (D M a θx θy : ℝ) (n : ℝ × ℝ) (p : ℤ × ℤ) :
    let F : ℤ × ℤ → ℝ := fun q ↦ Px.eval (a + q.1 * h) * Py.eval (a + q.2 * h)
    let xB := a + p.1 * h + sx * θx * h; let yB := a + p.2 * h + sy * θy * h
    ghostRobinExpr D M n
        (interp16DerivX sx sy h θx θy F p) (interp16DerivY sx sy h θx θy F p)
        (interp16DerivXX sx sy h θx θy F p) (interp16DerivXY sx sy h θx θy F p)
        (interp16DerivYY sx sy h θx θy F p) =
      ghostRobinExpr D M n
        (Px.derivative.eval xB * Py.eval yB) (Px.eval xB * Py.derivative.eval yB)
        ((Polynomial.derivative^[2] Px).eval xB * Py.eval yB)
        (Px.derivative.eval xB * Py.derivative.eval yB)
        (Px.eval xB * (Polynomial.derivative^[2] Py).eval yB) := by
  dsimp only
  rw [interp16DerivX_bicubic_exact hPx hPy sy hsx hh,
    interp16DerivY_bicubic_exact hPx hPy sx hsy hh,
    interp16DerivXX_bicubic_exact hPx hPy sy hsx hh,
    interp16DerivXY_bicubic_exact hPx hPy hsx hsy hh,
    interp16DerivYY_bicubic_exact hPx hPy sx hsy hh]

end Papers.arxiv_2401_12226
