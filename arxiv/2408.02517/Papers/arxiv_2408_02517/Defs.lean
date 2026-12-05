module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Miranda, "Cobordism of domes over
   curves", arXiv:2408.02517, https://arxiv.org/abs/2408.02517, DOI:
   https://doi.org/10.1090/proc/17333. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02517/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Core Definitions for Cobordism of Domes Over Curves

This module defines the foundational mathematical carriers and basic API for Robert Miranda's
*Cobordism of Domes Over Curves* (arXiv:2408.02517), built directly on
`EuclideanSpace ℝ (Fin 3)` and `Matrix.specialOrthogonalGroup (Fin 3) ℝ`.

## Main declarations

* Cyclic index helpers: `nextIdx`, `prevIdx`, `revIdx`, with bijection, involution, and sum
  reindexing lemmas (`nextIdx_prevIdx`, `prevIdx_nextIdx`, `nextIdx_bijective`,
  `revIdx_revIdx`, `nextIdx_revIdx`, `revIdx_nextIdx`, `sum_nextIdx`).
* Ambient 3D Euclidean geometry and `SO(3)` action: `E3`, `SO3`, `so3Act`, `cross3`, `det3`,
  with `MulAction SO3 E3`, inner-product/norm/distance/determinant/cross-product equivariance,
  Lagrange's vector triple product identity, and collinearity characterization.
* Integral curves, planarity, $\varepsilon$-packing, and unit rhombi: `IntegralCurve`,
  `UnitRhombus`, `IntegralCurve.edgeVec`, `IntegralCurve.reverse`, `IntegralCurve.IsPlanar`,
  `IntegralCurve.isPlanar_iff_exists_normal`, `IntegralCurve.IsPackingAround`,
  `IntegralCurve.IsPacking`.
* Sample polygons, polygon schemes, and polygon moduli spaces: `SamplePolygon`,
  `unitSamplePolygon`, `rhombusSamplePolygon`, `PolygonScheme`, `MultiPolygonScheme`,
  `PolygonModuli`, `polygonModuliMk`, `MultiPolygonModuli`, `multiPolygonModuliMk`, and the
  round-trip conversion between `IntegralCurve n` and `PolygonScheme (unitSamplePolygon n hn)`.
* Oriented genus-$m$ graph surfaces, sample polyhedra, polyhedron schemes, and boundary maps:
  `OrientedGraphSurface`, `OrientedGraphSurface.IsOneCycle`,
  `OrientedGraphSurface.isOneCycle_coboundary_sum_zero`,
  `OrientedGraphSurface.isOneCycle_bdry_sum_zero`,
  `OrientedGraphSurface.exists_vertexMap_of_forall_isOneCycle`, `SamplePolyhedron`,
  `SamplePolyhedron.bdryPolygon`, `PolyhedronScheme`, `polyhedronScheme_iff_exists_vertexMap`,
  `polyhedronBoundaryMap`, `PolyhedronModuli`, `polyhedronModuliMk`,
  `polyhedronModuliBoundaryMap`.
* Orientable domes, cobordism, rhombus equivalence, and the orientable Glazyrin–Pak conjecture:
  `HasOrientableDome`, `HasOrientableDome.of_equiv`, `HasOrientableDome.reverse_component`,
  `HasOrientableDome.union`, `AreOrientablyCobordant`, `IsOrientablyCobordantToRhombi`,
  `IsOrientablyRhombusEquiv`, `OrientableGlazyrinPakConjecture`.
* Concrete non-vacuity witnesses: `unitTriangle`, `unitSquare`,
  `hasOrientableDome_unitTriangle`, `nonempty_polygonScheme_rhombus`.

## Source correspondence

Corresponds to `dome-cobordism.tex`:
* Section 1 (`lines 71–103`): `IntegralCurve`, `UnitRhombus`,
  `HasOrientableDome`, `AreOrientablyCobordant`, `OrientableGlazyrinPakConjecture`.
* Section 2 (`lines 108–146`): `IsOrientablyCobordantToRhombi`, `IsOrientablyRhombusEquiv`,
  `IntegralCurve.IsPlanar`, `IntegralCurve.IsPackingAround`, `IntegralCurve.IsPacking`.
* Section 3 (`lines 193–242`): `SamplePolygon`, `PolygonScheme`, `MultiPolygonScheme`,
  `PolygonModuli`, `MultiPolygonModuli`, `OrientedGraphSurface`, `SamplePolyhedron`,
  `PolyhedronScheme`, `polyhedronBoundaryMap`, `PolyhedronModuli`,
  `polyhedronModuliBoundaryMap`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_02517

open scoped InnerProductSpace

/-! ### 1. Cyclic Index Helpers -/

section CyclicIndex

/-- Cyclic successor on `Fin n`, mapping `i` to `(i + 1) mod n`. -/
def nextIdx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- Cyclic predecessor on `Fin n`, mapping `i` to `(i + n - 1) mod n`. -/
def prevIdx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- Cyclic reversal on `Fin n`, mapping `i` to `(n - i) mod n`. -/
def revIdx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(n - i.1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- Definitional expansion of `(nextIdx i).1`. -/
theorem nextIdx_val {n : ℕ} (i : Fin n) : (nextIdx i).1 = (i.1 + 1) % n := rfl
/-- Definitional expansion of `(prevIdx i).1`. -/
theorem prevIdx_val {n : ℕ} (i : Fin n) : (prevIdx i).1 = (i.1 + n - 1) % n := rfl
/-- Definitional expansion of `(revIdx i).1`. -/
theorem revIdx_val {n : ℕ} (i : Fin n) : (revIdx i).1 = (n - i.1) % n := rfl

@[simp, grind =] theorem nextIdx_prevIdx {n : ℕ} (i : Fin n) : nextIdx (prevIdx i) = i := by
  ext; simp only [nextIdx_val, prevIdx_val]; have hi := i.2
  rcases eq_or_ne i.1 0 with h0 | hpos
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
      show n - 1 + 1 = n by omega, Nat.mod_self]
  · rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.1 - 1 < n), show i.1 - 1 + 1 = i.1 by omega,
      Nat.mod_eq_of_lt hi]

@[simp, grind =] theorem prevIdx_nextIdx {n : ℕ} (i : Fin n) : prevIdx (nextIdx i) = i := by
  ext; simp only [nextIdx_val, prevIdx_val]; have hi := i.2
  by_cases hlast : i.1 + 1 = n
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
  · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < n),
      show i.1 + 1 + n - 1 = i.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- `nextIdx` is bijective on `Fin n`. -/
theorem nextIdx_bijective (n : ℕ) : Function.Bijective (@nextIdx n) :=
  Function.bijective_iff_has_inverse.mpr ⟨prevIdx, prevIdx_nextIdx, nextIdx_prevIdx⟩
/-- `prevIdx` is bijective on `Fin n`. -/
theorem prevIdx_bijective (n : ℕ) : Function.Bijective (@prevIdx n) :=
  Function.bijective_iff_has_inverse.mpr ⟨nextIdx, nextIdx_prevIdx, prevIdx_nextIdx⟩

@[simp, grind =] theorem revIdx_revIdx {n : ℕ} (i : Fin n) : revIdx (revIdx i) = i := by
  ext; simp only [revIdx_val]; have hi := i.2
  rcases eq_or_ne i.1 0 with h0 | hpos
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega : n - i.1 < n),
      show n - (n - i.1) = i.1 by omega, Nat.mod_eq_of_lt hi]

/-- `revIdx` is bijective on `Fin n`. -/
theorem revIdx_bijective (n : ℕ) : Function.Bijective (@revIdx n) :=
  Function.bijective_iff_has_inverse.mpr ⟨revIdx, revIdx_revIdx, revIdx_revIdx⟩

@[simp, grind =] theorem nextIdx_revIdx {n : ℕ} (i : Fin n) :
    nextIdx (revIdx i) = revIdx (prevIdx i) := by
  ext; simp only [nextIdx_val, revIdx_val, prevIdx_val]; have hi := i.2
  rcases eq_or_ne i.1 0 with h0 | hpos
  · rw [h0, Nat.sub_zero, Nat.mod_self, zero_add, zero_add,
      Nat.mod_eq_of_lt (by omega : n - 1 < n), show n - (n - 1) = 1 by omega]
  · rw [Nat.mod_eq_of_lt (by omega : n - i.1 < n), show i.1 + n - 1 = (i.1 - 1) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < n),
      show n - i.1 + 1 = n - (i.1 - 1) by omega]

@[simp, grind =] theorem revIdx_nextIdx {n : ℕ} (i : Fin n) :
    revIdx (nextIdx i) = prevIdx (revIdx i) := by
  have h := congrArg prevIdx (nextIdx_revIdx (nextIdx i))
  rw [prevIdx_nextIdx, prevIdx_nextIdx] at h; exact h

/-- Reindexing a finite sum over `Fin n` by `nextIdx`. -/
theorem sum_nextIdx {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ i : Fin n, f (nextIdx i) = ∑ i : Fin n, f i :=
  Fintype.sum_bijective nextIdx (nextIdx_bijective n) _ _ fun _ ↦ rfl
/-- Reindexing a finite sum over `Fin n` by `prevIdx`. -/
theorem sum_prevIdx {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ i : Fin n, f (prevIdx i) = ∑ i : Fin n, f i :=
  Fintype.sum_bijective prevIdx (prevIdx_bijective n) _ _ fun _ ↦ rfl
/-- Reindexing a finite sum over `Fin n` by `revIdx`. -/
theorem sum_revIdx {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ i : Fin n, f (revIdx i) = ∑ i : Fin n, f i :=
  Fintype.sum_bijective revIdx (revIdx_bijective n) _ _ fun _ ↦ rfl

end CyclicIndex

/-! ### 2. Ambient Euclidean 3-Space `E3`, `SO(3)` Action, Cross Product, and Determinant -/

section AmbientE3

/-- Three-dimensional Euclidean space $\mathbb{E} = \mathbb{R}^3$. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The special orthogonal group $\mathrm{SO}(3)$ acting on $\mathbb{E}$. -/
abbrev SO3 : Type := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- Action of a rotation $g \in \mathrm{SO}(3)$ on $x \in \mathbb{E}$. -/
def so3Act (g : SO3) (x : E3) : E3 := WithLp.toLp 2 (g.1.mulVec x.ofLp)

/-- Definitional expansion of `so3Act`. -/
theorem so3Act_def (g : SO3) (x : E3) : so3Act g x = WithLp.toLp 2 (g.1.mulVec x.ofLp) := rfl

@[simp, grind =] theorem so3Act_ofLp (g : SO3) (x : E3) :
    (so3Act g x).ofLp = g.1.mulVec x.ofLp := rfl
@[simp, grind =] theorem so3Act_one (x : E3) : so3Act 1 x = x := by ext i; simp [so3Act_def]
@[simp, grind =] theorem so3Act_mul (g h : SO3) (x : E3) :
    so3Act (g * h) x = so3Act g (so3Act h x) := by ext i; simp [so3Act_def, Matrix.mulVec_mulVec]

/-- Standard `MulAction` of `SO3` on `E3` via `so3Act`. -/
instance instMulActionSO3E3 : MulAction SO3 E3 where
  smul := so3Act
  one_smul := so3Act_one
  mul_smul := so3Act_mul

theorem smul_eq_so3Act (g : SO3) (x : E3) : g • x = so3Act g x := rfl

@[simp, grind =] theorem so3Act_add (g : SO3) (x y : E3) :
    so3Act g (x + y) = so3Act g x + so3Act g y := by ext i; simp [so3Act_def, Matrix.mulVec_add]
@[simp, grind =] theorem so3Act_smul (g : SO3) (c : ℝ) (x : E3) :
    so3Act g (c • x) = c • so3Act g x := by ext i; simp [so3Act_def, Matrix.mulVec_smul]
@[simp, grind =] theorem so3Act_sub (g : SO3) (x y : E3) :
    so3Act g (x - y) = so3Act g x - so3Act g y := by ext i; simp [so3Act_def, Matrix.mulVec_sub]
@[simp, grind =] theorem so3Act_neg (g : SO3) (x : E3) :
    so3Act g (-x) = -so3Act g x := by ext i; simp [so3Act_def, Matrix.mulVec_neg]
@[simp, grind =] theorem so3Act_zero (g : SO3) : so3Act g 0 = 0 := by ext i; simp [so3Act_def]

/-- `so3Act g` commutes with finite sums. -/
theorem so3Act_sum {ι : Type*} (s : Finset ι) (g : SO3) (f : ι → E3) :
    so3Act g (∑ i ∈ s, f i) = ∑ i ∈ s, so3Act g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Inner product in `E3` equals the dot product of coordinate tuples. -/
theorem inner_eq_dotProduct (x y : E3) : ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

@[simp, grind =] theorem inner_so3Act (g : SO3) (x y : E3) :
    ⟪so3Act g x, so3Act g y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [inner_eq_dotProduct, inner_eq_dotProduct, so3Act_ofLp, so3Act_ofLp]
  have htr : g.1.transpose * g.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).1
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, htr, Matrix.one_mulVec]
@[simp, grind =] theorem norm_so3Act (g : SO3) (x : E3) : ‖so3Act g x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_so3Act]
@[simp, grind =] theorem dist_so3Act (g : SO3) (x y : E3) :
    dist (so3Act g x) (so3Act g y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← so3Act_sub, norm_so3Act]

/-- The linear map on `E3` induced by `so3Act g`. -/
def so3ActLinear (g : SO3) : E3 →ₗ[ℝ] E3 where
  toFun := so3Act g; map_add' := so3Act_add g; map_smul' := so3Act_smul g

/-- For fixed `g : SO3`, `so3Act g` is continuous on `E3`. -/
theorem continuous_so3Act (g : SO3) : Continuous (so3Act g) :=
  (so3ActLinear g).continuous_of_finiteDimensional

/-- Three-dimensional cross product on `E3`. -/
def cross3 (u v : E3) : E3 := WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)
/-- Definitional expansion of `cross3`. -/
theorem cross3_def (u v : E3) : cross3 u v = WithLp.toLp 2 (crossProduct u.ofLp v.ofLp) := rfl
@[simp, grind =] theorem cross3_ofLp (u v : E3) :
    (cross3 u v).ofLp = crossProduct u.ofLp v.ofLp := rfl

/-- Scalar triple product (3 × 3 determinant with rows `u, v, w`) on `E3`. -/
def det3 (u v w : E3) : ℝ := Matrix.det (Matrix.of ![u.ofLp, v.ofLp, w.ofLp])
/-- Definitional expansion of `det3`. -/
theorem det3_def (u v w : E3) : det3 u v w = Matrix.det (Matrix.of ![u.ofLp, v.ofLp, w.ofLp]) := rfl

/-- The determinant `det3 u v w` equals the inner product `⟪cross3 u v, w⟫_ℝ`. -/
theorem det3_eq_inner_cross3 (u v w : E3) : det3 u v w = ⟪cross3 u v, w⟫_ℝ := by
  rw [det3_def, inner_eq_dotProduct, cross3_ofLp, dotProduct_comm,
    ← triple_product_permutation, ← triple_product_permutation, triple_product_eq_det]
  rfl

@[simp, grind =] theorem cross3_self (u : E3) : cross3 u u = 0 := by ext i; simp [cross3_def]
theorem cross3_anticomm (u v : E3) : cross3 u v = -cross3 v u := by
  ext i; rw [PiLp.neg_apply, cross3_ofLp, cross3_ofLp, ← Pi.neg_apply, cross_anticomm]
@[simp, grind =] theorem cross3_add_left (u₁ u₂ v : E3) :
    cross3 (u₁ + u₂) v = cross3 u₁ v + cross3 u₂ v := by ext i; simp [cross3_def]
@[simp, grind =] theorem cross3_add_right (u v₁ v₂ : E3) :
    cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ := by ext i; simp [cross3_def]
@[simp, grind =] theorem cross3_smul_left (c : ℝ) (u v : E3) :
    cross3 (c • u) v = c • cross3 u v := by ext i; simp [cross3_def]
@[simp, grind =] theorem cross3_smul_right (c : ℝ) (u v : E3) :
    cross3 u (c • v) = c • cross3 u v := by ext i; simp [cross3_def]
@[simp, grind =] theorem cross3_zero_left (v : E3) : cross3 0 v = 0 := by ext i; simp [cross3_def]
@[simp, grind =] theorem cross3_zero_right (u : E3) : cross3 u 0 = 0 := by ext i; simp [cross3_def]
@[simp, grind =] theorem inner_cross3_left (u v : E3) : ⟪u, cross3 u v⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct, cross3_ofLp, dot_self_cross]
@[simp, grind =] theorem inner_cross3_right (u v : E3) : ⟪v, cross3 u v⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct, cross3_ofLp, dot_cross_self]

/-- Lagrange's vector triple product identity: `u × (v × w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w`. -/
theorem cross3_cross3 (u v w : E3) :
    cross3 u (cross3 v w) = ⟪u, w⟫_ℝ • v - ⟪u, v⟫_ℝ • w := by
  ext i; simp only [cross3_ofLp, PiLp.sub_apply, PiLp.smul_apply, inner_eq_dotProduct]
  simpa [dotProduct_comm] using congrFun (cross_cross_eq_smul_sub_smul' u.ofLp v.ofLp w.ofLp) i

/-- Lagrange's identity for the squared norm of a cross product. -/
theorem norm_cross3_sq (u v : E3) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_eq_dotProduct, inner_eq_dotProduct, inner_eq_dotProduct, inner_eq_dotProduct,
    cross3_ofLp, cross_dot_cross, dotProduct_comm v.ofLp u.ofLp, sq]

@[simp, grind =] theorem det3_add_left (u₁ u₂ v w : E3) :
    det3 (u₁ + u₂) v w = det3 u₁ v w + det3 u₂ v w := by simp [det3_eq_inner_cross3, inner_add_left]
@[simp, grind =] theorem det3_add_mid (u v₁ v₂ w : E3) :
    det3 u (v₁ + v₂) w = det3 u v₁ w + det3 u v₂ w := by simp [det3_eq_inner_cross3, inner_add_left]
@[simp, grind =] theorem det3_add_right (u v w₁ w₂ : E3) :
    det3 u v (w₁ + w₂) = det3 u v w₁ + det3 u v w₂ := by
  simp [det3_eq_inner_cross3, inner_add_right]
@[simp, grind =] theorem det3_smul_left (c : ℝ) (u v w : E3) :
    det3 (c • u) v w = c * det3 u v w := by simp [det3_eq_inner_cross3, inner_smul_left]
@[simp, grind =] theorem det3_smul_mid (c : ℝ) (u v w : E3) :
    det3 u (c • v) w = c * det3 u v w := by simp [det3_eq_inner_cross3, inner_smul_left]
@[simp, grind =] theorem det3_smul_right (c : ℝ) (u v w : E3) :
    det3 u v (c • w) = c * det3 u v w := by simp [det3_eq_inner_cross3, inner_smul_right]

/-- Swapping the first two arguments negates `det3`. -/
theorem det3_swap₁₂ (u v w : E3) : det3 v u w = -det3 u v w := by
  rw [det3_eq_inner_cross3, det3_eq_inner_cross3, cross3_anticomm, inner_neg_left]

/-- Cyclic permutation preserves `det3`. -/
theorem det3_cycle (u v w : E3) : det3 v w u = det3 u v w := by
  rw [det3_eq_inner_cross3, det3_eq_inner_cross3, inner_eq_dotProduct, inner_eq_dotProduct,
    cross3_ofLp, cross3_ofLp, dotProduct_comm (crossProduct v.ofLp w.ofLp) u.ofLp,
    dotProduct_comm (crossProduct u.ofLp v.ofLp) w.ofLp,
    triple_product_permutation u.ofLp v.ofLp w.ofLp,
    triple_product_permutation v.ofLp w.ofLp u.ofLp]

/-- Swapping the last two arguments negates `det3`. -/
theorem det3_swap₂₃ (u v w : E3) : det3 u w v = -det3 u v w := by
  rw [← det3_cycle, det3_swap₁₂, det3_cycle, det3_cycle]

@[simp, grind =]
theorem det3_so3Act (g : SO3) (u v w : E3) :
    det3 (so3Act g u) (so3Act g v) (so3Act g w) = det3 u v w := by
  rw [det3_def, det3_def]
  have hmul : Matrix.of ![(so3Act g u).ofLp, (so3Act g v).ofLp, (so3Act g w).ofLp] =
      Matrix.of ![u.ofLp, v.ofLp, w.ofLp] * g.1.transpose := by
    ext i j
    fin_cases i <;>
    · simp only [so3Act_ofLp, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
      change (g.1.mulVec _) j = ∑ k : Fin 3, _ * g.1 j k
      rw [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hmul, Matrix.det_mul, Matrix.det_transpose,
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).2, mul_one]

@[simp, grind =]
theorem cross3_so3Act (g : SO3) (u v : E3) :
    cross3 (so3Act g u) (so3Act g v) = so3Act g (cross3 u v) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  have hw : w = so3Act g (so3Act g⁻¹ w) := by rw [← so3Act_mul, mul_inv_cancel, so3Act_one]
  conv_lhs => rw [hw]
  conv_rhs => rw [hw]
  rw [← det3_eq_inner_cross3, det3_so3Act, inner_so3Act, det3_eq_inner_cross3]

/-- If `v = c • u`, then `cross3 u v = 0`. -/
theorem cross3_eq_zero_of_smul {u v : E3} {c : ℝ} (h : v = c • u) : cross3 u v = 0 := by
  rw [h, cross3_smul_right, cross3_self, smul_zero]

/-- If `u ≠ 0` and `cross3 u v = 0`, then `v` is a scalar multiple of `u`. -/
theorem exists_smul_eq_of_cross3_eq_zero {u v : E3} (hu : u ≠ 0) (h : cross3 u v = 0) :
    ∃ c : ℝ, v = c • u := by
  have h1 := cross3_cross3 u u v; rw [h, cross3_zero_right] at h1
  have hu2 : ⟪u, u⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  refine ⟨⟪u, v⟫_ℝ / ⟪u, u⟫_ℝ, ?_⟩
  have h2 : ⟪u, u⟫_ℝ • v = ⟪u, v⟫_ℝ • u := (sub_eq_zero.mp h1.symm).symm
  rw [div_eq_inv_mul, mul_smul, ← h2, inv_smul_smul₀ hu2]

/-- Two vectors in `E3` have zero cross product iff they are collinear. -/
theorem cross3_eq_zero_iff_collinear (u v : E3) :
    cross3 u v = 0 ↔ u = 0 ∨ ∃ c : ℝ, v = c • u := by
  constructor
  · intro h
    by_cases hu : u = 0
    · exact Or.inl hu
    · exact Or.inr (exists_smul_eq_of_cross3_eq_zero hu h)
  · rintro (rfl | ⟨c, rfl⟩)
    · exact cross3_zero_left v
    · exact cross3_eq_zero_of_smul rfl

end AmbientE3

/-! ### 3. Integral Curves, Planarity, $\varepsilon$-Packing, and Unit Rhombi -/

section IntegralCurves

/-- A closed piecewise-linear curve in $\mathbb{E}$ consisting of $n$ unit-length edges. -/
@[ext]
structure IntegralCurve (n : ℕ) where
  /-- The cyclically ordered vertices $v_0, \dots, v_{n-1} \in \mathbb{E}$. -/
  vertex : Fin n → E3
  /-- Consecutive vertices (cyclically) lie at Euclidean distance $1$. -/
  unit_edge : ∀ i : Fin n, dist (vertex i) (vertex (nextIdx i)) = 1

/-- A unit rhombus is an integral curve of length $4$. -/
abbrev UnitRhombus : Type := IntegralCurve 4

/-- The $i$-th directed edge vector $v_{i+1} - v_i$ of an integral curve $\gamma$. -/
def IntegralCurve.edgeVec {n : ℕ} (γ : IntegralCurve n) (i : Fin n) : E3 :=
  γ.vertex (nextIdx i) - γ.vertex i

/-- Definitional expansion of `IntegralCurve.edgeVec`. -/
theorem IntegralCurve.edgeVec_def {n : ℕ} (γ : IntegralCurve n) (i : Fin n) :
    γ.edgeVec i = γ.vertex (nextIdx i) - γ.vertex i := rfl
@[simp, grind =] theorem IntegralCurve.norm_edgeVec {n : ℕ} (γ : IntegralCurve n) (i : Fin n) :
    ‖γ.edgeVec i‖ = 1 := by rw [edgeVec_def, ← dist_eq_norm, dist_comm]; exact γ.unit_edge i
@[grind =] theorem IntegralCurve.inner_edgeVec_self {n : ℕ} (γ : IntegralCurve n)
    (i : Fin n) : ⟪γ.edgeVec i, γ.edgeVec i⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_edgeVec, one_pow]
@[simp, grind =] theorem IntegralCurve.sum_edgeVec {n : ℕ} (γ : IntegralCurve n) :
    ∑ i : Fin n, γ.edgeVec i = 0 := by
  simp only [edgeVec_def, Finset.sum_sub_distrib, sum_nextIdx, sub_self]

/-- Orientation-reversed integral curve with vertices $i \mapsto v_{-i \bmod n}$. -/
def IntegralCurve.reverse {n : ℕ} (γ : IntegralCurve n) : IntegralCurve n where
  vertex i := γ.vertex (revIdx i)
  unit_edge i := by
    rw [revIdx_nextIdx, dist_comm]
    simpa [nextIdx_prevIdx] using γ.unit_edge (prevIdx (revIdx i))

@[simp, grind =] theorem IntegralCurve.reverse_vertex {n : ℕ} (γ : IntegralCurve n) (i : Fin n) :
    γ.reverse.vertex i = γ.vertex (revIdx i) := rfl
@[simp, grind =] theorem IntegralCurve.reverse_reverse {n : ℕ} (γ : IntegralCurve n) :
    γ.reverse.reverse = γ := by ext i; simp

/-- An integral curve is *planar* if all its vertices lie in an affine plane (an affine
subspace of $\mathbb{E}$ whose direction has dimension at most $2$). -/
def IntegralCurve.IsPlanar {n : ℕ} (γ : IntegralCurve n) : Prop :=
  ∃ H : AffineSubspace ℝ E3, Module.finrank ℝ H.direction ≤ 2 ∧ ∀ i : Fin n, γ.vertex i ∈ H

/-- An integral curve is planar iff all vertices lie in a plane orthogonal to some nonzero
normal vector `u`. -/
theorem IntegralCurve.isPlanar_iff_exists_normal {n : ℕ} (γ : IntegralCurve n) :
    γ.IsPlanar ↔ ∃ (p₀ u : E3), u ≠ 0 ∧ ∀ i : Fin n, ⟪γ.vertex i - p₀, u⟫_ℝ = 0 := by
  constructor
  · rintro ⟨H, hdim, hmem⟩
    have hfinE : Module.finrank ℝ E3 = 3 := by simp [E3]
    have horth : Module.finrank ℝ H.direction + Module.finrank ℝ H.directionᗮ = 3 := by
      rw [Submodule.finrank_add_finrank_orthogonal, hfinE]
    obtain ⟨⟨u, hu⟩, hu0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega :
      0 < Module.finrank ℝ H.directionᗮ)
    have hu_ne : u ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
    by_cases hH : (H : Set E3).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hH
      refine ⟨p₀, u, hu_ne, fun i ↦ hu _ ?_⟩
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hmem i) hp₀
    · exact ⟨0, u, hu_ne, fun i ↦ (hH ⟨γ.vertex i, hmem i⟩).elim⟩
  · rintro ⟨p₀, u, hu, horth⟩
    let D : Submodule ℝ E3 := (Submodule.span ℝ {u})ᗮ
    refine ⟨AffineSubspace.mk' p₀ D, ?_, fun i ↦ ?_⟩
    · have hfinE : Module.finrank ℝ E3 = 3 := by simp [E3]
      have hspan : Module.finrank ℝ (Submodule.span ℝ {u}) = 1 := finrank_span_singleton hu
      have hsum : Module.finrank ℝ (Submodule.span ℝ {u}) + Module.finrank ℝ D = 3 := by
        rw [Submodule.finrank_add_finrank_orthogonal, hfinE]
      rw [AffineSubspace.direction_mk' p₀ D]; omega
    · rw [AffineSubspace.mem_mk']
      change γ.vertex i - p₀ ∈ (Submodule.span ℝ {u})ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]; exact horth i

/-- An integral curve $\gamma$ is *$\varepsilon$-packing around* vertex $i$ if every vertex of
$\gamma$ lies at distance strictly less than $\varepsilon$ from `γ.vertex i`. -/
def IntegralCurve.IsPackingAround {n : ℕ} (ε : ℝ) (γ : IntegralCurve n) (i : Fin n) : Prop :=
  ∀ j : Fin n, dist (γ.vertex i) (γ.vertex j) < ε

/-- Definitional expansion of `IntegralCurve.IsPackingAround`. -/
theorem IntegralCurve.isPackingAround_def {n : ℕ} (ε : ℝ) (γ : IntegralCurve n) (i : Fin n) :
    γ.IsPackingAround ε i ↔ ∀ j : Fin n, dist (γ.vertex i) (γ.vertex j) < ε := Iff.rfl

/-- An integral curve $\gamma$ is *$\varepsilon$-packing* if it is $\varepsilon$-packing around
some vertex. -/
def IntegralCurve.IsPacking {n : ℕ} (ε : ℝ) (γ : IntegralCurve n) : Prop :=
  ∃ i : Fin n, γ.IsPackingAround ε i

/-- Definitional expansion of `IntegralCurve.IsPacking`. -/
theorem IntegralCurve.isPacking_def {n : ℕ} (ε : ℝ) (γ : IntegralCurve n) :
    γ.IsPacking ε ↔ ∃ i : Fin n, γ.IsPackingAround ε i := Iff.rfl

end IntegralCurves

/-! ### 4. Sample Polygons, Polygon Schemes, and Polygon Moduli Spaces -/

section SamplePolygons

/-- A combinatorial sample polygon $P$ with positively weighted cyclically ordered edges
satisfying the strict triangle/nondegeneracy inequality $2 \ell_j < \sum_k \ell_k$. -/
@[ext]
structure SamplePolygon where
  /-- Number of edges of the polygon. -/
  numEdges : ℕ
  /-- The polygon has at least one edge (which together with `nondeg` forces `3 ≤ numEdges`). -/
  numEdges_pos : 0 < numEdges
  /-- Prescribed positive length of each edge. -/
  len : Fin numEdges → ℝ
  /-- Every edge length is strictly positive. -/
  len_pos : ∀ j : Fin numEdges, 0 < len j
  /-- Nondegeneracy: every edge is strictly shorter than the sum of the remaining edges. -/
  nondeg : ∀ j : Fin numEdges, 2 * len j < ∑ k : Fin numEdges, len k

/-- Every sample polygon has at least $3$ edges. -/
theorem SamplePolygon.three_le_numEdges (P : SamplePolygon) : 3 ≤ P.numEdges := by
  by_contra hlt; have hle : P.numEdges ≤ 2 := by omega
  have hpos := P.numEdges_pos
  interval_cases hn : P.numEdges
  · let z0 : Fin P.numEdges := ⟨0, by omega⟩
    have h0 := P.nondeg z0
    have hsum : (∑ k : Fin P.numEdges, P.len k) = P.len z0 := by
      refine Finset.sum_eq_single z0 ?_ (fun h ↦ (h (Finset.mem_univ _)).elim)
      intro b _ hb; exact (hb (Fin.ext (by have := b.2; omega))).elim
    linarith [P.len_pos z0]
  · let z0 : Fin P.numEdges := ⟨0, by omega⟩
    let z1 : Fin P.numEdges := ⟨1, by omega⟩
    have h0 := P.nondeg z0; have h1 := P.nondeg z1
    have hne : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; dsimp [z0, z1] at this; omega
    have hsum : ∑ k : Fin P.numEdges, P.len k = P.len z0 + P.len z1 := by
      have huniv : (Finset.univ : Finset (Fin P.numEdges)) = {z0, z1} := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hk : k.1 = 0 ∨ k.1 = 1 := by have := k.2; omega
        rcases hk with h | h <;> [left; right] <;> exact Fin.ext h
      rw [huniv, Finset.sum_pair hne]
    linarith

/-- The equilateral unit sample polygon with `n ≥ 3` edges of length $1$. -/
def unitSamplePolygon (n : ℕ) (hn : 3 ≤ n) : SamplePolygon where
  numEdges := n
  numEdges_pos := by omega
  len _ := 1
  len_pos _ := zero_lt_one
  nondeg _ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

@[simp, grind =] theorem unitSamplePolygon_numEdges (n : ℕ) (hn : 3 ≤ n) :
    (unitSamplePolygon n hn).numEdges = n := rfl
@[simp, grind =] theorem unitSamplePolygon_len (n : ℕ) (hn : 3 ≤ n) (j : Fin n) :
    (unitSamplePolygon n hn).len j = 1 := rfl

/-- The unit rhombus sample polygon (4 edges of length 1). -/
abbrev rhombusSamplePolygon : SamplePolygon := unitSamplePolygon 4 (by omega)

/-- The scheme of polygons $\mathbb{E}^P / \mathcal{E}$ (realizations up to translation),
represented by edge-vector tuples satisfying $\langle p_j, p_j \rangle = \ell_j^2$ and
$\sum_j p_j = 0$. -/
abbrev PolygonScheme (P : SamplePolygon) : Type :=
  {p : Fin P.numEdges → E3 //
    (∀ j : Fin P.numEdges, ⟪p j, p j⟫_ℝ = P.len j ^ 2) ∧ ∑ j : Fin P.numEdges, p j = 0}

@[ext] theorem PolygonScheme.ext {P : SamplePolygon} {p q : PolygonScheme P}
    (h : ∀ j, p.1 j = q.1 j) : p = q := Subtype.ext (funext h)
@[simp, grind =] theorem PolygonScheme.norm_apply {P : SamplePolygon} (p : PolygonScheme P)
    (j : Fin P.numEdges) : ‖p.1 j‖ = P.len j := by
  have hsq : ‖p.1 j‖ ^ 2 = P.len j ^ 2 := by rw [← real_inner_self_eq_norm_sq]; exact p.2.1 j
  exact (sq_eq_sq₀ (norm_nonneg _) (P.len_pos j).le).mp hsq
/-- Every edge vector in `PolygonScheme P` is nonzero. -/
theorem PolygonScheme.apply_ne_zero {P : SamplePolygon} (p : PolygonScheme P)
    (j : Fin P.numEdges) : p.1 j ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_apply]; exact (P.len_pos j).ne'
@[simp, grind =] theorem PolygonScheme.sum_eq_zero {P : SamplePolygon} (p : PolygonScheme P) :
    ∑ j : Fin P.numEdges, p.1 j = 0 := p.2.2

/-- Diagonal `SO3` action on `PolygonScheme P`. -/
instance instMulActionSO3PolygonScheme (P : SamplePolygon) :
    MulAction SO3 (PolygonScheme P) where
  smul g p :=
    ⟨fun j ↦ so3Act g (p.1 j),
      fun j ↦ by rw [inner_so3Act]; exact p.2.1 j,
      by rw [← so3Act_sum, p.2.2, so3Act_zero]⟩
  one_smul p := PolygonScheme.ext fun j ↦ so3Act_one (p.1 j)
  mul_smul g h p := PolygonScheme.ext fun j ↦ so3Act_mul g h (p.1 j)

@[simp, grind =]
theorem PolygonScheme.smul_apply {P : SamplePolygon} (g : SO3) (p : PolygonScheme P)
    (j : Fin P.numEdges) : (g • p).1 j = so3Act g (p.1 j) := rfl

/-- Map an integral curve of length `n ≥ 3` to the polygon scheme of `unitSamplePolygon n hn`. -/
def IntegralCurve.toPolygonScheme {n : ℕ} (hn : 3 ≤ n) (γ : IntegralCurve n) :
    PolygonScheme (unitSamplePolygon n hn) :=
  ⟨γ.edgeVec, fun j : Fin n ↦ by
    change ⟪γ.edgeVec j, γ.edgeVec j⟫_ℝ = (1 : ℝ) ^ 2
    rw [γ.inner_edgeVec_self, one_pow], γ.sum_edgeVec⟩

@[simp, grind =]
theorem IntegralCurve.toPolygonScheme_apply {n : ℕ} (hn : 3 ≤ n) (γ : IntegralCurve n)
    (j : Fin n) : (γ.toPolygonScheme hn).1 j = γ.edgeVec j := rfl

private theorem prefix_sum_step {n : ℕ} {f : Fin n → E3} (hf : ∑ k : Fin n, f k = 0)
    (j : Fin n) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < (nextIdx j).1), f k) -
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < j.1), f k) = f j := by
  have hnotmem : j ∉ Finset.univ.filter (fun k : Fin n ↦ k.1 < j.1) := by simp
  by_cases hlast : j.1 + 1 = n
  · have hnext : (nextIdx j).1 = 0 := by simp [nextIdx_val, hlast]
    have hempty : Finset.univ.filter (fun k : Fin n ↦ k.1 < (nextIdx j).1) = ∅ := by
      ext k; simp [hnext]
    have hcomp : insert j (Finset.univ.filter (fun k : Fin n ↦ k.1 < j.1)) = Finset.univ := by
      ext k; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hk := k.2
      by_cases hkj : k.1 = j.1
      · exact Or.inl (Fin.ext hkj)
      · exact Or.inr (by omega)
    have htot : f j + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < j.1), f k = 0 := by
      rw [← Finset.sum_insert hnotmem, hcomp]; exact hf
    rw [hempty, Finset.sum_empty, zero_sub]; exact (eq_neg_of_add_eq_zero_left htot).symm
  · have hj := j.2
    have hnext : (nextIdx j).1 = j.1 + 1 := by rw [nextIdx_val, Nat.mod_eq_of_lt (by omega)]
    have hfilt : Finset.univ.filter (fun k : Fin n ↦ k.1 < (nextIdx j).1) =
        insert j (Finset.univ.filter (fun k : Fin n ↦ k.1 < j.1)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hnext]
      constructor
      · intro hk
        by_cases hkj : k.1 = j.1
        · exact Or.inl (Fin.ext hkj)
        · exact Or.inr (by omega)
      · rintro (rfl | hk) <;> omega
    rw [hfilt, Finset.sum_insert hnotmem, add_sub_cancel_right]

/-- Reconstruct an integral curve starting at `v₀` from a point of
`PolygonScheme (unitSamplePolygon n hn)` by taking cumulative sums of edge vectors. -/
def PolygonScheme.toIntegralCurve {n : ℕ} {hn : 3 ≤ n}
    (p : PolygonScheme (unitSamplePolygon n hn)) (v₀ : E3 := 0) : IntegralCurve n where
  vertex j := v₀ + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < j.1), p.1 k
  unit_edge j := by
    let f : Fin n → E3 := fun k ↦ p.1 k
    have hf : ∑ k : Fin n, f k = 0 := p.2.2
    rw [dist_comm, dist_eq_norm, add_sub_add_left_eq_sub]
    change ‖(∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < (nextIdx j).1), f k) -
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < j.1), f k)‖ = 1
    rw [prefix_sum_step hf j]; exact p.norm_apply j

@[simp, grind =]
theorem PolygonScheme.edgeVec_toIntegralCurve {n : ℕ} {hn : 3 ≤ n}
    (p : PolygonScheme (unitSamplePolygon n hn)) (v₀ : E3) (j : Fin n) :
    (p.toIntegralCurve v₀).edgeVec j = p.1 j := by
  let f : Fin n → E3 := fun k ↦ p.1 k
  have hf : ∑ k : Fin n, f k = 0 := p.2.2
  change (v₀ + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < (nextIdx j).1), f k) -
    (v₀ + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < j.1), f k) = f j
  rw [add_sub_add_left_eq_sub]; exact prefix_sum_step hf j

@[simp, grind =]
theorem PolygonScheme.toIntegralCurve_toPolygonScheme {n : ℕ} {hn : 3 ≤ n}
    (p : PolygonScheme (unitSamplePolygon n hn)) (v₀ : E3) :
    (p.toIntegralCurve v₀).toPolygonScheme hn = p :=
  PolygonScheme.ext fun j : Fin n ↦ p.edgeVec_toIntegralCurve v₀ j

/-- Converting an integral curve `γ` to `PolygonScheme` and back with initial vertex `γ.vertex 0`
recovers `γ`. -/
theorem IntegralCurve.toPolygonScheme_toIntegralCurve {n : ℕ} (hn : 3 ≤ n)
    (γ : IntegralCurve n) :
    (γ.toPolygonScheme hn).toIntegralCurve (γ.vertex ⟨0, by omega⟩) = γ := by
  refine IntegralCurve.ext (funext fun j ↦ ?_)
  induction hj : j.1 generalizing j with
  | zero =>
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [hj0]
    let f : Fin n → E3 := fun k ↦ (γ.toPolygonScheme hn).1 k
    change γ.vertex ⟨0, by omega⟩ +
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < 0), f k = γ.vertex ⟨0, by omega⟩
    have hempty : Finset.univ.filter (fun k : Fin n ↦ k.1 < 0) = ∅ := by ext k; simp
    rw [hempty, Finset.sum_empty, add_zero]
  | succ m ih =>
    have hj_lt := j.2
    let prev : Fin n := ⟨m, by omega⟩
    have hnext : nextIdx prev = j := by
      ext; rw [nextIdx_val]; change (m + 1) % n = j.1
      rw [Nat.mod_eq_of_lt (by omega)]; exact hj.symm
    have hstep := (γ.toPolygonScheme hn).edgeVec_toIntegralCurve (γ.vertex ⟨0, by omega⟩) prev
    rw [IntegralCurve.edgeVec_def, hnext, IntegralCurve.toPolygonScheme_apply,
      IntegralCurve.edgeVec_def, hnext, ih prev rfl] at hstep
    exact sub_left_inj.mp hstep

/-- Product scheme of polygons
$\mathbb{E}^{\mathbf{P}} / \mathcal{E} = \prod_i \mathbb{E}^{P_i} / \mathcal{E}$. -/
abbrev MultiPolygonScheme {m : ℕ} (P : Fin m → SamplePolygon) : Type :=
  ∀ i : Fin m, PolygonScheme (P i)

/-- Independent factorwise action of $\mathrm{SO}(3)^m$ on `MultiPolygonScheme P`. -/
instance instMulActionMultiPolygonScheme {m : ℕ} (P : Fin m → SamplePolygon) :
    MulAction (Fin m → SO3) (MultiPolygonScheme P) where
  smul g p i := g i • p i
  one_smul p := funext fun i ↦ one_smul SO3 (p i)
  mul_smul g h p := funext fun i ↦ mul_smul (g i) (h i) (p i)

@[simp, grind =]
theorem multiPolygonScheme_smul_apply {m : ℕ} {P : Fin m → SamplePolygon}
    (g : Fin m → SO3) (p : MultiPolygonScheme P) (i : Fin m) :
    (g • p) i = g i • p i := rfl

/-- The moduli space of polygons $\mathbb{E}^P / \mathrm{Isom}^+ \mathbb{E}$,
defined as the $\mathrm{SO}(3)$-orbit quotient of `PolygonScheme P`. -/
def PolygonModuli (P : SamplePolygon) : Type := MulAction.orbitRel.Quotient SO3 (PolygonScheme P)

/-- Quotient projection from `PolygonScheme P` to `PolygonModuli P`. -/
def polygonModuliMk {P : SamplePolygon} (p : PolygonScheme P) : PolygonModuli P :=
  Quotient.mk (MulAction.orbitRel SO3 (PolygonScheme P)) p
@[simp, grind =] theorem polygonModuliMk_smul {P : SamplePolygon} (g : SO3) (p : PolygonScheme P) :
    polygonModuliMk (g • p) = polygonModuliMk p := Quotient.sound ⟨g, rfl⟩

/-- Product moduli space of polygons $\mathbb{E}^{\mathbf{P}} / \mathrm{Isom}^+ \mathbb{E}$. -/
def MultiPolygonModuli {m : ℕ} (P : Fin m → SamplePolygon) : Type :=
  ∀ i : Fin m, PolygonModuli (P i)

/-- Componentwise quotient projection from `MultiPolygonScheme P` to `MultiPolygonModuli P`. -/
def multiPolygonModuliMk {m : ℕ} {P : Fin m → SamplePolygon}
    (p : MultiPolygonScheme P) : MultiPolygonModuli P := fun i ↦ polygonModuliMk (p i)
@[simp, grind =] theorem multiPolygonModuliMk_apply {m : ℕ} {P : Fin m → SamplePolygon}
    (p : MultiPolygonScheme P) (i : Fin m) :
    multiPolygonModuliMk p i = polygonModuliMk (p i) := rfl
@[simp, grind =] theorem multiPolygonModuliMk_smul {m : ℕ} {P : Fin m → SamplePolygon}
    (g : Fin m → SO3) (p : MultiPolygonScheme P) :
    multiPolygonModuliMk (g • p) = multiPolygonModuliMk p :=
  funext fun i ↦ polygonModuliMk_smul (g i) (p i)

end SamplePolygons

/-! ### 5. Oriented Graph Surfaces, Sample Polyhedra, Polyhedron Schemes, and Boundary Maps -/

section SamplePolyhedra

/-- Combinatorial data of an oriented genus-$m$ graph surface $S \subset \widehat{S}$ with
$m$ oriented boundary components, finitely many vertices, oriented half-edges paired by `rev`,
and oriented triangular faces `tri`. Each oriented edge appears with total multiplicity $1$
across all triangle boundaries and reversed boundary components. -/
structure OrientedGraphSurface (m : ℕ) where
  /-- Number of vertices. -/
  numVerts : ℕ
  /-- Number of oriented edges (half-edges). -/
  numEdges : ℕ
  /-- Edge-orientation reversal involution $e \mapsto -e$. -/
  rev : Fin numEdges → Fin numEdges
  /-- Reversal is involutive. -/
  rev_rev : ∀ e, rev (rev e) = e
  /-- No oriented edge equals its own reversal. -/
  rev_ne : ∀ e, rev e ≠ e
  /-- Source vertex of an oriented edge. -/
  src : Fin numEdges → Fin numVerts
  /-- Target vertex of an oriented edge. -/
  dst : Fin numEdges → Fin numVerts
  /-- Source of the reversed edge equals target of the original edge. -/
  src_rev : ∀ e, src (rev e) = dst e
  /-- Number of triangular faces. -/
  numTris : ℕ
  /-- The three cyclically ordered boundary edges of each triangle. -/
  tri : Fin numTris → Fin 3 → Fin numEdges
  /-- Triangle edges are cyclically consecutive. -/
  tri_closed : ∀ t (k : Fin 3), dst (tri t k) = src (tri t (nextIdx k))
  /-- Cyclically ordered edge lists of the $m$ boundary components. -/
  bdry : Fin m → List (Fin numEdges)
  /-- Each boundary component is nonempty. -/
  bdry_nonempty : ∀ i, bdry i ≠ []
  /-- Consecutive edges in each boundary component share endpoints. -/
  bdry_closed : ∀ i (j : Fin (bdry i).length),
    dst ((bdry i)[j]) = src ((bdry i)[nextIdx j])
  /-- Orientability condition: every oriented edge appears exactly once across all triangle
  boundaries and reversed boundary components. -/
  oriented_edge_count : ∀ e : Fin numEdges,
    (∑ t : Fin numTris, ∑ k : Fin 3, if tri t k = e then 1 else 0) +
      (∑ i : Fin m, ((bdry i).map rev).count e) = 1

@[simp, grind =]
theorem OrientedGraphSurface.dst_rev {m : ℕ} (S : OrientedGraphSurface m) (e : Fin S.numEdges) :
    S.dst (S.rev e) = S.src e := by
  have h := S.src_rev (S.rev e); rw [S.rev_rev] at h; exact h.symm

/-- An integer 1-chain `h : Fin S.numEdges → ℤ` is a *1-cycle* if at every vertex the sum of
incoming weights equals the sum of outgoing weights. -/
def OrientedGraphSurface.IsOneCycle {m : ℕ} (S : OrientedGraphSurface m)
    (h : Fin S.numEdges → ℤ) : Prop :=
  ∀ v : Fin S.numVerts,
    (∑ e : Fin S.numEdges, if S.dst e = v then h e else 0) =
      (∑ e : Fin S.numEdges, if S.src e = v then h e else 0)

/-- Definitional expansion of `OrientedGraphSurface.IsOneCycle`. -/
theorem OrientedGraphSurface.isOneCycle_def {m : ℕ} (S : OrientedGraphSurface m)
    (h : Fin S.numEdges → ℤ) :
    S.IsOneCycle h ↔ ∀ v : Fin S.numVerts,
      (∑ e : Fin S.numEdges, if S.dst e = v then h e else 0) =
        (∑ e : Fin S.numEdges, if S.src e = v then h e else 0) := Iff.rfl

private theorem sum_smul_comp_eq_sum_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (h : α → ℤ) (v : β → E3) :
    ∑ e : α, (h e : ℝ) • v (f e) =
      ∑ u : β, ((∑ e : α, if f e = u then h e else 0 : ℤ) : ℝ) • v u := by
  have h1 : ∀ u : β, ((∑ e : α, if f e = u then h e else 0 : ℤ) : ℝ) • v u =
      ∑ e : α, if f e = u then (h e : ℝ) • v u else 0 := fun u ↦ by
    rw [Int.cast_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ ↦ by simp

/-- Every coboundary `e ↦ v (dst e) - v (src e)` pairs to zero against any 1-cycle. -/
theorem OrientedGraphSurface.isOneCycle_coboundary_sum_zero {m : ℕ} (S : OrientedGraphSurface m)
    (v : Fin S.numVerts → E3) {h : Fin S.numEdges → ℤ} (hh : S.IsOneCycle h) :
    ∑ e : Fin S.numEdges, (h e : ℝ) • (v (S.dst e) - v (S.src e)) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  rw [sum_smul_comp_eq_sum_fiber S.dst h v, sum_smul_comp_eq_sum_fiber S.src h v]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [hh u]

private def edgeListChain {k : ℕ} (L : List (Fin k)) (e : Fin k) : ℤ :=
  ∑ j : Fin L.length, if L[j] = e then (1 : ℤ) else 0

private theorem sum_edgeListChain_smul {k : ℕ} (L : List (Fin k)) (q : Fin k → E3) :
    ∑ e : Fin k, (edgeListChain L e : ℝ) • q e = ∑ j : Fin L.length, q (L[j]) := by
  have h1 : ∀ e : Fin k, (edgeListChain L e : ℝ) • q e =
      ∑ j : Fin L.length, if L[j] = e then q e else 0 := fun e ↦ by
    unfold edgeListChain; rw [Int.cast_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by simp

private theorem sum_ite_eq_and {α : Type*} [Fintype α] [DecidableEq α] (a : α) (P : α → Prop)
    [DecidablePred P] :
    (∑ x : α, if a = x ∧ P x then (1 : ℤ) else 0) = if P a then 1 else 0 := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hxa; simp [hxa.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem isOneCycle_edgeListChain {m : ℕ} (S : OrientedGraphSurface m)
    (L : List (Fin S.numEdges))
    (hclosed : ∀ j : Fin L.length, S.dst (L[j]) = S.src (L[nextIdx j])) :
    S.IsOneCycle (edgeListChain L) := by
  intro v
  have hsum : ∀ (endpt : Fin S.numEdges → Fin S.numVerts),
      (∑ e : Fin S.numEdges, if endpt e = v then edgeListChain L e else 0) =
        ∑ j : Fin L.length, if endpt (L[j]) = v then (1 : ℤ) else 0 := fun endpt ↦ by
    have hinner : ∀ e : Fin S.numEdges,
        (if endpt e = v then edgeListChain L e else 0) =
          ∑ j : Fin L.length, if L[j] = e ∧ endpt e = v then (1 : ℤ) else 0 := fun e ↦ by
      unfold edgeListChain; split_ifs with hv
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [hv]
      · simp [hv]
    simp_rw [hinner]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ sum_ite_eq_and (L[j]) (fun e ↦ endpt e = v)
  rw [hsum S.dst, hsum S.src]
  conv_lhs => arg 2; ext j; rw [hclosed j]
  exact sum_nextIdx (fun j : Fin L.length ↦ if S.src (L[j]) = v then (1 : ℤ) else 0)

/-- If `q` vanishes on all 1-cycles of `S`, then `q` sums to zero along every boundary
component of `S`. -/
theorem OrientedGraphSurface.isOneCycle_bdry_sum_zero {m : ℕ} (S : OrientedGraphSurface m)
    {q : Fin S.numEdges → E3}
    (hq : ∀ h : Fin S.numEdges → ℤ, S.IsOneCycle h → ∑ e, (h e : ℝ) • q e = 0)
    (i : Fin m) :
    ∑ j : Fin (S.bdry i).length, q ((S.bdry i)[j]) = 0 := by
  rw [← sum_edgeListChain_smul]
  exact hq (edgeListChain (S.bdry i)) (isOneCycle_edgeListChain S (S.bdry i) (S.bdry_closed i))

private inductive EdgeWalk {m : ℕ} (S : OrientedGraphSurface m) :
    Fin S.numVerts → Fin S.numVerts → Type
  | nil (u : Fin S.numVerts) : EdgeWalk S u u
  | cons {u w : Fin S.numVerts} (e : Fin S.numEdges) (he : S.src e = u)
      (rest : EdgeWalk S (S.dst e) w) : EdgeWalk S u w
private def EdgeWalk.single {m : ℕ} {S : OrientedGraphSurface m}
    (e : Fin S.numEdges) {u v : Fin S.numVerts} (hu : S.src e = u) (hv : S.dst e = v) :
    EdgeWalk S u v := EdgeWalk.cons e hu (hv ▸ EdgeWalk.nil v)
private def EdgeWalk.append {m : ℕ} {S : OrientedGraphSurface m} {u v w : Fin S.numVerts} :
    EdgeWalk S u v → EdgeWalk S v w → EdgeWalk S u w
  | .nil _, p₂ => p₂
  | .cons e he rest, p₂ => .cons e he (rest.append p₂)
private def EdgeWalk.reverse {m : ℕ} {S : OrientedGraphSurface m} {u v : Fin S.numVerts} :
    EdgeWalk S u v → EdgeWalk S v u
  | .nil u => .nil u
  | .cons e he rest =>
      rest.reverse.append (EdgeWalk.single (S.rev e) (S.src_rev e) ((S.dst_rev e).trans he))
private def EdgeWalk.chain {m : ℕ} {S : OrientedGraphSurface m} {u v : Fin S.numVerts} :
    EdgeWalk S u v → Fin S.numEdges → ℤ
  | .nil _ => fun _ ↦ 0
  | .cons e _ rest => fun e' ↦ (if e = e' then 1 else 0) + rest.chain e'
private def EdgeWalk.sum {m : ℕ} {S : OrientedGraphSurface m} {u v : Fin S.numVerts}
    (q : Fin S.numEdges → E3) : EdgeWalk S u v → E3
  | .nil _ => 0
  | .cons e _ rest => q e + rest.sum q
private theorem EdgeWalk.sum_cast {m : ℕ} {S : OrientedGraphSurface m}
    {u₁ u₂ v : Fin S.numVerts} (hu : u₁ = u₂) (q : Fin S.numEdges → E3)
    (p : EdgeWalk S u₁ v) : (hu ▸ p : EdgeWalk S u₂ v).sum q = p.sum q := by subst hu; rfl
private theorem EdgeWalk.sum_single {m : ℕ} {S : OrientedGraphSurface m}
    (q : Fin S.numEdges → E3) (e : Fin S.numEdges) {u v : Fin S.numVerts}
    (hu : S.src e = u) (hv : S.dst e = v) : (EdgeWalk.single e hu hv).sum q = q e := by
  unfold EdgeWalk.single; simp only [EdgeWalk.sum]
  have h0 : (hv ▸ EdgeWalk.nil v : EdgeWalk S (S.dst e) v).sum q = 0 := by cases hv; rfl
  rw [h0, add_zero]
private theorem EdgeWalk.sum_eq_chain {m : ℕ} {S : OrientedGraphSurface m} {u v : Fin S.numVerts}
    (q : Fin S.numEdges → E3) (w : EdgeWalk S u v) :
    w.sum q = ∑ e : Fin S.numEdges, (w.chain e : ℝ) • q e := by
  induction w with
  | nil u => simp [EdgeWalk.sum, EdgeWalk.chain]
  | cons _ _ _ ih =>
    simp only [EdgeWalk.sum, EdgeWalk.chain, ih, Int.cast_add, add_smul, Finset.sum_add_distrib]
    congr 1; simp
private theorem EdgeWalk.sum_append {m : ℕ} {S : OrientedGraphSurface m} {u v w : Fin S.numVerts}
    (q : Fin S.numEdges → E3) (p₁ : EdgeWalk S u v) (p₂ : EdgeWalk S v w) :
    (p₁.append p₂).sum q = p₁.sum q + p₂.sum q := by
  induction p₁ with
  | nil _ => simp [EdgeWalk.append, EdgeWalk.sum]
  | cons _ _ _ ih => simp [EdgeWalk.append, EdgeWalk.sum, ih, add_assoc]
private theorem EdgeWalk.sum_reverse {m : ℕ} {S : OrientedGraphSurface m} {u v : Fin S.numVerts}
    {q : Fin S.numEdges → E3} (hqrev : ∀ e, q (S.rev e) = -q e) (p : EdgeWalk S u v) :
    p.reverse.sum q = -(p.sum q) := by
  induction p with
  | nil _ => simp [EdgeWalk.reverse, EdgeWalk.sum]
  | cons _ _ _ ih =>
    simp only [EdgeWalk.reverse, EdgeWalk.sum_append, EdgeWalk.sum_single, ih, EdgeWalk.sum,
      hqrev, neg_add, add_comm]
private theorem EdgeWalk.boundary_balance {m : ℕ} {S : OrientedGraphSurface m}
    {u v : Fin S.numVerts} (p : EdgeWalk S u v) (x : Fin S.numVerts) :
    (∑ e : Fin S.numEdges, if S.dst e = x then p.chain e else 0) -
      (∑ e : Fin S.numEdges, if S.src e = x then p.chain e else 0) =
      (if v = x then 1 else 0) - (if u = x then 1 else 0) := by
  induction p with
  | nil u => simp [EdgeWalk.chain]
  | cons e he rest ih =>
    have hstep : ∀ (endpt : Fin S.numEdges → Fin S.numVerts),
        (∑ e' : Fin S.numEdges,
          if endpt e' = x then (if e = e' then (1 : ℤ) else 0) + rest.chain e' else 0) =
        (if endpt e = x then 1 else 0) +
          ∑ e' : Fin S.numEdges, if endpt e' = x then rest.chain e' else 0 := fun endpt ↦ by
      have hspl : ∀ e' : Fin S.numEdges,
          (if endpt e' = x then (if e = e' then (1 : ℤ) else 0) + rest.chain e' else 0) =
            (if e = e' ∧ endpt e' = x then 1 else 0) +
              (if endpt e' = x then rest.chain e' else 0) := fun e' ↦ by split_ifs <;> simp_all
      simp_rw [hspl, Finset.sum_add_distrib]; rw [sum_ite_eq_and e (fun e' ↦ endpt e' = x)]
    simp only [EdgeWalk.chain]; rw [hstep S.dst, hstep S.src, he]; linarith

/-- If an edge assignment `q : Fin S.numEdges → E3` is skew-symmetric under edge reversal and
vanishes on all 1-cycles of `S`, then `q` is the coboundary of some vertex realization
`v : Fin S.numVerts → E3`. -/
theorem OrientedGraphSurface.exists_vertexMap_of_forall_isOneCycle {m : ℕ}
    (S : OrientedGraphSurface m) {q : Fin S.numEdges → E3}
    (hqrev : ∀ e, q (S.rev e) = -q e)
    (hqcyc : ∀ h : Fin S.numEdges → ℤ, S.IsOneCycle h → ∑ e, (h e : ℝ) • q e = 0) :
    ∃ v : Fin S.numVerts → E3, ∀ e : Fin S.numEdges, q e = v (S.dst e) - v (S.src e) := by
  classical
  let R : Fin S.numVerts → Fin S.numVerts → Prop := fun u w ↦ Nonempty (EdgeWalk S u w)
  let setoid : Setoid (Fin S.numVerts) :=
    ⟨R, ⟨fun u ↦ ⟨EdgeWalk.nil u⟩, fun ⟨p⟩ ↦ ⟨p.reverse⟩, fun ⟨p₁⟩ ⟨p₂⟩ ↦ ⟨p₁.append p₂⟩⟩⟩
  let rep : Fin S.numVerts → Fin S.numVerts := fun u ↦ Quotient.out (Quotient.mk setoid u)
  have hrep_walk : ∀ u, Nonempty (EdgeWalk S (rep u) u) := fun u ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk setoid u))
  let v : Fin S.numVerts → E3 := fun u ↦ (Classical.choice (hrep_walk u)).sum q
  refine ⟨v, fun e ↦ ?_⟩
  have hsame : rep (S.dst e) = rep (S.src e) := by
    have hrel : R (S.dst e) (S.src e) := ⟨(EdgeWalk.cons e rfl (EdgeWalk.nil (S.dst e))).reverse⟩
    exact congrArg Quotient.out (Quotient.sound hrel)
  let p₁ : EdgeWalk S (rep (S.src e)) (S.src e) := Classical.choice (hrep_walk (S.src e))
  let p₂ : EdgeWalk S (rep (S.dst e)) (S.dst e) := Classical.choice (hrep_walk (S.dst e))
  let p₂' : EdgeWalk S (rep (S.src e)) (S.dst e) := hsame ▸ p₂
  have hp₂' : p₂'.sum q = p₂.sum q := EdgeWalk.sum_cast hsame q p₂
  let loop : EdgeWalk S (rep (S.src e)) (rep (S.src e)) :=
    (p₁.append (EdgeWalk.cons e rfl (EdgeWalk.nil (S.dst e)))).append p₂'.reverse
  have hzero : loop.sum q = 0 := by
    rw [EdgeWalk.sum_eq_chain]
    exact hqcyc loop.chain fun x ↦ by have h := loop.boundary_balance x; linarith
  have hcalc : loop.sum q = p₁.sum q + q e - p₂.sum q := by
    simp only [loop, EdgeWalk.sum_append, EdgeWalk.sum_reverse hqrev, hp₂', EdgeWalk.sum, add_zero,
      sub_eq_add_neg]
  rw [hcalc] at hzero
  change q e = p₂.sum q - p₁.sum q
  exact eq_sub_of_add_eq (by rw [add_comm]; exact eq_of_sub_eq_zero hzero)

/-- A sample polyhedron is an oriented genus-$m$ graph surface equipped with symmetric positive
edge lengths satisfying the strict triangle inequality on every face and the polygon
nondegeneracy inequality on every boundary component. -/
structure SamplePolyhedron (m : ℕ) where
  /-- The underlying oriented genus-$m$ graph surface. -/
  surface : OrientedGraphSurface m
  /-- Positive length assigned to each oriented edge. -/
  len : Fin surface.numEdges → ℝ
  /-- Every edge length is strictly positive. -/
  len_pos : ∀ e, 0 < len e
  /-- Reversing an edge preserves its length. -/
  len_rev : ∀ e, len (surface.rev e) = len e
  /-- Strict triangle inequality for every triangle face. -/
  tri_ineq : ∀ t (k : Fin 3),
    len (surface.tri t k) <
      len (surface.tri t (nextIdx k)) + len (surface.tri t (nextIdx (nextIdx k)))
  /-- Nondegeneracy for each boundary polygon. -/
  bdry_nondeg : ∀ i (j : Fin (surface.bdry i).length),
    2 * len ((surface.bdry i)[j]) < ∑ k : Fin (surface.bdry i).length, len ((surface.bdry i)[k])

/-- The $i$-th boundary sample polygon of a sample polyhedron `S`. -/
def SamplePolyhedron.bdryPolygon {m : ℕ} (S : SamplePolyhedron m) (i : Fin m) : SamplePolygon where
  numEdges := (S.surface.bdry i).length
  numEdges_pos := List.length_pos_iff.mpr (S.surface.bdry_nonempty i)
  len j := S.len ((S.surface.bdry i)[j])
  len_pos j := S.len_pos _
  nondeg j := S.bdry_nondeg i j

@[simp, grind =]
theorem SamplePolyhedron.bdryPolygon_numEdges {m : ℕ} (S : SamplePolyhedron m) (i : Fin m) :
    (S.bdryPolygon i).numEdges = (S.surface.bdry i).length := rfl

@[simp, grind =]
theorem SamplePolyhedron.bdryPolygon_len {m : ℕ} (S : SamplePolyhedron m) (i : Fin m)
    (j : Fin (S.surface.bdry i).length) :
    (S.bdryPolygon i).len j = S.len ((S.surface.bdry i)[j]) := rfl

/-- The scheme of polyhedra $\mathbb{E}^S / \mathcal{E}$ (realizations up to translation),
consisting of edge maps $q : E \to \mathbb{E}$ satisfying the length, orientation-reversal,
triangle-closure, and 1-cycle closure conditions. -/
abbrev PolyhedronScheme {m : ℕ} (S : SamplePolyhedron m) : Type :=
  {q : Fin S.surface.numEdges → E3 //
    (∀ e, ⟪q e, q e⟫_ℝ = S.len e ^ 2) ∧
    (∀ e, q (S.surface.rev e) = -q e) ∧
    (∀ t, q (S.surface.tri t 0) + q (S.surface.tri t 1) + q (S.surface.tri t 2) = 0) ∧
    (∀ h : Fin S.surface.numEdges → ℤ, S.surface.IsOneCycle h → ∑ e, (h e : ℝ) • q e = 0)}

@[ext]
theorem PolyhedronScheme.ext {m : ℕ} {S : SamplePolyhedron m} {q₁ q₂ : PolyhedronScheme S}
    (h : ∀ e, q₁.1 e = q₂.1 e) : q₁ = q₂ := Subtype.ext (funext h)

@[simp, grind =]
theorem PolyhedronScheme.norm_apply {m : ℕ} {S : SamplePolyhedron m} (q : PolyhedronScheme S)
    (e : Fin S.surface.numEdges) : ‖q.1 e‖ = S.len e := by
  have hsq : ‖q.1 e‖ ^ 2 = S.len e ^ 2 := by rw [← real_inner_self_eq_norm_sq]; exact q.2.1 e
  exact (sq_eq_sq₀ (norm_nonneg _) (S.len_pos e).le).mp hsq

/-- Diagonal `SO3` action on `PolyhedronScheme S`. -/
instance instMulActionSO3PolyhedronScheme {m : ℕ} (S : SamplePolyhedron m) :
    MulAction SO3 (PolyhedronScheme S) where
  smul g q :=
    ⟨fun e ↦ so3Act g (q.1 e),
      fun e ↦ by rw [inner_so3Act]; exact q.2.1 e,
      fun e ↦ by dsimp only; rw [q.2.2.1 e, so3Act_neg],
      fun t ↦ by dsimp only; rw [← so3Act_add, ← so3Act_add, q.2.2.2.1 t, so3Act_zero],
      fun h hh ↦ by
        dsimp only
        have hsum : ∑ e, (h e : ℝ) • so3Act g (q.1 e) = so3Act g (∑ e, (h e : ℝ) • q.1 e) := by
          rw [so3Act_sum]; exact Finset.sum_congr rfl fun e _ ↦ (so3Act_smul g _ _).symm
        rw [hsum, q.2.2.2.2 h hh, so3Act_zero]⟩
  one_smul q := PolyhedronScheme.ext fun e ↦ so3Act_one (q.1 e)
  mul_smul g h q := PolyhedronScheme.ext fun e ↦ so3Act_mul g h (q.1 e)

@[simp, grind =]
theorem PolyhedronScheme.smul_apply {m : ℕ} {S : SamplePolyhedron m} (g : SO3)
    (q : PolyhedronScheme S) (e : Fin S.surface.numEdges) :
    (g • q).1 e = so3Act g (q.1 e) := rfl

/-- An edge map `q` belongs to the defining predicate of `PolyhedronScheme S` iff it arises as
the coboundary of a vertex realization `v : Fin S.surface.numVerts → E3` respecting all edge
lengths. -/
theorem polyhedronScheme_iff_exists_vertexMap {m : ℕ} (S : SamplePolyhedron m)
    (q : Fin S.surface.numEdges → E3) :
    ((∀ e, ⟪q e, q e⟫_ℝ = S.len e ^ 2) ∧
      (∀ e, q (S.surface.rev e) = -q e) ∧
      (∀ t, q (S.surface.tri t 0) + q (S.surface.tri t 1) + q (S.surface.tri t 2) = 0) ∧
      (∀ h : Fin S.surface.numEdges → ℤ, S.surface.IsOneCycle h → ∑ e, (h e : ℝ) • q e = 0)) ↔
    ∃ v : Fin S.surface.numVerts → E3,
      (∀ e, q e = v (S.surface.dst e) - v (S.surface.src e)) ∧
      (∀ e, dist (v (S.surface.src e)) (v (S.surface.dst e)) = S.len e) := by
  constructor
  · rintro ⟨hlen, hrev, _, hcyc⟩
    obtain ⟨v, hv⟩ := S.surface.exists_vertexMap_of_forall_isOneCycle hrev hcyc
    refine ⟨v, hv, fun e ↦ ?_⟩
    rw [dist_comm, dist_eq_norm, ← hv e]
    have hsq : ‖q e‖ ^ 2 = S.len e ^ 2 := by rw [← real_inner_self_eq_norm_sq]; exact hlen e
    exact (sq_eq_sq₀ (norm_nonneg _) (S.len_pos e).le).mp hsq
  · rintro ⟨v, hv, hdist⟩
    refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun t ↦ ?_, fun h hh ↦ ?_⟩
    · rw [real_inner_self_eq_norm_sq, hv e, ← dist_eq_norm, dist_comm, hdist e]
    · rw [hv (S.surface.rev e), hv e, S.surface.dst_rev, S.surface.src_rev, neg_sub]
    · have h01 : S.surface.dst (S.surface.tri t 0) = S.surface.src (S.surface.tri t 1) :=
        S.surface.tri_closed t 0
      have h12 : S.surface.dst (S.surface.tri t 1) = S.surface.src (S.surface.tri t 2) :=
        S.surface.tri_closed t 1
      have h20 : S.surface.dst (S.surface.tri t 2) = S.surface.src (S.surface.tri t 0) :=
        S.surface.tri_closed t 2
      rw [hv (S.surface.tri t 0), hv (S.surface.tri t 1), hv (S.surface.tri t 2), h01, h12, h20]
      abel
    · simp_rw [hv]; exact S.surface.isOneCycle_coboundary_sum_zero v hh

/-- The boundary map $\delta : \mathbb{E}^S / \mathcal{E} \to \mathbb{E}^{\mathbf{P}} / \mathcal{E}$
restricting a polyhedron realization to its boundary polygons. -/
def polyhedronBoundaryMap {m : ℕ} (S : SamplePolyhedron m) (q : PolyhedronScheme S) :
    MultiPolygonScheme S.bdryPolygon :=
  fun i ↦ ⟨fun j ↦ q.1 ((S.surface.bdry i)[j]), fun j ↦ q.2.1 ((S.surface.bdry i)[j]),
    S.surface.isOneCycle_bdry_sum_zero q.2.2.2.2 i⟩
@[simp, grind =] theorem polyhedronBoundaryMap_apply {m : ℕ} (S : SamplePolyhedron m)
    (q : PolyhedronScheme S) (i : Fin m) (j : Fin (S.surface.bdry i).length) :
    (polyhedronBoundaryMap S q i).1 j = q.1 ((S.surface.bdry i)[j]) := rfl
@[simp, grind =] theorem polyhedronBoundaryMap_smul {m : ℕ} (S : SamplePolyhedron m) (g : SO3)
    (q : PolyhedronScheme S) :
    polyhedronBoundaryMap S (g • q) = (fun _ : Fin m ↦ g) • polyhedronBoundaryMap S q :=
  funext fun _ ↦ PolygonScheme.ext fun _ ↦ rfl

/-- The moduli space of polyhedra $\mathbb{E}^S / \mathrm{Isom}^+ \mathbb{E}$,
defined as the $\mathrm{SO}(3)$-orbit quotient of `PolyhedronScheme S`. -/
def PolyhedronModuli {m : ℕ} (S : SamplePolyhedron m) : Type :=
  MulAction.orbitRel.Quotient SO3 (PolyhedronScheme S)

/-- Quotient projection from `PolyhedronScheme S` to `PolyhedronModuli S`. -/
def polyhedronModuliMk {m : ℕ} {S : SamplePolyhedron m} (q : PolyhedronScheme S) :
    PolyhedronModuli S := Quotient.mk (MulAction.orbitRel SO3 (PolyhedronScheme S)) q
@[simp, grind =] theorem polyhedronModuliMk_smul {m : ℕ} {S : SamplePolyhedron m} (g : SO3)
    (q : PolyhedronScheme S) :
    polyhedronModuliMk (g • q) = polyhedronModuliMk q := Quotient.sound ⟨g, rfl⟩

/-- The induced boundary map on moduli spaces from `PolyhedronModuli S` to
`MultiPolygonModuli S.bdryPolygon`. -/
def polyhedronModuliBoundaryMap {m : ℕ} (S : SamplePolyhedron m) :
    PolyhedronModuli S → MultiPolygonModuli S.bdryPolygon :=
  Quotient.lift (fun q ↦ multiPolygonModuliMk (polyhedronBoundaryMap S q)) fun _ _ h ↦ by
    rcases h with ⟨g, rfl⟩; rw [polyhedronBoundaryMap_smul, multiPolygonModuliMk_smul]
@[simp, grind =] theorem polyhedronModuliBoundaryMap_mk {m : ℕ} (S : SamplePolyhedron m)
    (q : PolyhedronScheme S) :
    polyhedronModuliBoundaryMap S (polyhedronModuliMk q) =
      multiPolygonModuliMk (polyhedronBoundaryMap S q) := rfl

end SamplePolyhedra

/-! ### 6. Orientable Domes, Cobordism, Rhombus Equivalence, and Glazyrin–Pak Conjecture -/

section DomesAndCobordism

/-- An indexed family of $m$ integral curves admits an *orientable dome* if there exist an
oriented genus-$m$ graph surface `S` and a unit-edge-length vertex realization `v` whose $i$-th
boundary component traces `γ i` (up to orientation reversal). -/
def HasOrientableDome {m : ℕ} {L : Fin m → ℕ} (γ : ∀ i : Fin m, IntegralCurve (L i)) : Prop :=
  ∃ (S : OrientedGraphSurface m) (v : Fin S.numVerts → E3),
    (∀ e : Fin S.numEdges, dist (v (S.src e)) (v (S.dst e)) = 1) ∧
    ∀ i : Fin m, ∃ (hlen : (S.bdry i).length = L i) (rev : Bool),
      ∀ j : Fin (L i),
        v (S.src ((S.bdry i)[hlen.symm ▸ j])) = (if rev then (γ i).reverse else γ i).vertex j

private theorem getElem_cast_eq {α : Type*} (l : List α) {a b : ℕ}
    (ha : l.length = a) (hab : a = b) (j : Fin b) :
    l[(ha.trans hab).symm ▸ j] = l[ha.symm ▸ (hab.symm ▸ j)] := by subst hab; rfl
private theorem revIdx_cast {a b : ℕ} (h : a = b) (j : Fin b) :
    h ▸ revIdx (h.symm ▸ j) = revIdx j := by subst h; rfl
private theorem eq_rec_symm_self {a b : ℕ} (h : a = b) (j : Fin b) :
    h ▸ (h.symm ▸ j) = j := by subst h; rfl
private theorem eq_rec_trans {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (k : Fin a) :
    h₂ ▸ (h₁ ▸ k) = (h₁.trans h₂) ▸ k := by subst h₁; subst h₂; rfl
private theorem curve_vertex_of_eq {m : ℕ} {L : Fin m → ℕ}
    (γ : ∀ i : Fin m, IntegralCurve (L i)) {a b : Fin m} (hab : a = b) (k : Fin (L a)) :
    (γ a).vertex k = (γ b).vertex (congrArg L hab ▸ k) := by subst hab; rfl

/-- Reindexing the boundary components of an orientable dome along an equivalence `e`. -/
theorem HasOrientableDome.of_equiv {m₁ m₂ : ℕ} {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ}
    {γ₁ : ∀ i : Fin m₁, IntegralCurve (L₁ i)} {γ₂ : ∀ i : Fin m₂, IntegralCurve (L₂ i)}
    (e : Fin m₁ ≃ Fin m₂) (hL : ∀ i, L₁ i = L₂ (e i))
    (hγ : ∀ i (j : Fin (L₁ i)), (γ₁ i).vertex j = (γ₂ (e i)).vertex (hL i ▸ j))
    (h : HasOrientableDome γ₁) : HasOrientableDome γ₂ := by
  rcases h with ⟨S, v, hunit, hbdry⟩
  let S' : OrientedGraphSurface m₂ :=
    { S with
      bdry := fun i ↦ S.bdry (e.symm i)
      bdry_nonempty := fun i ↦ S.bdry_nonempty (e.symm i)
      bdry_closed := fun i ↦ S.bdry_closed (e.symm i)
      oriented_edge_count := fun edge ↦ by
        have hsum : (∑ i : Fin m₂, ((S.bdry (e.symm i)).map S.rev).count edge) =
            ∑ i : Fin m₁, ((S.bdry i).map S.rev).count edge :=
          Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
        rw [hsum]; exact S.oriented_edge_count edge }
  refine ⟨S', v, hunit, fun i₂ ↦ ?_⟩
  obtain ⟨hlen, rev, hv⟩ := hbdry (e.symm i₂)
  have hLi : L₁ (e.symm i₂) = L₂ i₂ := (hL (e.symm i₂)).trans (congrArg L₂ (e.apply_symm_apply i₂))
  refine ⟨hlen.trans hLi, rev, fun j ↦ ?_⟩
  change v (S.src ((S.bdry (e.symm i₂))[(hlen.trans hLi).symm ▸ j])) = _
  rw [getElem_cast_eq (S.bdry (e.symm i₂)) hlen hLi j, hv (hLi.symm ▸ j)]
  have hγ' : ∀ k : Fin (L₁ (e.symm i₂)),
      (γ₁ (e.symm i₂)).vertex k = (γ₂ i₂).vertex (hLi ▸ k) := fun k ↦ by
    rw [hγ (e.symm i₂) k, curve_vertex_of_eq γ₂ (e.apply_symm_apply i₂),
      eq_rec_trans (hL (e.symm i₂)) (congrArg L₂ (e.apply_symm_apply i₂)) k]
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hγ' (hLi.symm ▸ j), eq_rec_symm_self hLi j]
  · simp only [↓reduceIte, IntegralCurve.reverse_vertex]
    rw [hγ' (revIdx (hLi.symm ▸ j)), revIdx_cast hLi j]

/-- Reversing the orientation of a single boundary component preserves `HasOrientableDome`. -/
theorem HasOrientableDome.reverse_component {m : ℕ} {L : Fin m → ℕ}
    (γ : ∀ i : Fin m, IntegralCurve (L i)) (i₀ : Fin m) (h : HasOrientableDome γ) :
    HasOrientableDome (fun i ↦ if i = i₀ then (γ i).reverse else γ i) := by
  classical
  rcases h with ⟨S, v, hunit, hbdry⟩
  refine ⟨S, v, hunit, fun i ↦ ?_⟩
  obtain ⟨hlen, rev, hv⟩ := hbdry i
  by_cases hi : i = i₀
  · refine ⟨hlen, !rev, fun j ↦ ?_⟩
    rw [hv j]; simp only [hi, ↓reduceIte]; cases rev <;> simp
  · refine ⟨hlen, rev, fun j ↦ ?_⟩
    simp only [hi, ↓reduceIte]; exact hv j

private theorem castAdd_ne_natAdd {a b : ℕ} (x : Fin a) (y : Fin b) :
    Fin.castAdd b x ≠ Fin.natAdd a y := by
  intro h; have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega

private theorem bdry_closed_map_eq {k₁ k₂ v₁ v₂ : ℕ} {L₁ : List (Fin k₁)} {L₂ : List (Fin k₂)}
    (fE : Fin k₁ → Fin k₂) (fV : Fin v₁ → Fin v₂) (hL : L₂ = L₁.map fE)
    (src₁ dst₁ : Fin k₁ → Fin v₁) (src₂ dst₂ : Fin k₂ → Fin v₂)
    (hsrc : ∀ e, src₂ (fE e) = fV (src₁ e)) (hdst : ∀ e, dst₂ (fE e) = fV (dst₁ e))
    (hclosed : ∀ j : Fin L₁.length, dst₁ (L₁[j]) = src₁ (L₁[nextIdx j]))
    (j : Fin L₂.length) :
    dst₂ (L₂[j]) = src₂ (L₂[nextIdx j]) := by
  subst hL
  have hlen : (L₁.map fE).length = L₁.length := List.length_map _
  have hj1 : j.1 < L₁.length := hlen ▸ j.2
  have hj2 : (nextIdx j).1 = (nextIdx ⟨j.1, hj1⟩).1 := by simp [nextIdx_val, hlen]
  have hget1 : (L₁.map fE)[j] = fE (L₁[(⟨j.1, hj1⟩ : Fin L₁.length)]) := List.getElem_map _
  have hget2 : (L₁.map fE)[nextIdx j] = fE (L₁[nextIdx ⟨j.1, hj1⟩]) := by
    change (L₁.map fE)[(nextIdx j).1] = fE L₁[(nextIdx ⟨j.1, hj1⟩).1]
    rw [List.getElem_map]
    exact congrArg fE (by simp only [hj2])
  rw [hget1, hget2, hdst, hsrc]; exact congrArg fV (hclosed ⟨j.1, hj1⟩)

private theorem count_map_revU_same {a b : ℕ} (L : List (Fin a)) (f : Fin a → Fin b)
    (hf : Function.Injective f) (revA : Fin a → Fin a) (revB : Fin b → Fin b)
    (hcomm : ∀ x, revB (f x) = f (revA x)) (e : Fin a) :
    ((L.map f).map revB).count (f e) = (L.map revA).count e := by
  rw [List.map_map, show revB ∘ f = f ∘ revA from funext hcomm, ← List.map_map]
  exact List.count_map_of_injective _ _ hf _

private theorem count_map_revU_disj {a c : ℕ} (L : List (Fin a)) (f : Fin a → Fin c)
    (revB : Fin c → Fin c) (y : Fin c) (hdisj : ∀ x, revB (f x) ≠ y) :
    ((L.map f).map revB).count y = 0 := by
  rw [List.count_eq_zero, List.mem_map]
  rintro ⟨x, hx, rfl⟩
  rw [List.mem_map] at hx; rcases hx with ⟨z, _, rfl⟩; exact hdisj z rfl

private def surfaceUnion {m₁ m₂ : ℕ} (S₁ : OrientedGraphSurface m₁)
    (S₂ : OrientedGraphSurface m₂) : OrientedGraphSurface (m₁ + m₂) :=
  let revU : Fin (S₁.numEdges + S₂.numEdges) → Fin (S₁.numEdges + S₂.numEdges) :=
    Fin.addCases (fun e₁ ↦ Fin.castAdd S₂.numEdges (S₁.rev e₁))
      (fun e₂ ↦ Fin.natAdd S₁.numEdges (S₂.rev e₂))
  let srcU : Fin (S₁.numEdges + S₂.numEdges) → Fin (S₁.numVerts + S₂.numVerts) :=
    Fin.addCases (fun e₁ ↦ Fin.castAdd S₂.numVerts (S₁.src e₁))
      (fun e₂ ↦ Fin.natAdd S₁.numVerts (S₂.src e₂))
  let dstU : Fin (S₁.numEdges + S₂.numEdges) → Fin (S₁.numVerts + S₂.numVerts) :=
    Fin.addCases (fun e₁ ↦ Fin.castAdd S₂.numVerts (S₁.dst e₁))
      (fun e₂ ↦ Fin.natAdd S₁.numVerts (S₂.dst e₂))
  let triU : Fin (S₁.numTris + S₂.numTris) → Fin 3 → Fin (S₁.numEdges + S₂.numEdges) :=
    Fin.addCases (fun t₁ k ↦ Fin.castAdd S₂.numEdges (S₁.tri t₁ k))
      (fun t₂ k ↦ Fin.natAdd S₁.numEdges (S₂.tri t₂ k))
  let bdryU : Fin (m₁ + m₂) → List (Fin (S₁.numEdges + S₂.numEdges)) :=
    Fin.addCases (fun i₁ ↦ (S₁.bdry i₁).map (Fin.castAdd S₂.numEdges))
      (fun i₂ ↦ (S₂.bdry i₂).map (Fin.natAdd S₁.numEdges))
  { numVerts := S₁.numVerts + S₂.numVerts
    numEdges := S₁.numEdges + S₂.numEdges
    rev := revU
    rev_rev := Fin.addCases (fun e₁ ↦ by simp [revU, S₁.rev_rev])
      (fun e₂ ↦ by simp [revU, S₂.rev_rev])
    rev_ne := Fin.addCases
      (fun e₁ h ↦ by
        simp only [revU, Fin.addCases_left] at h; exact S₁.rev_ne e₁ (Fin.castAdd_injective _ _ h))
      (fun e₂ h ↦ by
        simp only [revU, Fin.addCases_right] at h; exact S₂.rev_ne e₂ (Fin.natAdd_injective _ _ h))
    src := srcU
    dst := dstU
    src_rev := Fin.addCases (fun e₁ ↦ by simp [revU, srcU, dstU, S₁.src_rev])
      (fun e₂ ↦ by simp [revU, srcU, dstU, S₂.src_rev])
    numTris := S₁.numTris + S₂.numTris
    tri := triU
    tri_closed := fun t k ↦ Fin.addCases (fun t₁ ↦ by simp [triU, srcU, dstU, S₁.tri_closed])
      (fun t₂ ↦ by simp [triU, srcU, dstU, S₂.tri_closed]) t
    bdry := bdryU
    bdry_nonempty := Fin.addCases (fun i₁ ↦ by simpa [bdryU] using S₁.bdry_nonempty i₁)
      (fun i₂ ↦ by simpa [bdryU] using S₂.bdry_nonempty i₂)
    bdry_closed := Fin.addCases
      (fun i₁ j ↦ bdry_closed_map_eq (Fin.castAdd S₂.numEdges) (Fin.castAdd S₂.numVerts)
        (Fin.addCases_left i₁) S₁.src S₁.dst srcU dstU
        (fun e₁ ↦ Fin.addCases_left e₁) (fun e₁ ↦ Fin.addCases_left e₁) (S₁.bdry_closed i₁) j)
      (fun i₂ j ↦ bdry_closed_map_eq (Fin.natAdd S₁.numEdges) (Fin.natAdd S₁.numVerts)
        (Fin.addCases_right i₂) S₂.src S₂.dst srcU dstU
        (fun e₂ ↦ Fin.addCases_right e₂) (fun e₂ ↦ Fin.addCases_right e₂) (S₂.bdry_closed i₂) j)
    oriented_edge_count := Fin.addCases
      (fun e₁ ↦ by
        rw [Fin.sum_univ_add, Fin.sum_univ_add]
        simp only [triU, bdryU, Fin.addCases_left, Fin.addCases_right]
        have ht1 : ∀ t₁, (∑ k : Fin 3, if Fin.castAdd S₂.numEdges (S₁.tri t₁ k) =
            Fin.castAdd S₂.numEdges e₁ then 1 else 0) =
            ∑ k : Fin 3, if S₁.tri t₁ k = e₁ then 1 else 0 := fun _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by simp [(Fin.castAdd_injective _ _).eq_iff]
        have ht2 : ∀ t₂, (∑ k : Fin 3, if Fin.natAdd S₁.numEdges (S₂.tri t₂ k) =
            Fin.castAdd S₂.numEdges e₁ then 1 else 0) = 0 := fun _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [(castAdd_ne_natAdd e₁ _).symm]
        rw [Finset.sum_congr rfl fun t₁ _ ↦ ht1 t₁, Finset.sum_eq_zero fun t₂ _ ↦ ht2 t₂, add_zero,
          Finset.sum_congr rfl fun i₁ _ ↦ count_map_revU_same (S₁.bdry i₁) (Fin.castAdd S₂.numEdges)
            (Fin.castAdd_injective _ _) S₁.rev revU (fun x ↦ Fin.addCases_left x) e₁,
          Finset.sum_eq_zero fun i₂ _ ↦ count_map_revU_disj (S₂.bdry i₂) (Fin.natAdd S₁.numEdges)
            revU (Fin.castAdd S₂.numEdges e₁) (fun x ↦ by
              rw [show revU (Fin.natAdd S₁.numEdges x) = Fin.natAdd S₁.numEdges (S₂.rev x) from
                Fin.addCases_right x]; exact (castAdd_ne_natAdd e₁ _).symm), add_zero]
        exact S₁.oriented_edge_count e₁)
      (fun e₂ ↦ by
        rw [Fin.sum_univ_add, Fin.sum_univ_add]
        simp only [triU, bdryU, Fin.addCases_left, Fin.addCases_right]
        have ht1 : ∀ t₁, (∑ k : Fin 3, if Fin.castAdd S₂.numEdges (S₁.tri t₁ k) =
            Fin.natAdd S₁.numEdges e₂ then 1 else 0) = 0 := fun _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [castAdd_ne_natAdd _ e₂]
        have ht2 : ∀ t₂, (∑ k : Fin 3, if Fin.natAdd S₁.numEdges (S₂.tri t₂ k) =
            Fin.natAdd S₁.numEdges e₂ then 1 else 0) =
            ∑ k : Fin 3, if S₂.tri t₂ k = e₂ then 1 else 0 := fun _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by simp [(Fin.natAdd_injective _ _).eq_iff]
        rw [Finset.sum_eq_zero fun t₁ _ ↦ ht1 t₁, Finset.sum_congr rfl fun t₂ _ ↦ ht2 t₂, zero_add,
          Finset.sum_eq_zero fun i₁ _ ↦ count_map_revU_disj (S₁.bdry i₁) (Fin.castAdd S₂.numEdges)
            revU (Fin.natAdd S₁.numEdges e₂) (fun x ↦ by
              rw [show revU (Fin.castAdd S₂.numEdges x) = Fin.castAdd S₂.numEdges (S₁.rev x) from
                Fin.addCases_left x]; exact castAdd_ne_natAdd _ e₂),
          Finset.sum_congr rfl fun i₂ _ ↦ count_map_revU_same (S₂.bdry i₂) (Fin.natAdd S₁.numEdges)
            (Fin.natAdd_injective _ _) S₂.rev revU (fun x ↦ Fin.addCases_right x) e₂, zero_add]
        exact S₂.oriented_edge_count e₂) }

private theorem fin_val_eq_rec {a b : ℕ} (h : a = b) (j : Fin a) : (h ▸ j : Fin b).1 = j.1 := by
  subst h; rfl

private theorem getElem_map_cast {α β : Type*} {l₁ : List α} {l₂ : List β} {f : α → β}
    (hmap : l₂ = l₁.map f) {n : ℕ} (hlen : l₁.length = n) (hlen' : l₂.length = n) (j : Fin n) :
    l₂[hlen'.symm ▸ j] = f (l₁[hlen.symm ▸ j]) := by
  subst hmap; subst hlen; change (l₁.map f)[(hlen'.symm ▸ j).1] = f l₁[j.1]
  rw [List.getElem_map]; exact congrArg f (by simp only [fin_val_eq_rec hlen'.symm j])

/-- Combined length tuple for the disjoint union of two indexed curve families. -/
def unionLengths {m₁ m₂ : ℕ} (L₁ : Fin m₁ → ℕ) (L₂ : Fin m₂ → ℕ) (i : Fin (m₁ + m₂)) : ℕ :=
  if h : i.1 < m₁ then L₁ ⟨i.1, h⟩ else L₂ ⟨i.1 - m₁, by omega⟩

/-- Combined curve family for the disjoint union of two indexed curve families. -/
def unionCurves {m₁ m₂ : ℕ} {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ}
    (γ₁ : ∀ i : Fin m₁, IntegralCurve (L₁ i)) (γ₂ : ∀ i : Fin m₂, IntegralCurve (L₂ i))
    (i : Fin (m₁ + m₂)) : IntegralCurve (unionLengths L₁ L₂ i) :=
  if h : i.1 < m₁ then
    (show unionLengths L₁ L₂ i = L₁ ⟨i.1, h⟩ from dite_eq_left h).symm ▸ γ₁ ⟨i.1, h⟩
  else
    (show unionLengths L₁ L₂ i = L₂ ⟨i.1 - m₁, by omega⟩ from dite_eq_right h).symm ▸
      γ₂ ⟨i.1 - m₁, by omega⟩

private theorem curve_vertex_cast {a b : ℕ} (h : a = b) (γ : IntegralCurve b) (rev : Bool)
    (j : Fin a) :
    (if rev then (h.symm ▸ γ : IntegralCurve a).reverse else (h.symm ▸ γ)).vertex j =
      (if rev then γ.reverse else γ).vertex (h ▸ j) := by
  subst h; rfl

/-- Disjoint union of two families of integral curves, each admitting an orientable dome,
admits an orientable dome. -/
theorem HasOrientableDome.union {m₁ m₂ : ℕ} {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ}
    {γ₁ : ∀ i : Fin m₁, IntegralCurve (L₁ i)} {γ₂ : ∀ i : Fin m₂, IntegralCurve (L₂ i)}
    (h₁ : HasOrientableDome γ₁) (h₂ : HasOrientableDome γ₂) :
    HasOrientableDome (unionCurves γ₁ γ₂) := by
  rcases h₁ with ⟨S₁, v₁, hunit₁, hbdry₁⟩
  rcases h₂ with ⟨S₂, v₂, hunit₂, hbdry₂⟩
  let S := surfaceUnion S₁ S₂
  let v : Fin S.numVerts → E3 := Fin.addCases v₁ v₂
  refine ⟨S, v, ?_, fun i ↦ ?_⟩
  · exact Fin.addCases (fun e₁ ↦ by simp [S, v, surfaceUnion, hunit₁])
      (fun e₂ ↦ by simp [S, v, surfaceUnion, hunit₂])
  · by_cases hi : i.1 < m₁
    · let i₁ : Fin m₁ := ⟨i.1, hi⟩
      have hL : unionLengths L₁ L₂ i = L₁ i₁ := dite_eq_left hi
      obtain ⟨hlen, rev, hv⟩ := hbdry₁ i₁
      have hmap : S.bdry i = (S₁.bdry i₁).map (Fin.castAdd S₂.numEdges) := by
        rw [show i = Fin.castAdd m₂ i₁ from Fin.ext rfl]; simp [S, surfaceUnion]
      have hlen' : (S.bdry i).length = unionLengths L₁ L₂ i := by
        have hm : (S.bdry i).length = ((S₁.bdry i₁).map (Fin.castAdd S₂.numEdges)).length :=
          congrArg List.length hmap
        rw [hm, List.length_map, hlen, hL]
      refine ⟨hlen', rev, fun j ↦ ?_⟩
      have he : (S.bdry i)[hlen'.symm ▸ j] =
          Fin.castAdd S₂.numEdges ((S₁.bdry i₁)[(hlen.trans hL.symm).symm ▸ j]) :=
        getElem_map_cast hmap (hlen.trans hL.symm) hlen' j
      have hsrc : v (S.src ((S.bdry i)[hlen'.symm ▸ j])) =
          v₁ (S₁.src ((S₁.bdry i₁)[(hlen.trans hL.symm).symm ▸ j])) := by
        have := congrArg (fun x : Fin S.numEdges ↦ v (S.src x)) he
        simpa [S, v, surfaceUnion] using this
      rw [hsrc, getElem_cast_eq (S₁.bdry i₁) hlen hL.symm j, hv (hL ▸ j)]
      simp only [unionCurves, hi, ↓reduceDIte]
      exact (curve_vertex_cast hL (γ₁ i₁) rev j).symm
    · let i₂ : Fin m₂ := ⟨i.1 - m₁, by omega⟩
      have hL : unionLengths L₁ L₂ i = L₂ i₂ := dite_eq_right hi
      obtain ⟨hlen, rev, hv⟩ := hbdry₂ i₂
      have hmap : S.bdry i = (S₂.bdry i₂).map (Fin.natAdd S₁.numEdges) := by
        rw [show i = Fin.natAdd m₁ i₂ from Fin.ext (by dsimp [i₂]; omega)]; simp [S, surfaceUnion]
      have hlen' : (S.bdry i).length = unionLengths L₁ L₂ i := by
        have hm : (S.bdry i).length = ((S₂.bdry i₂).map (Fin.natAdd S₁.numEdges)).length :=
          congrArg List.length hmap
        rw [hm, List.length_map, hlen, hL]
      refine ⟨hlen', rev, fun j ↦ ?_⟩
      have he : (S.bdry i)[hlen'.symm ▸ j] =
          Fin.natAdd S₁.numEdges ((S₂.bdry i₂)[(hlen.trans hL.symm).symm ▸ j]) :=
        getElem_map_cast hmap (hlen.trans hL.symm) hlen' j
      have hsrc : v (S.src ((S.bdry i)[hlen'.symm ▸ j])) =
          v₂ (S₂.src ((S₂.bdry i₂)[(hlen.trans hL.symm).symm ▸ j])) := by
        have := congrArg (fun x : Fin S.numEdges ↦ v (S.src x)) he
        simpa [S, v, surfaceUnion] using this
      rw [hsrc, getElem_cast_eq (S₂.bdry i₂) hlen hL.symm j, hv (hL ▸ j)]
      simp only [unionCurves, hi, ↓reduceDIte]
      exact (curve_vertex_cast hL (γ₂ i₂) rev j).symm

/-- Two integral curves $\gamma$ and $\eta$ are *orientably cobordant* if there is an orientable
dome over $\gamma \cup \eta$. -/
def AreOrientablyCobordant {n₁ n₂ : ℕ} (γ : IntegralCurve n₁) (η : IntegralCurve n₂) : Prop :=
  HasOrientableDome (m := 2) (L := ![n₁, n₂])
    (fun i ↦ match i with | ⟨0, _⟩ => γ | ⟨1, _⟩ => η)

/-- An integral curve $\gamma$ is *orientably cobordant to the unit rhombi*
$\rho_0, \dots, \rho_{k-1}$ if there is an orientable dome over
$\gamma \cup \rho_0 \cup \dots \cup \rho_{k-1}$. -/
def IsOrientablyCobordantToRhombi {n : ℕ} (γ : IntegralCurve n) (k : ℕ)
    (ρ : Fin k → UnitRhombus) : Prop :=
  HasOrientableDome (m := k + 1)
    (L := fun i ↦ match i with | ⟨0, _⟩ => n | ⟨_ + 1, _⟩ => 4)
    (fun i ↦ match i with | ⟨0, _⟩ => γ | ⟨j + 1, h⟩ => ρ ⟨j, Nat.lt_of_succ_lt_succ h⟩)

/-- Two integral curves $\gamma$ and $\eta$ are *orientably rhombus equivalent* using $k$ rhombi
if there exist unit rhombi $\rho_0, \dots, \rho_{k-1}$ and an orientable dome over
$\gamma \cup \eta \cup \rho_0 \cup \dots \cup \rho_{k-1}$. -/
def IsOrientablyRhombusEquiv {n₁ n₂ : ℕ} (k : ℕ) (γ : IntegralCurve n₁)
    (η : IntegralCurve n₂) : Prop :=
  ∃ ρ : Fin k → UnitRhombus,
    HasOrientableDome (m := k + 2)
      (L := fun i ↦ match i with | ⟨0, _⟩ => n₁ | ⟨1, _⟩ => n₂ | ⟨_ + 2, _⟩ => 4)
      (fun i ↦ match i with
        | ⟨0, _⟩ => γ
        | ⟨1, _⟩ => η
        | ⟨j + 2, h⟩ => ρ ⟨j, by omega⟩)

/-- The orientable version of the Glazyrin–Pak conjecture: every nonempty integral curve is
orientably cobordant to a single unit rhombus. -/
def OrientableGlazyrinPakConjecture : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ γ : IntegralCurve n, ∃ ρ : UnitRhombus, AreOrientablyCobordant γ ρ

end DomesAndCobordism

/-! ### 7. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- An equilateral unit triangle in the $xy$-plane with vertices
$(0, 0, 0)$, $(1, 0, 0)$, and $(1/2, \sqrt{3}/2, 0)$. -/
noncomputable def unitTriangle : IntegralCurve 3 where
  vertex i := match i with
    | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0, 0]
    | ⟨1, _⟩ => WithLp.toLp 2 ![1, 0, 0]
    | ⟨2, _⟩ => WithLp.toLp 2 ![1 / 2, √3 / 2, 0]
  unit_edge i := by
    have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases i
    · rw [EuclideanSpace.dist_eq]; simp [nextIdx, Fin.sum_univ_three]
    · rw [EuclideanSpace.dist_eq]
      have h : dist (1 : ℝ) (1 / 2) ^ 2 + dist (0 : ℝ) (√3 / 2) ^ 2 + dist (0 : ℝ) 0 ^ 2 = 1 := by
        rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
        nlinarith [sq_abs (1 - 1 / 2 : ℝ), sq_abs (0 - √3 / 2 : ℝ)]
      simpa [nextIdx, Fin.sum_univ_three] using congrArg Real.sqrt h
    · rw [EuclideanSpace.dist_eq]
      have h : dist (1 / 2 : ℝ) 0 ^ 2 + dist (√3 / 2 : ℝ) 0 ^ 2 + dist (0 : ℝ) 0 ^ 2 = 1 := by
        rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
        nlinarith [sq_abs (1 / 2 - 0 : ℝ), sq_abs (√3 / 2 - 0 : ℝ)]
      simpa [nextIdx, Fin.sum_univ_three] using congrArg Real.sqrt h

/-- The standard unit square in the $xy$-plane with vertices
$(0, 0, 0)$, $(1, 0, 0)$, $(1, 1, 0)$, and $(0, 1, 0)$. -/
def unitSquare : UnitRhombus where
  vertex i := match i with
    | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0, 0] | ⟨1, _⟩ => WithLp.toLp 2 ![1, 0, 0]
    | ⟨2, _⟩ => WithLp.toLp 2 ![1, 1, 0] | ⟨3, _⟩ => WithLp.toLp 2 ![0, 1, 0]
  unit_edge i := by
    fin_cases i <;> (rw [EuclideanSpace.dist_eq]; simp [nextIdx, Fin.sum_univ_three])

private def singleTriangleSurface : OrientedGraphSurface 1 where
  numVerts := 3; numEdges := 6; numTris := 1
  rev e := ⟨(e.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩
  rev_rev e := by fin_cases e <;> decide
  rev_ne e := by fin_cases e <;> decide
  src e := match e with
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 0
  dst e := match e with
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 2
  src_rev e := by fin_cases e <;> decide
  tri _ k := match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
  tri_closed t k := by fin_cases t; fin_cases k <;> decide
  bdry _ := [0, 1, 2]
  bdry_nonempty _ := by decide
  bdry_closed i j := by fin_cases i; fin_cases j <;> decide
  oriented_edge_count e := by fin_cases e <;> decide

/-- Concrete non-vacuity witness: `unitTriangle` admits a single-triangle orientable dome. -/
theorem hasOrientableDome_unitTriangle :
    HasOrientableDome (m := 1) (L := fun _ ↦ 3) (fun _ ↦ unitTriangle) := by
  refine ⟨singleTriangleSurface, unitTriangle.vertex, fun e ↦ ?_, fun i ↦ ⟨rfl, false, fun j ↦ ?_⟩⟩
  · fin_cases e
    · exact unitTriangle.unit_edge 0
    · exact unitTriangle.unit_edge 1
    · exact unitTriangle.unit_edge 2
    · rw [dist_comm]; exact unitTriangle.unit_edge 0
    · rw [dist_comm]; exact unitTriangle.unit_edge 1
    · rw [dist_comm]; exact unitTriangle.unit_edge 2
  · fin_cases i; fin_cases j <;> rfl

/-- Concrete non-vacuity witness: `PolygonScheme rhombusSamplePolygon` is nonempty. -/
theorem nonempty_polygonScheme_rhombus : Nonempty (PolygonScheme rhombusSamplePolygon) :=
  ⟨unitSquare.toPolygonScheme (by omega)⟩

end Witnesses

end Papers.arxiv_2408_02517
