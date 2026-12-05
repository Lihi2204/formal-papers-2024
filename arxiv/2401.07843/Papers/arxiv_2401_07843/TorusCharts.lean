module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supriyo Jana, "Characterization and
   dynamics of certain classes of polynomial vector fields on the torus", arXiv:2401.07843,
   https://arxiv.org/abs/2401.07843, DOI: https://doi.org/10.1016/j.jmaa.2024.128875. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.DarbouxIntegrability.Algebraic
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.CompactFlows
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.FirstIntegrals
public import Papers.arxiv_2401_07843.Defs

/-!
# Parallel Circles, Upper/Lower Torus Charts, and Planar Pushforwards

Parallel planes and parallel circles on $\mathbb{T}^2_a$, open upper and lower half-torus
projections onto the planar annulus $M \subset \mathbb{R}^2$, planar pushforwards of polynomial
vector fields, and isolated singular points on subsets of $\mathbb{R}^n$ for Supriyo Jana,
*"Characterization and dynamics of certain classes of polynomial vector fields on the torus"*
(`arXiv:2401.07843`, `manuscript_rev2.tex`).

## Main declarations

* `Papers.arxiv_2401_07843.parallelPlanePoly`, `Papers.arxiv_2401_07843.parallelPlaneSet`,
  `Papers.arxiv_2401_07843.IsInvariantParallelPlane`,
  `Papers.arxiv_2401_07843.IsInvariantParallelPlaneSet`: invariant horizontal parallel planes
  `{z - k = 0}`.
* `Papers.arxiv_2401_07843.parallelCircle`, `Papers.arxiv_2401_07843.topParallel`,
  `Papers.arxiv_2401_07843.bottomParallel`, `Papers.arxiv_2401_07843.IsInvariantParallel`:
  parallel circles on `torusSet a` and invariant parallels.
* `Papers.arxiv_2401_07843.upperHalfTorus`, `Papers.arxiv_2401_07843.lowerHalfTorus`,
  `Papers.arxiv_2401_07843.torusAnnulus`, `Papers.arxiv_2401_07843.projXY`,
  `Papers.arxiv_2401_07843.liftUpper`, `Papers.arxiv_2401_07843.liftLower`,
  `Papers.arxiv_2401_07843.pushforwardUpper`, `Papers.arxiv_2401_07843.pushforwardLower`:
  upper/lower half-torus coordinate charts and planar vector-field pushforwards.
* `Papers.arxiv_2401_07843.IsIsolatedSingularPtOn`: isolated singular points of a vector field
  restricted to a subset of `EuclideanSpace ℝ (Fin n)`.

## Source correspondence

Corresponds to `manuscript_rev2.tex` (`arXiv:2401.07843`,
Sections 3, 5B, and 6):
* Parallels and invariance: L234–236, L650–673.
* Isolated singular points, upper/lower half-torus projections, and planar pushforwards: L704–730.

## Formalization Notes

None.

Developed under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_07843

open MvPolynomial
open PaperLib
open PaperLib.MvPolynomial
open scoped Topology

/-! ### 1. Parallel Planes and Parallels on $\mathbb{T}^2_a$ -/

section Parallels

/-- Linear polynomial `z - k` defining a parallel plane orthogonal to the `z`-axis. -/
noncomputable def parallelPlanePoly (k : ℝ) : MvPolynomial (Fin 3) ℝ := X 2 - C k

/-- Definitional expansion of `parallelPlanePoly`. -/
theorem parallelPlanePoly_def (k : ℝ) : parallelPlanePoly k = X 2 - C k := by rfl

@[simp, grind =]
theorem evalEuclidean_parallelPlanePoly (k : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    MvPolynomial.evalEuclidean (parallelPlanePoly k) p = p 2 - k := by simp [parallelPlanePoly_def]

/-- The parallel plane `{p ∈ ℝ³ | p₂ - k = 0}` orthogonal to the `z`-axis. -/
def parallelPlaneSet (k : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 2 - k = 0}

/-- Definitional expansion of `parallelPlaneSet`. -/
theorem parallelPlaneSet_def (k : ℝ) : parallelPlaneSet k = {p | p 2 - k = 0} := by rfl

@[simp, grind =]
theorem mem_parallelPlaneSet_iff {k : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ parallelPlaneSet k ↔ p 2 - k = 0 := by rfl

/-- Two parallel planes `parallelPlaneSet k₁` and `parallelPlaneSet k₂` coincide if and only if
`k₁ = k₂`. -/
theorem parallelPlaneSet_inj {k₁ k₂ : ℝ} :
    parallelPlaneSet k₁ = parallelPlaneSet k₂ ↔ k₁ = k₂ := by
  constructor
  · intro heq
    have hmem2 : (!₂[0, 0, k₁] : EuclideanSpace ℝ (Fin 3)) ∈ parallelPlaneSet k₂ :=
      heq ▸ show (!₂[0, 0, k₁] : EuclideanSpace ℝ (Fin 3)) 2 - k₁ = 0 by simp
    rw [mem_parallelPlaneSet_iff] at hmem2; simp at hmem2; linarith
  · rintro rfl; rfl

/-- Parameter-level predicate that `{z - k = 0}` is an invariant parallel plane for `χ`. -/
def IsInvariantParallelPlane (χ : Fin 3 → MvPolynomial (Fin 3) ℝ) (k : ℝ) : Prop :=
  ∃ K, MvPolynomial.HasCofactor χ (parallelPlanePoly k) K

/-- Definitional expansion of `IsInvariantParallelPlane`. -/
theorem isInvariantParallelPlane_def (χ : Fin 3 → MvPolynomial (Fin 3) ℝ) (k : ℝ) :
    IsInvariantParallelPlane χ k =
      ∃ K, MvPolynomial.HasCofactor χ (parallelPlanePoly k) K := by rfl

@[simp, grind =]
theorem isInvariantParallelPlane_iff {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} {k : ℝ} :
    IsInvariantParallelPlane χ k ↔
      ∃ K, MvPolynomial.HasCofactor χ (parallelPlanePoly k) K := by rfl

/-- `{z - k = 0}` is an invariant parallel plane for `χ` if and only if `z - k` divides the third
component `χ 2`. -/
theorem isInvariantParallelPlane_iff_dvd {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} {k : ℝ} :
    IsInvariantParallelPlane χ k ↔ parallelPlanePoly k ∣ χ 2 := by
  rw [isInvariantParallelPlane_iff]
  simp only [MvPolynomial.hasCofactor_iff, parallelPlanePoly_def, map_sub, mkDerivation_X,
    ← algebraMap_eq, Derivation.map_algebraMap, sub_zero]
  exact ⟨fun ⟨K, hK⟩ ↦ ⟨K, by rw [hK, mul_comm]⟩, fun ⟨K, hK⟩ ↦ ⟨K, by rw [hK, mul_comm]⟩⟩

/-- Set-level predicate that `H ⊆ ℝ³` is an invariant parallel plane for `χ`. -/
def IsInvariantParallelPlaneSet (χ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (H : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ k : ℝ, H = parallelPlaneSet k ∧ IsInvariantParallelPlane χ k

/-- Definitional expansion of `IsInvariantParallelPlaneSet`. -/
theorem isInvariantParallelPlaneSet_def (χ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (H : Set (EuclideanSpace ℝ (Fin 3))) :
    IsInvariantParallelPlaneSet χ H =
      (∃ k : ℝ, H = parallelPlaneSet k ∧ IsInvariantParallelPlane χ k) := by rfl

@[simp, grind =]
theorem isInvariantParallelPlaneSet_iff {χ : Fin 3 → MvPolynomial (Fin 3) ℝ}
    {H : Set (EuclideanSpace ℝ (Fin 3))} :
    IsInvariantParallelPlaneSet χ H ↔
      ∃ k : ℝ, H = parallelPlaneSet k ∧ IsInvariantParallelPlane χ k := by rfl

/-- A single parallel circle on `torusSet a` at height `z = k` (`sgn = true` for the outer circle
`x² + y² = a² + √(1 - k²)`, `sgn = false` for the inner circle `x² + y² = a² - √(1 - k²)`). -/
def parallelCircle (a k : ℝ) (sgn : Bool) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ torusSet a | p 2 = k ∧
    p 0 ^ 2 + p 1 ^ 2 =
      if sgn then a ^ 2 + Real.sqrt (1 - k ^ 2) else a ^ 2 - Real.sqrt (1 - k ^ 2)}

/-- Definitional expansion of `parallelCircle`. -/
theorem parallelCircle_def (a k : ℝ) (sgn : Bool) :
    parallelCircle a k sgn =
      {p ∈ torusSet a | p 2 = k ∧
        p 0 ^ 2 + p 1 ^ 2 =
          if sgn then a ^ 2 + Real.sqrt (1 - k ^ 2) else a ^ 2 - Real.sqrt (1 - k ^ 2)} := by rfl

@[simp, grind =]
theorem mem_parallelCircle_iff {a k : ℝ} {sgn : Bool} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ parallelCircle a k sgn ↔
      p ∈ torusSet a ∧ p 2 = k ∧
        p 0 ^ 2 + p 1 ^ 2 =
          if sgn then a ^ 2 + Real.sqrt (1 - k ^ 2) else a ^ 2 - Real.sqrt (1 - k ^ 2) := by rfl

/-- The top parallel `{p ∈ torusSet a | p 2 = 1}`. -/
def topParallel (a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {p ∈ torusSet a | p 2 = 1}

/-- The bottom parallel `{p ∈ torusSet a | p 2 = -1}`. -/
def bottomParallel (a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {p ∈ torusSet a | p 2 = -1}

@[simp, grind =]
theorem mem_topParallel_iff {a : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ topParallel a ↔ p ∈ torusSet a ∧ p 2 = 1 := by rfl

@[simp, grind =]
theorem mem_bottomParallel_iff {a : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ bottomParallel a ↔ p ∈ torusSet a ∧ p 2 = -1 := by rfl

/-- `topParallel a` equals `parallelCircle a 1 sgn` for both signs `sgn`. -/
theorem topParallel_eq_parallelCircle (a : ℝ) (sgn : Bool) :
    topParallel a = parallelCircle a 1 sgn := by
  ext p
  simp only [mem_topParallel_iff, mem_parallelCircle_iff, mem_torusSet_iff, one_pow, sub_self,
    Real.sqrt_zero, add_zero, sub_zero, ite_self]
  refine ⟨fun ⟨hp, hp2⟩ ↦ ⟨hp, hp2, ?_⟩, fun ⟨hp, hp2, _⟩ ↦ ⟨hp, hp2⟩⟩
  rw [hp2] at hp; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))

/-- `bottomParallel a` equals `parallelCircle a (-1) sgn` for both signs `sgn`. -/
theorem bottomParallel_eq_parallelCircle (a : ℝ) (sgn : Bool) :
    bottomParallel a = parallelCircle a (-1) sgn := by
  ext p
  simp only [mem_bottomParallel_iff, mem_parallelCircle_iff, mem_torusSet_iff, neg_sq, one_pow,
    sub_self, Real.sqrt_zero, add_zero, sub_zero, ite_self]
  refine ⟨fun ⟨hp, hp2⟩ ↦ ⟨hp, hp2, ?_⟩, fun ⟨hp, hp2, _⟩ ↦ ⟨hp, hp2⟩⟩
  rw [hp2] at hp; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))

/-- A subset `Γ ⊆ ℝ³` is an invariant parallel of `χ` on `torusSet a` if it is a parallel circle
cut out by an invariant parallel plane `{z - k = 0}` with `k ∈ [-1, 1]`. -/
def IsInvariantParallel (a : ℝ) (χ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ k ∈ Set.Icc (-1 : ℝ) 1, IsInvariantParallelPlane χ k ∧ ∃ sgn : Bool, Γ = parallelCircle a k sgn

/-- Definitional expansion of `IsInvariantParallel`. -/
theorem isInvariantParallel_def (a : ℝ) (χ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 3))) :
    IsInvariantParallel a χ Γ =
      (∃ k ∈ Set.Icc (-1 : ℝ) 1, IsInvariantParallelPlane χ k ∧
        ∃ sgn : Bool, Γ = parallelCircle a k sgn) := by rfl

@[simp, grind =]
theorem isInvariantParallel_iff {a : ℝ} {χ : Fin 3 → MvPolynomial (Fin 3) ℝ}
    {Γ : Set (EuclideanSpace ℝ (Fin 3))} :
    IsInvariantParallel a χ Γ ↔
      ∃ k ∈ Set.Icc (-1 : ℝ) 1, IsInvariantParallelPlane χ k ∧
        ∃ sgn : Bool, Γ = parallelCircle a k sgn := by rfl

end Parallels

/-! ### 2. Upper/Lower Torus Projections, Planar Pushforwards, and Isolated Singularities -/

section PlanarProjections

/-- The open upper half-torus `{p ∈ torusSet a | 0 < p 2}`. -/
def upperHalfTorus (a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {p ∈ torusSet a | 0 < p 2}

@[simp, grind =]
theorem mem_upperHalfTorus_iff {a : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ upperHalfTorus a ↔ p ∈ torusSet a ∧ 0 < p 2 := by rfl

/-- The open lower half-torus `{p ∈ torusSet a | p 2 < 0}`. -/
def lowerHalfTorus (a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {p ∈ torusSet a | p 2 < 0}

@[simp, grind =]
theorem mem_lowerHalfTorus_iff {a : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ lowerHalfTorus a ↔ p ∈ torusSet a ∧ p 2 < 0 := by rfl

/-- The open planar annulus `{x ∈ ℝ² | a² - 1 < x₀² + x₁² < a² + 1}`. -/
def torusAnnulus (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | a ^ 2 - 1 < x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 < a ^ 2 + 1}

@[simp, grind =]
theorem mem_torusAnnulus_iff {a : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ torusAnnulus a ↔ a ^ 2 - 1 < x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 < a ^ 2 + 1 := by rfl

/-- The planar annulus `torusAnnulus a` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_torusAnnulus (a : ℝ) : IsOpen (torusAnnulus a) :=
  isOpen_Ioo.preimage (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2))

/-- Orthogonal projection `(x, y, z) ↦ (x, y)` from `ℝ³` to `ℝ²`. -/
def projXY (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) := !₂[p 0, p 1]

@[simp, grind =]
theorem projXY_zero (p : EuclideanSpace ℝ (Fin 3)) : projXY p 0 = p 0 := by rfl

@[simp, grind =]
theorem projXY_one (p : EuclideanSpace ℝ (Fin 3)) : projXY p 1 = p 1 := by rfl

/-- Upper half-torus section `(x, y) ↦ (x, y, √(1 - (x² + y² - a²)²))`. -/
noncomputable def liftUpper (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, x 1, Real.sqrt (1 - (x 0 ^ 2 + x 1 ^ 2 - a ^ 2) ^ 2)]

@[simp, grind =]
theorem liftUpper_zero (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : liftUpper a x 0 = x 0 := by rfl

@[simp, grind =]
theorem liftUpper_one (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : liftUpper a x 1 = x 1 := by rfl

@[simp, grind =]
theorem liftUpper_two (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    liftUpper a x 2 = Real.sqrt (1 - (x 0 ^ 2 + x 1 ^ 2 - a ^ 2) ^ 2) := by rfl

/-- Lower half-torus section `(x, y) ↦ (x, y, -√(1 - (x² + y² - a²)²))`. -/
noncomputable def liftLower (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, x 1, -Real.sqrt (1 - (x 0 ^ 2 + x 1 ^ 2 - a ^ 2) ^ 2)]

@[simp, grind =]
theorem liftLower_zero (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : liftLower a x 0 = x 0 := by rfl

@[simp, grind =]
theorem liftLower_one (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : liftLower a x 1 = x 1 := by rfl

@[simp, grind =]
theorem liftLower_two (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    liftLower a x 2 = -Real.sqrt (1 - (x 0 ^ 2 + x 1 ^ 2 - a ^ 2) ^ 2) := by rfl

@[simp, grind =]
theorem projXY_liftUpper (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    projXY (liftUpper a x) = x := by ext i; fin_cases i <;> simp

@[simp, grind =]
theorem projXY_liftLower (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    projXY (liftLower a x) = x := by ext i; fin_cases i <;> simp

/-- `liftUpper a` maps `torusAnnulus a` into `upperHalfTorus a`. -/
theorem liftUpper_mem_upperHalfTorus {a : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ torusAnnulus a) : liftUpper a x ∈ upperHalfTorus a := by
  rw [mem_torusAnnulus_iff] at hx
  have hrad : 0 < 1 - (x 0 ^ 2 + x 1 ^ 2 - a ^ 2) ^ 2 := by
    set u := x 0 ^ 2 + x 1 ^ 2 - a ^ 2; nlinarith [sq_nonneg (u + 1), sq_nonneg (u - 1)]
  refine ⟨?_, Real.sqrt_pos.mpr hrad⟩
  rw [mem_torusSet_iff]
  simp only [liftUpper_zero, liftUpper_one, liftUpper_two, Real.sq_sqrt hrad.le]; ring

/-- `liftLower a` maps `torusAnnulus a` into `lowerHalfTorus a`. -/
theorem liftLower_mem_lowerHalfTorus {a : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ torusAnnulus a) : liftLower a x ∈ lowerHalfTorus a := by
  rw [mem_torusAnnulus_iff] at hx
  have hrad : 0 < 1 - (x 0 ^ 2 + x 1 ^ 2 - a ^ 2) ^ 2 := by
    set u := x 0 ^ 2 + x 1 ^ 2 - a ^ 2; nlinarith [sq_nonneg (u + 1), sq_nonneg (u - 1)]
  refine ⟨?_, neg_lt_zero.mpr (Real.sqrt_pos.mpr hrad)⟩
  rw [mem_torusSet_iff]
  simp only [liftLower_zero, liftLower_one, liftLower_two, neg_sq, Real.sq_sqrt hrad.le]; ring

/-- Planar pushforward of `realPolyVecField χ` along the upper projection `p₁`. -/
noncomputable def pushforwardUpper (a : ℝ) (χ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  projXY (MvPolynomial.realPolyVecField χ (liftUpper a x))

@[simp, grind =]
theorem pushforwardUpper_zero (a : ℝ) (χ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    pushforwardUpper a χ x 0 = MvPolynomial.evalEuclidean (χ 0) (liftUpper a x) := by
  simp [pushforwardUpper]

@[simp, grind =]
theorem pushforwardUpper_one (a : ℝ) (χ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    pushforwardUpper a χ x 1 = MvPolynomial.evalEuclidean (χ 1) (liftUpper a x) := by
  simp [pushforwardUpper]

/-- Planar pushforward of `realPolyVecField χ` along the lower projection `p₂`. -/
noncomputable def pushforwardLower (a : ℝ) (χ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  projXY (MvPolynomial.realPolyVecField χ (liftLower a x))

@[simp, grind =]
theorem pushforwardLower_zero (a : ℝ) (χ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    pushforwardLower a χ x 0 = MvPolynomial.evalEuclidean (χ 0) (liftLower a x) := by
  simp [pushforwardLower]

@[simp, grind =]
theorem pushforwardLower_one (a : ℝ) (χ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    pushforwardLower a χ x 1 = MvPolynomial.evalEuclidean (χ 1) (liftLower a x) := by
  simp [pushforwardLower]

/-- Predicate that `q ∈ S` is an isolated singular point of the vector field `v` restricted to
`S`. -/
def IsIsolatedSingularPtOn {n : ℕ} (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) (q : EuclideanSpace ℝ (Fin n)) : Prop :=
  q ∈ S ∧ Dynamics.IsSingularPt v q ∧ ∃ U ∈ nhds q, ∀ p ∈ S ∩ U, Dynamics.IsSingularPt v p → p = q

/-- Definitional expansion of `IsIsolatedSingularPtOn`. -/
theorem isIsolatedSingularPtOn_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) (q : EuclideanSpace ℝ (Fin n)) :
    IsIsolatedSingularPtOn v S q =
      (q ∈ S ∧ Dynamics.IsSingularPt v q ∧
        ∃ U ∈ nhds q, ∀ p ∈ S ∩ U, Dynamics.IsSingularPt v p → p = q) := by rfl

@[simp, grind =]
theorem isIsolatedSingularPtOn_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {q : EuclideanSpace ℝ (Fin n)} :
    IsIsolatedSingularPtOn v S q ↔
      q ∈ S ∧ Dynamics.IsSingularPt v q ∧
        ∃ U ∈ nhds q, ∀ p ∈ S ∩ U, Dynamics.IsSingularPt v p → p = q := by rfl

end PlanarProjections

end Papers.arxiv_2401_07843
