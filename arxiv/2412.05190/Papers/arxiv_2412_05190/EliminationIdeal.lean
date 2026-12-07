module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Kovács, "A note on Erd\H{o}s's
   mysterious remark", arXiv:2412.05190 (v2), https://arxiv.org/abs/2412.05190v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2412_05190.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Systems, Elimination Ideal, and the 33-Point Variety

Algebraic geometry formulation, elimination ideal generators, 33-point solution variety, and
unit-ideal contradiction for Zoltán Kovács, *A note on Erdős's mysterious remark*
(`arXiv:2412.05190v2`, Sections 2--4):

* **Coordinate and multivariate isosceles polynomials**: `triplePolyCoords` expresses the
  degree-$6$ Pythagorean triple polynomial in planar coordinates, and `tripleMvPoly` /
  `distSqMvPoly` build the exact `MvPolynomial (Fin 7) ℚ` system (`p₁, p₂, p₃, p₅, p₆, p₈, p₁₁,
  p₁₂, p₁₄, p₁₇` together with the Rabinowitsch non-degeneracy polynomial) for five points
  normalized with $A_1 = (-1, 0)$ and $A_2 = (1, 0)$.
* **Elimination ideal generators**: `elimPoly1`, `elimPoly2`, `elimPoly3`, `elimPoly4` (and
  their `MvPolynomial (Fin 2) ℚ` counterparts `elimMvPoly1..4`) formalize the four generators
  $r_1, r_2, r_3, r_4$ of the elimination ideal in $\mathbb{Q}[x_3, y_3]$, together with their
  explicit factorizations.
* **33-point solution set**: `thirtyThreePoints` collects the exact $33$ real solutions for
  $A_3 = (x_3, y_3)$ ($3$ on the $x$-axis, $4$ at $(\pm 1, \pm 2)$, $16$ pentagram points, and
  $10$ additional points on the $y$-axis), proved to have cardinality $33$, exclude $(\pm 1, 0)$,
  and coincide with the real zero locus of `elimPoly1..4`.
* **Section 4 extension system (`\dice{5}` non-extendability)**: `diceFiveExtGenerators` and
  `diceFiveExtSystem_no_real_zero` prove that the Section 4 polynomial system (`p₁, p₅, p₆, p₇,
  p₁₁, p₁₂, p₁₃, p₁₇, p₁₈, p₁₉`, the Rabinowitsch polynomial `q₁ q₅ q₉ q₁₀ q₁₁ t - 1`, and
  `r₁, r₂, r₃, r₄`) has no real zero in `ℝ³`.

## Main declarations

* `Papers.arxiv_2412_05190.triplePolyCoords`, `Papers.arxiv_2412_05190.tripleMvPoly`,
  `Papers.arxiv_2412_05190.fivePtGenerators`,
  `Papers.arxiv_2412_05190.isIsoscelesSet_fivePt_iff_exists_zero`
* `Papers.arxiv_2412_05190.elimPoly1`, `Papers.arxiv_2412_05190.elimPoly2`,
  `Papers.arxiv_2412_05190.elimPoly3`, `Papers.arxiv_2412_05190.elimPoly4`
* `Papers.arxiv_2412_05190.thirtyThreePoints`,
  `Papers.arxiv_2412_05190.thirtyThreePoints_ncard`,
  `Papers.arxiv_2412_05190.mem_thirtyThreePoints_iff_elimPoly`
* `Papers.arxiv_2412_05190.diceFiveExtGenerators`,
  `Papers.arxiv_2412_05190.forall_aeval_diceFiveExtGenerators_iff`,
  `Papers.arxiv_2412_05190.diceFiveExtSystem_no_real_zero`

## Source correspondence

* `Erdos91.tex`, Section 2 (lines 36--55), Section 3
  (lines 65--141), and Section 4 (lines 184--250).

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2412_05190

/-! ### Coordinate and Multivariate Triple Polynomials -/

/-- Degree-$6$ Pythagorean triple polynomial in Cartesian coordinates `(x₁, y₁)`, `(x₂, y₂)`,
`(x₃, y₃)`. -/
def triplePolyCoords (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) : ℝ :=
  ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 - ((x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2)) *
    ((x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2 - ((x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2)) *
    ((x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2 - ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2))

/-- Definitional unfolding of `triplePolyCoords`. -/
theorem triplePolyCoords_def :
    triplePolyCoords = fun x₁ y₁ x₂ y₂ x₃ y₃ ↦
      ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 - ((x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2)) *
        ((x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2 - ((x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2)) *
        ((x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2 - ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)) := by
  rfl

/-- Evaluation formula for `triplePolyCoords`. -/
@[simp]
theorem triplePolyCoords_apply (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    triplePolyCoords x₁ y₁ x₂ y₂ x₃ y₃ =
      ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 - ((x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2)) *
        ((x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2 - ((x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2)) *
        ((x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2 - ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)) := by
  rfl

/-- Agreement of `triplePolyCoords` with `tripleIsoscelesPoly` on planar points `pt xᵢ yᵢ`. -/
theorem triplePolyCoords_eq_tripleIsoscelesPoly (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    triplePolyCoords x₁ y₁ x₂ y₂ x₃ y₃ =
      tripleIsoscelesPoly (pt x₁ y₁) (pt x₂ y₂) (pt x₃ y₃) := by
  rw [triplePolyCoords_apply, tripleIsoscelesPoly_apply, dist_pt_sq, dist_pt_sq, dist_pt_sq]

/-- Multivariate squared-distance polynomial `(x₂ - x₁)^2 + (y₂ - y₁)^2` over `ℚ`. -/
noncomputable def distSqMvPoly {σ : Type*} (x₁ y₁ x₂ y₂ : MvPolynomial σ ℚ) :
    MvPolynomial σ ℚ :=
  (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2

/-- Multivariate degree-$6$ Pythagorean triple polynomial over `ℚ` matching the symbolic
elimination encoding. -/
noncomputable def tripleMvPoly {σ : Type*} (x₁ y₁ x₂ y₂ x₃ y₃ : MvPolynomial σ ℚ) :
    MvPolynomial σ ℚ :=
  ((x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2 - (x₃ - x₂) ^ 2 - (y₃ - y₂) ^ 2) *
    ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 - (x₁ - x₃) ^ 2 - (y₁ - y₃) ^ 2) *
    ((x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2 - (x₂ - x₁) ^ 2 - (y₂ - y₁) ^ 2)

/-- Real evaluation of `distSqMvPoly` equals squared Euclidean distance between `pt` images. -/
@[simp]
theorem aeval_distSqMvPoly {σ : Type*} (v : σ → ℝ) (x₁ y₁ x₂ y₂ : MvPolynomial σ ℚ) :
    MvPolynomial.aeval v (distSqMvPoly x₁ y₁ x₂ y₂) =
      dist (pt (MvPolynomial.aeval v x₁) (MvPolynomial.aeval v y₁))
        (pt (MvPolynomial.aeval v x₂) (MvPolynomial.aeval v y₂)) ^ 2 := by
  simp only [distSqMvPoly, map_add, map_sub, map_pow, dist_pt_sq]
  ring

/-- Real evaluation of `tripleMvPoly` equals `-tripleIsoscelesPoly` on `pt` images (the cyclic
ordering of the three squared-distance differences negates one factor). -/
@[simp]
theorem aeval_tripleMvPoly {σ : Type*} (v : σ → ℝ) (x₁ y₁ x₂ y₂ x₃ y₃ : MvPolynomial σ ℚ) :
    MvPolynomial.aeval v (tripleMvPoly x₁ y₁ x₂ y₂ x₃ y₃) =
      -tripleIsoscelesPoly (pt (MvPolynomial.aeval v x₁) (MvPolynomial.aeval v y₁))
        (pt (MvPolynomial.aeval v x₂) (MvPolynomial.aeval v y₂))
        (pt (MvPolynomial.aeval v x₃) (MvPolynomial.aeval v y₃)) := by
  simp only [tripleMvPoly, tripleIsoscelesPoly_apply, map_mul, map_sub, map_add, map_pow,
    dist_pt_sq]
  ring

/-! ### Normalized 5-Point Polynomial System -/

/-- Triple polynomial `p₁` for `(A₁, A₂, A₃)` in `ℚ[x₃, y₃, x₄, y₄, x₅, y₅, t]`. -/
noncomputable def fivePtP1 : MvPolynomial (Fin 7) ℚ :=
  tripleMvPoly (-1) 0 1 0 (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- Triple polynomial `p₂` for `(A₁, A₂, A₄)` in `ℚ[x₃, y₃, x₄, y₄, x₅, y₅, t]`. -/
noncomputable def fivePtP2 : MvPolynomial (Fin 7) ℚ :=
  tripleMvPoly (-1) 0 1 0 (MvPolynomial.X 2) (MvPolynomial.X 3)

/-- Triple polynomial `p₃` for `(A₁, A₂, A₅)` in `ℚ[x₃, y₃, x₄, y₄, x₅, y₅, t]`. -/
noncomputable def fivePtP3 : MvPolynomial (Fin 7) ℚ :=
  tripleMvPoly (-1) 0 1 0 (MvPolynomial.X 4) (MvPolynomial.X 5)

/-- Triple polynomial `p₅` for `(A₁, A₃, A₄)` in `ℚ[x₃, y₃, x₄, y₄, x₅, y₅, t]`. -/
noncomputable def fivePtP5 : MvPolynomial (Fin 7) ℚ :=
  tripleMvPoly (-1) 0 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)

/-- Triple polynomial `p₆` for `(A₁, A₃, A₅)` in `ℚ[x₃, y₃, x₄, y₄, x₅, y₅, t]`. -/
noncomputable def fivePtP6 : MvPolynomial (Fin 7) ℚ :=
  tripleMvPoly (-1) 0 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 4) (MvPolynomial.X 5)

/-- Triple polynomial `p₈` for `(A₁, A₄, A₅)` in `ℚ[x₃, y₃, x₄, y₄, x₅, y₅, t]`. -/
noncomputable def fivePtP8 : MvPolynomial (Fin 7) ℚ :=
  tripleMvPoly (-1) 0 (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5)

/-- Triple polynomial `p₁₁` for `(A₂, A₃, A₄)` in `ℚ[x₃, y₃, x₄, y₄, x₅, y₅, t]`. -/
noncomputable def fivePtP11 : MvPolynomial (Fin 7) ℚ :=
  tripleMvPoly 1 0 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)

/-- Triple polynomial `p₁₂` for `(A₂, A₃, A₅)` in `ℚ[x₃, y₃, x₄, y₄, x₅, y₅, t]`. -/
noncomputable def fivePtP12 : MvPolynomial (Fin 7) ℚ :=
  tripleMvPoly 1 0 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 4) (MvPolynomial.X 5)

/-- Triple polynomial `p₁₄` for `(A₂, A₄, A₅)` in `ℚ[x₃, y₃, x₄, y₄, x₅, y₅, t]`. -/
noncomputable def fivePtP14 : MvPolynomial (Fin 7) ℚ :=
  tripleMvPoly 1 0 (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5)

/-- Triple polynomial `p₁₇` for `(A₃, A₄, A₅)` in `ℚ[x₃, y₃, x₄, y₄, x₅, y₅, t]`. -/
noncomputable def fivePtP17 : MvPolynomial (Fin 7) ℚ :=
  tripleMvPoly (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)
    (MvPolynomial.X 4) (MvPolynomial.X 5)

/-- Squared-distance polynomial `q₁` for `(A₁, A₃)`. -/
noncomputable def fivePtQ1 : MvPolynomial (Fin 7) ℚ :=
  distSqMvPoly (-1) 0 (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- Squared-distance polynomial `q₂` for `(A₁, A₄)`. -/
noncomputable def fivePtQ2 : MvPolynomial (Fin 7) ℚ :=
  distSqMvPoly (-1) 0 (MvPolynomial.X 2) (MvPolynomial.X 3)

/-- Squared-distance polynomial `q₃` for `(A₁, A₅)`. -/
noncomputable def fivePtQ3 : MvPolynomial (Fin 7) ℚ :=
  distSqMvPoly (-1) 0 (MvPolynomial.X 4) (MvPolynomial.X 5)

/-- Squared-distance polynomial `q₅` for `(A₂, A₃)`. -/
noncomputable def fivePtQ5 : MvPolynomial (Fin 7) ℚ :=
  distSqMvPoly 1 0 (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- Squared-distance polynomial `q₆` for `(A₂, A₄)`. -/
noncomputable def fivePtQ6 : MvPolynomial (Fin 7) ℚ :=
  distSqMvPoly 1 0 (MvPolynomial.X 2) (MvPolynomial.X 3)

/-- Squared-distance polynomial `q₇` for `(A₂, A₅)`. -/
noncomputable def fivePtQ7 : MvPolynomial (Fin 7) ℚ :=
  distSqMvPoly 1 0 (MvPolynomial.X 4) (MvPolynomial.X 5)

/-- Squared-distance polynomial `q₉` for `(A₃, A₄)`. -/
noncomputable def fivePtQ9 : MvPolynomial (Fin 7) ℚ :=
  distSqMvPoly (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)

/-- Squared-distance polynomial `q₁₀` for `(A₃, A₅)`. -/
noncomputable def fivePtQ10 : MvPolynomial (Fin 7) ℚ :=
  distSqMvPoly (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 4) (MvPolynomial.X 5)

/-- Squared-distance polynomial `q₁₂` for `(A₄, A₅)`. -/
noncomputable def fivePtQ12 : MvPolynomial (Fin 7) ℚ :=
  distSqMvPoly (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5)

/-- Rabinowitsch non-degeneracy polynomial `q₁ * q₂ * q₃ * q₅ * q₆ * q₇ * q₉ * q₁₀ * q₁₂ * t - 1`
from Section 3. -/
noncomputable def fivePtRabinowitsch : MvPolynomial (Fin 7) ℚ :=
  fivePtQ1 * fivePtQ2 * fivePtQ3 * fivePtQ5 * fivePtQ6 * fivePtQ7 * fivePtQ9 * fivePtQ10 *
    fivePtQ12 * MvPolynomial.X 6 - 1

/-- The $11$ polynomial generators of the normalized $5$-point system in Section 3. -/
noncomputable def fivePtGenerators : List (MvPolynomial (Fin 7) ℚ) :=
  [fivePtP1, fivePtP2, fivePtP3, fivePtP5, fivePtP6, fivePtP8, fivePtP11, fivePtP12, fivePtP14,
    fivePtP17, fivePtRabinowitsch]

/-- `fivePtRabinowitsch` belongs to `fivePtGenerators`. -/
theorem fivePtRabinowitsch_mem_fivePtGenerators : fivePtRabinowitsch ∈ fivePtGenerators := by
  simp [fivePtGenerators]

/-- Real evaluation of `fivePtRabinowitsch` at `v : Fin 7 → ℝ`. -/
@[simp]
theorem aeval_fivePtRabinowitsch (v : Fin 7 → ℝ) :
    MvPolynomial.aeval v fivePtRabinowitsch =
      dist (pt (-1) 0) (pt (v 0) (v 1)) ^ 2 * dist (pt (-1) 0) (pt (v 2) (v 3)) ^ 2 *
        dist (pt (-1) 0) (pt (v 4) (v 5)) ^ 2 * dist (pt 1 0) (pt (v 0) (v 1)) ^ 2 *
        dist (pt 1 0) (pt (v 2) (v 3)) ^ 2 * dist (pt 1 0) (pt (v 4) (v 5)) ^ 2 *
        dist (pt (v 0) (v 1)) (pt (v 2) (v 3)) ^ 2 *
        dist (pt (v 0) (v 1)) (pt (v 4) (v 5)) ^ 2 *
        dist (pt (v 2) (v 3)) (pt (v 4) (v 5)) ^ 2 * v 6 - 1 := by
  simp [fivePtRabinowitsch, fivePtQ1, fivePtQ2, fivePtQ3, fivePtQ5, fivePtQ6, fivePtQ7,
    fivePtQ9, fivePtQ10, fivePtQ12]

private lemma isIsoscelesSet_insert {p : EuclideanSpace ℝ (Fin 2)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsIsoscelesSet S)
    (hp : ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → b ≠ c → IsIsoscelesTriple p b c) :
    IsIsoscelesSet (insert p S) := by
  intro u hu v hv w hw huv huw hvw
  rcases mem_insert_iff.mp hu with rfl | huS <;>
    rcases mem_insert_iff.mp hv with rfl | hvS <;>
    rcases mem_insert_iff.mp hw with rfl | hwS
  · exact absurd rfl huv
  · exact absurd rfl huv
  · exact absurd rfl huw
  · exact hp hvS hwS hvw
  · exact absurd rfl hvw
  · exact (hp huS hwS huw).swap_left
  · exact (hp huS hvS huv).rotate
  · exact hS huS hvS hwS huv huw hvw

private lemma isIsoscelesSet_pair (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    IsIsoscelesSet {p₁, p₂} := by
  refine isIsoscelesSet_insert (fun u hu v hv w hw huv _ _ ↦ ?_) (fun b hb c hc hbc ↦ ?_)
  · rw [mem_singleton_iff.mp hu, mem_singleton_iff.mp hv] at huv
    exact absurd rfl huv
  · rw [mem_singleton_iff.mp hb, mem_singleton_iff.mp hc] at hbc
    exact absurd rfl hbc

private lemma isIsoscelesSet_five {p₁ p₂ p₃ p₄ p₅ : EuclideanSpace ℝ (Fin 2)}
    (t123 : IsIsoscelesTriple p₁ p₂ p₃) (t124 : IsIsoscelesTriple p₁ p₂ p₄)
    (t125 : IsIsoscelesTriple p₁ p₂ p₅) (t134 : IsIsoscelesTriple p₁ p₃ p₄)
    (t135 : IsIsoscelesTriple p₁ p₃ p₅) (t145 : IsIsoscelesTriple p₁ p₄ p₅)
    (t234 : IsIsoscelesTriple p₂ p₃ p₄) (t235 : IsIsoscelesTriple p₂ p₃ p₅)
    (t245 : IsIsoscelesTriple p₂ p₄ p₅) (t345 : IsIsoscelesTriple p₃ p₄ p₅) :
    IsIsoscelesSet {p₁, p₂, p₃, p₄, p₅} := by
  have h3 : IsIsoscelesSet {p₃, p₄, p₅} := by
    refine isIsoscelesSet_insert (isIsoscelesSet_pair p₄ p₅) fun b hb c hc hbc ↦ ?_
    rcases mem_insert_iff.mp hb with rfl | hb' <;> rcases mem_insert_iff.mp hc with rfl | hc'
    · exact absurd rfl hbc
    · rw [mem_singleton_iff.mp hc']; exact t345
    · rw [mem_singleton_iff.mp hb']; exact t345.swap_right
    · rw [mem_singleton_iff.mp hb', mem_singleton_iff.mp hc'] at hbc; exact absurd rfl hbc
  have h4 : IsIsoscelesSet {p₂, p₃, p₄, p₅} := by
    refine isIsoscelesSet_insert h3 fun b hb c hc hbc ↦ ?_
    simp only [mem_insert_iff, mem_singleton_iff] at hb hc
    rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
    · exact absurd rfl hbc
    · exact t234
    · exact t235
    · exact t234.swap_right
    · exact absurd rfl hbc
    · exact t245
    · exact t235.swap_right
    · exact t245.swap_right
    · exact absurd rfl hbc
  refine isIsoscelesSet_insert h4 fun b hb c hc hbc ↦ ?_
  simp only [mem_insert_iff, mem_singleton_iff] at hb hc
  rcases hb with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl
  · exact absurd rfl hbc
  · exact t123
  · exact t124
  · exact t125
  · exact t123.swap_right
  · exact absurd rfl hbc
  · exact t134
  · exact t135
  · exact t124.swap_right
  · exact t134.swap_right
  · exact absurd rfl hbc
  · exact t145
  · exact t125.swap_right
  · exact t135.swap_right
  · exact t145.swap_right
  · exact absurd rfl hbc

/-- Equivalence between `{pt (-1) 0, pt 1 0, A₃, A₄, A₅}` being an isosceles set of $5$ distinct
points and the existence of a Rabinowitsch witness `t : ℝ` solving `fivePtGenerators`. -/
theorem isIsoscelesSet_fivePt_iff_exists_zero {A₃ A₄ A₅ : EuclideanSpace ℝ (Fin 2)}
    (h13 : pt (-1) 0 ≠ A₃) (h14 : pt (-1) 0 ≠ A₄) (h15 : pt (-1) 0 ≠ A₅)
    (h23 : pt 1 0 ≠ A₃) (h24 : pt 1 0 ≠ A₄) (h25 : pt 1 0 ≠ A₅)
    (h34 : A₃ ≠ A₄) (h35 : A₃ ≠ A₅) (h45 : A₄ ≠ A₅) :
    IsIsoscelesSet {pt (-1) 0, pt 1 0, A₃, A₄, A₅} ↔
      ∃ t : ℝ, ∀ f ∈ fivePtGenerators,
        MvPolynomial.aeval ![A₃ 0, A₃ 1, A₄ 0, A₄ 1, A₅ 0, A₅ 1, t] f = 0 := by
  have hq :
      dist (pt (-1) 0) A₃ ^ 2 * dist (pt (-1) 0) A₄ ^ 2 * dist (pt (-1) 0) A₅ ^ 2 *
        dist (pt 1 0) A₃ ^ 2 * dist (pt 1 0) A₄ ^ 2 * dist (pt 1 0) A₅ ^ 2 *
        dist A₃ A₄ ^ 2 * dist A₃ A₅ ^ 2 * dist A₄ A₅ ^ 2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
      exact pow_ne_zero 2 (dist_ne_zero.mpr ‹_›)
  have heval : ∀ t : ℝ,
      (∀ f ∈ fivePtGenerators,
        MvPolynomial.aeval ![A₃ 0, A₃ 1, A₄ 0, A₄ 1, A₅ 0, A₅ 1, t] f = 0) ↔
      IsIsoscelesTriple (pt (-1) 0) (pt 1 0) A₃ ∧
        IsIsoscelesTriple (pt (-1) 0) (pt 1 0) A₄ ∧
        IsIsoscelesTriple (pt (-1) 0) (pt 1 0) A₅ ∧
        IsIsoscelesTriple (pt (-1) 0) A₃ A₄ ∧
        IsIsoscelesTriple (pt (-1) 0) A₃ A₅ ∧
        IsIsoscelesTriple (pt (-1) 0) A₄ A₅ ∧
        IsIsoscelesTriple (pt 1 0) A₃ A₄ ∧
        IsIsoscelesTriple (pt 1 0) A₃ A₅ ∧
        IsIsoscelesTriple (pt 1 0) A₄ A₅ ∧
        IsIsoscelesTriple A₃ A₄ A₅ ∧
        (dist (pt (-1) 0) A₃ ^ 2 * dist (pt (-1) 0) A₄ ^ 2 * dist (pt (-1) 0) A₅ ^ 2 *
          dist (pt 1 0) A₃ ^ 2 * dist (pt 1 0) A₄ ^ 2 * dist (pt 1 0) A₅ ^ 2 *
          dist A₃ A₄ ^ 2 * dist A₃ A₅ ^ 2 * dist A₄ A₅ ^ 2 * t - 1 = 0) := by
    intro t
    let v : Fin 7 → ℝ := ![A₃ 0, A₃ 1, A₄ 0, A₄ 1, A₅ 0, A₅ 1, t]
    have hv0 : v 0 = A₃ 0 := rfl
    have hv1 : v 1 = A₃ 1 := rfl
    have hv2 : v 2 = A₄ 0 := rfl
    have hv3 : v 3 = A₄ 1 := rfl
    have hv4 : v 4 = A₅ 0 := rfl
    have hv5 : v 5 = A₅ 1 := rfl
    have hv6 : v 6 = t := rfl
    change (∀ f ∈ fivePtGenerators, MvPolynomial.aeval v f = 0) ↔ _
    simp only [fivePtGenerators, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, fivePtP1, fivePtP2, fivePtP3, fivePtP5, fivePtP6, fivePtP8, fivePtP11,
      fivePtP12, fivePtP14, fivePtP17, fivePtRabinowitsch, fivePtQ1, fivePtQ2, fivePtQ3,
      fivePtQ5, fivePtQ6, fivePtQ7, fivePtQ9, fivePtQ10, fivePtQ12, aeval_tripleMvPoly,
      aeval_distSqMvPoly, map_neg, map_one, map_zero, map_sub, map_mul, MvPolynomial.aeval_X,
      hv0, hv1, hv2, hv3, hv4, hv5, hv6, neg_eq_zero, ← eq_pt_self, isIsoscelesTriple_def]
  constructor
  · intro hiso
    have h12 : pt (-1) 0 ≠ pt 1 0 := by simp [pt_inj]; norm_num
    refine ⟨(dist (pt (-1) 0) A₃ ^ 2 * dist (pt (-1) 0) A₄ ^ 2 * dist (pt (-1) 0) A₅ ^ 2 *
      dist (pt 1 0) A₃ ^ 2 * dist (pt 1 0) A₄ ^ 2 * dist (pt 1 0) A₅ ^ 2 *
      dist A₃ A₄ ^ 2 * dist A₃ A₅ ^ 2 * dist A₄ A₅ ^ 2)⁻¹, (heval _).mpr ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hiso (by simp) (by simp) (by simp) h12 h13 h23
    · exact hiso (by simp) (by simp) (by simp) h12 h14 h24
    · exact hiso (by simp) (by simp) (by simp) h12 h15 h25
    · exact hiso (by simp) (by simp) (by simp) h13 h14 h34
    · exact hiso (by simp) (by simp) (by simp) h13 h15 h35
    · exact hiso (by simp) (by simp) (by simp) h14 h15 h45
    · exact hiso (by simp) (by simp) (by simp) h23 h24 h34
    · exact hiso (by simp) (by simp) (by simp) h23 h25 h35
    · exact hiso (by simp) (by simp) (by simp) h24 h25 h45
    · exact hiso (by simp) (by simp) (by simp) h34 h35 h45
    · rw [mul_inv_cancel₀ hq, sub_self]
  · rintro ⟨t, ht⟩
    obtain ⟨t123, t124, t125, t134, t135, t145, t234, t235, t245, t345, -⟩ := (heval t).mp ht
    exact isIsoscelesSet_five t123 t124 t125 t134 t135 t145 t234 t235 t245 t345

/-! ### Elimination Ideal Generators `r₁, r₂, r₃, r₄` (Section 3, lines 114--120) -/

/-- First generator `r₁` of the elimination ideal in `ℚ[x₃, y₃]` evaluated on `ℝ × ℝ`. -/
def elimPoly1 (x y : ℝ) : ℝ :=
  5 * y ^ 11 - 65 * y ^ 9 - 1680 * x ^ 4 * y ^ 3 - 5418 * x ^ 2 * y ^ 5 + 186 * y ^ 7 +
    2325 * x ^ 4 * y + 31740 * x ^ 2 * y ^ 3 - 186 * y ^ 5 - 33540 * x ^ 2 * y + 65 * y ^ 3 -
    5 * y

/-- Definitional unfolding of `elimPoly1`. -/
theorem elimPoly1_def :
    elimPoly1 = fun x y ↦
      5 * y ^ 11 - 65 * y ^ 9 - 1680 * x ^ 4 * y ^ 3 - 5418 * x ^ 2 * y ^ 5 + 186 * y ^ 7 +
        2325 * x ^ 4 * y + 31740 * x ^ 2 * y ^ 3 - 186 * y ^ 5 - 33540 * x ^ 2 * y +
        65 * y ^ 3 - 5 * y := by
  rfl

/-- Evaluation formula for `elimPoly1`. -/
@[simp]
theorem elimPoly1_apply (x y : ℝ) :
    elimPoly1 x y =
      5 * y ^ 11 - 65 * y ^ 9 - 1680 * x ^ 4 * y ^ 3 - 5418 * x ^ 2 * y ^ 5 + 186 * y ^ 7 +
        2325 * x ^ 4 * y + 31740 * x ^ 2 * y ^ 3 - 186 * y ^ 5 - 33540 * x ^ 2 * y +
        65 * y ^ 3 - 5 * y := by
  rfl

/-- Second generator `r₂` of the elimination ideal in `ℚ[x₃, y₃]` evaluated on `ℝ × ℝ`. -/
def elimPoly2 (x y : ℝ) : ℝ :=
  x * y ^ 7 - 9 * x * y ^ 5 + 25 * x * y ^ 3 - 20 * x * y

/-- Definitional unfolding of `elimPoly2`. -/
theorem elimPoly2_def :
    elimPoly2 = fun x y ↦ x * y ^ 7 - 9 * x * y ^ 5 + 25 * x * y ^ 3 - 20 * x * y := by
  rfl

/-- Evaluation formula for `elimPoly2`. -/
@[simp]
theorem elimPoly2_apply (x y : ℝ) :
    elimPoly2 x y = x * y ^ 7 - 9 * x * y ^ 5 + 25 * x * y ^ 3 - 20 * x * y := by
  rfl

/-- Third generator `r₃` of the elimination ideal in `ℚ[x₃, y₃]` evaluated on `ℝ × ℝ`. -/
def elimPoly3 (x y : ℝ) : ℝ :=
  x ^ 3 * y ^ 4 + 2 * x * y ^ 6 - 5 * x ^ 3 * y ^ 2 - 19 * x * y ^ 4 + 5 * x ^ 3 +
    55 * x * y ^ 2 - 45 * x

/-- Definitional unfolding of `elimPoly3`. -/
theorem elimPoly3_def :
    elimPoly3 = fun x y ↦
      x ^ 3 * y ^ 4 + 2 * x * y ^ 6 - 5 * x ^ 3 * y ^ 2 - 19 * x * y ^ 4 + 5 * x ^ 3 +
        55 * x * y ^ 2 - 45 * x := by
  rfl

/-- Evaluation formula for `elimPoly3`. -/
@[simp]
theorem elimPoly3_apply (x y : ℝ) :
    elimPoly3 x y =
      x ^ 3 * y ^ 4 + 2 * x * y ^ 6 - 5 * x ^ 3 * y ^ 2 - 19 * x * y ^ 4 + 5 * x ^ 3 +
        55 * x * y ^ 2 - 45 * x := by
  rfl

/-- Fourth generator `r₄` of the elimination ideal in `ℚ[x₃, y₃]` evaluated on `ℝ × ℝ`. -/
def elimPoly4 (x y : ℝ) : ℝ :=
  x ^ 5 + 2 * x ^ 3 * y ^ 2 + x * y ^ 4 - 10 * x ^ 3 - 6 * x * y ^ 2 + 9 * x

/-- Definitional unfolding of `elimPoly4`. -/
theorem elimPoly4_def :
    elimPoly4 = fun x y ↦
      x ^ 5 + 2 * x ^ 3 * y ^ 2 + x * y ^ 4 - 10 * x ^ 3 - 6 * x * y ^ 2 + 9 * x := by
  rfl

/-- Evaluation formula for `elimPoly4`. -/
@[simp]
theorem elimPoly4_apply (x y : ℝ) :
    elimPoly4 x y =
      x ^ 5 + 2 * x ^ 3 * y ^ 2 + x * y ^ 4 - 10 * x ^ 3 - 6 * x * y ^ 2 + 9 * x := by
  rfl

/-- First elimination ideal generator `r₁` as an element of `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def elimMvPoly1 : MvPolynomial (Fin 2) ℚ :=
  5 * MvPolynomial.X 1 ^ 11 - 65 * MvPolynomial.X 1 ^ 9 -
    1680 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 3 -
    5418 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 5 + 186 * MvPolynomial.X 1 ^ 7 +
    2325 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 +
    31740 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 3 - 186 * MvPolynomial.X 1 ^ 5 -
    33540 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + 65 * MvPolynomial.X 1 ^ 3 -
    5 * MvPolynomial.X 1

/-- Second elimination ideal generator `r₂` as an element of `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def elimMvPoly2 : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 ^ 7 - 9 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 5 +
    25 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 - 20 * MvPolynomial.X 0 * MvPolynomial.X 1

/-- Third elimination ideal generator `r₃` as an element of `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def elimMvPoly3 : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 4 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 6 -
    5 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 -
    19 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 4 + 5 * MvPolynomial.X 0 ^ 3 +
    55 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 - 45 * MvPolynomial.X 0

/-- Fourth elimination ideal generator `r₄` as an element of `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def elimMvPoly4 : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 ^ 5 + 2 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.X 0 * MvPolynomial.X 1 ^ 4 - 10 * MvPolynomial.X 0 ^ 3 -
    6 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + 9 * MvPolynomial.X 0

/-- Real evaluation of `elimMvPoly1` equals `elimPoly1`. -/
@[simp]
theorem aeval_elimMvPoly1 (x y : ℝ) :
    MvPolynomial.aeval ![x, y] elimMvPoly1 = elimPoly1 x y := by
  simp [elimMvPoly1, elimPoly1]

/-- Real evaluation of `elimMvPoly2` equals `elimPoly2`. -/
@[simp]
theorem aeval_elimMvPoly2 (x y : ℝ) :
    MvPolynomial.aeval ![x, y] elimMvPoly2 = elimPoly2 x y := by
  simp [elimMvPoly2, elimPoly2]

/-- Real evaluation of `elimMvPoly3` equals `elimPoly3`. -/
@[simp]
theorem aeval_elimMvPoly3 (x y : ℝ) :
    MvPolynomial.aeval ![x, y] elimMvPoly3 = elimPoly3 x y := by
  simp [elimMvPoly3, elimPoly3]

/-- Real evaluation of `elimMvPoly4` equals `elimPoly4`. -/
@[simp]
theorem aeval_elimMvPoly4 (x y : ℝ) :
    MvPolynomial.aeval ![x, y] elimMvPoly4 = elimPoly4 x y := by
  simp [elimMvPoly4, elimPoly4]

/-- Factorization of `elimPoly2`: `r₂(x, y) = x y (y^2 - 4)(y^4 - 5 y^2 + 5)`. -/
theorem elimPoly2_factor (x y : ℝ) :
    elimPoly2 x y = x * y * (y ^ 2 - 4) * (y ^ 4 - 5 * y ^ 2 + 5) := by
  rw [elimPoly2_apply]
  ring

/-- Factorization of `elimPoly3`: `r₃(x, y) = x (x^2 + 2 y^2 - 9)(y^4 - 5 y^2 + 5)`. -/
theorem elimPoly3_factor (x y : ℝ) :
    elimPoly3 x y = x * (x ^ 2 + 2 * y ^ 2 - 9) * (y ^ 4 - 5 * y ^ 2 + 5) := by
  rw [elimPoly3_apply]
  ring

/-- Factorization of `elimPoly4`: `r₄(x, y) = x ((x^2 + y^2)^2 - 10 x^2 - 6 y^2 + 9)`. -/
theorem elimPoly4_factor (x y : ℝ) :
    elimPoly4 x y = x * ((x ^ 2 + y ^ 2) ^ 2 - 10 * x ^ 2 - 6 * y ^ 2 + 9) := by
  rw [elimPoly4_apply]
  ring

/-- Factorization of `elimPoly1` along `x = 0`:
`r₁(0, y) = y (y^2 - 1)(y^4 - 10 y^2 + 5)(5 y^4 - 10 y^2 + 1)`. -/
theorem elimPoly1_zero_factor (y : ℝ) :
    elimPoly1 0 y =
      y * (y ^ 2 - 1) * (y ^ 4 - 10 * y ^ 2 + 5) * (5 * y ^ 4 - 10 * y ^ 2 + 1) := by
  rw [elimPoly1_apply]
  ring

/-! ### The 33-Point Real Variety (Section 3, lines 124--141) -/

/-- Positive ordinate $\sqrt{(\sqrt{5} + 5) / 2}$ of the outer pentagram solutions. -/
noncomputable def pentagramPlusY : ℝ :=
  Real.sqrt ((Real.sqrt 5 + 5) / 2)

/-- Positive ordinate $\sqrt{(-\sqrt{5} + 5) / 2}$ of the inner pentagram solutions. -/
noncomputable def pentagramMinusY : ℝ :=
  Real.sqrt ((-Real.sqrt 5 + 5) / 2)

/-- Positive ordinate $\sqrt{2\sqrt{5} + 5}$ on the $y$-axis. -/
noncomputable def yAxisOuter : ℝ :=
  Real.sqrt (2 * Real.sqrt 5 + 5)

/-- Positive ordinate $\sqrt{-2\sqrt{5} + 5}$ on the $y$-axis. -/
noncomputable def yAxisInner : ℝ :=
  Real.sqrt (-2 * Real.sqrt 5 + 5)

/-- Positive ordinate $\sqrt{(2\sqrt{5} + 5) / 5}$ on the $y$-axis. -/
noncomputable def yAxisScaledOuter : ℝ :=
  Real.sqrt ((2 * Real.sqrt 5 + 5) / 5)

/-- Positive ordinate $\sqrt{(-2\sqrt{5} + 5) / 5}$ on the $y$-axis. -/
noncomputable def yAxisScaledInner : ℝ :=
  Real.sqrt ((-2 * Real.sqrt 5 + 5) / 5)

private lemma sqrt_five_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt_five_pos : 0 < Real.sqrt 5 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt_five_gt_eleven_fifths : (11 / 5 : ℝ) < Real.sqrt 5 := by
  nlinarith [sqrt_five_sq, sqrt_five_pos]

private lemma sqrt_five_lt_nine_fourths : Real.sqrt 5 < 9 / 4 := by
  nlinarith [sqrt_five_sq, sqrt_five_pos]

private lemma pentagramPlusY_sq : pentagramPlusY ^ 2 = (Real.sqrt 5 + 5) / 2 :=
  Real.sq_sqrt (by linarith [sqrt_five_pos])

private lemma pentagramMinusY_sq : pentagramMinusY ^ 2 = (-Real.sqrt 5 + 5) / 2 :=
  Real.sq_sqrt (by linarith [sqrt_five_lt_nine_fourths])

private lemma yAxisOuter_sq : yAxisOuter ^ 2 = 2 * Real.sqrt 5 + 5 :=
  Real.sq_sqrt (by linarith [sqrt_five_pos])

private lemma yAxisInner_sq : yAxisInner ^ 2 = -2 * Real.sqrt 5 + 5 :=
  Real.sq_sqrt (by linarith [sqrt_five_lt_nine_fourths])

private lemma yAxisScaledOuter_sq : yAxisScaledOuter ^ 2 = (2 * Real.sqrt 5 + 5) / 5 :=
  Real.sq_sqrt (by linarith [sqrt_five_pos])

private lemma yAxisScaledInner_sq : yAxisScaledInner ^ 2 = (-2 * Real.sqrt 5 + 5) / 5 :=
  Real.sq_sqrt (by linarith [sqrt_five_lt_nine_fourths])

private lemma pentagramPlusY_pos : 0 < pentagramPlusY :=
  Real.sqrt_pos.mpr (by linarith [sqrt_five_pos])

private lemma pentagramMinusY_pos : 0 < pentagramMinusY :=
  Real.sqrt_pos.mpr (by linarith [sqrt_five_lt_nine_fourths])

private lemma yAxisOuter_pos : 0 < yAxisOuter :=
  Real.sqrt_pos.mpr (by linarith [sqrt_five_pos])

private lemma yAxisInner_pos : 0 < yAxisInner :=
  Real.sqrt_pos.mpr (by linarith [sqrt_five_lt_nine_fourths])

private lemma yAxisScaledOuter_pos : 0 < yAxisScaledOuter :=
  Real.sqrt_pos.mpr (by linarith [sqrt_five_pos])

private lemma yAxisScaledInner_pos : 0 < yAxisScaledInner :=
  Real.sqrt_pos.mpr (by linarith [sqrt_five_lt_nine_fourths])

/-- The $33$ planar solution points of the four-generator elimination ideal. -/
noncomputable def thirtyThreePoints : Set (EuclideanSpace ℝ (Fin 2)) :=
  {pt 0 0, pt 3 0, pt (-3) 0, pt 1 2, pt (-1) 2, pt 1 (-2), pt (-1) (-2),
    pt ((Real.sqrt 5 + 1) / 2) pentagramPlusY,
    pt ((-Real.sqrt 5 + 3) / 2) pentagramPlusY,
    pt ((Real.sqrt 5 + 1) / 2) (-pentagramPlusY),
    pt ((-Real.sqrt 5 + 3) / 2) (-pentagramPlusY),
    pt ((Real.sqrt 5 + 3) / 2) pentagramMinusY,
    pt ((-Real.sqrt 5 + 1) / 2) pentagramMinusY,
    pt ((Real.sqrt 5 + 3) / 2) (-pentagramMinusY),
    pt ((-Real.sqrt 5 + 1) / 2) (-pentagramMinusY),
    pt ((Real.sqrt 5 - 3) / 2) pentagramPlusY,
    pt ((-Real.sqrt 5 - 1) / 2) pentagramPlusY,
    pt ((Real.sqrt 5 - 3) / 2) (-pentagramPlusY),
    pt ((-Real.sqrt 5 - 1) / 2) (-pentagramPlusY),
    pt ((Real.sqrt 5 - 1) / 2) pentagramMinusY,
    pt ((-Real.sqrt 5 - 3) / 2) pentagramMinusY,
    pt ((Real.sqrt 5 - 1) / 2) (-pentagramMinusY),
    pt ((-Real.sqrt 5 - 3) / 2) (-pentagramMinusY),
    pt 0 1, pt 0 (-1), pt 0 yAxisOuter, pt 0 (-yAxisOuter),
    pt 0 yAxisInner, pt 0 (-yAxisInner), pt 0 yAxisScaledOuter, pt 0 (-yAxisScaledOuter),
    pt 0 yAxisScaledInner, pt 0 (-yAxisScaledInner)}

/-- Definitional unfolding of `pentagramPlusY`. -/
theorem pentagramPlusY_def : pentagramPlusY = Real.sqrt ((Real.sqrt 5 + 5) / 2) := by
  rfl

/-- Definitional unfolding of `pentagramMinusY`. -/
theorem pentagramMinusY_def : pentagramMinusY = Real.sqrt ((-Real.sqrt 5 + 5) / 2) := by
  rfl

/-- Definitional unfolding of `yAxisOuter`. -/
theorem yAxisOuter_def : yAxisOuter = Real.sqrt (2 * Real.sqrt 5 + 5) := by
  rfl

/-- Definitional unfolding of `yAxisInner`. -/
theorem yAxisInner_def : yAxisInner = Real.sqrt (-2 * Real.sqrt 5 + 5) := by
  rfl

/-- Definitional unfolding of `yAxisScaledOuter`. -/
theorem yAxisScaledOuter_def : yAxisScaledOuter = Real.sqrt ((2 * Real.sqrt 5 + 5) / 5) := by
  rfl

/-- Definitional unfolding of `yAxisScaledInner`. -/
theorem yAxisScaledInner_def : yAxisScaledInner = Real.sqrt ((-2 * Real.sqrt 5 + 5) / 5) := by
  rfl

/-- Definitional unfolding of `thirtyThreePoints`. -/
theorem thirtyThreePoints_def :
    thirtyThreePoints =
      {pt 0 0, pt 3 0, pt (-3) 0, pt 1 2, pt (-1) 2, pt 1 (-2), pt (-1) (-2),
        pt ((Real.sqrt 5 + 1) / 2) pentagramPlusY,
        pt ((-Real.sqrt 5 + 3) / 2) pentagramPlusY,
        pt ((Real.sqrt 5 + 1) / 2) (-pentagramPlusY),
        pt ((-Real.sqrt 5 + 3) / 2) (-pentagramPlusY),
        pt ((Real.sqrt 5 + 3) / 2) pentagramMinusY,
        pt ((-Real.sqrt 5 + 1) / 2) pentagramMinusY,
        pt ((Real.sqrt 5 + 3) / 2) (-pentagramMinusY),
        pt ((-Real.sqrt 5 + 1) / 2) (-pentagramMinusY),
        pt ((Real.sqrt 5 - 3) / 2) pentagramPlusY,
        pt ((-Real.sqrt 5 - 1) / 2) pentagramPlusY,
        pt ((Real.sqrt 5 - 3) / 2) (-pentagramPlusY),
        pt ((-Real.sqrt 5 - 1) / 2) (-pentagramPlusY),
        pt ((Real.sqrt 5 - 1) / 2) pentagramMinusY,
        pt ((-Real.sqrt 5 - 3) / 2) pentagramMinusY,
        pt ((Real.sqrt 5 - 1) / 2) (-pentagramMinusY),
        pt ((-Real.sqrt 5 - 3) / 2) (-pentagramMinusY),
        pt 0 1, pt 0 (-1), pt 0 yAxisOuter, pt 0 (-yAxisOuter),
        pt 0 yAxisInner, pt 0 (-yAxisInner), pt 0 yAxisScaledOuter, pt 0 (-yAxisScaledOuter),
        pt 0 yAxisScaledInner, pt 0 (-yAxisScaledInner)} := by
  rfl

/-- `thirtyThreePoints` is finite. -/
theorem thirtyThreePoints_finite : thirtyThreePoints.Finite := by
  rw [thirtyThreePoints_def]
  repeat' apply Set.Finite.insert
  exact Set.finite_singleton _

private noncomputable def sortedThirtyThreeList : List (EuclideanSpace ℝ (Fin 2)) :=
  [pt (-3) 0,
    pt ((-Real.sqrt 5 - 3) / 2) (-pentagramMinusY), pt ((-Real.sqrt 5 - 3) / 2) pentagramMinusY,
    pt ((-Real.sqrt 5 - 1) / 2) (-pentagramPlusY), pt ((-Real.sqrt 5 - 1) / 2) pentagramPlusY,
    pt (-1) (-2), pt (-1) 2,
    pt ((-Real.sqrt 5 + 1) / 2) (-pentagramMinusY), pt ((-Real.sqrt 5 + 1) / 2) pentagramMinusY,
    pt ((Real.sqrt 5 - 3) / 2) (-pentagramPlusY), pt ((Real.sqrt 5 - 3) / 2) pentagramPlusY,
    pt 0 (-yAxisOuter), pt 0 (-yAxisScaledOuter), pt 0 (-1),
    pt 0 (-yAxisInner), pt 0 (-yAxisScaledInner),
    pt 0 0,
    pt 0 yAxisScaledInner, pt 0 yAxisInner,
    pt 0 1, pt 0 yAxisScaledOuter, pt 0 yAxisOuter,
    pt ((-Real.sqrt 5 + 3) / 2) (-pentagramPlusY), pt ((-Real.sqrt 5 + 3) / 2) pentagramPlusY,
    pt ((Real.sqrt 5 - 1) / 2) (-pentagramMinusY), pt ((Real.sqrt 5 - 1) / 2) pentagramMinusY,
    pt 1 (-2), pt 1 2,
    pt ((Real.sqrt 5 + 1) / 2) (-pentagramPlusY), pt ((Real.sqrt 5 + 1) / 2) pentagramPlusY,
    pt ((Real.sqrt 5 + 3) / 2) (-pentagramMinusY), pt ((Real.sqrt 5 + 3) / 2) pentagramMinusY,
    pt 3 0]

private def ptLexLt (p q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1)

private lemma ptLexLt_irrefl (p : EuclideanSpace ℝ (Fin 2)) : ¬ ptLexLt p p := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

private local instance instTransPtLexLt : Trans ptLexLt ptLexLt ptLexLt where
  trans
    | Or.inl hpq, Or.inl hqr => Or.inl (lt_trans hpq hqr)
    | Or.inl hpq, Or.inr ⟨hqr0, _⟩ => Or.inl (hqr0 ▸ hpq)
    | Or.inr ⟨hpq0, _⟩, Or.inl hqr => Or.inl (hpq0.symm ▸ hqr)
    | Or.inr ⟨hpq0, hpq1⟩, Or.inr ⟨hqr0, hqr1⟩ => Or.inr ⟨hpq0.trans hqr0, lt_trans hpq1 hqr1⟩

private lemma yAxis_lt_chain :
    yAxisScaledInner < yAxisInner ∧ yAxisInner < 1 ∧
      1 < yAxisScaledOuter ∧ yAxisScaledOuter < yAxisOuter := by
  have h1 : yAxisScaledInner < yAxisInner :=
    Real.sqrt_lt_sqrt (by linarith [sqrt_five_lt_nine_fourths])
      (by linarith [sqrt_five_lt_nine_fourths])
  have h2sq : yAxisInner ^ 2 < 1 := by
    rw [yAxisInner_sq]; linarith [sqrt_five_gt_eleven_fifths]
  have h2 : yAxisInner < 1 := by nlinarith [yAxisInner_pos]
  have h3sq : 1 < yAxisScaledOuter ^ 2 := by
    rw [yAxisScaledOuter_sq]; linarith [sqrt_five_pos]
  have h3 : 1 < yAxisScaledOuter := by nlinarith [yAxisScaledOuter_pos]
  have h4 : yAxisScaledOuter < yAxisOuter :=
    Real.sqrt_lt_sqrt (by linarith [sqrt_five_pos]) (by linarith [sqrt_five_pos])
  exact ⟨h1, h2, h3, h4⟩

private lemma sortedThirtyThreeList_nodup : sortedThirtyThreeList.Nodup := by
  have hchain : sortedThirtyThreeList.IsChain ptLexLt := by
    obtain ⟨hy1, hy2, hy3, hy4⟩ := yAxis_lt_chain
    simp only [sortedThirtyThreeList, List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | exact Or.inl (by simp only [pt_zero]; nlinarith [sqrt_five_gt_eleven_fifths,
          sqrt_five_lt_nine_fourths])
      | exact Or.inr ⟨rfl, by simp only [pt_one]; linarith [pentagramPlusY_pos,
          pentagramMinusY_pos, yAxisScaledInner_pos, hy1, hy2, hy3, hy4]⟩
  exact hchain.pairwise.imp fun {a b} (hne : ptLexLt a b) (heq : a = b) ↦
    ptLexLt_irrefl b (heq ▸ hne)

private lemma mem_thirtyThreePoints_iff_sorted (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ thirtyThreePoints ↔ p ∈ sortedThirtyThreeList := by
  simp only [thirtyThreePoints_def, sortedThirtyThreeList, mem_insert_iff, mem_singleton_iff,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl)
    all_goals simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl)
    all_goals simp

/-- `thirtyThreePoints` has exact cardinality `33`. -/
theorem thirtyThreePoints_ncard : thirtyThreePoints.ncard = 33 := by
  classical
  have hset :
      thirtyThreePoints = (sortedThirtyThreeList.toFinset : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p
    rw [mem_thirtyThreePoints_iff_sorted, Finset.mem_coe, List.mem_toFinset]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup sortedThirtyThreeList_nodup]
  rfl

/-- `pt (-1) 0` does not belong to `thirtyThreePoints`. -/
theorem pt_neg_one_zero_notMem_thirtyThreePoints : pt (-1) 0 ∉ thirtyThreePoints := by
  rw [thirtyThreePoints_def]
  simp only [mem_insert_iff, mem_singleton_iff, pt_inj]
  rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ |
    ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ |
    ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ |
    ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ |
    ⟨hx, hy⟩ | ⟨hx, hy⟩) <;>
    nlinarith [sqrt_five_gt_eleven_fifths, sqrt_five_lt_nine_fourths]

/-- `pt 1 0` does not belong to `thirtyThreePoints`. -/
theorem pt_one_zero_notMem_thirtyThreePoints : pt 1 0 ∉ thirtyThreePoints := by
  rw [thirtyThreePoints_def]
  simp only [mem_insert_iff, mem_singleton_iff, pt_inj]
  rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ |
    ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ |
    ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ |
    ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ |
    ⟨hx, hy⟩ | ⟨hx, hy⟩) <;>
    nlinarith [sqrt_five_gt_eleven_fifths, sqrt_five_lt_nine_fourths]

private lemma elimPoly_of_pentagram {x y s : ℝ} (hs : s ^ 2 = 5) (hy : y ^ 2 = (5 + s) / 2)
    (hx : x ^ 2 = (3 + s) / 2 ∨ x ^ 2 = (7 - 3 * s) / 2) :
    elimPoly1 x y = 0 ∧ elimPoly2 x y = 0 ∧ elimPoly3 x y = 0 ∧ elimPoly4 x y = 0 := by
  have hy4 : y ^ 4 - 5 * y ^ 2 + 5 = 0 := by
    linear_combination (y ^ 2 + (s - 5) / 2) * hy + (1 / 4 : ℝ) * hs
  have hxquad : (x ^ 2 + y ^ 2) ^ 2 - 10 * x ^ 2 - 6 * y ^ 2 + 9 = 0 := by
    rcases hx with hx1 | hx2
    · have hxy : x ^ 2 + y ^ 2 - 5 = s - 1 := by linear_combination hx1 + hy
      have hy4' : 4 * (4 - y ^ 2) = (s - 1) ^ 2 := by linear_combination -4 * hy - hs
      linear_combination (x ^ 2 + y ^ 2 - 5 + s - 1) * hxy - hy4'
    · have hxy : x ^ 2 + y ^ 2 - 5 = 1 - s := by linear_combination hx2 + hy
      have hy4' : 4 * (4 - y ^ 2) = (1 - s) ^ 2 := by linear_combination -4 * hy - hs
      linear_combination (x ^ 2 + y ^ 2 - 5 + 1 - s) * hxy - hy4'
  have hy4v : y ^ 4 = (15 + 5 * s) / 2 := by
    linear_combination (y ^ 2 + (5 + s) / 2) * hy + (1 / 4 : ℝ) * hs
  have hy6v : y ^ 6 = 25 + 10 * s := by
    linear_combination y ^ 2 * hy4v + ((15 + 5 * s) / 2) * hy + (5 / 4 : ℝ) * hs
  have hy8v : y ^ 8 = (175 + 75 * s) / 2 := by
    linear_combination y ^ 2 * hy6v + (25 + 10 * s) * hy + (5 : ℝ) * hs
  have hy10v : y ^ 10 = (625 + 275 * s) / 2 := by
    linear_combination y ^ 2 * hy8v + ((175 + 75 * s) / 2) * hy + (75 / 4 : ℝ) * hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfac : elimPoly1 x y = y * (5 * y ^ 10 - 65 * y ^ 8 + 186 * y ^ 6 - 186 * y ^ 4 +
        65 * y ^ 2 - 5 - 1680 * x ^ 4 * y ^ 2 - 5418 * x ^ 2 * y ^ 4 + 2325 * x ^ 4 +
        31740 * x ^ 2 * y ^ 2 - 33540 * x ^ 2) := by
      rw [elimPoly1_apply]; ring
    rw [hfac]
    rcases hx with hx1 | hx2
    · have hx4v : x ^ 4 = (7 + 3 * s) / 2 := by
        linear_combination (x ^ 2 + (3 + s) / 2) * hx1 + (1 / 4 : ℝ) * hs
      rw [hy10v, hy8v, hy6v, hy4v, hy, hx4v, hx1]
      linear_combination (-195 / 2 : ℝ) * y * hs
    · have hx4v : x ^ 4 = (47 - 21 * s) / 2 := by
        linear_combination (x ^ 2 + (7 - 3 * s) / 2) * hx2 + (9 / 4 : ℝ) * hs
      rw [hy10v, hy8v, hy6v, hy4v, hy, hx4v, hx2]
      linear_combination (10665 / 2 : ℝ) * y * hs
  · rw [elimPoly2_factor, hy4]; ring
  · rw [elimPoly3_factor, hy4]; ring
  · rw [elimPoly4_factor, hxquad]; ring

private lemma elimPoly_of_yAxis {y : ℝ}
    (hy : y = 0 ∨ y ^ 2 = 1 ∨ y ^ 4 - 10 * y ^ 2 + 5 = 0 ∨ 5 * y ^ 4 - 10 * y ^ 2 + 1 = 0) :
    elimPoly1 0 y = 0 ∧ elimPoly2 0 y = 0 ∧ elimPoly3 0 y = 0 ∧ elimPoly4 0 y = 0 := by
  refine ⟨?_, by simp, by simp, by simp⟩
  rw [elimPoly1_zero_factor]
  rcases hy with rfl | h | h | h
  · ring
  · have : y ^ 2 - 1 = 0 := sub_eq_zero.mpr h
    rw [this]; ring
  · rw [h]; ring
  · rw [h]; ring

/-- Complete characterization of `thirtyThreePoints` as the real zero locus of the four
elimination ideal generators `elimPoly1..4` (Section 3, lines 124--141). -/
theorem mem_thirtyThreePoints_iff_elimPoly (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ thirtyThreePoints ↔
      elimPoly1 (p 0) (p 1) = 0 ∧ elimPoly2 (p 0) (p 1) = 0 ∧
        elimPoly3 (p 0) (p 1) = 0 ∧ elimPoly4 (p 0) (p 1) = 0 := by
  constructor
  · intro hp
    simp only [thirtyThreePoints_def, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    all_goals simp only [pt_zero, pt_one]
    · exact elimPoly_of_yAxis (Or.inl rfl)
    · simp only [elimPoly1_apply, elimPoly2_apply, elimPoly3_apply, elimPoly4_apply]; norm_num
    · simp only [elimPoly1_apply, elimPoly2_apply, elimPoly3_apply, elimPoly4_apply]; norm_num
    · simp only [elimPoly1_apply, elimPoly2_apply, elimPoly3_apply, elimPoly4_apply]; norm_num
    · simp only [elimPoly1_apply, elimPoly2_apply, elimPoly3_apply, elimPoly4_apply]; norm_num
    · simp only [elimPoly1_apply, elimPoly2_apply, elimPoly3_apply, elimPoly4_apply]; norm_num
    · simp only [elimPoly1_apply, elimPoly2_apply, elimPoly3_apply, elimPoly4_apply]; norm_num
    · exact elimPoly_of_pentagram sqrt_five_sq (by rw [pentagramPlusY_sq]; ring)
        (Or.inl (by linear_combination (1 / 4 : ℝ) * sqrt_five_sq))
    · exact elimPoly_of_pentagram sqrt_five_sq (by rw [pentagramPlusY_sq]; ring)
        (Or.inr (by linear_combination (1 / 4 : ℝ) * sqrt_five_sq))
    · exact elimPoly_of_pentagram sqrt_five_sq (by rw [neg_sq, pentagramPlusY_sq]; ring)
        (Or.inl (by linear_combination (1 / 4 : ℝ) * sqrt_five_sq))
    · exact elimPoly_of_pentagram sqrt_five_sq (by rw [neg_sq, pentagramPlusY_sq]; ring)
        (Or.inr (by linear_combination (1 / 4 : ℝ) * sqrt_five_sq))
    · exact elimPoly_of_pentagram (s := -Real.sqrt 5) (by linarith [sqrt_five_sq])
        (by rw [pentagramMinusY_sq]; ring)
        (Or.inr (by linear_combination (1 / 4 : ℝ) * sqrt_five_sq))
    · exact elimPoly_of_pentagram (s := -Real.sqrt 5) (by linarith [sqrt_five_sq])
        (by rw [pentagramMinusY_sq]; ring)
        (Or.inl (by linear_combination (1 / 4 : ℝ) * sqrt_five_sq))
    · exact elimPoly_of_pentagram (s := -Real.sqrt 5) (by linarith [sqrt_five_sq])
        (by rw [neg_sq, pentagramMinusY_sq]; ring)
        (Or.inr (by linear_combination (1 / 4 : ℝ) * sqrt_five_sq))
    · exact elimPoly_of_pentagram (s := -Real.sqrt 5) (by linarith [sqrt_five_sq])
        (by rw [neg_sq, pentagramMinusY_sq]; ring)
        (Or.inl (by linear_combination (1 / 4 : ℝ) * sqrt_five_sq))
    · exact elimPoly_of_pentagram sqrt_five_sq (by rw [pentagramPlusY_sq]; ring)
        (Or.inr (by linear_combination (1 / 4 : ℝ) * sqrt_five_sq))
    · exact elimPoly_of_pentagram sqrt_five_sq (by rw [pentagramPlusY_sq]; ring)
        (Or.inl (by linear_combination (1 / 4 : ℝ) * sqrt_five_sq))
    · exact elimPoly_of_pentagram sqrt_five_sq (by rw [neg_sq, pentagramPlusY_sq]; ring)
        (Or.inr (by linear_combination (1 / 4 : ℝ) * sqrt_five_sq))
    · exact elimPoly_of_pentagram sqrt_five_sq (by rw [neg_sq, pentagramPlusY_sq]; ring)
        (Or.inl (by linear_combination (1 / 4 : ℝ) * sqrt_five_sq))
    · exact elimPoly_of_pentagram (s := -Real.sqrt 5) (by linarith [sqrt_five_sq])
        (by rw [pentagramMinusY_sq]; ring)
        (Or.inl (by linear_combination (1 / 4 : ℝ) * sqrt_five_sq))
    · exact elimPoly_of_pentagram (s := -Real.sqrt 5) (by linarith [sqrt_five_sq])
        (by rw [pentagramMinusY_sq]; ring)
        (Or.inr (by linear_combination (1 / 4 : ℝ) * sqrt_five_sq))
    · exact elimPoly_of_pentagram (s := -Real.sqrt 5) (by linarith [sqrt_five_sq])
        (by rw [neg_sq, pentagramMinusY_sq]; ring)
        (Or.inl (by linear_combination (1 / 4 : ℝ) * sqrt_five_sq))
    · exact elimPoly_of_pentagram (s := -Real.sqrt 5) (by linarith [sqrt_five_sq])
        (by rw [neg_sq, pentagramMinusY_sq]; ring)
        (Or.inr (by linear_combination (1 / 4 : ℝ) * sqrt_five_sq))
    · exact elimPoly_of_yAxis (Or.inr (Or.inl (by norm_num)))
    · exact elimPoly_of_yAxis (Or.inr (Or.inl (by norm_num)))
    · exact elimPoly_of_yAxis (Or.inr (Or.inr (Or.inl
        (by linear_combination (yAxisOuter ^ 2 + 2 * Real.sqrt 5 - 5) * yAxisOuter_sq +
          (4 : ℝ) * sqrt_five_sq))))
    · exact elimPoly_of_yAxis (Or.inr (Or.inr (Or.inl
        (by linear_combination ((-yAxisOuter) ^ 2 + 2 * Real.sqrt 5 - 5) *
          (by rw [neg_sq]; exact yAxisOuter_sq : (-yAxisOuter) ^ 2 = 2 * Real.sqrt 5 + 5) +
          (4 : ℝ) * sqrt_five_sq))))
    · exact elimPoly_of_yAxis (Or.inr (Or.inr (Or.inl
        (by linear_combination (yAxisInner ^ 2 - 2 * Real.sqrt 5 - 5) * yAxisInner_sq +
          (4 : ℝ) * sqrt_five_sq))))
    · exact elimPoly_of_yAxis (Or.inr (Or.inr (Or.inl
        (by linear_combination ((-yAxisInner) ^ 2 - 2 * Real.sqrt 5 - 5) *
          (by rw [neg_sq]; exact yAxisInner_sq : (-yAxisInner) ^ 2 = -2 * Real.sqrt 5 + 5) +
          (4 : ℝ) * sqrt_five_sq))))
    · exact elimPoly_of_yAxis (Or.inr (Or.inr (Or.inr
        (by linear_combination (5 * yAxisScaledOuter ^ 2 + 2 * Real.sqrt 5 - 5) *
          yAxisScaledOuter_sq + (4 / 5 : ℝ) * sqrt_five_sq))))
    · exact elimPoly_of_yAxis (Or.inr (Or.inr (Or.inr
        (by linear_combination (5 * (-yAxisScaledOuter) ^ 2 + 2 * Real.sqrt 5 - 5) *
          (by rw [neg_sq]; exact yAxisScaledOuter_sq :
            (-yAxisScaledOuter) ^ 2 = (2 * Real.sqrt 5 + 5) / 5) +
          (4 / 5 : ℝ) * sqrt_five_sq))))
    · exact elimPoly_of_yAxis (Or.inr (Or.inr (Or.inr
        (by linear_combination (5 * yAxisScaledInner ^ 2 - 2 * Real.sqrt 5 - 5) *
          yAxisScaledInner_sq + (4 / 5 : ℝ) * sqrt_five_sq))))
    · exact elimPoly_of_yAxis (Or.inr (Or.inr (Or.inr
        (by linear_combination (5 * (-yAxisScaledInner) ^ 2 - 2 * Real.sqrt 5 - 5) *
          (by rw [neg_sq]; exact yAxisScaledInner_sq :
            (-yAxisScaledInner) ^ 2 = (-2 * Real.sqrt 5 + 5) / 5) +
          (4 / 5 : ℝ) * sqrt_five_sq))))
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨x, y, rfl⟩ : ∃ x y, p = pt x y := ⟨p 0, p 1, eq_pt_self p⟩
    simp only [pt_zero, pt_one] at h1 h2 h3 h4
    by_cases hx0 : x = 0
    · subst hx0
      rw [elimPoly1_zero_factor, mul_eq_zero, mul_eq_zero, mul_eq_zero] at h1
      simp only [thirtyThreePoints_def, mem_insert_iff, mem_singleton_iff, pt_inj, true_and]
      rcases h1 with ((hy0 | hy1) | hy4a) | hy4b
      · exact Or.inl hy0
      · have hypm : y = 1 ∨ y = -1 := sq_eq_one_iff.mp (sub_eq_zero.mp hy1)
        rcases hypm with rfl | rfl <;> simp
      · have hsq : (y ^ 2 - 5) ^ 2 = 20 := by linear_combination hy4a
        have hpm : y ^ 2 - 5 = 2 * Real.sqrt 5 ∨ y ^ 2 - 5 = -(2 * Real.sqrt 5) := by
          have h20 : (2 * Real.sqrt 5) ^ 2 = 20 := by linear_combination 4 * sqrt_five_sq
          exact sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans h20.symm)
        rcases hpm with hpos | hneg
        · have hy2 : y ^ 2 = yAxisOuter ^ 2 := by rw [yAxisOuter_sq]; linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with rfl | rfl <;> simp
        · have hy2 : y ^ 2 = yAxisInner ^ 2 := by rw [yAxisInner_sq]; linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with rfl | rfl <;> simp
      · have hsq : (5 * y ^ 2 - 5) ^ 2 = 20 := by linear_combination 5 * hy4b
        have hpm : 5 * y ^ 2 - 5 = 2 * Real.sqrt 5 ∨ 5 * y ^ 2 - 5 = -(2 * Real.sqrt 5) := by
          have h20 : (2 * Real.sqrt 5) ^ 2 = 20 := by linear_combination 4 * sqrt_five_sq
          exact sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans h20.symm)
        rcases hpm with hpos | hneg
        · have hy2 : y ^ 2 = yAxisScaledOuter ^ 2 := by rw [yAxisScaledOuter_sq]; linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy | hy <;> simp [hy]
        · have hy2 : y ^ 2 = yAxisScaledInner ^ 2 := by rw [yAxisScaledInner_sq]; linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy | hy <;> simp [hy]
    · rw [elimPoly2_factor, mul_eq_zero, mul_eq_zero, mul_eq_zero] at h2
      rw [elimPoly3_factor, mul_eq_zero, mul_eq_zero] at h3
      rw [elimPoly4_factor, mul_eq_zero] at h4
      have h4' : (x ^ 2 + y ^ 2) ^ 2 - 10 * x ^ 2 - 6 * y ^ 2 + 9 = 0 :=
        h4.resolve_left hx0
      simp only [thirtyThreePoints_def, mem_insert_iff, mem_singleton_iff, pt_inj]
      rcases h2 with ((hx0' | hy0) | hy4) | hyq
      · exact absurd hx0' hx0
      · subst hy0
        have h3' : x ^ 2 + 2 * 0 ^ 2 - 9 = 0 := by
          rcases h3 with (h3a | h3b) | h3c
          · exact absurd h3a hx0
          · exact h3b
          · norm_num at h3c
        have hx9 : x ^ 2 = 3 ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx9 with rfl | rfl <;> simp
      · have hy2 : y ^ 2 = 4 := sub_eq_zero.mp hy4
        have hx1 : (x ^ 2 - 1) ^ 2 = 0 := by
          linear_combination h4' - (2 * x ^ 2 + y ^ 2 - 2) * hy2
        have hxsq : x ^ 2 = 1 ^ 2 := by nlinarith [sq_nonneg (x ^ 2 - 1)]
        have hysq : y ^ 2 = 2 ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with rfl | rfl <;>
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with rfl | rfl <;> simp
      · have hysq : (2 * y ^ 2 - 5) ^ 2 = 5 := by linear_combination 4 * hyq
        have hpm : 2 * y ^ 2 - 5 = Real.sqrt 5 ∨ 2 * y ^ 2 - 5 = -Real.sqrt 5 :=
          sq_eq_sq_iff_eq_or_eq_neg.mp (hysq.trans sqrt_five_sq.symm)
        rcases hpm with hypos | hyneg
        · have hy2 : y ^ 2 = pentagramPlusY ^ 2 := by rw [pentagramPlusY_sq]; linarith
          have hxfac :
              (2 * x ^ 2 - (Real.sqrt 5 + 3)) * (2 * x ^ 2 - (-3 * Real.sqrt 5 + 7)) = 0 := by
            linear_combination 4 * h4' - (4 * x ^ 2 + 2 * y ^ 2 + Real.sqrt 5 - 7) * hypos -
              (4 : ℝ) * sqrt_five_sq
          rcases mul_eq_zero.mp hxfac with hxa | hxb
          · have hx2 : x ^ 2 = ((Real.sqrt 5 + 1) / 2) ^ 2 := by
              linear_combination (1 / 2 : ℝ) * hxa - (1 / 4 : ℝ) * sqrt_five_sq
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with hxval | hxval <;>
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hyval | hyval
            all_goals rw [hxval, hyval]; ring_nf; simp
          · have hx2 : x ^ 2 = ((-Real.sqrt 5 + 3) / 2) ^ 2 := by
              linear_combination (1 / 2 : ℝ) * hxb - (1 / 4 : ℝ) * sqrt_five_sq
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with hxval | hxval <;>
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hyval | hyval
            all_goals rw [hxval, hyval]; ring_nf; simp
        · have hy2 : y ^ 2 = pentagramMinusY ^ 2 := by rw [pentagramMinusY_sq]; linarith
          have hxfac :
              (2 * x ^ 2 - (-Real.sqrt 5 + 3)) * (2 * x ^ 2 - (3 * Real.sqrt 5 + 7)) = 0 := by
            linear_combination 4 * h4' - (4 * x ^ 2 + 2 * y ^ 2 - Real.sqrt 5 - 7) * hyneg -
              (4 : ℝ) * sqrt_five_sq
          rcases mul_eq_zero.mp hxfac with hxa | hxb
          · have hx2 : x ^ 2 = ((-Real.sqrt 5 + 1) / 2) ^ 2 := by
              linear_combination (1 / 2 : ℝ) * hxa - (1 / 4 : ℝ) * sqrt_five_sq
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with hxval | hxval <;>
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hyval | hyval
            all_goals rw [hxval, hyval]; ring_nf; simp
          · have hx2 : x ^ 2 = ((Real.sqrt 5 + 3) / 2) ^ 2 := by
              linear_combination (1 / 2 : ℝ) * hxb - (1 / 4 : ℝ) * sqrt_five_sq
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with hxval | hxval <;>
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hyval | hyval
            all_goals rw [hxval, hyval]; ring_nf; simp

/-! ### Section 4 Extension Polynomial System (lines 198--250) -/

private lemma not_exists_diceFive_extension_three_triples (p : EuclideanSpace ℝ (Fin 2))
    (hp1 : p ≠ pt (-1) 0) (hp2 : p ≠ pt 1 0) (hp4 : p ≠ pt 0 0)
    (hp5 : p ≠ pt 0 1) (hp6 : p ≠ pt 0 (-1))
    (tp1 : IsIsoscelesTriple p (pt (-1) 0) (pt 1 0))
    (tp17 : IsIsoscelesTriple p (pt 0 0) (pt 0 1))
    (tp18 : IsIsoscelesTriple p (pt 0 0) (pt 0 (-1))) : False := by
  rw [isIsoscelesTriple_iff_or] at tp1 tp17 tp18
  conv at tp1 => simp only [dist_sq_eq_coord, pt_zero, pt_one]
  conv at tp17 => simp only [dist_sq_eq_coord, pt_zero, pt_one]
  conv at tp18 => simp only [dist_sq_eq_coord, pt_zero, pt_one]
  set x := p 0
  set y := p 1
  ring_nf at tp1 tp17 tp18
  have hp_eq : p = pt x y := eq_pt_self p
  have hunit : x ^ 2 + y ^ 2 = 1 := by
    by_contra hne
    have h17' : x ^ 2 + y ^ 2 - y * 2 + 1 = 1 ∨ y = 1 / 2 := by
      rcases tp17 with h | h | h
      · exact absurd h hne
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have h18' : x ^ 2 + y ^ 2 + y * 2 + 1 = 1 ∨ y = -1 / 2 := by
      rcases tp18 with h | h | h
      · exact absurd h hne
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases h17' with ha | hb <;> rcases h18' with hc | hd
    · have hy0 : y = 0 := by linarith
      have hx0 : x = 0 := by nlinarith
      exact hp4 (hp_eq.trans (by rw [hx0, hy0]))
    · nlinarith
    · nlinarith
    · linarith
  rcases tp1 with h | h | h
  · have hx1 : x = 1 := by linarith
    have hy0 : y = 0 := by nlinarith
    exact hp2 (hp_eq.trans (by rw [hx1, hy0]))
  · have hx1 : x = -1 := by linarith
    have hy0 : y = 0 := by nlinarith
    exact hp1 (hp_eq.trans (by rw [hx1, hy0]))
  · have hx0 : x = 0 := by linarith
    have hy1 : y ^ 2 = 1 ^ 2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy1 with hy | hy
    · exact hp5 (hp_eq.trans (by rw [hx0, hy]))
    · exact hp6 (hp_eq.trans (by rw [hx0, hy]))

/-- The $15$ polynomial generators of the `diceFiveSet` extension contradiction system in
`ℚ[x₃, y₃, t]`. -/
noncomputable def diceFiveExtGenerators : List (MvPolynomial (Fin 3) ℚ) :=
  let x3 : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
  let y3 : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
  let t : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
  let embed23 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.aeval ![x3, y3]
  [tripleMvPoly (-1) 0 1 0 x3 y3,
    tripleMvPoly (-1) 0 x3 y3 0 0,
    tripleMvPoly (-1) 0 x3 y3 0 1,
    tripleMvPoly (-1) 0 x3 y3 0 (-1),
    tripleMvPoly 1 0 x3 y3 0 0,
    tripleMvPoly 1 0 x3 y3 0 1,
    tripleMvPoly 1 0 x3 y3 0 (-1),
    tripleMvPoly x3 y3 0 0 0 1,
    tripleMvPoly x3 y3 0 0 0 (-1),
    tripleMvPoly x3 y3 0 1 0 (-1),
    distSqMvPoly (-1) 0 x3 y3 * distSqMvPoly 1 0 x3 y3 * distSqMvPoly x3 y3 0 0 *
      distSqMvPoly x3 y3 0 1 * distSqMvPoly x3 y3 0 (-1) * t - 1,
    embed23 elimMvPoly1, embed23 elimMvPoly2, embed23 elimMvPoly3, embed23 elimMvPoly4]

/-- Characterization of common real zeros `v : Fin 3 → ℝ` of `diceFiveExtGenerators`. -/
theorem forall_aeval_diceFiveExtGenerators_iff (v : Fin 3 → ℝ) :
    (∀ f ∈ diceFiveExtGenerators, MvPolynomial.aeval v f = 0) ↔
      let p := pt (v 0) (v 1)
      IsIsoscelesTriple (pt (-1) 0) (pt 1 0) p ∧
        IsIsoscelesTriple (pt (-1) 0) p (pt 0 0) ∧
        IsIsoscelesTriple (pt (-1) 0) p (pt 0 1) ∧
        IsIsoscelesTriple (pt (-1) 0) p (pt 0 (-1)) ∧
        IsIsoscelesTriple (pt 1 0) p (pt 0 0) ∧
        IsIsoscelesTriple (pt 1 0) p (pt 0 1) ∧
        IsIsoscelesTriple (pt 1 0) p (pt 0 (-1)) ∧
        IsIsoscelesTriple p (pt 0 0) (pt 0 1) ∧
        IsIsoscelesTriple p (pt 0 0) (pt 0 (-1)) ∧
        IsIsoscelesTriple p (pt 0 1) (pt 0 (-1)) ∧
        (dist (pt (-1) 0) p ^ 2 * dist (pt 1 0) p ^ 2 * dist p (pt 0 0) ^ 2 *
          dist p (pt 0 1) ^ 2 * dist p (pt 0 (-1)) ^ 2 * v 2 - 1 = 0) ∧
        elimPoly1 (v 0) (v 1) = 0 ∧ elimPoly2 (v 0) (v 1) = 0 ∧
        elimPoly3 (v 0) (v 1) = 0 ∧ elimPoly4 (v 0) (v 1) = 0 := by
  have hEmbed : ∀ g : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.aeval v
          (MvPolynomial.aeval (R := ℚ) (S₁ := MvPolynomial (Fin 3) ℚ)
            ![MvPolynomial.X 0, MvPolynomial.X 1] g) =
        MvPolynomial.aeval ![v 0, v 1] g := by
    intro g
    rw [MvPolynomial.comp_aeval_apply]
    congr 1
    ext i
    fin_cases i <;> simp
  simp only [diceFiveExtGenerators, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, aeval_tripleMvPoly, aeval_distSqMvPoly, map_neg, map_one, map_zero, map_sub,
    map_mul, MvPolynomial.aeval_X, neg_eq_zero, ← isIsoscelesTriple_def, hEmbed,
    aeval_elimMvPoly1, aeval_elimMvPoly2, aeval_elimMvPoly3, aeval_elimMvPoly4]

/-- The `diceFiveSet` extension polynomial system (`p₁, p₅, p₆, p₇, p₁₁, p₁₂, p₁₃, p₁₇, p₁₈,
p₁₉`, the Rabinowitsch polynomial `q₁ q₅ q₉ q₁₀ q₁₁ t - 1`, and `r₁, r₂, r₃, r₄`) has no common
real zero in `ℝ³`. -/
theorem diceFiveExtSystem_no_real_zero :
    ¬ ∃ v : Fin 3 → ℝ, ∀ f ∈ diceFiveExtGenerators, MvPolynomial.aeval v f = 0 := by
  rintro ⟨v, hv⟩
  set p := pt (v 0) (v 1)
  obtain ⟨hp1, _, _, _, _, _, _, hp17, hp18, _, hrab, -⟩ :=
    (forall_aeval_diceFiveExtGenerators_iff v).mp hv
  have hq : dist (pt (-1) 0) p ^ 2 * dist (pt 1 0) p ^ 2 * dist p (pt 0 0) ^ 2 *
      dist p (pt 0 1) ^ 2 * dist p (pt 0 (-1)) ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_sub] at hrab
    norm_num at hrab
  have hd1 : p ≠ pt (-1) 0 := fun h ↦ hq (by simp [h])
  have hd2 : p ≠ pt 1 0 := fun h ↦ hq (by simp [h])
  have hd4 : p ≠ pt 0 0 := fun h ↦ hq (by simp [h])
  have hd5 : p ≠ pt 0 1 := fun h ↦ hq (by simp [h])
  have hd6 : p ≠ pt 0 (-1) := fun h ↦ hq (by simp [h])
  exact not_exists_diceFive_extension_three_triples p hd1 hd2 hd4 hd5 hd6
    hp1.rotate.rotate hp17 hp18

end Papers.arxiv_2412_05190
