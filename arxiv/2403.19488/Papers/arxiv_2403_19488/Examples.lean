module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ovidiu Popescu and Cristina Maria Păcurar,
   "Mappings contracting triangles", arXiv:2403.19488 (v1), https://arxiv.org/abs/2403.19488.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2403_19488.FixedPoint

/-!
# Separating Finite Metric Examples (Examples 2.1 and 2.2)

This module formalizes Examples 2.1 and 2.2 of Popescu and Păcurar (`arXiv:2403.19488v1`),
constructing the explicit five-point and four-point finite metric spaces and self-maps separating
Banach contractions, Petrov's triangle-perimeter contractions, maximum-side triangle contractions
(Corollary 2.1), and squared root-sum triangle contractions (Theorem 2.1 with
$\varphi(a, b, c) = (\sqrt{a} + \sqrt{b} + \sqrt{c})^2$).

## Main declarations

- `Papers.arxiv_2403_19488.Example1Point`, `Papers.arxiv_2403_19488.example1Map`:
  the five-point metric space $X = \{A, B, C, D, E\}$ and self-map $TA = C$, $TB = D$,
  $TC = TD = TE = E$ of Example 2.1.
- `Papers.arxiv_2403_19488.isTriangleContractionWith_maxSideGauge_example1Map`,
  `Papers.arxiv_2403_19488.not_contractingWith_example1Map`,
  `Papers.arxiv_2403_19488.fixedPoints_example1Map_eq_singleton`:
  verification that `example1Map` contracts triangles with `maxSideGauge` and $\alpha = 3 / 4$,
  is not a Banach contraction ($d(TA, TC) = 3 > 2 = d(A, C)$), and has unique fixed point $E$.
- `trianglePerimeter_example1Map_ABC_eq_eight`,
  `isTrianglePerimeterContractionWith_example1Map`:
  formal verification of the perimeter calculation in Example 2.1
  (`Mappings_contracting_triangles.tex`, lines 370–371):
  $d(TA, TB) + d(TB, TC) + d(TA, TC) = 2 + 3 + 3 = 8 < 10$, and in fact
  `example1Map` contracts triangle perimeters on all triples with $\alpha = 4 / 5$.
- `Papers.arxiv_2403_19488.Example2Point`, `Papers.arxiv_2403_19488.example2Map`:
  the four-point metric space $X = \{A, B, C, D\}$ and self-map $TA = TC = C$, $TB = TD = D$ of
  Example 2.2.
- `Papers.arxiv_2403_19488.not_isTrianglePerimeterContraction_example2Map`,
  `Papers.arxiv_2403_19488.not_isTriangleContractionWith_maxSideGauge_example2Map`,
  `Papers.arxiv_2403_19488.isTriangleContractionWith_sqrtSumSqGauge_example2Map`,
  `Papers.arxiv_2403_19488.fixedPoints_example2Map_eq_pair`:
  verification that `example2Map` fails both Petrov's triangle-perimeter contraction and
  Corollary 2.1's maximum-side contraction, yet contracts triangles with `sqrtSumSqGauge` and
  $\alpha = 2 / 3$ and attains the sharp bound of two fixed points $\{C, D\}$.

## Source correspondence

- Source file: `Mappings_contracting_triangles.tex`
  (`arXiv:2403.19488v1`)
- Section 2, Example 2.1 (lines 356–401): `Example1Point`, `example1Dist`,
  `three_le_card_example1Point`, `example1Map`,
  `isTriangleContractionWith_maxSideGauge_example1Map`, `not_contractingWith_example1Map`,
  `fixedPoints_example1Map_eq_singleton`, `trianglePerimeter_example1Map_ABC_eq_eight`,
  `isTrianglePerimeterContractionWith_example1Map`
- Section 2, Example 2.2 (lines 403–440): `Example2Point`, `example2Dist`,
  `three_le_card_example2Point`, `example2Map`,
  `not_isTrianglePerimeterContraction_example2Map`,
  `not_isTriangleContractionWith_maxSideGauge_example2Map`,
  `isTriangleContractionWith_sqrtSumSqGauge_example2Map`,
  `fixedPoints_example2Map_eq_pair`
-/

@[expose] public section

open Filter Function Set
open scoped Topology NNReal

namespace Papers.arxiv_2403_19488

/-! ### Example 2.1 -/

/-- Five-point carrier $X = \{A, B, C, D, E\}$ of Example 2.1. -/
inductive Example1Point : Type
  /-- Vertex $A$. -/
  | A
  /-- Vertex $B$. -/
  | B
  /-- Vertex $C$. -/
  | C
  /-- Vertex $D$. -/
  | D
  /-- Vertex $E$. -/
  | E
  deriving DecidableEq

/-- Rational-valued metric table for `Example1Point`: $d(A, B) = d(A, D) = d(A, E) = d(B, C) =
d(B, E) = 4$, $d(C, E) = d(D, E) = 3$, and $d(A, C) = d(B, D) = d(C, D) = 2$. -/
def example1Dist : Example1Point → Example1Point → ℚ
  | .A, .A => 0
  | .B, .B => 0
  | .C, .C => 0
  | .D, .D => 0
  | .E, .E => 0
  | .A, .B | .B, .A => 4
  | .A, .D | .D, .A => 4
  | .A, .E | .E, .A => 4
  | .B, .C | .C, .B => 4
  | .B, .E | .E, .B => 4
  | .C, .E | .E, .C => 3
  | .D, .E | .E, .D => 3
  | .A, .C | .C, .A => 2
  | .B, .D | .D, .B => 2
  | .C, .D | .D, .C => 2

namespace Example1Point

instance : Nonempty Example1Point := ⟨.A⟩

instance : MetricSpace Example1Point where
  dist x y := (example1Dist x y : ℝ)
  dist_self x := by cases x <;> simp [example1Dist]
  dist_comm x y := by cases x <;> cases y <;> rfl
  dist_triangle x y z := by cases x <;> cases y <;> cases z <;> simp [example1Dist] <;> norm_num
  eq_of_dist_eq_zero {x y} h := by cases x <;> cases y <;> simp [example1Dist] at h ⊢

/-- Distance evaluation formula on `Example1Point`. -/
@[simp, grind =]
lemma dist_eq (x y : Example1Point) : dist x y = (example1Dist x y : ℝ) :=
  rfl

instance : CompleteSpace Example1Point := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
  have hlt := hN n hn N le_rfl
  cases h1 : u n <;> cases h2 : u N <;>
    simp [h1, h2, Example1Point.dist_eq, example1Dist] at hlt ⊢

end Example1Point

/-- `Example1Point` has cardinality $5 \ge 3$. -/
theorem three_le_card_example1Point : 3 ≤ ENat.card Example1Point := by
  have hinj : Function.Injective (![Example1Point.A, .B, .C] : Fin 3 → Example1Point) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  simpa using ENat.card_le_card_of_injective hinj

/-- Self-map $T : X \to X$ of Example 2.1: $TA = C$, $TB = D$, and $TC = TD = TE = E$. -/
def example1Map : Example1Point → Example1Point
  | .A => .C
  | .B => .D
  | .C => .E
  | .D => .E
  | .E => .E

/-- Definitional unfolding of `example1Map`. -/
lemma example1Map_def :
    example1Map = fun x ↦ match x with
      | .A => .C
      | .B => .D
      | .C => .E
      | .D => .E
      | .E => .E :=
  rfl

@[simp, grind =]
lemma example1Map_A : example1Map .A = .C := rfl

@[simp, grind =]
lemma example1Map_B : example1Map .B = .D := rfl

@[simp, grind =]
lemma example1Map_C : example1Map .C = .E := rfl

@[simp, grind =]
lemma example1Map_D : example1Map .D = .E := rfl

@[simp, grind =]
lemma example1Map_E : example1Map .E = .E := rfl

/-- **Example 2.1 (positive contraction)**: `example1Map` contracts triangles with respect to
`maxSideGauge` and factor $\alpha = 3 / 4$. -/
theorem isTriangleContractionWith_maxSideGauge_example1Map :
    IsTriangleContractionWith maxSideGauge (3 / 4) example1Map := by
  rw [isTriangleContractionWith_maxSideGauge_iff]
  refine ⟨by norm_num, by norm_num, fun x y z hxy hyz hxz ↦ ?_⟩
  cases x <;> cases y <;> cases z <;>
    simp only [ne_eq, not_true_eq_false] at hxy hyz hxz <;>
    simp only [example1Map_A, example1Map_B, example1Map_C, example1Map_D, example1Map_E,
      Example1Point.dist_eq, example1Dist, Rat.cast_ofNat, Rat.cast_zero] <;>
    norm_num

/-- **Example 2.1 (not a Banach contraction)**: `example1Map` is not a contraction for any
$K \in [0, 1)$, since $d(TA, TC) = d(C, E) = 3 > 2 = d(A, C)$. -/
theorem not_contractingWith_example1Map (K : ℝ≥0) : ¬ ContractingWith K example1Map := by
  intro hK
  have hle := hK.dist_le_mul Example1Point.A Example1Point.C
  simp only [example1Map_A, example1Map_C, Example1Point.dist_eq, example1Dist,
    Rat.cast_ofNat] at hle
  have hK_lt : (K : ℝ) < 1 := NNReal.coe_lt_one.mpr hK.1
  nlinarith

/-- The unique fixed point of `example1Map` is $E$. -/
theorem fixedPoints_example1Map_eq_singleton :
    fixedPoints example1Map = {Example1Point.E} := by
  ext x
  cases x <;> simp [IsFixedPt]

/-- **Example 2.1 (perimeter evaluation)**: on the triple $(A, B, C)$, the image triangle
perimeter is $d(TA, TB) + d(TB, TC) + d(TA, TC) = d(C, D) + d(D, E) + d(C, E) = 2 + 3 + 3 = 8$
(not $10$ as stated in line 370 of `Mappings_contracting_triangles.tex`). -/
theorem trianglePerimeter_example1Map_ABC_eq_eight :
    trianglePerimeter (example1Map .A) (example1Map .B) (example1Map .C) = 8 := by
  simp only [trianglePerimeter_def, example1Map_A, example1Map_B, example1Map_C,
    Example1Point.dist_eq, example1Dist, Rat.cast_ofNat]
  norm_num

/-- **Example 2.1 (perimeter contraction)**: contrary to lines 370–371 of
`Mappings_contracting_triangles.tex`, `example1Map` actually satisfies Petrov's
triangle-perimeter contraction inequality on all $10$ triples of distinct points with factor
$\alpha = 4 / 5$. -/
theorem isTrianglePerimeterContractionWith_example1Map :
    IsTrianglePerimeterContractionWith (4 / 5) example1Map := by
  rw [isTrianglePerimeterContractionWith_iff]
  refine ⟨by norm_num, by norm_num, fun x y z hxy hyz hxz ↦ ?_⟩
  cases x <;> cases y <;> cases z <;>
    simp only [ne_eq, not_true_eq_false] at hxy hyz hxz <;>
    simp only [trianglePerimeter_def, example1Map_A, example1Map_B, example1Map_C,
      example1Map_D, example1Map_E, Example1Point.dist_eq, example1Dist,
      Rat.cast_ofNat, Rat.cast_zero] <;>
    norm_num

/-! ### Example 2.2 -/

/-- Four-point carrier $X = \{A, B, C, D\}$ of Example 2.2. -/
inductive Example2Point : Type
  /-- Vertex $A$. -/
  | A
  /-- Vertex $B$. -/
  | B
  /-- Vertex $C$. -/
  | C
  /-- Vertex $D$. -/
  | D
  deriving DecidableEq

/-- Rational-valued metric table for `Example2Point`: $d(A, B) = d(A, C) = d(A, D) = d(B, C) =
d(B, D) = 2$ and $d(C, D) = 3$. -/
def example2Dist : Example2Point → Example2Point → ℚ
  | .A, .A => 0
  | .B, .B => 0
  | .C, .C => 0
  | .D, .D => 0
  | .A, .B | .B, .A => 2
  | .A, .C | .C, .A => 2
  | .A, .D | .D, .A => 2
  | .B, .C | .C, .B => 2
  | .B, .D | .D, .B => 2
  | .C, .D | .D, .C => 3

namespace Example2Point

instance : Nonempty Example2Point := ⟨.A⟩

instance : MetricSpace Example2Point where
  dist x y := (example2Dist x y : ℝ)
  dist_self x := by cases x <;> simp [example2Dist]
  dist_comm x y := by cases x <;> cases y <;> rfl
  dist_triangle x y z := by cases x <;> cases y <;> cases z <;> simp [example2Dist] <;> norm_num
  eq_of_dist_eq_zero {x y} h := by cases x <;> cases y <;> simp [example2Dist] at h ⊢

/-- Distance evaluation formula on `Example2Point`. -/
@[simp, grind =]
lemma dist_eq (x y : Example2Point) : dist x y = (example2Dist x y : ℝ) :=
  rfl

instance : CompleteSpace Example2Point := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
  have hlt := hN n hn N le_rfl
  cases h1 : u n <;> cases h2 : u N <;>
    simp [h1, h2, Example2Point.dist_eq, example2Dist] at hlt ⊢

end Example2Point

/-- `Example2Point` has cardinality $4 \ge 3$. -/
theorem three_le_card_example2Point : 3 ≤ ENat.card Example2Point := by
  have hinj : Function.Injective (![Example2Point.A, .B, .C] : Fin 3 → Example2Point) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  simpa using ENat.card_le_card_of_injective hinj

/-- Self-map $T : X \to X$ of Example 2.2: $TA = TC = C$ and $TB = TD = D$. -/
def example2Map : Example2Point → Example2Point
  | .A => .C
  | .B => .D
  | .C => .C
  | .D => .D

/-- Definitional unfolding of `example2Map`. -/
lemma example2Map_def :
    example2Map = fun x ↦ match x with
      | .A => .C
      | .B => .D
      | .C => .C
      | .D => .D :=
  rfl

@[simp, grind =]
lemma example2Map_A : example2Map .A = .C := rfl

@[simp, grind =]
lemma example2Map_B : example2Map .B = .D := rfl

@[simp, grind =]
lemma example2Map_C : example2Map .C = .C := rfl

@[simp, grind =]
lemma example2Map_D : example2Map .D = .D := rfl

/-- **Example 2.2 (fails Petrov's perimeter contraction)**: `example2Map` does not contract
perimeters of triangles, since on $(A, B, C)$ we have
$p(TA, TB, TC) = 6 = p(A, B, C)$. -/
theorem not_isTrianglePerimeterContraction_example2Map :
    ¬ IsTrianglePerimeterContraction example2Map := by
  rintro ⟨α, _, hα₁, hbound⟩
  have hABC := hbound (by decide : Example2Point.A ≠ .B) (by decide : Example2Point.B ≠ .C)
    (by decide : Example2Point.A ≠ .C)
  simp only [trianglePerimeter_def, example2Map_A, example2Map_B, example2Map_C,
    Example2Point.dist_eq, example2Dist, Rat.cast_ofNat, Rat.cast_zero] at hABC
  linarith

/-- **Example 2.2 (fails Corollary 2.1's maximum-side contraction)**: `example2Map` is not a
triangle contraction for `maxSideGauge` and any $\alpha < 1$, since on $(A, B, C)$ we have
$M(TA, TB, TC) = 3 > 2 = M(A, B, C)$. -/
theorem not_isTriangleContractionWith_maxSideGauge_example2Map (α : ℝ) :
    ¬ IsTriangleContractionWith maxSideGauge α example2Map := by
  intro hT
  rw [isTriangleContractionWith_maxSideGauge_iff] at hT
  obtain ⟨hα₀, hα₁, hbound⟩ := hT
  have hABC := hbound (by decide : Example2Point.A ≠ .B) (by decide : Example2Point.B ≠ .C)
    (by decide : Example2Point.A ≠ .C)
  simp only [example2Map_A, example2Map_B, example2Map_C,
    Example2Point.dist_eq, example2Dist, Rat.cast_ofNat, Rat.cast_zero] at hABC
  norm_num at hABC
  linarith

/-- **Example 2.2 (positive contraction with `sqrtSumSqGauge`)**: `example2Map` contracts
triangles with $\varphi(a, b, c) = (\sqrt{a} + \sqrt{b} + \sqrt{c})^2$ (`sqrtSumSqGauge`)
and factor $\alpha = 2 / 3$. -/
theorem isTriangleContractionWith_sqrtSumSqGauge_example2Map :
    IsTriangleContractionWith sqrtSumSqGauge (2 / 3) example2Map := by
  rw [isTriangleContractionWith_iff]
  refine ⟨isTriangleGauge_sqrtSumSqGauge, by norm_num, by norm_num, fun x y z hxy hyz hxz ↦ ?_⟩
  simp only [coe_sqrtSumSqGauge_apply, coe_nndist, Example2Point.dist_eq]
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h23_sq : (Real.sqrt 2 * Real.sqrt 3) ^ 2 = 6 := by
    calc (Real.sqrt 2 * Real.sqrt 3) ^ 2 = Real.sqrt 2 ^ 2 * Real.sqrt 3 ^ 2 := by ring
      _ = 2 * 3 := by rw [hs2_sq, hs3_sq]
      _ = 6 := by norm_num
  cases x <;> cases y <;> cases z <;>
    simp only [ne_eq, not_true_eq_false] at hxy hyz hxz <;>
    simp only [example2Map_A, example2Map_B, example2Map_C, example2Map_D,
      example2Dist, Rat.cast_ofNat, Rat.cast_zero, Real.sqrt_zero] <;>
    nlinarith

/-- **Example 2.2 (sharpness of two fixed points)**: the fixed-point set of `example2Map` is
$\{C, D\}$, attaining the upper bound of $2$ fixed points in Theorem 2.1. -/
theorem fixedPoints_example2Map_eq_pair :
    fixedPoints example2Map = {Example2Point.C, Example2Point.D} := by
  ext x
  cases x <;> simp [IsFixedPt]

end Papers.arxiv_2403_19488
