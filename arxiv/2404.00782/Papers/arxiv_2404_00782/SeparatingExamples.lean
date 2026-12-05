module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ovidiu Popescu, Cristina Maria Păcurar,
   "Fixed point theorem for generalized Chatterjea type mappings", arXiv:2404.00782v1,
   https://arxiv.org/abs/2404.00782v1, DOI: https://doi.org/10.1007/s10474-024-01455-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Isometry
public import Papers.arxiv_2404_00782.FixedPointTheorem

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Six-Point Metric Prism and Discontinuous Real Step Separating Examples

Concrete complete-metric separating examples from Section 2 (Examples 2.2 and 2.3) of Ovidiu
Popescu and Cristina Maria Păcurar, *Fixed point theorem for generalized Chatterjea type mappings*
(`arXiv:2404.00782v1`). Both examples satisfy all hypotheses of the generalized Chatterjea
fixed-point theorem with contraction constant $\lambda = 1 / 3$ and admit a unique fixed point,
while simultaneously failing the classical Chatterjea, Petrov triangle-perimeter, Petrov–Bisht
generalized Kannan (as well as the literal printed Section 1 inequality), and classical Kannan
contraction conditions; the second example on $\mathbb{R}$ is additionally discontinuous.

## Main declarations

- `Papers.arxiv_2404_00782.SixPointPrism`, `Papers.arxiv_2404_00782.sixPointNatDist`,
  `Papers.arxiv_2404_00782.sixPointDist`, `Papers.arxiv_2404_00782.sixPointEmbed`,
  `Papers.arxiv_2404_00782.dist_sixPointEmbed`, `Papers.arxiv_2404_00782.isometry_sixPointEmbed`,
  `Papers.arxiv_2404_00782.fintypeCard_sixPointPrism`,
  `Papers.arxiv_2404_00782.enatCard_sixPointPrism`,
  `Papers.arxiv_2404_00782.three_le_enatCard_sixPointPrism`,
  `Papers.arxiv_2404_00782.sixPointPrism_distances`: the six-vertex metric prism
  $\{A, B, C, D, E, F\}$, its $\ell^\infty_3$ isometric embedding, completeness and cardinality
  instances, and verification of all fifteen off-diagonal distances.
- `Papers.arxiv_2404_00782.sixPointMap`,
  `Papers.arxiv_2404_00782.trianglePerimeter_sixPointMap_eq_three`,
  `Papers.arxiv_2404_00782.trianglePerimeter_sixPointMap_eq_two`,
  `Papers.arxiv_2404_00782.trianglePerimeter_sixPointMap_eq_zero`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_sixPointMap_eq_twelve`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_sixPointMap_eq_eleven`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_sixPointMap_eq_ten`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_sixPointMap_eq_nine`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_sixPointMap_eq_seven`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_sixPointMap_eq_six`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjeaWith_sixPointMap`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjea_sixPointMap`,
  `Papers.arxiv_2404_00782.apply_apply_ne_sixPointMap`,
  `Papers.arxiv_2404_00782.existsUnique_fixedPt_sixPointMap`,
  `Papers.arxiv_2404_00782.not_isChatterjeaContraction_sixPointMap`,
  `Papers.arxiv_2404_00782.not_isTrianglePerimeterContraction_sixPointMap`,
  `Papers.arxiv_2404_00782.not_isGeneralizedKannan_sixPointMap`,
  `Papers.arxiv_2404_00782.not_isPrintedGeneralizedKannan_sixPointMap`,
  `Papers.arxiv_2404_00782.not_isKannanContraction_sixPointMap`: the prism self-map $T$, all
  twenty perimeter and cross-sum evaluations, generalized Chatterjea contraction with
  $\lambda = 1 / 3$, unique fixed point $F$, and full four-class separation on a finite metric
  space.
- `Papers.arxiv_2404_00782.stepTwoMap`,
  `Papers.arxiv_2404_00782.trianglePerimeter_stepTwoMap_of_lt_two`,
  `Papers.arxiv_2404_00782.trianglePerimeter_stepTwoMap_of_two_le`,
  `Papers.arxiv_2404_00782.stepTwoMap_regime_two_lt_one_ge`,
  `Papers.arxiv_2404_00782.stepTwoMap_regime_one_lt_two_ge`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjeaWith_stepTwoMap`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjea_stepTwoMap`,
  `Papers.arxiv_2404_00782.apply_apply_ne_stepTwoMap`,
  `Papers.arxiv_2404_00782.existsUnique_fixedPt_stepTwoMap`,
  `Papers.arxiv_2404_00782.not_isTrianglePerimeterContraction_stepTwoMap`,
  `Papers.arxiv_2404_00782.not_isGeneralizedKannan_stepTwoMap`,
  `Papers.arxiv_2404_00782.not_isPrintedGeneralizedKannan_stepTwoMap`,
  `Papers.arxiv_2404_00782.not_isKannanContraction_stepTwoMap`,
  `Papers.arxiv_2404_00782.not_isChatterjeaContraction_stepTwoMap`,
  `Papers.arxiv_2404_00782.not_continuous_stepTwoMap`: the discontinuous step function on
  $\mathbb{R}$, its four ordered-triple regimes, generalized Chatterjea bound with
  $\lambda = 1 / 3$, unique fixed point $0$, and counterexample witnesses for continuity and all
  four comparison classes.
- `Papers.arxiv_2404_00782.sixPointMap_separating_summary`,
  `Papers.arxiv_2404_00782.stepTwoMap_separating_summary`,
  `Papers.arxiv_2404_00782.exists_finite_complete_generalizedChatterjea_separating_all`,
  `Papers.arxiv_2404_00782.exists_discontinuous_generalizedChatterjea_separating_all`: packaged
  non-vacuity and class-separation theorems confirming intended-domain joint satisfiability of the
  main fixed-point theorem outside all four classical and three-point comparison classes.

## Source correspondence

- Paper source: `Chatterjea.tex` (`arXiv:2404.00782v1`)
- Section 2, Example 2.2 and Figure 1 / `\label{Ex}` (lines 277–362):
  `Papers.arxiv_2404_00782.SixPointPrism`, `Papers.arxiv_2404_00782.sixPointNatDist`,
  `Papers.arxiv_2404_00782.sixPointNatDist_def`,
  `Papers.arxiv_2404_00782.sixPointNatDist_self`,
  `Papers.arxiv_2404_00782.sixPointNatDist_comm`,
  `Papers.arxiv_2404_00782.sixPointNatDist_triangle`,
  `Papers.arxiv_2404_00782.sixPointNatDist_eq_zero`, `Papers.arxiv_2404_00782.sixPointDist`,
  `Papers.arxiv_2404_00782.sixPointDist_def`, `Papers.arxiv_2404_00782.sixPointDist_apply`,
  `Papers.arxiv_2404_00782.SixPointPrism.dist_eq`,
  `Papers.arxiv_2404_00782.SixPointPrism.equivFinSix`,
  `Papers.arxiv_2404_00782.fintypeCard_sixPointPrism`,
  `Papers.arxiv_2404_00782.enatCard_sixPointPrism`,
  `Papers.arxiv_2404_00782.three_le_enatCard_sixPointPrism`,
  `Papers.arxiv_2404_00782.sixPointCoord`, `Papers.arxiv_2404_00782.sixPointCoord_def`,
  `Papers.arxiv_2404_00782.sixPointEmbed`, `Papers.arxiv_2404_00782.sixPointEmbed_def`,
  `Papers.arxiv_2404_00782.sixPointEmbed_apply`,
  `Papers.arxiv_2404_00782.dist_sixPointEmbed`,
  `Papers.arxiv_2404_00782.isometry_sixPointEmbed`,
  `Papers.arxiv_2404_00782.sixPointPrism_distances`, `Papers.arxiv_2404_00782.sixPointMap`,
  `Papers.arxiv_2404_00782.sixPointMap_def`, `Papers.arxiv_2404_00782.sixPointMap_A`,
  `Papers.arxiv_2404_00782.sixPointMap_B`, `Papers.arxiv_2404_00782.sixPointMap_C`,
  `Papers.arxiv_2404_00782.sixPointMap_D`, `Papers.arxiv_2404_00782.sixPointMap_E`,
  `Papers.arxiv_2404_00782.sixPointMap_F`,
  `Papers.arxiv_2404_00782.trianglePerimeter_sixPointMap_eq_three`,
  `Papers.arxiv_2404_00782.trianglePerimeter_sixPointMap_eq_two`,
  `Papers.arxiv_2404_00782.trianglePerimeter_sixPointMap_eq_zero`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_sixPointMap_eq_twelve`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_sixPointMap_eq_eleven`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_sixPointMap_eq_ten`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_sixPointMap_eq_nine`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_sixPointMap_eq_seven`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_sixPointMap_eq_six`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjeaWith_sixPointMap`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjea_sixPointMap`,
  `Papers.arxiv_2404_00782.sixPointMap_apply_apply`,
  `Papers.arxiv_2404_00782.apply_apply_ne_sixPointMap`,
  `Papers.arxiv_2404_00782.minimalPeriod_ne_two_sixPointMap`,
  `Papers.arxiv_2404_00782.isFixedPt_sixPointMap_iff`,
  `Papers.arxiv_2404_00782.fixedPoints_sixPointMap`,
  `Papers.arxiv_2404_00782.existsUnique_fixedPt_sixPointMap`,
  `Papers.arxiv_2404_00782.dist_sixPointMap_B_D`,
  `Papers.arxiv_2404_00782.chatterjeaPairSum_sixPointMap_B_D`,
  `Papers.arxiv_2404_00782.not_isChatterjeaContraction_sixPointMap`,
  `Papers.arxiv_2404_00782.trianglePerimeter_sixPointMap_A_B_C`,
  `Papers.arxiv_2404_00782.trianglePerimeter_sixPointPrism_A_B_C`,
  `Papers.arxiv_2404_00782.not_isTrianglePerimeterContractionWith_sixPointMap`,
  `Papers.arxiv_2404_00782.not_isTrianglePerimeterContraction_sixPointMap`,
  `Papers.arxiv_2404_00782.not_isPrintedGeneralizedKannanWith_sixPointMap`,
  `Papers.arxiv_2404_00782.not_isPrintedGeneralizedKannan_sixPointMap`,
  `Papers.arxiv_2404_00782.trianglePerimeter_sixPointMap_B_C_D`,
  `Papers.arxiv_2404_00782.kannanTripleSum_sixPointMap_B_C_D`,
  `Papers.arxiv_2404_00782.not_isGeneralizedKannanWith_sixPointMap`,
  `Papers.arxiv_2404_00782.not_isGeneralizedKannan_sixPointMap`,
  `Papers.arxiv_2404_00782.dist_sixPointMap_B_C`,
  `Papers.arxiv_2404_00782.kannanPairSum_sixPointMap_B_C`,
  `Papers.arxiv_2404_00782.not_isKannanContraction_sixPointMap`,
  `Papers.arxiv_2404_00782.sixPointMap_separating_summary`,
  `Papers.arxiv_2404_00782.exists_finite_complete_generalizedChatterjea_separating_all`
- Section 2, Example 2.3 (lines 364–412):
  `Papers.arxiv_2404_00782.stepTwoMap`, `Papers.arxiv_2404_00782.stepTwoMap_def`,
  `Papers.arxiv_2404_00782.stepTwoMap_apply`, `Papers.arxiv_2404_00782.stepTwoMap_of_lt`,
  `Papers.arxiv_2404_00782.stepTwoMap_of_ge`,
  `Papers.arxiv_2404_00782.trianglePerimeter_stepTwoMap_of_lt_two`,
  `Papers.arxiv_2404_00782.trianglePerimeter_stepTwoMap_of_two_le`,
  `Papers.arxiv_2404_00782.stepTwoMap_regime_two_lt_one_ge`,
  `Papers.arxiv_2404_00782.stepTwoMap_regime_one_lt_two_ge`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjeaWith_stepTwoMap`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjea_stepTwoMap`,
  `Papers.arxiv_2404_00782.stepTwoMap_apply_apply`,
  `Papers.arxiv_2404_00782.apply_apply_ne_stepTwoMap`,
  `Papers.arxiv_2404_00782.minimalPeriod_ne_two_stepTwoMap`,
  `Papers.arxiv_2404_00782.isFixedPt_stepTwoMap_iff`,
  `Papers.arxiv_2404_00782.fixedPoints_stepTwoMap`,
  `Papers.arxiv_2404_00782.existsUnique_fixedPt_stepTwoMap`,
  `Papers.arxiv_2404_00782.trianglePerimeter_stepTwoMap_witness`,
  `Papers.arxiv_2404_00782.trianglePerimeter_real_witness`,
  `Papers.arxiv_2404_00782.not_isTrianglePerimeterContractionWith_stepTwoMap`,
  `Papers.arxiv_2404_00782.not_isTrianglePerimeterContraction_stepTwoMap`,
  `Papers.arxiv_2404_00782.not_isPrintedGeneralizedKannanWith_stepTwoMap`,
  `Papers.arxiv_2404_00782.not_isPrintedGeneralizedKannan_stepTwoMap`,
  `Papers.arxiv_2404_00782.trianglePerimeter_stepTwoMap_zero_one_two`,
  `Papers.arxiv_2404_00782.kannanTripleSum_stepTwoMap_zero_one_two`,
  `Papers.arxiv_2404_00782.not_isGeneralizedKannanWith_stepTwoMap`,
  `Papers.arxiv_2404_00782.not_isGeneralizedKannan_stepTwoMap`,
  `Papers.arxiv_2404_00782.dist_stepTwoMap_one_two`,
  `Papers.arxiv_2404_00782.kannanPairSum_stepTwoMap_one_two`,
  `Papers.arxiv_2404_00782.not_isKannanContraction_stepTwoMap`,
  `Papers.arxiv_2404_00782.chatterjeaPairSum_stepTwoMap_one_two`,
  `Papers.arxiv_2404_00782.not_isChatterjeaContraction_stepTwoMap`,
  `Papers.arxiv_2404_00782.not_continuous_stepTwoMap`,
  `Papers.arxiv_2404_00782.stepTwoMap_separating_summary`,
  `Papers.arxiv_2404_00782.exists_discontinuous_generalizedChatterjea_separating_all`
-/

@[expose] public section

namespace Papers.arxiv_2404_00782

/-! ### Finite Six-Point Metric Prism Example -/

section SixPointPrismExample

open Set Function

/-- Six-element vertex carrier $\{A, B, C, D, E, F\}$ of the finite metric prism separating
generalized Chatterjea contractions from classical Chatterjea, Kannan, triangle-perimeter, and
generalized Kannan contractions. -/
inductive SixPointPrism : Type
  /-- Left apex vertex $A$ adjacent to $B$ and $C$. -/
  | A
  /-- Upper-left prism vertex $B$ adjacent to $A$, $C$, and $D$. -/
  | B
  /-- Lower-left prism vertex $C$ adjacent to $A$, $B$, and $E$. -/
  | C
  /-- Upper-right prism vertex $D$ adjacent to $B$, $E$, and $F$. -/
  | D
  /-- Lower-right prism vertex $E$ adjacent to $C$, $D$, and $F$. -/
  | E
  /-- Right apex vertex $F$ adjacent to $D$ and $E$. -/
  | F
  deriving DecidableEq, Repr

/-- Symmetric integer shortest-path distance on `SixPointPrism`: $0$ on the diagonal, $1$ on the
eight edges $(A, B)$, $(A, C)$, $(B, C)$, $(B, D)$, $(C, E)$, $(D, E)$, $(D, F)$, $(E, F)$, $2$ on
the six pairs $(A, D)$, $(A, E)$, $(B, E)$, $(C, D)$, $(B, F)$, $(C, F)$, and $3$ on $(A, F)$. -/
def sixPointNatDist : SixPointPrism → SixPointPrism → ℕ
  | .A, .A | .B, .B | .C, .C | .D, .D | .E, .E | .F, .F => 0
  | .A, .B | .B, .A | .A, .C | .C, .A | .B, .C | .C, .B
  | .B, .D | .D, .B | .C, .E | .E, .C
  | .D, .E | .E, .D | .D, .F | .F, .D | .E, .F | .F, .E => 1
  | .A, .D | .D, .A | .A, .E | .E, .A
  | .B, .E | .E, .B | .C, .D | .D, .C
  | .B, .F | .F, .B | .C, .F | .F, .C => 2
  | .A, .F | .F, .A => 3

/-- Explicit unfolding formula for `Metric.sixPointNatDist`. -/
lemma sixPointNatDist_def :
    sixPointNatDist = fun x y ↦ match x, y with
      | .A, .A | .B, .B | .C, .C | .D, .D | .E, .E | .F, .F => 0
      | .A, .B | .B, .A | .A, .C | .C, .A | .B, .C | .C, .B
      | .B, .D | .D, .B | .C, .E | .E, .C
      | .D, .E | .E, .D | .D, .F | .F, .D | .E, .F | .F, .E => 1
      | .A, .D | .D, .A | .A, .E | .E, .A
      | .B, .E | .E, .B | .C, .D | .D, .C
      | .B, .F | .F, .B | .C, .F | .F, .C => 2
      | .A, .F | .F, .A => 3 :=
  rfl

/-- `Metric.sixPointNatDist` vanishes on the diagonal. -/
@[simp]
lemma sixPointNatDist_self (x : SixPointPrism) : sixPointNatDist x x = 0 := by
  cases x <;> rfl

/-- Symmetry of `Metric.sixPointNatDist`. -/
theorem sixPointNatDist_comm (x y : SixPointPrism) :
    sixPointNatDist x y = sixPointNatDist y x := by
  cases x <;> cases y <;> rfl

/-- Triangle inequality for `Metric.sixPointNatDist` across all triples in `SixPointPrism`. -/
theorem sixPointNatDist_triangle (x y z : SixPointPrism) :
    sixPointNatDist x z ≤ sixPointNatDist x y + sixPointNatDist y z := by
  cases x <;> cases y <;> cases z <;> decide

/-- `Metric.sixPointNatDist x y = 0` holds if and only if `x = y`. -/
@[simp]
lemma sixPointNatDist_eq_zero {x y : SixPointPrism} : sixPointNatDist x y = 0 ↔ x = y := by
  cases x <;> cases y <;> decide

/-- Real-valued graph distance on `SixPointPrism` cast from `Metric.sixPointNatDist`. -/
def sixPointDist (x y : SixPointPrism) : ℝ :=
  (sixPointNatDist x y : ℝ)

/-- Explicit unfolding formula for `Metric.sixPointDist`. -/
lemma sixPointDist_def : sixPointDist = fun x y ↦ (sixPointNatDist x y : ℝ) :=
  rfl

/-- Evaluation formula for `Metric.sixPointDist`. -/
@[simp, grind =]
lemma sixPointDist_apply (x y : SixPointPrism) :
    sixPointDist x y = (sixPointNatDist x y : ℝ) :=
  rfl

namespace SixPointPrism

/-- `SixPointPrism` is nonempty, witnessed by `A`. -/
instance instNonempty : Nonempty SixPointPrism :=
  ⟨.A⟩

/-- `SixPointPrism` is nontrivial ($A \ne B$). -/
instance instNontrivial : Nontrivial SixPointPrism :=
  ⟨.A, .B, by decide⟩

/-- Metric space structure on `SixPointPrism` with `dist = sixPointDist`. -/
instance instMetricSpace : MetricSpace SixPointPrism where
  dist := sixPointDist
  dist_self x := by simp
  dist_comm x y := by simp [sixPointNatDist_comm]
  dist_triangle x y z := by
    simp only [sixPointDist_apply]
    exact_mod_cast sixPointNatDist_triangle x y z
  eq_of_dist_eq_zero {x y} h := by
    simp only [sixPointDist_apply, Nat.cast_eq_zero, sixPointNatDist_eq_zero] at h
    exact h

/-- Distance evaluation formula on `SixPointPrism` in terms of `sixPointNatDist`. -/
@[simp, grind =]
lemma dist_eq (x y : SixPointPrism) : dist x y = (sixPointNatDist x y : ℝ) :=
  rfl

/-- Explicit equivalence between `SixPointPrism` and `Fin 6`. -/
def equivFinSix : SixPointPrism ≃ Fin 6 where
  toFun
    | .A => 0
    | .B => 1
    | .C => 2
    | .D => 3
    | .E => 4
    | .F => 5
  invFun
    | ⟨0, _⟩ => .A
    | ⟨1, _⟩ => .B
    | ⟨2, _⟩ => .C
    | ⟨3, _⟩ => .D
    | ⟨4, _⟩ => .E
    | _ => .F
  left_inv x := by cases x <;> rfl
  right_inv := fun ⟨n, hn⟩ ↦ by
    rcases n with _ | _ | _ | _ | _ | _ | n <;> [rfl; rfl; rfl; rfl; rfl; rfl; omega]

/-- Explicit six-element `Fintype` enumeration of `SixPointPrism`. -/
instance instFintype : Fintype SixPointPrism :=
  Fintype.ofEquiv (Fin 6) equivFinSix.symm

/-- `SixPointPrism` is compact because its underlying set is finite. -/
instance instCompactSpace : CompactSpace SixPointPrism :=
  ⟨Set.finite_univ.isCompact⟩

/-- `SixPointPrism` is a complete metric space (every Cauchy sequence is eventually constant). -/
instance instCompleteSpace : CompleteSpace SixPointPrism := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num)
  refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
  have hlt := hN n hn N le_rfl
  rw [SixPointPrism.dist_eq] at hlt
  have hzero : sixPointNatDist (u n) (u N) = 0 := by
    have hlt1 : (sixPointNatDist (u n) (u N) : ℝ) < ((1 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.lt_one_iff.mp (Nat.cast_lt.mp hlt1)
  exact sixPointNatDist_eq_zero.mp hzero

end SixPointPrism

/-- `SixPointPrism` has `Fintype.card = 6`. -/
@[simp]
theorem fintypeCard_sixPointPrism : Fintype.card SixPointPrism = 6 := by
  rw [Fintype.card_congr SixPointPrism.equivFinSix, Fintype.card_fin]

/-- `SixPointPrism` has extended cardinality `ENat.card SixPointPrism = 6`. -/
theorem enatCard_sixPointPrism : ENat.card SixPointPrism = 6 := by
  rw [ENat.card_eq_coe_fintype_card, fintypeCard_sixPointPrism]
  rfl

/-- `SixPointPrism` satisfies the cardinality bound `3 ≤ ENat.card SixPointPrism`. -/
theorem three_le_enatCard_sixPointPrism : 3 ≤ ENat.card SixPointPrism := by
  rw [enatCard_sixPointPrism]
  decide

/-- Integer coordinates realizing `SixPointPrism` inside $\mathbb{Z}^3$:
$A \mapsto (0, 1, 1)$, $B \mapsto (1, 0, 1)$, $C \mapsto (1, 1, 0)$,
$D \mapsto (2, 1, 2)$, $E \mapsto (2, 2, 1)$, and $F \mapsto (3, 2, 2)$. -/
def sixPointCoord : SixPointPrism → Fin 3 → ℤ
  | .A => fun | 0 => 0 | 1 => 1 | 2 => 1
  | .B => fun | 0 => 1 | 1 => 0 | 2 => 1
  | .C => fun | 0 => 1 | 1 => 1 | 2 => 0
  | .D => fun | 0 => 2 | 1 => 1 | 2 => 2
  | .E => fun | 0 => 2 | 1 => 2 | 2 => 1
  | .F => fun | 0 => 3 | 1 => 2 | 2 => 2

/-- Explicit unfolding formula for `Metric.sixPointCoord`. -/
lemma sixPointCoord_def :
    sixPointCoord = fun x ↦ match x with
      | .A => fun | 0 => 0 | 1 => 1 | 2 => 1
      | .B => fun | 0 => 1 | 1 => 0 | 2 => 1
      | .C => fun | 0 => 1 | 1 => 1 | 2 => 0
      | .D => fun | 0 => 2 | 1 => 1 | 2 => 2
      | .E => fun | 0 => 2 | 1 => 2 | 2 => 1
      | .F => fun | 0 => 3 | 1 => 2 | 2 => 2 :=
  rfl

/-- Coordinate embedding of `SixPointPrism` into $(\mathrm{Fin}\, 3 \to \mathbb{R})$ with the
supremum metric. -/
def sixPointEmbed (x : SixPointPrism) (i : Fin 3) : ℝ :=
  (sixPointCoord x i : ℝ)

/-- Explicit unfolding formula for `Metric.sixPointEmbed`. -/
lemma sixPointEmbed_def : sixPointEmbed = fun x i ↦ (sixPointCoord x i : ℝ) :=
  rfl

/-- Coordinate evaluation of `Metric.sixPointEmbed`. -/
@[simp, grind =]
lemma sixPointEmbed_apply (x : SixPointPrism) (i : Fin 3) :
    sixPointEmbed x i = (sixPointCoord x i : ℝ) :=
  rfl

private lemma sixPointCoord_natAbs_le (x y : SixPointPrism) (i : Fin 3) :
    (sixPointCoord x i - sixPointCoord y i).natAbs ≤ sixPointNatDist x y := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> cases x <;> cases y <;> decide

private lemma exists_sixPointCoord_natAbs_ge (x y : SixPointPrism) :
    ∃ i : Fin 3, sixPointNatDist x y ≤ (sixPointCoord x i - sixPointCoord y i).natAbs := by
  cases x <;> cases y <;> decide

private lemma dist_sixPointEmbed_coord (x y : SixPointPrism) (i : Fin 3) :
    dist (sixPointEmbed x i) (sixPointEmbed y i) =
      (((sixPointCoord x i - sixPointCoord y i).natAbs : ℕ) : ℝ) := by
  rw [Real.dist_eq, sixPointEmbed_apply, sixPointEmbed_apply, ← Int.cast_sub, ← Int.cast_abs,
    Int.abs_eq_natAbs, Int.cast_natCast]

/-- `Metric.sixPointEmbed` preserves all pairwise distances into $(\mathrm{Fin}\, 3 \to \mathbb{R})$
with its supremum metric. -/
theorem dist_sixPointEmbed (x y : SixPointPrism) :
    dist (sixPointEmbed x) (sixPointEmbed y) = dist x y := by
  refine le_antisymm ?_ ?_
  · refine (dist_pi_le_iff dist_nonneg).mpr fun i ↦ ?_
    rw [dist_sixPointEmbed_coord, SixPointPrism.dist_eq]
    exact Nat.cast_le.mpr (sixPointCoord_natAbs_le x y i)
  · obtain ⟨i, hi⟩ := exists_sixPointCoord_natAbs_ge x y
    calc
      dist x y = (sixPointNatDist x y : ℝ) := rfl
      _ ≤ (((sixPointCoord x i - sixPointCoord y i).natAbs : ℕ) : ℝ) := Nat.cast_le.mpr hi
      _ = dist (sixPointEmbed x i) (sixPointEmbed y i) := (dist_sixPointEmbed_coord x y i).symm
      _ ≤ dist (sixPointEmbed x) (sixPointEmbed y) :=
        dist_le_pi_dist (sixPointEmbed x) (sixPointEmbed y) i

/-- `Metric.sixPointEmbed` is an isometric embedding of `SixPointPrism` into
$(\mathrm{Fin}\, 3 \to \mathbb{R})$. -/
theorem isometry_sixPointEmbed : Isometry sixPointEmbed :=
  Isometry.of_dist_eq dist_sixPointEmbed

/-- Explicit verification of all fifteen off-diagonal distances on `SixPointPrism`: eight unit
distances, six distance-$2$ pairs, and $d(A, F) = 3$. -/
theorem sixPointPrism_distances :
    dist SixPointPrism.A .B = 1 ∧ dist SixPointPrism.A .C = 1 ∧
      dist SixPointPrism.B .C = 1 ∧ dist SixPointPrism.B .D = 1 ∧
      dist SixPointPrism.C .E = 1 ∧ dist SixPointPrism.D .E = 1 ∧
      dist SixPointPrism.D .F = 1 ∧ dist SixPointPrism.E .F = 1 ∧
      dist SixPointPrism.A .D = 2 ∧ dist SixPointPrism.A .E = 2 ∧
      dist SixPointPrism.B .E = 2 ∧ dist SixPointPrism.C .D = 2 ∧
      dist SixPointPrism.B .F = 2 ∧ dist SixPointPrism.C .F = 2 ∧
      dist SixPointPrism.A .F = 3 := by
  simp only [SixPointPrism.dist_eq, sixPointNatDist]
  norm_num

/-- Separating self-map $T : \mathrm{SixPointPrism} \to \mathrm{SixPointPrism}$ sending
$B \mapsto D$, $C \mapsto E$, and $A, D, E, F \mapsto F$. -/
def sixPointMap : SixPointPrism → SixPointPrism
  | .B => .D
  | .C => .E
  | _ => .F

/-- Explicit unfolding formula for `Metric.sixPointMap`. -/
lemma sixPointMap_def :
    sixPointMap = fun x ↦ match x with
      | .B => .D
      | .C => .E
      | _ => .F :=
  rfl

/-- Evaluation of `Metric.sixPointMap` at `A`. -/
@[simp, grind =]
lemma sixPointMap_A : sixPointMap .A = .F := rfl

/-- Evaluation of `Metric.sixPointMap` at `B`. -/
@[simp, grind =]
lemma sixPointMap_B : sixPointMap .B = .D := rfl

/-- Evaluation of `Metric.sixPointMap` at `C`. -/
@[simp, grind =]
lemma sixPointMap_C : sixPointMap .C = .E := rfl

/-- Evaluation of `Metric.sixPointMap` at `D`. -/
@[simp, grind =]
lemma sixPointMap_D : sixPointMap .D = .F := rfl

/-- Evaluation of `Metric.sixPointMap` at `E`. -/
@[simp, grind =]
lemma sixPointMap_E : sixPointMap .E = .F := rfl

/-- Evaluation of `Metric.sixPointMap` at `F`. -/
@[simp, grind =]
lemma sixPointMap_F : sixPointMap .F = .F := rfl

private lemma eval_trianglePerimeter_sixPointMap (x y z : SixPointPrism) :
    trianglePerimeter (sixPointMap x) (sixPointMap y) (sixPointMap z) =
      ((sixPointNatDist (sixPointMap x) (sixPointMap y) +
        sixPointNatDist (sixPointMap y) (sixPointMap z) +
        sixPointNatDist (sixPointMap x) (sixPointMap z) : ℕ) : ℝ) := by
  rw [trianglePerimeter_def, SixPointPrism.dist_eq, SixPointPrism.dist_eq, SixPointPrism.dist_eq]
  push_cast
  rfl

private lemma eval_chatterjeaTripleSum_sixPointMap (x y z : SixPointPrism) :
    chatterjeaTripleSum sixPointMap x y z =
      ((sixPointNatDist x (sixPointMap y) + sixPointNatDist y (sixPointMap x) +
        sixPointNatDist y (sixPointMap z) + sixPointNatDist z (sixPointMap x) +
        sixPointNatDist z (sixPointMap y) + sixPointNatDist x (sixPointMap z) : ℕ) : ℝ) := by
  rw [chatterjeaTripleSum_def]
  simp only [SixPointPrism.dist_eq]
  push_cast
  rfl

/-- Image perimeter $M(x, y, z) = 3$ under `Metric.sixPointMap` on the four triples $(A, B, C)$,
$(B, C, D)$, $(B, C, E)$, and $(B, C, F)$ containing both $B$ and $C$. -/
theorem trianglePerimeter_sixPointMap_eq_three :
    trianglePerimeter (sixPointMap .A) (sixPointMap .B) (sixPointMap .C) = 3 ∧
      trianglePerimeter (sixPointMap .B) (sixPointMap .C) (sixPointMap .D) = 3 ∧
      trianglePerimeter (sixPointMap .B) (sixPointMap .C) (sixPointMap .E) = 3 ∧
      trianglePerimeter (sixPointMap .B) (sixPointMap .C) (sixPointMap .F) = 3 := by
  simp only [trianglePerimeter_def, SixPointPrism.dist_eq, sixPointMap, sixPointNatDist]
  norm_num

/-- Image perimeter $M(x, y, z) = 2$ under `Metric.sixPointMap` on all twelve triples containing
exactly one of $B, C$ and two of $A, D, E, F$: $(A, B, D)$, $(A, B, F)$, $(A, B, E)$, $(A, C, D)$,
$(A, C, E)$, $(A, C, F)$, $(B, D, E)$, $(B, D, F)$, $(B, E, F)$, $(C, D, E)$, $(C, D, F)$, and
$(C, E, F)$. -/
theorem trianglePerimeter_sixPointMap_eq_two :
    trianglePerimeter (sixPointMap .A) (sixPointMap .B) (sixPointMap .D) = 2 ∧
      trianglePerimeter (sixPointMap .A) (sixPointMap .B) (sixPointMap .F) = 2 ∧
      trianglePerimeter (sixPointMap .A) (sixPointMap .B) (sixPointMap .E) = 2 ∧
      trianglePerimeter (sixPointMap .A) (sixPointMap .C) (sixPointMap .D) = 2 ∧
      trianglePerimeter (sixPointMap .A) (sixPointMap .C) (sixPointMap .E) = 2 ∧
      trianglePerimeter (sixPointMap .A) (sixPointMap .C) (sixPointMap .F) = 2 ∧
      trianglePerimeter (sixPointMap .B) (sixPointMap .D) (sixPointMap .E) = 2 ∧
      trianglePerimeter (sixPointMap .B) (sixPointMap .D) (sixPointMap .F) = 2 ∧
      trianglePerimeter (sixPointMap .B) (sixPointMap .E) (sixPointMap .F) = 2 ∧
      trianglePerimeter (sixPointMap .C) (sixPointMap .D) (sixPointMap .E) = 2 ∧
      trianglePerimeter (sixPointMap .C) (sixPointMap .D) (sixPointMap .F) = 2 ∧
      trianglePerimeter (sixPointMap .C) (sixPointMap .E) (sixPointMap .F) = 2 := by
  simp only [trianglePerimeter_def, SixPointPrism.dist_eq, sixPointMap, sixPointNatDist]
  norm_num

/-- Image perimeter $M(x, y, z) = 0$ under `Metric.sixPointMap` on the four triples $(A, D, E)$,
$(A, D, F)$, $(A, E, F)$, and $(D, E, F)$ mapped entirely to $F$. -/
theorem trianglePerimeter_sixPointMap_eq_zero :
    trianglePerimeter (sixPointMap .A) (sixPointMap .D) (sixPointMap .E) = 0 ∧
      trianglePerimeter (sixPointMap .A) (sixPointMap .D) (sixPointMap .F) = 0 ∧
      trianglePerimeter (sixPointMap .A) (sixPointMap .E) (sixPointMap .F) = 0 ∧
      trianglePerimeter (sixPointMap .D) (sixPointMap .E) (sixPointMap .F) = 0 := by
  simp only [trianglePerimeter_def, SixPointPrism.dist_eq, sixPointMap, sixPointNatDist]
  norm_num

/-- Six-term cross-distance sum $N(A, B, C) = 12$ for `Metric.sixPointMap`. -/
theorem chatterjeaTripleSum_sixPointMap_eq_twelve :
    chatterjeaTripleSum sixPointMap .A .B .C = 12 := by
  simp only [eval_chatterjeaTripleSum_sixPointMap, sixPointMap, sixPointNatDist]
  norm_num

/-- Six-term cross-distance sums $N(A, B, E) = 11$ and $N(A, C, D) = 11$ for
`Metric.sixPointMap`. -/
theorem chatterjeaTripleSum_sixPointMap_eq_eleven :
    chatterjeaTripleSum sixPointMap .A .B .E = 11 ∧
      chatterjeaTripleSum sixPointMap .A .C .D = 11 := by
  simp only [eval_chatterjeaTripleSum_sixPointMap, sixPointMap, sixPointNatDist]
  norm_num

/-- Six-term cross-distance sums equal to $10$ for `Metric.sixPointMap` on $(A, B, D)$,
$(A, B, F)$, $(A, C, E)$, $(A, C, F)$, and $(B, C, F)$. -/
theorem chatterjeaTripleSum_sixPointMap_eq_ten :
    chatterjeaTripleSum sixPointMap .A .B .D = 10 ∧
      chatterjeaTripleSum sixPointMap .A .B .F = 10 ∧
      chatterjeaTripleSum sixPointMap .A .C .E = 10 ∧
      chatterjeaTripleSum sixPointMap .A .C .F = 10 ∧
      chatterjeaTripleSum sixPointMap .B .C .F = 10 := by
  simp only [eval_chatterjeaTripleSum_sixPointMap, sixPointMap, sixPointNatDist]
  norm_num

/-- Six-term cross-distance sums $N(B, C, D) = 9$ and $N(B, C, E) = 9$ for `Metric.sixPointMap`. -/
theorem chatterjeaTripleSum_sixPointMap_eq_nine :
    chatterjeaTripleSum sixPointMap .B .C .D = 9 ∧
      chatterjeaTripleSum sixPointMap .B .C .E = 9 := by
  simp only [eval_chatterjeaTripleSum_sixPointMap, sixPointMap, sixPointNatDist]
  norm_num

/-- Six-term cross-distance sums equal to $7$ for `Metric.sixPointMap` on $(B, D, E)$,
$(B, E, F)$, $(C, D, E)$, and $(C, D, F)$. -/
theorem chatterjeaTripleSum_sixPointMap_eq_seven :
    chatterjeaTripleSum sixPointMap .B .D .E = 7 ∧
      chatterjeaTripleSum sixPointMap .B .E .F = 7 ∧
      chatterjeaTripleSum sixPointMap .C .D .E = 7 ∧
      chatterjeaTripleSum sixPointMap .C .D .F = 7 := by
  simp only [eval_chatterjeaTripleSum_sixPointMap, sixPointMap, sixPointNatDist]
  norm_num

/-- Six-term cross-distance sums $N(B, D, F) = 6$ and $N(C, E, F) = 6$ for `Metric.sixPointMap`. -/
theorem chatterjeaTripleSum_sixPointMap_eq_six :
    chatterjeaTripleSum sixPointMap .B .D .F = 6 ∧
      chatterjeaTripleSum sixPointMap .C .E .F = 6 := by
  simp only [eval_chatterjeaTripleSum_sixPointMap, sixPointMap, sixPointNatDist]
  norm_num

private lemma sixPointMap_nat_bound {x y z : SixPointPrism} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) :
    3 * (sixPointNatDist (sixPointMap x) (sixPointMap y) +
      sixPointNatDist (sixPointMap y) (sixPointMap z) +
      sixPointNatDist (sixPointMap x) (sixPointMap z)) ≤
      sixPointNatDist x (sixPointMap y) + sixPointNatDist y (sixPointMap x) +
        sixPointNatDist y (sixPointMap z) + sixPointNatDist z (sixPointMap x) +
        sixPointNatDist z (sixPointMap y) + sixPointNatDist x (sixPointMap z) := by
  revert hxy hyz hxz
  cases x <;> cases y <;> cases z <;> decide

/-- `Metric.sixPointMap` is a generalized Chatterjea contraction on `SixPointPrism` with parameter
$\lambda = 1 / 3 \in [0, 1/2)$, satisfying $M(x, y, z) \le \frac{1}{3} N(x, y, z)$ on all pairwise
distinct triples. -/
theorem isGeneralizedChatterjeaWith_sixPointMap :
    IsGeneralizedChatterjeaWith (1 / 3) sixPointMap := by
  rw [isGeneralizedChatterjeaWith_iff]
  refine ⟨by norm_num, by norm_num, fun x y z hxy hyz hxz ↦ ?_⟩
  have hnat : ((3 * (sixPointNatDist (sixPointMap x) (sixPointMap y) +
      sixPointNatDist (sixPointMap y) (sixPointMap z) +
      sixPointNatDist (sixPointMap x) (sixPointMap z)) : ℕ) : ℝ) ≤
      ((sixPointNatDist x (sixPointMap y) + sixPointNatDist y (sixPointMap x) +
        sixPointNatDist y (sixPointMap z) + sixPointNatDist z (sixPointMap x) +
        sixPointNatDist z (sixPointMap y) + sixPointNatDist x (sixPointMap z) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (sixPointMap_nat_bound hxy hyz hxz)
  rw [eval_trianglePerimeter_sixPointMap, eval_chatterjeaTripleSum_sixPointMap]
  push_cast at hnat ⊢
  linarith

/-- `Metric.sixPointMap` satisfies `Metric.IsGeneralizedChatterjea`. -/
theorem isGeneralizedChatterjea_sixPointMap : IsGeneralizedChatterjea sixPointMap :=
  isGeneralizedChatterjeaWith_sixPointMap.isGeneralizedChatterjea

/-- Every two-step iterate $T(Tx)$ of `Metric.sixPointMap` equals $F$. -/
@[simp]
theorem sixPointMap_apply_apply (x : SixPointPrism) : sixPointMap (sixPointMap x) = .F := by
  cases x <;> rfl

/-- `Metric.sixPointMap` has no periodic points of prime period $2$: if $Tx \ne x$, then
$T(Tx) \ne x$. -/
theorem apply_apply_ne_sixPointMap (x : SixPointPrism) (hx : sixPointMap x ≠ x) :
    sixPointMap (sixPointMap x) ≠ x := by
  rw [sixPointMap_apply_apply]
  rintro rfl
  exact hx rfl

/-- `Metric.sixPointMap` has no periodic points of minimal period $2$. -/
theorem minimalPeriod_ne_two_sixPointMap (x : SixPointPrism) :
    minimalPeriod sixPointMap x ≠ 2 :=
  forall_apply_apply_ne_iff_minimalPeriod_ne_two.mp apply_apply_ne_sixPointMap x

/-- A vertex $x \in \mathrm{SixPointPrism}$ is a fixed point of `Metric.sixPointMap` if and only if
$x = F$. -/
@[simp]
theorem isFixedPt_sixPointMap_iff {x : SixPointPrism} :
    IsFixedPt sixPointMap x ↔ x = .F := by
  cases x <;> decide

/-- The fixed-point set of `Metric.sixPointMap` is the singleton $\{F\}$. -/
theorem fixedPoints_sixPointMap : fixedPoints sixPointMap = {.F} := by
  ext x
  exact isFixedPt_sixPointMap_iff

/-- `Metric.sixPointMap` admits $F$ as its unique fixed point. -/
theorem existsUnique_fixedPt_sixPointMap : ∃! x : SixPointPrism, IsFixedPt sixPointMap x :=
  ⟨.F, rfl, fun _ hx ↦ isFixedPt_sixPointMap_iff.mp hx⟩

/-- Image distance $d(TB, TD) = d(D, F) = 1$ for the Chatterjea counterexample pair $(B, D)$. -/
theorem dist_sixPointMap_B_D : dist (sixPointMap .B) (sixPointMap .D) = 1 := by
  simp only [SixPointPrism.dist_eq, sixPointMap, sixPointNatDist]
  norm_num

/-- Cross-distance sum $d(B, TD) + d(D, TB) = d(B, F) + d(D, D) = 2$ for the pair $(B, D)$. -/
theorem chatterjeaPairSum_sixPointMap_B_D :
    dist SixPointPrism.B (sixPointMap .D) + dist SixPointPrism.D (sixPointMap .B) = 2 := by
  rw [sixPointMap_D, sixPointMap_B, sixPointPrism_distances.2.2.2.2.2.2.2.2.2.2.2.2.1, dist_self,
    add_zero]

/-- `Metric.sixPointMap` is not a classical Chatterjea contraction for any $\lambda \in \mathbb{R}$,
witnessed at $(B, D)$ where $d(TB, TD) = 1$ while $d(B, TD) + d(D, TB) = 2$. -/
theorem not_isChatterjeaContraction_sixPointMap (lam : ℝ) :
    ¬ IsChatterjeaContraction lam sixPointMap := by
  intro h
  obtain ⟨_, hlt, hbd⟩ := isChatterjeaContraction_iff.mp h
  have hBD := hbd .B .D
  rw [dist_sixPointMap_B_D, chatterjeaPairSum_sixPointMap_B_D] at hBD
  linarith

/-- Image triangle perimeter $p(TA, TB, TC) = 3$ on $(A, B, C)$. -/
theorem trianglePerimeter_sixPointMap_A_B_C :
    trianglePerimeter (sixPointMap .A) (sixPointMap .B) (sixPointMap .C) = 3 :=
  trianglePerimeter_sixPointMap_eq_three.1

/-- Domain triangle perimeter $p(A, B, C) = 3$ on `SixPointPrism`. -/
theorem trianglePerimeter_sixPointPrism_A_B_C :
    trianglePerimeter SixPointPrism.A .B .C = 3 := by
  rw [trianglePerimeter_def, sixPointPrism_distances.1, sixPointPrism_distances.2.2.1,
    sixPointPrism_distances.2.1]
  norm_num

/-- `Metric.sixPointMap` fails `IsTrianglePerimeterContractionWith α` for every $\alpha \in
\mathbb{R}$, witnessed on $(A, B, C)$ where $p(TA, TB, TC) = 3 = p(A, B, C)$. -/
theorem not_isTrianglePerimeterContractionWith_sixPointMap (α : ℝ) :
    ¬ IsTrianglePerimeterContractionWith α sixPointMap := by
  intro h
  obtain ⟨_, hlt, hbd⟩ := isTrianglePerimeterContractionWith_iff.mp h
  have hABC := hbd (x := .A) (y := .B) (z := .C) (by decide) (by decide) (by decide)
  rw [trianglePerimeter_sixPointMap_A_B_C, trianglePerimeter_sixPointPrism_A_B_C] at hABC
  linarith

/-- `Metric.sixPointMap` is not a mapping contracting perimeters of triangles. -/
theorem not_isTrianglePerimeterContraction_sixPointMap :
    ¬ IsTrianglePerimeterContraction sixPointMap :=
  fun h ↦ let ⟨α, hα⟩ := isTrianglePerimeterContraction_iff.mp h
    not_isTrianglePerimeterContractionWith_sixPointMap α hα

/-- `Metric.sixPointMap` fails `Metric.IsPrintedGeneralizedKannanWith lam` for every
$\lambda \in \mathbb{R}$. -/
theorem not_isPrintedGeneralizedKannanWith_sixPointMap (lam : ℝ) :
    ¬ IsPrintedGeneralizedKannanWith lam sixPointMap :=
  fun h ↦
    not_isTrianglePerimeterContractionWith_sixPointMap lam h.isTrianglePerimeterContractionWith

/-- `Metric.sixPointMap` fails `Metric.IsPrintedGeneralizedKannan`. -/
theorem not_isPrintedGeneralizedKannan_sixPointMap :
    ¬ IsPrintedGeneralizedKannan sixPointMap :=
  fun h ↦ not_isTrianglePerimeterContraction_sixPointMap h.isTrianglePerimeterContraction

/-- Image triangle perimeter $p(TB, TC, TD) = 3$ on $(B, C, D)$. -/
theorem trianglePerimeter_sixPointMap_B_C_D :
    trianglePerimeter (sixPointMap .B) (sixPointMap .C) (sixPointMap .D) = 3 :=
  trianglePerimeter_sixPointMap_eq_three.2.1

/-- Three-point displacement sum $K(B, C, D) = d(B, TB) + d(C, TC) + d(D, TD) = 3$ for
`Metric.sixPointMap`. -/
theorem kannanTripleSum_sixPointMap_B_C_D :
    kannanTripleSum sixPointMap .B .C .D = 3 := by
  rw [kannanTripleSum_def, sixPointMap_B, sixPointMap_C, sixPointMap_D,
    sixPointPrism_distances.2.2.2.1, sixPointPrism_distances.2.2.2.2.1,
    sixPointPrism_distances.2.2.2.2.2.2.1]
  norm_num

/-- `Metric.sixPointMap` fails `IsGeneralizedKannanWith lam` for every $\lambda \in \mathbb{R}$,
witnessed on $(B, C, D)$ where $p(TB, TC, TD) = 3 = K(B, C, D)$. -/
theorem not_isGeneralizedKannanWith_sixPointMap (lam : ℝ) :
    ¬ IsGeneralizedKannanWith lam sixPointMap := by
  intro h
  obtain ⟨_, hlt, hbd⟩ := isGeneralizedKannanWith_iff.mp h
  have hBCD := hbd (x := .B) (y := .C) (z := .D) (by decide) (by decide) (by decide)
  rw [trianglePerimeter_sixPointMap_B_C_D, kannanTripleSum_sixPointMap_B_C_D] at hBCD
  linarith

/-- `Metric.sixPointMap` is not a Petrov–Bisht generalized Kannan mapping. -/
theorem not_isGeneralizedKannan_sixPointMap : ¬ IsGeneralizedKannan sixPointMap :=
  fun h ↦ let ⟨lam, hlam⟩ := isGeneralizedKannan_iff.mp h
    not_isGeneralizedKannanWith_sixPointMap lam hlam

/-- Image distance $d(TB, TC) = d(D, E) = 1$ for the Kannan counterexample pair $(B, C)$. -/
theorem dist_sixPointMap_B_C : dist (sixPointMap .B) (sixPointMap .C) = 1 := by
  simp only [SixPointPrism.dist_eq, sixPointMap, sixPointNatDist]
  norm_num

/-- Two-point displacement sum $d(B, TB) + d(C, TC) = d(B, D) + d(C, E) = 2$ for $(B, C)$. -/
theorem kannanPairSum_sixPointMap_B_C :
    dist SixPointPrism.B (sixPointMap .B) + dist SixPointPrism.C (sixPointMap .C) = 2 := by
  rw [sixPointMap_B, sixPointMap_C, sixPointPrism_distances.2.2.2.1,
    sixPointPrism_distances.2.2.2.2.1]
  norm_num

/-- `Metric.sixPointMap` is not a classical Kannan contraction for any parameter $a \in \mathbb{R}$,
witnessed at $(B, C)$ where $d(TB, TC) = 1$ while $d(B, TB) + d(C, TC) = 2$. -/
theorem not_isKannanContraction_sixPointMap (a : ℝ) : ¬ IsKannanContraction a sixPointMap := by
  intro h
  obtain ⟨_, hlt, hbd⟩ := isKannanContraction_iff.mp h
  have hBC := hbd .B .C
  rw [dist_sixPointMap_B_C, kannanPairSum_sixPointMap_B_C] at hBC
  linarith

end SixPointPrismExample

/-! ### Discontinuous Step Map on the Real Line -/

section RealStepTwoExample

open Set Filter Function
open scoped Topology

/-- Discontinuous step map $T : \mathbb{R} \to \mathbb{R}$ sending $x \mapsto 0$ for $x < 2$ and
$x \mapsto 1$ for $x \ge 2$. -/
noncomputable def stepTwoMap (x : ℝ) : ℝ :=
  if x < 2 then 0 else 1

/-- Explicit unfolding formula for `Metric.stepTwoMap`. -/
lemma stepTwoMap_def : stepTwoMap = fun x : ℝ ↦ if x < 2 then 0 else 1 :=
  rfl

/-- Evaluation formula for `Metric.stepTwoMap x`. -/
@[simp, grind =]
lemma stepTwoMap_apply (x : ℝ) : stepTwoMap x = if x < 2 then 0 else 1 :=
  rfl

/-- Below the threshold $2$, `Metric.stepTwoMap` evaluates to $0$. -/
theorem stepTwoMap_of_lt {x : ℝ} (hx : x < 2) : stepTwoMap x = 0 := by
  simp only [stepTwoMap_apply, hx, ↓reduceIte]

/-- At or above the threshold $2$, `Metric.stepTwoMap` evaluates to $1$. -/
theorem stepTwoMap_of_ge {x : ℝ} (hx : 2 ≤ x) : stepTwoMap x = 1 := by
  simp only [stepTwoMap_apply, not_lt.mpr hx, ↓reduceIte]

/-- First ordered-triple regime ($x, y, z < 2$): all three points map to $0$, so the image triangle
perimeter $M(x, y, z)$ vanishes. -/
theorem trianglePerimeter_stepTwoMap_of_lt_two {x y z : ℝ} (hx : x < 2) (hy : y < 2) (hz : z < 2) :
    trianglePerimeter (stepTwoMap x) (stepTwoMap y) (stepTwoMap z) = 0 := by
  rw [stepTwoMap_of_lt hx, stepTwoMap_of_lt hy, stepTwoMap_of_lt hz, trianglePerimeter_self]

/-- Second ordered-triple regime ($2 \le x, y, z$): all three points map to $1$, so the image
triangle perimeter $M(x, y, z)$ vanishes. -/
theorem trianglePerimeter_stepTwoMap_of_two_le {x y z : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) :
    trianglePerimeter (stepTwoMap x) (stepTwoMap y) (stepTwoMap z) = 0 := by
  rw [stepTwoMap_of_ge hx, stepTwoMap_of_ge hy, stepTwoMap_of_ge hz, trianglePerimeter_self]

private lemma one_le_abs_add_abs_sub_one (u : ℝ) : 1 ≤ |u| + |u - 1| := by
  have htri : dist (0 : ℝ) 1 ≤ dist 0 u + dist u 1 := dist_triangle 0 u 1
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, zero_sub, abs_neg] at htri
  norm_num at htri
  exact htri

/-- Third ordered-triple regime ($x < y < 2 \le z$): the image triangle perimeter equals $2$ and the
cross-distance sum satisfies $N(x, y, z) \ge 2z + 2 \ge 6$. -/
theorem stepTwoMap_regime_two_lt_one_ge {x y z : ℝ} (hxy : x < y) (hy : y < 2) (hz : 2 ≤ z) :
    trianglePerimeter (stepTwoMap x) (stepTwoMap y) (stepTwoMap z) = 2 ∧
      2 * z + 2 ≤ chatterjeaTripleSum stepTwoMap x y z ∧
      6 ≤ chatterjeaTripleSum stepTwoMap x y z := by
  have hx : x < 2 := hxy.trans hy
  have hM : trianglePerimeter (stepTwoMap x) (stepTwoMap y) (stepTwoMap z) = 2 := by
    rw [stepTwoMap_of_lt hx, stepTwoMap_of_lt hy, stepTwoMap_of_ge hz, trianglePerimeter_self_left,
      Real.dist_eq]
    norm_num
  have hN : 2 * z + 2 ≤ chatterjeaTripleSum stepTwoMap x y z := by
    rw [chatterjeaTripleSum_def, stepTwoMap_of_lt hx, stepTwoMap_of_lt hy, stepTwoMap_of_ge hz]
    simp only [Real.dist_eq, sub_zero]
    have hzx : |z| = z := abs_of_nonneg (by linarith)
    linarith [one_le_abs_add_abs_sub_one x, one_le_abs_add_abs_sub_one y]
  exact ⟨hM, hN, by linarith⟩

/-- Fourth ordered-triple regime ($x < 2 \le y < z$): the image triangle perimeter equals $2$ and
the cross-distance sum satisfies $N(x, y, z) \ge 2y + 2z - 2 > 6$. -/
theorem stepTwoMap_regime_one_lt_two_ge {x y z : ℝ} (hx : x < 2) (hy : 2 ≤ y) (hyz : y < z) :
    trianglePerimeter (stepTwoMap x) (stepTwoMap y) (stepTwoMap z) = 2 ∧
      2 * y + 2 * z - 2 ≤ chatterjeaTripleSum stepTwoMap x y z ∧
      6 < chatterjeaTripleSum stepTwoMap x y z := by
  have hz : 2 ≤ z := hy.trans hyz.le
  have hM : trianglePerimeter (stepTwoMap x) (stepTwoMap y) (stepTwoMap z) = 2 := by
    rw [stepTwoMap_of_lt hx, stepTwoMap_of_ge hy, stepTwoMap_of_ge hz,
      trianglePerimeter_self_right, Real.dist_eq]
    norm_num
  have hN : 2 * y + 2 * z - 2 ≤ chatterjeaTripleSum stepTwoMap x y z := by
    rw [chatterjeaTripleSum_def, stepTwoMap_of_lt hx, stepTwoMap_of_ge hy, stepTwoMap_of_ge hz]
    simp only [Real.dist_eq, sub_zero]
    have hy0 : |y| = y := abs_of_nonneg (by linarith)
    have hy1 : |y - 1| = y - 1 := abs_of_nonneg (by linarith)
    have hz0 : |z| = z := abs_of_nonneg (by linarith)
    have hz1 : |z - 1| = z - 1 := abs_of_nonneg (by linarith)
    linarith [abs_nonneg (x - 1)]
  exact ⟨hM, hN, by linarith⟩

/-- `Metric.stepTwoMap` is a generalized Chatterjea contraction on $\mathbb{R}$ with parameter
$\lambda = 1 / 3 \in [0, 1/2)$. -/
theorem isGeneralizedChatterjeaWith_stepTwoMap :
    IsGeneralizedChatterjeaWith (1 / 3) stepTwoMap := by
  refine IsGeneralizedChatterjeaWith.of_strictMono_triple (by norm_num) (by norm_num)
    fun x y z hxy hyz ↦ ?_
  rcases lt_or_ge z 2 with hz | hz
  · rw [trianglePerimeter_stepTwoMap_of_lt_two (hxy.trans (hyz.trans hz)) (hyz.trans hz) hz]
    exact mul_nonneg (by norm_num) (chatterjeaTripleSum_nonneg stepTwoMap x y z)
  · rcases lt_or_ge y 2 with hy | hy
    · obtain ⟨hM, _, h6⟩ := stepTwoMap_regime_two_lt_one_ge hxy hy hz
      linarith
    · rcases lt_or_ge x 2 with hx | hx
      · obtain ⟨hM, _, h6⟩ := stepTwoMap_regime_one_lt_two_ge hx hy hyz
        linarith
      · rw [trianglePerimeter_stepTwoMap_of_two_le hx hy hz]
        exact mul_nonneg (by norm_num) (chatterjeaTripleSum_nonneg stepTwoMap x y z)

/-- `Metric.stepTwoMap` satisfies `Metric.IsGeneralizedChatterjea`. -/
theorem isGeneralizedChatterjea_stepTwoMap : IsGeneralizedChatterjea stepTwoMap :=
  isGeneralizedChatterjeaWith_stepTwoMap.isGeneralizedChatterjea

/-- Every two-step iterate $T(Tx)$ of `Metric.stepTwoMap` equals $0$ since $Tx \in \{0, 1\} \subset
(-\infty, 2)$. -/
theorem stepTwoMap_apply_apply (x : ℝ) : stepTwoMap (stepTwoMap x) = 0 := by
  by_cases hx : x < 2
  · rw [stepTwoMap_of_lt hx, stepTwoMap_of_lt (by norm_num)]
  · rw [stepTwoMap_of_ge (not_lt.mp hx), stepTwoMap_of_lt (by norm_num)]

/-- `Metric.stepTwoMap` has no periodic points of prime period $2$: if $Tx \ne x$, then
$T(Tx) \ne x$. -/
theorem apply_apply_ne_stepTwoMap (x : ℝ) (hx : stepTwoMap x ≠ x) :
    stepTwoMap (stepTwoMap x) ≠ x := by
  rw [stepTwoMap_apply_apply]
  rintro rfl
  exact hx (stepTwoMap_of_lt (by norm_num))

/-- `Metric.stepTwoMap` has no periodic points of minimal period $2$. -/
theorem minimalPeriod_ne_two_stepTwoMap (x : ℝ) : minimalPeriod stepTwoMap x ≠ 2 :=
  forall_apply_apply_ne_iff_minimalPeriod_ne_two.mp apply_apply_ne_stepTwoMap x

/-- A real number $x$ is a fixed point of `Metric.stepTwoMap` if and only if $x = 0$. -/
@[simp]
theorem isFixedPt_stepTwoMap_iff {x : ℝ} : IsFixedPt stepTwoMap x ↔ x = 0 := by
  constructor
  · intro hx
    have heq : stepTwoMap x = x := hx
    by_cases hlt : x < 2
    · rw [stepTwoMap_of_lt hlt] at heq
      exact heq.symm
    · rw [stepTwoMap_of_ge (not_lt.mp hlt)] at heq
      linarith [not_lt.mp hlt]
  · rintro rfl
    exact stepTwoMap_of_lt (by norm_num)

/-- The fixed-point set of `Metric.stepTwoMap` is $\{0\}$. -/
theorem fixedPoints_stepTwoMap : fixedPoints stepTwoMap = {0} := by
  ext x
  exact isFixedPt_stepTwoMap_iff

/-- `Metric.stepTwoMap` admits $0 \in \mathbb{R}$ as its unique fixed point. -/
theorem existsUnique_fixedPt_stepTwoMap : ∃! x : ℝ, IsFixedPt stepTwoMap x :=
  ⟨0, isFixedPt_stepTwoMap_iff.mpr rfl, fun _ hx ↦ isFixedPt_stepTwoMap_iff.mp hx⟩

/-- Image triangle perimeter $M(1.9, 2, 2.1) = 2$ under `Metric.stepTwoMap` at
$(19 / 10, 2, 21 / 10)$. -/
theorem trianglePerimeter_stepTwoMap_witness :
    trianglePerimeter (stepTwoMap (19 / 10)) (stepTwoMap 2) (stepTwoMap (21 / 10)) = 2 :=
  (stepTwoMap_regime_one_lt_two_ge (by norm_num) le_rfl (by norm_num)).1

/-- Domain triangle perimeter $d(1.9, 2) + d(2, 2.1) + d(1.9, 2.1) = 2 / 5$ on $\mathbb{R}$. -/
theorem trianglePerimeter_real_witness :
    trianglePerimeter (19 / 10 : ℝ) 2 (21 / 10) = 2 / 5 := by
  rw [trianglePerimeter_def]
  norm_num [Real.dist_eq]

/-- `Metric.stepTwoMap` fails `IsTrianglePerimeterContractionWith α` for every
$\alpha \in \mathbb{R}$, witnessed at $(19 / 10, 2, 21 / 10)$ where $M = 2$ and the domain
perimeter equals $2 / 5$. -/
theorem not_isTrianglePerimeterContractionWith_stepTwoMap (α : ℝ) :
    ¬ IsTrianglePerimeterContractionWith α stepTwoMap := by
  intro h
  obtain ⟨_, hlt, hbd⟩ := isTrianglePerimeterContractionWith_iff.mp h
  have hw := hbd (x := (19 / 10 : ℝ)) (y := 2) (z := 21 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  rw [trianglePerimeter_stepTwoMap_witness, trianglePerimeter_real_witness] at hw
  linarith

/-- `Metric.stepTwoMap` is not a mapping contracting perimeters of triangles on $\mathbb{R}$. -/
theorem not_isTrianglePerimeterContraction_stepTwoMap :
    ¬ IsTrianglePerimeterContraction stepTwoMap :=
  fun h ↦ let ⟨α, hα⟩ := isTrianglePerimeterContraction_iff.mp h
    not_isTrianglePerimeterContractionWith_stepTwoMap α hα

/-- `Metric.stepTwoMap` fails `Metric.IsPrintedGeneralizedKannanWith lam` for every
$\lambda \in \mathbb{R}$. -/
theorem not_isPrintedGeneralizedKannanWith_stepTwoMap (lam : ℝ) :
    ¬ IsPrintedGeneralizedKannanWith lam stepTwoMap :=
  fun h ↦ not_isTrianglePerimeterContractionWith_stepTwoMap lam h.isTrianglePerimeterContractionWith

/-- `Metric.stepTwoMap` fails `Metric.IsPrintedGeneralizedKannan`. -/
theorem not_isPrintedGeneralizedKannan_stepTwoMap :
    ¬ IsPrintedGeneralizedKannan stepTwoMap :=
  fun h ↦ not_isTrianglePerimeterContraction_stepTwoMap h.isTrianglePerimeterContraction

/-- Image triangle perimeter $M(0, 1, 2) = 2$ under `Metric.stepTwoMap`. -/
theorem trianglePerimeter_stepTwoMap_zero_one_two :
    trianglePerimeter (stepTwoMap 0) (stepTwoMap 1) (stepTwoMap 2) = 2 :=
  (stepTwoMap_regime_two_lt_one_ge (by norm_num) (by norm_num) le_rfl).1

/-- Three-point displacement sum $d(0, T0) + d(1, T1) + d(2, T2) = 2$ for `Metric.stepTwoMap` on
$(0, 1, 2)$. -/
theorem kannanTripleSum_stepTwoMap_zero_one_two :
    kannanTripleSum stepTwoMap 0 1 2 = 2 := by
  rw [kannanTripleSum_def, stepTwoMap_of_lt (by norm_num : (0 : ℝ) < 2),
    stepTwoMap_of_lt (by norm_num : (1 : ℝ) < 2), stepTwoMap_of_ge (le_rfl : (2 : ℝ) ≤ 2)]
  norm_num [Real.dist_eq]

/-- `Metric.stepTwoMap` fails `IsGeneralizedKannanWith lam` for every $\lambda \in \mathbb{R}$,
witnessed at $(0, 1, 2)$ where $M(0, 1, 2) = 2$ and $K(0, 1, 2) = 2$. -/
theorem not_isGeneralizedKannanWith_stepTwoMap (lam : ℝ) :
    ¬ IsGeneralizedKannanWith lam stepTwoMap := by
  intro h
  obtain ⟨_, hlt, hbd⟩ := isGeneralizedKannanWith_iff.mp h
  have hw := hbd (x := (0 : ℝ)) (y := 1) (z := 2) (by norm_num) (by norm_num) (by norm_num)
  rw [trianglePerimeter_stepTwoMap_zero_one_two, kannanTripleSum_stepTwoMap_zero_one_two] at hw
  linarith

/-- `Metric.stepTwoMap` is not a Petrov–Bisht generalized Kannan mapping on $\mathbb{R}$. -/
theorem not_isGeneralizedKannan_stepTwoMap : ¬ IsGeneralizedKannan stepTwoMap :=
  fun h ↦ let ⟨lam, hlam⟩ := isGeneralizedKannan_iff.mp h
    not_isGeneralizedKannanWith_stepTwoMap lam hlam

/-- Image distance $d(T1, T2) = 1$ under `Metric.stepTwoMap`. -/
theorem dist_stepTwoMap_one_two : dist (stepTwoMap 1) (stepTwoMap 2) = 1 := by
  rw [stepTwoMap_of_lt (by norm_num : (1 : ℝ) < 2), stepTwoMap_of_ge (le_rfl : (2 : ℝ) ≤ 2)]
  norm_num [Real.dist_eq]

/-- Two-point displacement sum $d(1, T1) + d(2, T2) = 2$ under `Metric.stepTwoMap`. -/
theorem kannanPairSum_stepTwoMap_one_two :
    dist (1 : ℝ) (stepTwoMap 1) + dist 2 (stepTwoMap 2) = 2 := by
  rw [stepTwoMap_of_lt (by norm_num : (1 : ℝ) < 2), stepTwoMap_of_ge (le_rfl : (2 : ℝ) ≤ 2)]
  norm_num [Real.dist_eq]

/-- `Metric.stepTwoMap` is not a classical Kannan contraction for any parameter $a \in \mathbb{R}$,
witnessed at $(1, 2)$ where $d(T1, T2) = 1$ and $d(1, T1) + d(2, T2) = 2$. -/
theorem not_isKannanContraction_stepTwoMap (a : ℝ) : ¬ IsKannanContraction a stepTwoMap := by
  intro h
  obtain ⟨_, hlt, hbd⟩ := isKannanContraction_iff.mp h
  have hw := hbd 1 2
  rw [dist_stepTwoMap_one_two, kannanPairSum_stepTwoMap_one_two] at hw
  linarith

/-- Cross-distance sum $d(1, T2) + d(2, T1) = 2$ under `Metric.stepTwoMap`. -/
theorem chatterjeaPairSum_stepTwoMap_one_two :
    dist (1 : ℝ) (stepTwoMap 2) + dist 2 (stepTwoMap 1) = 2 := by
  rw [stepTwoMap_of_ge (le_rfl : (2 : ℝ) ≤ 2), stepTwoMap_of_lt (by norm_num : (1 : ℝ) < 2)]
  norm_num [Real.dist_eq]

/-- `Metric.stepTwoMap` is not a classical Chatterjea contraction for any parameter
$\lambda \in \mathbb{R}$, witnessed at $(1, 2)$ where $d(T1, T2) = 1$ and
$d(1, T2) + d(2, T1) = 2$. -/
theorem not_isChatterjeaContraction_stepTwoMap (lam : ℝ) :
    ¬ IsChatterjeaContraction lam stepTwoMap := by
  intro h
  obtain ⟨_, hlt, hbd⟩ := isChatterjeaContraction_iff.mp h
  have hw := hbd 1 2
  rw [dist_stepTwoMap_one_two, chatterjeaPairSum_stepTwoMap_one_two] at hw
  linarith

/-- `Metric.stepTwoMap` is discontinuous on $\mathbb{R}$, witnessed by the left-approaching
sequence $2 - \frac{1}{n + 1} \to 2$ along which $T\bigl(2 - \frac{1}{n + 1}\bigr) = 0 \ne 1 = T2$.
-/
theorem not_continuous_stepTwoMap : ¬ Continuous stepTwoMap := by
  intro hcont
  have hu : Tendsto (fun n : ℕ ↦ (2 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := (hcont.tendsto 2).comp hu
  have hseq : (stepTwoMap ∘ fun n : ℕ ↦ (2 : ℝ) - 1 / ((n : ℝ) + 1)) = fun _ ↦ (0 : ℝ) := by
    ext n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact stepTwoMap_of_lt (by linarith)
  rw [hseq, stepTwoMap_of_ge le_rfl] at hlim
  linarith [tendsto_nhds_unique tendsto_const_nhds hlim]

end RealStepTwoExample

/-! ### Packaged Intended-Domain Non-Vacuity and Full Class-Separation Summaries -/

section SeparationSummaries

open Set Function
open scoped Topology

/-- Complete separation and fixed-point summary for `Metric.sixPointMap` on the six-point complete
metric space `SixPointPrism`: all hypotheses of the generalized Chatterjea fixed-point theorem hold
with $\lambda = 1 / 3$ and unique fixed point $F$, while Chatterjea, triangle-perimeter,
Petrov–Bisht generalized Kannan, printed generalized Kannan, and Kannan conditions all fail. -/
theorem sixPointMap_separating_summary :
    ENat.card SixPointPrism = 6 ∧
      3 ≤ ENat.card SixPointPrism ∧
      (∀ x : SixPointPrism, sixPointMap x ≠ x → sixPointMap (sixPointMap x) ≠ x) ∧
      IsGeneralizedChatterjeaWith (1 / 3) sixPointMap ∧
      ((∃ p : SixPointPrism, IsFixedPt sixPointMap p) ∧ (fixedPoints sixPointMap).encard ≤ 2) ∧
      (∃! x : SixPointPrism, IsFixedPt sixPointMap x) ∧
      (∀ lam : ℝ, ¬ IsChatterjeaContraction lam sixPointMap) ∧
      ¬ IsTrianglePerimeterContraction sixPointMap ∧
      ¬ IsGeneralizedKannan sixPointMap ∧
      ¬ IsPrintedGeneralizedKannan sixPointMap ∧
      (∀ a : ℝ, ¬ IsKannanContraction a sixPointMap) :=
  ⟨enatCard_sixPointPrism, three_le_enatCard_sixPointPrism, apply_apply_ne_sixPointMap,
    isGeneralizedChatterjeaWith_sixPointMap,
    exists_isFixedPt_and_encard_le_two_of_isGeneralizedChatterjea three_le_enatCard_sixPointPrism
      apply_apply_ne_sixPointMap isGeneralizedChatterjea_sixPointMap,
    existsUnique_fixedPt_sixPointMap, not_isChatterjeaContraction_sixPointMap,
    not_isTrianglePerimeterContraction_sixPointMap, not_isGeneralizedKannan_sixPointMap,
    not_isPrintedGeneralizedKannan_sixPointMap, not_isKannanContraction_sixPointMap⟩

/-- Complete separation and fixed-point summary for `Metric.stepTwoMap` on $\mathbb{R}$: all
hypotheses of the generalized Chatterjea fixed-point theorem hold with $\lambda = 1 / 3$ and unique
fixed point $0$, while `stepTwoMap` is discontinuous and fails Chatterjea, triangle-perimeter,
Petrov–Bisht generalized Kannan, printed generalized Kannan, and Kannan conditions. -/
theorem stepTwoMap_separating_summary :
    3 ≤ ENat.card ℝ ∧
      (∀ x : ℝ, stepTwoMap x ≠ x → stepTwoMap (stepTwoMap x) ≠ x) ∧
      IsGeneralizedChatterjeaWith (1 / 3) stepTwoMap ∧
      ¬ Continuous stepTwoMap ∧
      ((∃ p : ℝ, IsFixedPt stepTwoMap p) ∧ (fixedPoints stepTwoMap).encard ≤ 2) ∧
      (∃! x : ℝ, IsFixedPt stepTwoMap x) ∧
      (∀ lam : ℝ, ¬ IsChatterjeaContraction lam stepTwoMap) ∧
      ¬ IsTrianglePerimeterContraction stepTwoMap ∧
      ¬ IsGeneralizedKannan stepTwoMap ∧
      ¬ IsPrintedGeneralizedKannan stepTwoMap ∧
      (∀ a : ℝ, ¬ IsKannanContraction a stepTwoMap) :=
  ⟨three_le_enatCard_real, apply_apply_ne_stepTwoMap, isGeneralizedChatterjeaWith_stepTwoMap,
    not_continuous_stepTwoMap,
    exists_isFixedPt_and_encard_le_two_of_isGeneralizedChatterjea three_le_enatCard_real
      apply_apply_ne_stepTwoMap isGeneralizedChatterjea_stepTwoMap,
    existsUnique_fixedPt_stepTwoMap, not_isChatterjeaContraction_stepTwoMap,
    not_isTrianglePerimeterContraction_stepTwoMap, not_isGeneralizedKannan_stepTwoMap,
    not_isPrintedGeneralizedKannan_stepTwoMap, not_isKannanContraction_stepTwoMap⟩

/-- Finite complete metric space witness (`ENat.card X = 6`) satisfying every hypothesis of the
generalized Chatterjea fixed-point theorem with a unique fixed point while belonging to none of the
Chatterjea, triangle-perimeter, generalized Kannan, printed generalized Kannan, or Kannan classes.
-/
theorem exists_finite_complete_generalizedChatterjea_separating_all :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      ENat.card X = 6 ∧
        3 ≤ ENat.card X ∧
        @CompleteSpace X m.toUniformSpace ∧
        (∀ x : X, T x ≠ x → T (T x) ≠ x) ∧
        @IsGeneralizedChatterjea X m.toPseudoMetricSpace T ∧
        (∃! x : X, IsFixedPt T x) ∧
        (∀ lam : ℝ, ¬ @IsChatterjeaContraction X m.toPseudoMetricSpace lam T) ∧
        ¬ @IsTrianglePerimeterContraction X m.toPseudoMetricSpace T ∧
        ¬ @IsGeneralizedKannan X m.toPseudoMetricSpace T ∧
        ¬ @IsPrintedGeneralizedKannan X m.toPseudoMetricSpace T ∧
        (∀ a : ℝ, ¬ @IsKannanContraction X m.toPseudoMetricSpace a T) :=
  ⟨SixPointPrism, inferInstance, sixPointMap, enatCard_sixPointPrism,
    three_le_enatCard_sixPointPrism, inferInstance, apply_apply_ne_sixPointMap,
    isGeneralizedChatterjea_sixPointMap, existsUnique_fixedPt_sixPointMap,
    not_isChatterjeaContraction_sixPointMap, not_isTrianglePerimeterContraction_sixPointMap,
    not_isGeneralizedKannan_sixPointMap, not_isPrintedGeneralizedKannan_sixPointMap,
    not_isKannanContraction_sixPointMap⟩

/-- Discontinuous real-line witness (`X = ℝ`) satisfying every hypothesis of the generalized
Chatterjea fixed-point theorem with a unique fixed point while being discontinuous and belonging to
none of the Chatterjea, triangle-perimeter, generalized Kannan, printed generalized Kannan, or
Kannan classes. -/
theorem exists_discontinuous_generalizedChatterjea_separating_all :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      3 ≤ ENat.card X ∧
        @CompleteSpace X m.toUniformSpace ∧
        (∀ x : X, T x ≠ x → T (T x) ≠ x) ∧
        @IsGeneralizedChatterjea X m.toPseudoMetricSpace T ∧
        ¬ Continuous[m.toUniformSpace.toTopologicalSpace,
          m.toUniformSpace.toTopologicalSpace] T ∧
        (∃! x : X, IsFixedPt T x) ∧
        (∀ lam : ℝ, ¬ @IsChatterjeaContraction X m.toPseudoMetricSpace lam T) ∧
        ¬ @IsTrianglePerimeterContraction X m.toPseudoMetricSpace T ∧
        ¬ @IsGeneralizedKannan X m.toPseudoMetricSpace T ∧
        ¬ @IsPrintedGeneralizedKannan X m.toPseudoMetricSpace T ∧
        (∀ a : ℝ, ¬ @IsKannanContraction X m.toPseudoMetricSpace a T) :=
  ⟨ℝ, inferInstance, stepTwoMap, three_le_enatCard_real, inferInstance, apply_apply_ne_stepTwoMap,
    isGeneralizedChatterjea_stepTwoMap, not_continuous_stepTwoMap,
    existsUnique_fixedPt_stepTwoMap, not_isChatterjeaContraction_stepTwoMap,
    not_isTrianglePerimeterContraction_stepTwoMap, not_isGeneralizedKannan_stepTwoMap,
    not_isPrintedGeneralizedKannan_stepTwoMap, not_isKannanContraction_stepTwoMap⟩

end SeparationSummaries

end Papers.arxiv_2404_00782
