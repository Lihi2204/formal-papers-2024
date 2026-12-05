module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariana Sarkociová Remešíková, Peter
   Sarkoci, Mária Trnovská, "Length-minimizing LED Trees", arXiv:2408.11385,
   https://arxiv.org/abs/2408.11385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2408_11385.ConvexRelaxation
public import Papers.arxiv_2408_11385.FeasibleSetExamples

import PaperLib.Analysis.Convex.SublevelCoercivity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fixed-Topology Euclidean Steiner Trees and 3-Leaf Comparison Examples

Fixed-topology Euclidean Steiner tree theory on `BinaryTree Unit` and concrete 3-leaf comparison
witnesses contrasting length-minimizing LED trees with Euclidean Steiner trees
(`arXiv:2408.11385v1`):

1. **Unit angle bisector `uBisector`**: normalized sum `(u_i^L + u_i^R) / ‖u_i^L + u_i^R‖`, unit
   norm when `u_i^L ≠ -u_i^R`, inner-product and angle symmetry between child edges, and the
   double-angle identity `2 * angle u_i^L u_i^{LR} = angle u_i^L u_i^R`.
2. **Fixed-topology Euclidean Steiner problem**: unconstrained global minimizers
   `IsSteinerMinimizer` and positive-edge-length stationary points `IsSteinerStationaryPoint`,
   characterization by root and non-root unit-vector balance equations, and equivalence between
   stationarity and unconstrained global optimality at positive edge lengths.
3. **Steiner vertex geometry and non-root uniqueness**: opposite root directions and open-segment
   root placement, `u_i^L ≠ u_i^R` at all inner vertices, pairwise inner products `-1 / 2` and
   `2π / 3` angles at non-root inner vertices, `-u_i^U = uBisector`, Steiner anti-parallel
   exclusions and coplanarity, and uniqueness of non-root inner vertices (plus full uniqueness on
   `feasibleSet`).
4. **Three-leaf comparison witnesses (`treeThree`)**: coincidence of the regular LED minimizer and
   the Steiner stationary minimizer on an isosceles triangle, and nonemptiness of `feasibleSet`
   with no feasible Steiner stationary point on an asymmetric triangle.

## Main declarations

- `Papers.«arxiv-2408.11385».uBisector`, `Papers.«arxiv-2408.11385».norm_uBisector`,
  `Papers.«arxiv-2408.11385».inner_uLeft_uBisector_eq_inner_uRight`,
  `Papers.«arxiv-2408.11385».angle_uLeft_uBisector_eq_angle_uRight`,
  `Papers.«arxiv-2408.11385».two_mul_angle_uLeft_uBisector`.
- `Papers.«arxiv-2408.11385».IsSteinerMinimizer`,
  `Papers.«arxiv-2408.11385».IsSteinerStationaryPoint`,
  `Papers.«arxiv-2408.11385».isSteinerStationaryPoint_iff_balance`,
  `Papers.«arxiv-2408.11385».isSteinerMinimizer_of_isSteinerStationaryPoint`,
  `Papers.«arxiv-2408.11385».isSteinerStationaryPoint_of_isSteinerMinimizer`.
- `Papers.«arxiv-2408.11385».steiner_root_mem_openSegment_children`,
  `Papers.«arxiv-2408.11385».steiner_uLeft_ne_uRight`,
  `Papers.«arxiv-2408.11385».steiner_angle_uLeft_uRight`,
  `Papers.«arxiv-2408.11385».steiner_angle_uLeft_uUp`,
  `Papers.«arxiv-2408.11385».steiner_angle_uRight_uUp`,
  `Papers.«arxiv-2408.11385».steiner_neg_uUp_eq_uBisector`,
  `Papers.«arxiv-2408.11385».steiner_uLeft_uRight_ne_neg_uUp`,
  `Papers.«arxiv-2408.11385».steiner_uLeft_ne_neg_uRight`,
  `Papers.«arxiv-2408.11385».steiner_not_linearIndependent`,
  `Papers.«arxiv-2408.11385».steinerStationaryPoint_eq_nonroot`,
  `Papers.«arxiv-2408.11385».steinerStationaryPoint_eq_of_mem_feasibleSet`.
- `Papers.«arxiv-2408.11385».isosceles_led_eq_steiner`,
  `Papers.«arxiv-2408.11385».exists_isosceles_led_eq_steiner`,
  `Papers.«arxiv-2408.11385».asymmetric_no_feasible_steinerStationaryPoint`.

## Source correspondence

Anchored to `Length-minimizing_LED_Trees_0824.tex`
(`arXiv:2408.11385v1`, `\label{secComparisonLEDSteiner}`, `\label{FigSteiner}`):

- `\label{secComparisonLEDSteiner}`: `uBisector`, `IsSteinerMinimizer`,
  `IsSteinerStationaryPoint`, `isSteinerStationaryPoint_iff_balance`,
  `isSteinerMinimizer_of_isSteinerStationaryPoint`,
  `isSteinerStationaryPoint_of_isSteinerMinimizer`, `steiner_angle_uLeft_uRight`,
  `steiner_angle_uLeft_uUp`, `steiner_angle_uRight_uUp`, `steiner_neg_uUp_eq_uBisector`,
  `steiner_uLeft_uRight_ne_neg_uUp`, `steiner_uLeft_ne_neg_uRight`,
  `steiner_not_linearIndependent`, `steinerStationaryPoint_eq_nonroot`.
- `\label{FigSteiner}`: `isosceles_led_eq_steiner`, `exists_isosceles_led_eq_steiner`,
  `asymmetric_no_feasible_steinerStationaryPoint`, `asymmetric_isLengthMinimizer_not_steiner`.
-/

public section

namespace Papers.arxiv_2408_11385

open Finset InnerProductGeometry Set
open scoped BigOperators RealInnerProductSpace

/-! ### 1. Unit Angle Bisector `uBisector` -/

section UnitBisector

variable {t : BinaryTree Unit} {n : ℕ}

/-- Normalized angle-bisector vector `(u_i^L + u_i^R) / ‖u_i^L + u_i^R‖` of the left and right
child unit directions at an inner vertex `i`. -/
noncomputable def uBisector (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i : InnerVertex t) : EuclideanSpace ℝ (Fin n) :=
  unitDir (uLeft leaves β i + uRight leaves β i) 0

/-- Definitional unfolding of `uBisector`. -/
theorem uBisector_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i : InnerVertex t) :
    uBisector leaves β i = unitDir (uLeft leaves β i + uRight leaves β i) 0 := by rfl

/-- Explicit norm-rescaling formula for `uBisector`. -/
theorem uBisector_eq_smul (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i : InnerVertex t) :
    uBisector leaves β i =
      ‖uLeft leaves β i + uRight leaves β i‖⁻¹ • (uLeft leaves β i + uRight leaves β i) := by
  rw [uBisector_def, unitDir_def, sub_zero]

/-- When `u_i^L ≠ -u_i^R`, the bisector vector `uBisector leaves β i` has unit norm. -/
theorem norm_uBisector {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} {i : InnerVertex t}
    (hopp : uLeft leaves β i ≠ -uRight leaves β i) :
    ‖uBisector leaves β i‖ = 1 := by
  rw [uBisector_def]
  exact norm_unitDir fun h0 ↦ hopp (eq_neg_of_add_eq_zero_left h0)

/-- When both child edges at `i` have positive length, `uLeft` and `uRight` have equal inner
products with `uBisector`. -/
theorem inner_uLeft_uBisector_eq_inner_uRight
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n} {i : InnerVertex t}
    (hL : 0 < edgeLen leaves β (i, false)) (hR : 0 < edgeLen leaves β (i, true)) :
    ⟪uLeft leaves β i, uBisector leaves β i⟫ = ⟪uRight leaves β i, uBisector leaves β i⟫ := by
  apply sub_eq_zero.1
  rw [← inner_sub_left, uBisector_eq_smul, real_inner_smul_right, inner_sub_left,
    inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_uLeft hL, norm_uRight hR, real_inner_comm (uRight leaves β i)]
  ring

/-- Exact formula `⟪u_i^L, u_i^{LR}⟫ = ‖u_i^L + u_i^R‖ / 2` under positive child edge lengths. -/
theorem inner_uLeft_uBisector {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} {i : InnerVertex t}
    (hL : 0 < edgeLen leaves β (i, false)) (hR : 0 < edgeLen leaves β (i, true)) :
    ⟪uLeft leaves β i, uBisector leaves β i⟫ = ‖uLeft leaves β i + uRight leaves β i‖ / 2 := by
  have hsum : ⟪uLeft leaves β i + uRight leaves β i, uBisector leaves β i⟫ =
      ‖uLeft leaves β i + uRight leaves β i‖ := by
    rw [uBisector_eq_smul, real_inner_smul_right, real_inner_self_eq_norm_sq]
    set s := ‖uLeft leaves β i + uRight leaves β i‖
    by_cases hs : s = 0
    · simp [hs]
    · field_simp [hs]
  have heq := inner_uLeft_uBisector_eq_inner_uRight hL hR
  rw [inner_add_left, ← heq] at hsum
  linarith

/-- Exact formula `⟪u_i^R, u_i^{LR}⟫ = ‖u_i^L + u_i^R‖ / 2` under positive child edge lengths. -/
theorem inner_uRight_uBisector {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} {i : InnerVertex t}
    (hL : 0 < edgeLen leaves β (i, false)) (hR : 0 < edgeLen leaves β (i, true)) :
    ⟪uRight leaves β i, uBisector leaves β i⟫ = ‖uLeft leaves β i + uRight leaves β i‖ / 2 := by
  rw [← inner_uLeft_uBisector_eq_inner_uRight hL hR, inner_uLeft_uBisector hL hR]

/-- Unoriented angle symmetry `angle u_i^L u_i^{LR} = angle u_i^R u_i^{LR}` when both child edges
have positive length. -/
theorem angle_uLeft_uBisector_eq_angle_uRight
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n} {i : InnerVertex t}
    (hL : 0 < edgeLen leaves β (i, false)) (hR : 0 < edgeLen leaves β (i, true)) :
    angle (uLeft leaves β i) (uBisector leaves β i) =
      angle (uRight leaves β i) (uBisector leaves β i) := by
  by_cases hopp : uLeft leaves β i = -uRight leaves β i
  · have hzero : uBisector leaves β i = 0 := by
      rw [uBisector_eq_smul, hopp, neg_add_cancel, norm_zero, inv_zero, zero_smul]
    rw [hzero, angle_zero_right, angle_zero_right]
  · have hnB : ‖uBisector leaves β i‖ = 1 := norm_uBisector hopp
    have hcos : Real.cos (angle (uLeft leaves β i) (uBisector leaves β i)) =
        Real.cos (angle (uRight leaves β i) (uBisector leaves β i)) := by
      rw [← inner_eq_cos_angle_of_norm_eq_one (norm_uLeft hL) hnB,
        ← inner_eq_cos_angle_of_norm_eq_one (norm_uRight hR) hnB,
        inner_uLeft_uBisector_eq_inner_uRight hL hR]
    exact Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      hcos

/-- Double-angle identity `2 * angle u_i^L u_i^{LR} = angle u_i^L u_i^R` when `u_i^L ≠ -u_i^R` and
both child edges have positive length. -/
theorem two_mul_angle_uLeft_uBisector
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n} {i : InnerVertex t}
    (hL : 0 < edgeLen leaves β (i, false)) (hR : 0 < edgeLen leaves β (i, true))
    (hopp : uLeft leaves β i ≠ -uRight leaves β i) :
    2 * angle (uLeft leaves β i) (uBisector leaves β i) =
      angle (uLeft leaves β i) (uRight leaves β i) := by
  set ρ := angle (uLeft leaves β i) (uBisector leaves β i)
  have hnL : ‖uLeft leaves β i‖ = 1 := norm_uLeft hL
  have hnR : ‖uRight leaves β i‖ = 1 := norm_uRight hR
  have hnB : ‖uBisector leaves β i‖ = 1 := norm_uBisector hopp
  have hw_pos : 0 < ‖uLeft leaves β i + uRight leaves β i‖ :=
    norm_pos_iff.2 fun h0 ↦ hopp (eq_neg_of_add_eq_zero_left h0)
  have hcos_ρ : Real.cos ρ = ‖uLeft leaves β i + uRight leaves β i‖ / 2 := by
    rw [← inner_eq_cos_angle_of_norm_eq_one hnL hnB, inner_uLeft_uBisector hL hR]
  have hρ_lt : ρ < Real.pi / 2 := by
    by_contra! hge
    have hle : Real.cos ρ ≤ 0 :=
      (inner_eq_cos_angle_of_norm_eq_one hnL hnB).symm.trans_le
        (inner_nonpos_iff_pi_div_two_le_angle.2 hge)
    linarith
  have hcos_two : Real.cos (2 * ρ) = Real.cos (angle (uLeft leaves β i) (uRight leaves β i)) := by
    rw [Real.cos_two_mul, hcos_ρ, ← inner_eq_cos_angle_of_norm_eq_one hnL hnR]
    have hsq := norm_add_sq_real (uLeft leaves β i) (uRight leaves β i)
    rw [hnL, hnR] at hsq
    linarith
  exact Real.injOn_cos ⟨by linarith [angle_nonneg (uLeft leaves β i) (uBisector leaves β i)],
    by linarith⟩ ⟨angle_nonneg _ _, angle_le_pi _ _⟩ hcos_two

end UnitBisector

/-! ### 2. Fixed-Topology Euclidean Steiner Problem -/

section SteinerProblem

variable {t : BinaryTree Unit} {n : ℕ}

/-- Unconstrained fixed-topology Euclidean Steiner minimizer: `β` minimizes `totalLen leaves` over
the entire configuration space `ConfigSpace t n`. -/
def IsSteinerMinimizer (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) : Prop :=
  ∀ β' : ConfigSpace t n, totalLen leaves β ≤ totalLen leaves β'

/-- Definitional unfolding of `IsSteinerMinimizer`. -/
theorem isSteinerMinimizer_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) :
    IsSteinerMinimizer leaves β =
      (∀ β' : ConfigSpace t n, totalLen leaves β ≤ totalLen leaves β') := by rfl

/-- Characterization of `IsSteinerMinimizer`. -/
@[simp, grind =] theorem isSteinerMinimizer_iff
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (β : ConfigSpace t n) :
    IsSteinerMinimizer leaves β ↔
      ∀ β' : ConfigSpace t n, totalLen leaves β ≤ totalLen leaves β' := by exact Iff.rfl

/-- Any unconstrained Steiner minimizer that lies in `feasibleSet leaves` is a constrained LED
length minimizer. -/
theorem isLengthMinimizer_of_isSteinerMinimizer
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hfeas : β ∈ feasibleSet leaves) (hmin : IsSteinerMinimizer leaves β) :
    IsLengthMinimizer leaves β :=
  ⟨hfeas, fun β' _ ↦ hmin β'⟩

/-- Unconstrained fixed-topology Euclidean Steiner stationary point: every edge has strictly
positive length and `fderiv ℝ (totalLen leaves) β = 0`. -/
def IsSteinerStationaryPoint (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) : Prop :=
  (∀ e : TreeEdge t, 0 < edgeLen leaves β e) ∧ fderiv ℝ (totalLen leaves) β = 0

/-- Definitional unfolding of `IsSteinerStationaryPoint`. -/
theorem isSteinerStationaryPoint_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) :
    IsSteinerStationaryPoint leaves β =
      ((∀ e : TreeEdge t, 0 < edgeLen leaves β e) ∧ fderiv ℝ (totalLen leaves) β = 0) := by rfl

/-- Characterization of `IsSteinerStationaryPoint`. -/
@[simp, grind =] theorem isSteinerStationaryPoint_iff
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (β : ConfigSpace t n) :
    IsSteinerStationaryPoint leaves β ↔
      (∀ e : TreeEdge t, 0 < edgeLen leaves β e) ∧ fderiv ℝ (totalLen leaves) β = 0 := by
  exact Iff.rfl

/-- At a positive-edge-length configuration `β`, `fderiv ℝ (totalLen leaves) β = 0` holds if and
only if the incident unit edge vectors sum to zero at the root and at every non-root inner
vertex. -/
theorem fderiv_totalLen_eq_zero_iff_balance
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e) :
    fderiv ℝ (totalLen leaves) β = 0 ↔
      (∀ r : InnerVertex t, parentInner r = none → uLeft leaves β r + uRight leaves β r = 0) ∧
        (∀ i : InnerVertex t, parentInner i ≠ none →
          uLeft leaves β i + uRight leaves β i + uUp β i = 0) := by
  constructor
  · intro h0
    have hall : ∀ i : InnerVertex t, uLeft leaves β i + uRight leaves β i + uUp β i = 0 := by
      intro i
      set w := uLeft leaves β i + uRight leaves β i + uUp β i
      have happly : fderiv ℝ (totalLen leaves) β (Function.update 0 i w) = 0 := by
        rw [h0]; rfl
      rw [fderiv_totalLen_apply hpos, Finset.sum_eq_single i] at happly
      · simp only [Function.update_self] at happly
        exact inner_self_eq_zero.1 happly
      · intro k _ hki; simp [hki]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    refine ⟨fun r hr ↦ ?_, fun i _ ↦ hall i⟩
    have hup : uUp β r = 0 := by simp [uUp_def, hr]
    simpa [hup] using hall r
  · rintro ⟨hroot, hnonroot⟩
    ext τ
    change fderiv ℝ (totalLen leaves) β τ = 0
    rw [fderiv_totalLen_apply hpos]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : parentInner i = none
    · have hup : uUp β i = 0 := by simp [uUp_def, hi]
      rw [hup, add_zero, hroot i hi, inner_zero_left]
    · rw [hnonroot i hi, inner_zero_left]

/-- Balance characterization of `IsSteinerStationaryPoint` in terms of root two-vector cancellation
and non-root three-vector balance. -/
theorem isSteinerStationaryPoint_iff_balance
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (β : ConfigSpace t n) :
    IsSteinerStationaryPoint leaves β ↔
      (∀ e : TreeEdge t, 0 < edgeLen leaves β e) ∧
        (∀ r : InnerVertex t, parentInner r = none → uLeft leaves β r + uRight leaves β r = 0) ∧
        (∀ i : InnerVertex t, parentInner i ≠ none →
          uLeft leaves β i + uRight leaves β i + uUp β i = 0) := by
  rw [isSteinerStationaryPoint_iff]
  exact and_congr_right fun hpos ↦ fderiv_totalLen_eq_zero_iff_balance hpos

/-- Every Steiner stationary point is a global unconstrained Steiner minimizer. -/
theorem isSteinerMinimizer_of_isSteinerStationaryPoint
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hstat : IsSteinerStationaryPoint leaves β) :
    IsSteinerMinimizer leaves β := by
  obtain ⟨hpos, hf0⟩ := (isSteinerStationaryPoint_iff leaves β).1 hstat
  have hf : HasFDerivAt (totalLen leaves) (0 : StrongDual ℝ (ConfigSpace t n)) β := by
    have hd := (hasFDerivAt_totalLen hpos).differentiableAt.hasFDerivAt
    rwa [hf0] at hd
  have hmin := (convexOn_totalLen leaves).isMinOn_univ_of_hasFDerivAt_zero hf
  exact fun β' ↦ hmin (Set.mem_univ β')

/-- Every global unconstrained Steiner minimizer with strictly positive edge lengths is a Steiner
stationary point. -/
theorem isSteinerStationaryPoint_of_isSteinerMinimizer
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e) (hmin : IsSteinerMinimizer leaves β) :
    IsSteinerStationaryPoint leaves β := by
  have hloc : IsLocalMin (totalLen leaves) β := Filter.Eventually.of_forall (isSteinerMinimizer_iff
    leaves β |>.1 hmin)
  exact (isSteinerStationaryPoint_iff leaves β).2 ⟨hpos, hloc.fderiv_eq_zero⟩

/-- Equivalence of `IsSteinerStationaryPoint` and `IsSteinerMinimizer` under positive edge
lengths. -/
theorem isSteinerStationaryPoint_iff_isSteinerMinimizer
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e) :
    IsSteinerStationaryPoint leaves β ↔ IsSteinerMinimizer leaves β :=
  ⟨isSteinerMinimizer_of_isSteinerStationaryPoint,
    isSteinerStationaryPoint_of_isSteinerMinimizer hpos⟩

end SteinerProblem

/-! ### 3. Steiner Vertex Geometry and Uniqueness of Non-Root Vertices -/

section SteinerGeometry

variable {t : BinaryTree Unit} {n : ℕ}

private lemma norm_uUp_of_parentInner_ne_none
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e) {i : InnerVertex t}
    (hi : parentInner i ≠ none) :
    ‖uUp β i‖ = 1 := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨b, _, hch⟩ := (parentEdge_eq_parentInner i).2 p hp
  exact norm_uUp hch (hpos (p, b))

private lemma sub_eq_edgeLen_smul_unitDir {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} {e : TreeEdge t} (hpos : 0 < edgeLen leaves β e) :
    β e.1 - fullPos leaves β (child e.1 e.2) =
      edgeLen leaves β e • unitDir (β e.1) (fullPos leaves β (child e.1 e.2)) := by
  have hne : ‖β e.1 - fullPos leaves β (child e.1 e.2)‖ ≠ 0 :=
    norm_ne_zero_iff.2 (sub_ne_zero.2 (dist_pos.1 hpos))
  rw [edgeLen_def, dist_eq_norm, unitDir_def, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- At any root vertex (`parentInner r = none`) of a Steiner stationary point, `u_r^L = -u_r^R`. -/
theorem steiner_uLeft_eq_neg_uRight_of_root
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hstat : IsSteinerStationaryPoint leaves β) {r : InnerVertex t} (hr : parentInner r = none) :
    uLeft leaves β r = -uRight leaves β r :=
  eq_neg_of_add_eq_zero_left (((isSteinerStationaryPoint_iff_balance leaves β).1 hstat).2.1 r hr)

/-- On `.node () l r`, at any Steiner stationary point `β`,
`uLeft leaves β .root = -uRight leaves β .root`. -/
theorem steiner_uLeft_root_eq_neg_uRight {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hstat : IsSteinerStationaryPoint leaves β) :
    uLeft leaves β .root = -uRight leaves β .root :=
  steiner_uLeft_eq_neg_uRight_of_root hstat rfl

/-- At any Steiner stationary point on `.node () l r`, the root `β .root` lies in the open line
segment between its two children, and the sum of its child edge lengths equals the inter-child
distance. -/
theorem steiner_root_mem_openSegment_children {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hstat : IsSteinerStationaryPoint leaves β) :
    β .root ∈ openSegment ℝ (fullPos leaves β (leftChild .root))
        (fullPos leaves β (rightChild .root)) ∧
      edgeLen leaves β (.root, false) + edgeLen leaves β (.root, true) =
        dist (fullPos leaves β (leftChild .root)) (fullPos leaves β (rightChild .root)) := by
  have hopp := steiner_uLeft_root_eq_neg_uRight hstat
  have hpos := ((isSteinerStationaryPoint_iff leaves β).1 hstat).1
  set p := fullPos leaves β (leftChild .root)
  set q := fullPos leaves β (rightChild .root)
  set dL := edgeLen leaves β (.root, false)
  set dR := edgeLen leaves β (.root, true)
  have hdL : 0 < dL := hpos (.root, false)
  have hdR : 0 < dR := hpos (.root, true)
  have hsum_pos : 0 < dL + dR := add_pos hdL hdR
  have huL : β .root - p = dL • uLeft leaves β .root := by
    simpa only [child_false, ← uLeft_def] using sub_eq_edgeLen_smul_unitDir hdL
  have huR : β .root - q = dR • uRight leaves β .root := by
    simpa only [child_true, ← uRight_def] using sub_eq_edgeLen_smul_unitDir hdR
  have hneg : uRight leaves β .root = -uLeft leaves β .root := by rw [hopp, neg_neg]
  have hcomb : dR • (β .root - p) + dL • (β .root - q) = 0 := by
    rw [huL, huR, hneg]; module
  have hseg : (dR / (dL + dR)) • p + (dL / (dL + dR)) • q = β .root := by
    apply smul_right_injective (M := EuclideanSpace ℝ (Fin n)) hsum_pos.ne'
    dsimp only
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum_pos.ne',
      mul_div_cancel₀ _ hsum_pos.ne']
    have h1 : dR • p + dL • q - (dL + dR) • β .root =
        -(dR • (β .root - p) + dL • (β .root - q)) := by module
    have h2 : dR • p + dL • q - (dL + dR) • β .root = 0 := by rw [h1, hcomb, neg_zero]
    exact sub_eq_zero.1 h2
  have hdist : dL + dR = dist p q := by
    have hpq : q - p = (dL + dR) • uLeft leaves β .root := by
      calc q - p = (β .root - p) - (β .root - q) := by abel
        _ = (dL + dR) • uLeft leaves β .root := by rw [huL, huR, hneg]; module
    have hnorm := congrArg norm hpq
    rw [← dist_eq_norm q p, dist_comm q p, norm_smul, Real.norm_eq_abs, norm_uLeft hdL, mul_one,
      abs_of_pos hsum_pos] at hnorm
    exact hnorm.symm
  exact ⟨⟨dR / (dL + dR), dL / (dL + dR), div_pos hdR hsum_pos, div_pos hdL hsum_pos,
    by field_simp [hsum_pos.ne']; ring, hseg⟩, hdist⟩

/-- At every inner vertex `i` of a Steiner stationary point, `u_i^L ≠ u_i^R`. -/
theorem steiner_uLeft_ne_uRight {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hstat : IsSteinerStationaryPoint leaves β) (i : InnerVertex t) :
    uLeft leaves β i ≠ uRight leaves β i := by
  intro heq
  obtain ⟨hpos, hroot, hnonroot⟩ := (isSteinerStationaryPoint_iff_balance leaves β).1 hstat
  have hnL : ‖uLeft leaves β i‖ = 1 := norm_uLeft (hpos (i, false))
  by_cases hi : parentInner i = none
  · have hsum := hroot i hi
    rw [← heq, ← two_smul ℝ] at hsum
    have hnorm := congrArg norm hsum
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hnL, norm_zero] at hnorm
    norm_num at hnorm
  · have hsum : (2 : ℝ) • uLeft leaves β i = -uUp β i := by
      have hbal := hnonroot i hi; rw [← heq] at hbal
      exact eq_neg_of_add_eq_zero_left (by simpa [two_smul] using hbal)
    have hnorm := congrArg norm hsum
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hnL, norm_neg,
      norm_uUp_of_parentInner_ne_none hpos hi] at hnorm
    norm_num at hnorm

/-- Any Steiner stationary point that lies in `feasibleSet leaves` is regular. -/
theorem isRegular_of_isSteinerStationaryPoint
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hfeas : β ∈ feasibleSet leaves) (hstat : IsSteinerStationaryPoint leaves β) :
    IsRegular leaves β :=
  ⟨hfeas, ((isSteinerStationaryPoint_iff leaves β).1 hstat).1, steiner_uLeft_ne_uRight hstat⟩

/-- At any non-root inner vertex `i` of a Steiner stationary point, `‖u_i^L + u_i^R‖ = 1`. -/
theorem steiner_norm_uLeft_add_uRight {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hstat : IsSteinerStationaryPoint leaves β)
    {i : InnerVertex t} (hi : parentInner i ≠ none) :
    ‖uLeft leaves β i + uRight leaves β i‖ = 1 := by
  obtain ⟨hpos, _, hnonroot⟩ := (isSteinerStationaryPoint_iff_balance leaves β).1 hstat
  rw [eq_neg_of_add_eq_zero_left (hnonroot i hi), norm_neg,
    norm_uUp_of_parentInner_ne_none hpos hi]

/-- At any non-root inner vertex `i` of a Steiner stationary point, `⟪u_i^L, u_i^R⟫ = -1 / 2`. -/
theorem steiner_inner_uLeft_uRight {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hstat : IsSteinerStationaryPoint leaves β)
    {i : InnerVertex t} (hi : parentInner i ≠ none) :
    ⟪uLeft leaves β i, uRight leaves β i⟫ = -1 / 2 := by
  have hpos := ((isSteinerStationaryPoint_iff leaves β).1 hstat).1
  have hsq : ‖uLeft leaves β i + uRight leaves β i‖ ^ 2 = 1 := by
    rw [steiner_norm_uLeft_add_uRight hstat hi, one_pow]
  rw [norm_add_sq_real, norm_uLeft (hpos (i, false)), norm_uRight (hpos (i, true))] at hsq
  linarith

/-- At any non-root inner vertex `i` of a Steiner stationary point, `⟪u_i^L, u_i^U⟫ = -1 / 2`. -/
theorem steiner_inner_uLeft_uUp {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hstat : IsSteinerStationaryPoint leaves β)
    {i : InnerVertex t} (hi : parentInner i ≠ none) :
    ⟪uLeft leaves β i, uUp β i⟫ = -1 / 2 := by
  obtain ⟨hpos, _, hnonroot⟩ := (isSteinerStationaryPoint_iff_balance leaves β).1 hstat
  have heq : uLeft leaves β i + uUp β i = -uRight leaves β i :=
    eq_neg_of_add_eq_zero_left (by convert hnonroot i hi using 1; abel)
  have hsq : ‖uLeft leaves β i + uUp β i‖ ^ 2 = 1 := by
    rw [heq, norm_neg, norm_uRight (hpos (i, true)), one_pow]
  rw [norm_add_sq_real, norm_uLeft (hpos (i, false)),
    norm_uUp_of_parentInner_ne_none hpos hi] at hsq
  linarith

/-- At any non-root inner vertex `i` of a Steiner stationary point, `⟪u_i^R, u_i^U⟫ = -1 / 2`. -/
theorem steiner_inner_uRight_uUp {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hstat : IsSteinerStationaryPoint leaves β)
    {i : InnerVertex t} (hi : parentInner i ≠ none) :
    ⟪uRight leaves β i, uUp β i⟫ = -1 / 2 := by
  obtain ⟨hpos, _, hnonroot⟩ := (isSteinerStationaryPoint_iff_balance leaves β).1 hstat
  have heq : uRight leaves β i + uUp β i = -uLeft leaves β i :=
    eq_neg_of_add_eq_zero_left (by convert hnonroot i hi using 1; abel)
  have hsq : ‖uRight leaves β i + uUp β i‖ ^ 2 = 1 := by
    rw [heq, norm_neg, norm_uLeft (hpos (i, false)), one_pow]
  rw [norm_add_sq_real, norm_uRight (hpos (i, true)),
    norm_uUp_of_parentInner_ne_none hpos hi] at hsq
  linarith

private lemma angle_eq_two_pi_div_three_of_norm_eq_one
    {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫ = -1 / 2) :
    angle x y = 2 * Real.pi / 3 := by
  have hcos1 : Real.cos (angle x y) = -1 / 2 := by
    rw [← inner_eq_cos_angle_of_norm_eq_one hx hy, hxy]
  have hcos2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  exact Real.injOn_cos ⟨angle_nonneg x y, angle_le_pi x y⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (hcos1.trans hcos2.symm)

/-- At any non-root inner vertex `i` of a Steiner stationary point, `angle u_i^L u_i^R = 2π / 3`. -/
theorem steiner_angle_uLeft_uRight {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hstat : IsSteinerStationaryPoint leaves β)
    {i : InnerVertex t} (hi : parentInner i ≠ none) :
    angle (uLeft leaves β i) (uRight leaves β i) = 2 * Real.pi / 3 := by
  have hpos := ((isSteinerStationaryPoint_iff leaves β).1 hstat).1
  exact angle_eq_two_pi_div_three_of_norm_eq_one (norm_uLeft (hpos (i, false)))
    (norm_uRight (hpos (i, true))) (steiner_inner_uLeft_uRight hstat hi)

/-- At any non-root inner vertex `i` of a Steiner stationary point, `angle u_i^L u_i^U = 2π / 3`. -/
theorem steiner_angle_uLeft_uUp {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hstat : IsSteinerStationaryPoint leaves β)
    {i : InnerVertex t} (hi : parentInner i ≠ none) :
    angle (uLeft leaves β i) (uUp β i) = 2 * Real.pi / 3 := by
  have hpos := ((isSteinerStationaryPoint_iff leaves β).1 hstat).1
  exact angle_eq_two_pi_div_three_of_norm_eq_one (norm_uLeft (hpos (i, false)))
    (norm_uUp_of_parentInner_ne_none hpos hi) (steiner_inner_uLeft_uUp hstat hi)

/-- At any non-root inner vertex `i` of a Steiner stationary point, `angle u_i^R u_i^U = 2π / 3`. -/
theorem steiner_angle_uRight_uUp {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hstat : IsSteinerStationaryPoint leaves β)
    {i : InnerVertex t} (hi : parentInner i ≠ none) :
    angle (uRight leaves β i) (uUp β i) = 2 * Real.pi / 3 := by
  have hpos := ((isSteinerStationaryPoint_iff leaves β).1 hstat).1
  exact angle_eq_two_pi_div_three_of_norm_eq_one (norm_uRight (hpos (i, true)))
    (norm_uUp_of_parentInner_ne_none hpos hi) (steiner_inner_uRight_uUp hstat hi)

/-- Bisector law at non-root Steiner vertices: `-u_i^U = uBisector leaves β i`. -/
theorem steiner_neg_uUp_eq_uBisector {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hstat : IsSteinerStationaryPoint leaves β)
    {i : InnerVertex t} (hi : parentInner i ≠ none) :
    -uUp β i = uBisector leaves β i := by
  obtain ⟨_, _, hnonroot⟩ := (isSteinerStationaryPoint_iff_balance leaves β).1 hstat
  rw [uBisector_eq_smul, steiner_norm_uLeft_add_uRight hstat hi, inv_one, one_smul,
    eq_neg_of_add_eq_zero_left (hnonroot i hi)]

/-- Steiner anti-parallel exclusion with the parent edge: at every non-root inner vertex `i`,
`u_i^L ≠ -u_i^U` and `u_i^R ≠ -u_i^U`. -/
theorem steiner_uLeft_uRight_ne_neg_uUp {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hstat : IsSteinerStationaryPoint leaves β)
    {i : InnerVertex t} (hi : parentInner i ≠ none) :
    uLeft leaves β i ≠ -uUp β i ∧ uRight leaves β i ≠ -uUp β i := by
  have hpos := ((isSteinerStationaryPoint_iff leaves β).1 hstat).1
  have hnU : ‖uUp β i‖ = 1 := norm_uUp_of_parentInner_ne_none hpos hi
  refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
  · have h := steiner_inner_uLeft_uUp hstat hi
    rw [hL, inner_neg_left, real_inner_self_eq_norm_sq, hnU] at h; norm_num at h
  · have h := steiner_inner_uRight_uUp hstat hi
    rw [hR, inner_neg_left, real_inner_self_eq_norm_sq, hnU] at h; norm_num at h

/-- Steiner anti-parallel exclusion between child edges: at every non-root inner vertex `i`,
`u_i^L ≠ -u_i^R`. -/
theorem steiner_uLeft_ne_neg_uRight {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hstat : IsSteinerStationaryPoint leaves β)
    {i : InnerVertex t} (hi : parentInner i ≠ none) :
    uLeft leaves β i ≠ -uRight leaves β i := by
  intro hopp
  have h := steiner_norm_uLeft_add_uRight hstat hi
  rw [hopp, neg_add_cancel, norm_zero] at h; norm_num at h

/-- Coplanarity of incident edges at non-root Steiner vertices: `(u_i^L, u_i^R, u_i^U)` is linearly
dependent over `ℝ`. -/
theorem steiner_not_linearIndependent {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hstat : IsSteinerStationaryPoint leaves β)
    {i : InnerVertex t} (hi : parentInner i ≠ none) :
    ¬ LinearIndependent ℝ ![uLeft leaves β i, uRight leaves β i, uUp β i] := by
  intro hli
  have hbal := ((isSteinerStationaryPoint_iff_balance leaves β).1 hstat).2.2 i hi
  let g : Fin 3 → ℝ := ![1, 1, 1]
  have hcomb : ∑ k : Fin 3, g k • ![uLeft leaves β i, uRight leaves β i, uUp β i] k = 0 := by
    rw [Fin.sum_univ_three]; simpa [g, add_assoc] using hbal
  have hg0 := Fintype.linearIndependent_iff.1 hli g hcomb 0
  norm_num [g] at hg0

/-- Any two Steiner stationary points achieve the same global minimum total length. -/
theorem steinerStationaryPoint_totalLen_eq
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β₁ β₂ : ConfigSpace t n}
    (h₁ : IsSteinerStationaryPoint leaves β₁) (h₂ : IsSteinerStationaryPoint leaves β₂) :
    totalLen leaves β₁ = totalLen leaves β₂ :=
  le_antisymm (isSteinerMinimizer_of_isSteinerStationaryPoint h₁ β₂)
    (isSteinerMinimizer_of_isSteinerStationaryPoint h₂ β₁)

/-- Across any two Steiner stationary points `β₁, β₂`, every edge length is affine at the midpoint
`(1 / 2) • β₁ + (1 / 2) • β₂`. -/
theorem steinerStationaryPoint_edgeLen_midpoint_eq
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β₁ β₂ : ConfigSpace t n}
    (h₁ : IsSteinerStationaryPoint leaves β₁) (h₂ : IsSteinerStationaryPoint leaves β₂)
    (e : TreeEdge t) :
    edgeLen leaves ((1 / 2 : ℝ) • β₁ + (1 / 2 : ℝ) • β₂) e =
      (1 / 2 : ℝ) * edgeLen leaves β₁ e + (1 / 2 : ℝ) * edgeLen leaves β₂ e := by
  let M : ConfigSpace t n := (1 / 2 : ℝ) • β₁ + (1 / 2 : ℝ) • β₂
  have hle : ∀ e' : TreeEdge t,
      edgeLen leaves M e' ≤
        (1 / 2 : ℝ) * edgeLen leaves β₁ e' + (1 / 2 : ℝ) * edgeLen leaves β₂ e' := fun e' ↦ by
    simpa [M, smul_eq_mul] using (convexOn_edgeLen leaves e').2 (Set.mem_univ β₁)
      (Set.mem_univ β₂) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
  have hsum_eq : (∑ e' : TreeEdge t, edgeLen leaves M e') =
      ∑ e' : TreeEdge t,
        ((1 / 2 : ℝ) * edgeLen leaves β₁ e' + (1 / 2 : ℝ) * edgeLen leaves β₂ e') := by
    apply le_antisymm (Finset.sum_le_sum fun e' _ ↦ hle e')
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← totalLen_def,
      ← totalLen_def, ← steinerStationaryPoint_totalLen_eq h₁ h₂, ← totalLen_def]
    linarith [isSteinerMinimizer_of_isSteinerStationaryPoint h₁ M]
  exact (Finset.sum_eq_sum_iff_of_le fun e' _ ↦ hle e').1 hsum_eq e (Finset.mem_univ e)

/-- Across any two Steiner stationary points `β₁, β₂`, every edge has identical unit direction. -/
theorem steinerStationaryPoint_unitDir_eq
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β₁ β₂ : ConfigSpace t n}
    (h₁ : IsSteinerStationaryPoint leaves β₁) (h₂ : IsSteinerStationaryPoint leaves β₂)
    (e : TreeEdge t) :
    unitDir (β₁ e.1) (fullPos leaves β₁ (child e.1 e.2)) =
      unitDir (β₂ e.1) (fullPos leaves β₂ (child e.1 e.2)) :=
  unitDir_eq_of_edgeLen_midpoint_eq (((isSteinerStationaryPoint_iff leaves β₁).1 h₁).1 e)
    (((isSteinerStationaryPoint_iff leaves β₂).1 h₂).1 e)
    (steinerStationaryPoint_edgeLen_midpoint_eq h₁ h₂ e)

private lemma eq_zero_of_smul_unit_eq
    {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : u ≠ v) (hopp : u ≠ -v) {a b : ℝ} (hab : a • u = b • v) :
    a = 0 := by
  by_contra ha
  have hnorm : |b| = |a| := by simpa [norm_smul, hu, hv] using (congrArg norm hab).symm
  rcases abs_eq_abs.1 hnorm with hb | hb
  · have hsub : a • (u - v) = 0 := by rw [smul_sub, hab, hb, sub_self]
    exact hne (sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_left ha))
  · have hsum : a • (u + v) = 0 := by rw [smul_add, hab, hb, neg_smul, neg_add_cancel]
    exact hopp (eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 hsum).resolve_left ha))

/-- Uniqueness of non-root Steiner vertices: if `β₁` and `β₂` are Steiner stationary points, then
`β₁ i = β₂ i` for every non-root inner vertex `i` (`parentInner i ≠ none`). -/
theorem steinerStationaryPoint_eq_nonroot
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β₁ β₂ : ConfigSpace t n}
    (h₁ : IsSteinerStationaryPoint leaves β₁) (h₂ : IsSteinerStationaryPoint leaves β₂)
    {i : InnerVertex t} (hi : parentInner i ≠ none) :
    β₁ i = β₂ i := by
  have hpos₁ := ((isSteinerStationaryPoint_iff leaves β₁).1 h₁).1
  have hpos₂ := ((isSteinerStationaryPoint_iff leaves β₂).1 h₂).1
  have hstep : ∀ j : InnerVertex t, parentInner j ≠ none →
      (∀ b : Bool, fullPos leaves β₁ (child j b) = fullPos leaves β₂ (child j b)) →
      β₁ j = β₂ j := by
    intro j hj hchild_eq
    have hdiff_b : ∀ b : Bool, β₁ j - β₂ j =
        (edgeLen leaves β₁ (j, b) - edgeLen leaves β₂ (j, b)) •
          unitDir (β₁ j) (fullPos leaves β₁ (child j b)) := fun b ↦ by
      have he1 := sub_eq_edgeLen_smul_unitDir (hpos₁ (j, b))
      have he2 := sub_eq_edgeLen_smul_unitDir (hpos₂ (j, b))
      have hdir := steinerStationaryPoint_unitDir_eq h₁ h₂ (j, b)
      dsimp only at he1 he2 hdir
      rw [← hdir, ← hchild_eq b] at he2
      calc β₁ j - β₂ j
          = (β₁ j - fullPos leaves β₁ (child j b)) -
              (β₂ j - fullPos leaves β₁ (child j b)) := by abel
        _ = (edgeLen leaves β₁ (j, b) - edgeLen leaves β₂ (j, b)) •
              unitDir (β₁ j) (fullPos leaves β₁ (child j b)) := by rw [he1, he2, ← sub_smul]
    have hf := hdiff_b false
    have ht := hdiff_b true
    simp only [child_false, child_true, ← uLeft_def, ← uRight_def] at hf ht
    have hzero := eq_zero_of_smul_unit_eq (norm_uLeft (hpos₁ (j, false)))
      (norm_uRight (hpos₁ (j, true))) (steiner_uLeft_ne_uRight h₁ j)
      (steiner_uLeft_ne_neg_uRight h₁ hj) (hf.symm.trans ht)
    exact sub_eq_zero.1 (by rw [hf, hzero, zero_smul])
  let M : ℕ := Finset.univ.sup (innerDepth (t := t))
  suffices hrec : ∀ (k : ℕ) (j : InnerVertex t),
      M - innerDepth j ≤ k → parentInner j ≠ none → β₁ j = β₂ j from
    hrec (M - innerDepth i) i le_rfl hi
  intro k
  induction k with
  | zero =>
    intro j hle hj
    refine hstep j hj fun b ↦ ?_
    cases hch : child j b with
    | inr _ => rfl
    | inl c =>
      have hlt := innerDepth_lt_of_child_eq_inl j b c hch
      have hsup : innerDepth c ≤ M := Finset.le_sup (f := innerDepth (t := t)) (Finset.mem_univ c)
      omega
  | succ k ih =>
    intro j hle hj
    refine hstep j hj fun b ↦ ?_
    cases hch : child j b with
    | inr _ => rfl
    | inl c =>
      have hlt := innerDepth_lt_of_child_eq_inl j b c hch
      have hsup : innerDepth c ≤ M := Finset.le_sup (f := innerDepth (t := t)) (Finset.mem_univ c)
      have hc_par : parentInner c ≠ none := by rw [parentInner_child_eq_inl hch]; simp
      simp [ih c (by omega) hc_par]

/-- Full uniqueness for feasible Steiner stationary points: if `β₁, β₂ ∈ feasibleSet leaves` are
both Steiner stationary points, then `β₁ = β₂`. -/
theorem steinerStationaryPoint_eq_of_mem_feasibleSet
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β₁ β₂ : ConfigSpace t n}
    (hfeas₁ : β₁ ∈ feasibleSet leaves) (hfeas₂ : β₂ ∈ feasibleSet leaves)
    (h₁ : IsSteinerStationaryPoint leaves β₁) (h₂ : IsSteinerStationaryPoint leaves β₂) :
    β₁ = β₂ :=
  eq_of_isRegular_of_edgeLen_midpoint_eq (isRegular_of_isSteinerStationaryPoint hfeas₁ h₁)
    (isRegular_of_isSteinerStationaryPoint hfeas₂ h₂)
    (steinerStationaryPoint_edgeLen_midpoint_eq h₁ h₂)

end SteinerGeometry

/-! ### 4. Concrete Three-Leaf Comparison Witnesses (`treeThree`) -/

section ThreeLeafComparison

private lemma inner_treeThree_elim {P : InnerVertex treeThree → Prop}
    (h0 : P .root) (h1 : P (.left .root)) : ∀ i, P i
  | .root => h0
  | .left .root => h1

private lemma dist_vec2_eq {x₁ x₂ y₁ y₂ d : ℝ} (hd : 0 ≤ d)
    (h : (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 = d ^ 2) :
    dist (!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) !₂[y₁, y₂] = d := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h, Real.sqrt_sq hd]

private lemma unitDir_vec2_eq {x₁ x₂ y₁ y₂ d u₁ u₂ : ℝ} (hd : 0 < d)
    (hdist : dist (!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) !₂[y₁, y₂] = d)
    (h0 : x₁ - y₁ = d * u₁) (h1 : x₂ - y₂ = d * u₂) :
    unitDir (!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) !₂[y₁, y₂] = !₂[u₁, u₂] := by
  rw [unitDir_def, ← dist_eq_norm, hdist]
  ext k; fin_cases k
  · change d⁻¹ * (x₁ - y₁) = u₁; rw [h0, inv_mul_cancel_left₀ hd.ne']
  · change d⁻¹ * (x₂ - y₂) = u₂; rw [h1, inv_mul_cancel_left₀ hd.ne']

/-- Coincidence of the length-minimizing LED tree and the fixed-topology Euclidean Steiner tree on
the isosceles triangle `A = (-1, 0)`, `B = (1, 0)`, `C = (0, 2)`: the explicit configuration
`β = beta3 (0, 1 - 1 / (2 √3)) (0, 1 / √3)` is simultaneously regular, a Steiner stationary point,
a global Steiner minimizer, and a global LED length minimizer. -/
theorem isosceles_led_eq_steiner :
    let leaves := leaves3 !₂[-1, 0] !₂[1, 0] !₂[0, 2]
    let β := beta3 !₂[0, 1 - 1 / (2 * √3)] !₂[0, 1 / √3]
    IsRegular leaves β ∧ IsSteinerStationaryPoint leaves β ∧
      IsSteinerMinimizer leaves β ∧ IsLengthMinimizer leaves β := by
  set leaves := leaves3 !₂[-1, 0] !₂[1, 0] !₂[0, 2]
  set r₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1 - 1 / (2 * √3)]
  set x₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1 / √3]
  set β := beta3 r₀ x₀
  have hs3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hs3_ne : (√3 : ℝ) ≠ 0 := hs3_pos.ne'
  have hs3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd_RX_pos : 0 < 1 - 3 / (2 * √3) := by
    have hlt : 3 / (2 * √3) < 1 := (div_lt_one (by positivity)).2 (by nlinarith [hs3_sq, hs3_pos])
    linarith
  have hd_RC_pos : 0 < 1 + 1 / (2 * √3) := by positivity
  have hd_XA_pos : 0 < 2 / √3 := by positivity
  have hd_XA : dist x₀ !₂[-1, 0] = 2 / √3 :=
    dist_vec2_eq hd_XA_pos.le (by field_simp [hs3_ne]; nlinarith [hs3_sq])
  have hd_XB : dist x₀ !₂[1, 0] = 2 / √3 :=
    dist_vec2_eq hd_XA_pos.le (by field_simp [hs3_ne]; nlinarith [hs3_sq])
  have hd_RX : dist r₀ x₀ = 1 - 3 / (2 * √3) :=
    dist_vec2_eq hd_RX_pos.le (by field_simp [hs3_ne]; ring)
  have hd_RC : dist r₀ !₂[0, 2] = 1 + 1 / (2 * √3) :=
    dist_vec2_eq hd_RC_pos.le (by field_simp [hs3_ne]; ring)
  have hβ_root : β .root = r₀ := beta3_root r₀ x₀
  have hβ_left : β (.left .root) = x₀ := beta3_left r₀ x₀
  have hfeas : β ∈ feasibleSet leaves := by
    rw [mem_feasibleSet_treeThree_iff, hβ_root, hβ_left, hd_XA, hd_XB, hd_RX, hd_RC]
    exact ⟨rfl, by field_simp [hs3_ne]; ring⟩
  have hfl_r : fullPos leaves β (leftChild .root) = x₀ := hβ_left
  have hfr_r : fullPos leaves β (rightChild .root) = !₂[0, 2] := rfl
  have hfl_l : fullPos leaves β (leftChild (.left .root)) = !₂[-1, 0] := rfl
  have hfr_l : fullPos leaves β (rightChild (.left .root)) = !₂[1, 0] := rfl
  have hpos : ∀ e : TreeEdge treeThree, 0 < edgeLen leaves β e := by
    rintro ⟨i, b⟩
    refine inner_treeThree_elim (P := fun i ↦ ∀ b, 0 < edgeLen leaves β (i, b)) ?_ ?_ i b
    · intro b; cases b
      · rw [edgeLen_left, hβ_root, hfl_r, hd_RX]; exact hd_RX_pos
      · rw [edgeLen_right, hβ_root, hfr_r, hd_RC]; exact hd_RC_pos
    · intro b; cases b
      · rw [edgeLen_left, hβ_left, hfl_l, hd_XA]; exact hd_XA_pos
      · rw [edgeLen_right, hβ_left, hfr_l, hd_XB]; exact hd_XA_pos
  have huL_root : uLeft leaves β .root = !₂[0, 1] := by
    rw [uLeft_def, hβ_root, hfl_r]
    exact unitDir_vec2_eq hd_RX_pos hd_RX (by ring) (by field_simp [hs3_ne]; ring)
  have huR_root : uRight leaves β .root = !₂[0, -1] := by
    rw [uRight_def, hβ_root, hfr_r]
    exact unitDir_vec2_eq hd_RC_pos hd_RC (by ring) (by ring)
  have huL_left : uLeft leaves β (.left .root) = !₂[√3 / 2, 1 / 2] := by
    rw [uLeft_def, hβ_left, hfl_l]
    exact unitDir_vec2_eq hd_XA_pos hd_XA (by field_simp [hs3_ne]; nlinarith [hs3_sq])
      (by field_simp [hs3_ne]; ring)
  have huR_left : uRight leaves β (.left .root) = !₂[-√3 / 2, 1 / 2] := by
    rw [uRight_def, hβ_left, hfr_l]
    exact unitDir_vec2_eq hd_XA_pos hd_XB (by field_simp [hs3_ne]; nlinarith [hs3_sq])
      (by field_simp [hs3_ne]; ring)
  have huU_left : uUp β (.left .root) = !₂[0, -1] := by
    have hch : leftChild (.root : InnerVertex treeThree) = Sum.inl (.left .root) := rfl
    rw [uUp_eq_neg_uLeft_of_leftChild (leaves := leaves) hch, huL_root]
    ext k; fin_cases k <;> simp
  have hstat : IsSteinerStationaryPoint leaves β := by
    rw [isSteinerStationaryPoint_iff_balance]
    refine ⟨hpos, inner_treeThree_elim ?_ ?_, inner_treeThree_elim ?_ ?_⟩
    · intro _; rw [huL_root, huR_root]; ext k; fin_cases k <;> simp
    · intro hr; exact absurd hr (by decide)
    · intro hi; exact absurd rfl hi
    · intro _; rw [huL_left, huR_left, huU_left]
      ext k; fin_cases k <;> simp <;> ring
  have hmin : IsSteinerMinimizer leaves β := isSteinerMinimizer_of_isSteinerStationaryPoint hstat
  exact ⟨isRegular_of_isSteinerStationaryPoint hfeas hstat, hstat, hmin,
    isLengthMinimizer_of_isSteinerMinimizer hfeas hmin⟩

/-- Existential witness on `treeThree` where the regular LED length minimizer and the Steiner
stationary minimizer coincide. -/
theorem exists_isosceles_led_eq_steiner :
    ∃ β : ConfigSpace treeThree 2,
      let leaves := leaves3 !₂[-1, 0] !₂[1, 0] !₂[0, 2]
      IsRegular leaves β ∧ IsSteinerStationaryPoint leaves β ∧
        IsSteinerMinimizer leaves β ∧ IsLengthMinimizer leaves β :=
  ⟨beta3 !₂[0, 1 - 1 / (2 * √3)] !₂[0, 1 / √3], isosceles_led_eq_steiner⟩

/-- Divergence between the LED feasible set and the Steiner tree on the asymmetric triangle
`A = (-1, 0)`, `B = (1, 0)`, `C = (2, 2)`: the LED feasible set is nonempty, yet no feasible LED
configuration is a Steiner stationary point. -/
theorem asymmetric_no_feasible_steinerStationaryPoint :
    let leaves := leaves3 !₂[-1, 0] !₂[1, 0] !₂[2, 2]
    (feasibleSet leaves).Nonempty ∧
      ∀ β ∈ feasibleSet leaves, ¬ IsSteinerStationaryPoint leaves β := by
  set leaves := leaves3 !₂[-1, 0] !₂[1, 0] !₂[2, 2]
  refine ⟨?_, ?_⟩
  · have hdXA : dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-1, 0] = 1 :=
      dist_vec2_eq zero_le_one (by norm_num)
    have hdXB : dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] = 1 :=
      dist_vec2_eq zero_le_one (by norm_num)
    have hdXC : dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, 2] = √8 :=
      dist_vec2_eq (Real.sqrt_nonneg 8) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have hle : |-dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-1, 0]| ≤
        dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, 2] := by
      rw [hdXA, hdXC, abs_neg, abs_one, ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    obtain ⟨r, hr⟩ :=
      (exists_root_hyperbola_iff (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, 2]
        (-dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-1, 0])).2 hle
    refine ⟨beta3 r !₂[0, 0], (mem_feasibleSet_treeThree_iff _ _ _ _).2 ?_⟩
    rw [beta3_root, beta3_left]
    exact ⟨hdXA.trans hdXB.symm, by linarith⟩
  · intro β hfeas hstat
    obtain ⟨hAB, _⟩ := (mem_feasibleSet_treeThree_iff _ _ _ β).1 hfeas
    have hx0 : β (.left .root) 0 = 0 := bisector_vertical_eq_zero one_ne_zero hAB
    have huLR_0 : (uLeft leaves β (.left .root) + uRight leaves β (.left .root)) 0 = 0 := by
      have hfl : fullPos leaves β (leftChild (.left .root)) = !₂[-1, 0] := rfl
      have hfr : fullPos leaves β (rightChild (.left .root)) = !₂[1, 0] := rfl
      rw [PiLp.add_apply, uLeft_def, uRight_def, hfl, hfr, unitDir_def, unitDir_def,
        ← dist_eq_norm, ← dist_eq_norm, ← hAB]
      simp only [PiLp.smul_apply, PiLp.sub_apply, hx0, Matrix.cons_val_zero, smul_eq_mul]
      ring
    have hpar : parentInner (.left .root : InnerVertex treeThree) ≠ none := by decide
    have hbal := ((isSteinerStationaryPoint_iff_balance leaves β).1 hstat).2.2 (.left .root) hpar
    have huU_0 : uUp β (.left .root) 0 = 0 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hbal
      rw [PiLp.add_apply, huLR_0, zero_add, PiLp.zero_apply] at h0
      exact h0
    obtain ⟨⟨a, b, _, hb_pos, _, hseg⟩, _⟩ := steiner_root_mem_openSegment_children hstat
    have hr0_pos : 0 < β .root 0 := by
      have hfl : fullPos leaves β (leftChild .root) = β (.left .root) := rfl
      have hfr : fullPos leaves β (rightChild .root) = !₂[2, 2] := rfl
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hseg
      rw [hfl, hfr] at h0
      simp only [PiLp.add_apply, PiLp.smul_apply, hx0, Matrix.cons_val_zero, smul_eq_mul, mul_zero,
        zero_add] at h0
      linarith
    have hpos := ((isSteinerStationaryPoint_iff leaves β).1 hstat).1
    have hnorm_pos : 0 < ‖β (.left .root) - β .root‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact hpos (.root, false)
    have hps : parentInner (.left .root : InnerVertex treeThree) = some .root := rfl
    rw [uUp_eq_of_parentInner hps, unitDir_def, PiLp.smul_apply, PiLp.sub_apply, hx0, zero_sub,
      smul_eq_mul] at huU_0
    exact mul_ne_zero (inv_ne_zero hnorm_pos.ne') (neg_ne_zero.2 hr0_pos.ne') huU_0

/-- On the asymmetric triangle `A = (-1, 0)`, `B = (1, 0)`, `C = (2, 2)`, no global LED length
minimizer is a Steiner stationary point. -/
theorem asymmetric_isLengthMinimizer_not_steiner
    {β : ConfigSpace treeThree 2}
    (hmin : IsLengthMinimizer (leaves3 !₂[-1, 0] !₂[1, 0] !₂[2, 2]) β) :
    ¬ IsSteinerStationaryPoint (leaves3 !₂[-1, 0] !₂[1, 0] !₂[2, 2]) β :=
  asymmetric_no_feasible_steinerStationaryPoint.2 β hmin.1

end ThreeLeafComparison

end Papers.arxiv_2408_11385
