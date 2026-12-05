module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Habib, Dylan Helliwell, "Cassini
   sets in taxicab geometry", arXiv:2403.05734, https://arxiv.org/abs/2403.05734. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

/-!
# Supporting Structure for Taxicab Cassini Sets

This module develops the foundational geometry of the taxicab plane $(\mathbb{R}^2, d)$ with
$d(p, q) = |p_1 - q_1| + |p_2 - q_2|$ under standard Lean axioms, establishing the supporting
definitions, region decompositions, relative proximity properties, isometry group structure,
standard position reductions, and invariance properties for taxicab Cassini sets and filled Cassini
sets.

## Main declarations

* `Papers.arxiv_2403_05734.TaxicabPlane`, `Papers.arxiv_2403_05734.cassiniSet`,
  `Papers.arxiv_2403_05734.filledCassiniSet`, `Papers.arxiv_2403_05734.criticalRadius`:
  the taxicab plane `WithLp 1 (ℝ × ℝ)`, Cassini sets $K(p, q; r)$, filled Cassini sets
  $L(p, q; r)$, and the critical parameter $r^* = \frac{1}{2} d(p, q)$.
* `Papers.arxiv_2403_05734.coordLine1`, `Papers.arxiv_2403_05734.guideLinePos`,
  `Papers.arxiv_2403_05734.coordCompl1`, `Papers.arxiv_2403_05734.guideComplPos`,
  `Papers.arxiv_2403_05734.quadrants`, `Papers.arxiv_2403_05734.halfStrips`,
  `Papers.arxiv_2403_05734.centralRect`, `Papers.arxiv_2403_05734.signPair`: coordinate and
  guide lines, complements, nine regions, sign functions, and `centralRect_eq_dist_add`.
* `Papers.arxiv_2403_05734.equidistantSet`, `Papers.arxiv_2403_05734.closerHalfPlane`,
  `Papers.arxiv_2403_05734.closerHalfPlane_union_eq_univ`: equidistant and relative proximity
  sets and the covering theorem for points on distinct guide lines.
* `Papers.arxiv_2403_05734.dihedralLinearIsometryEquiv`,
  `Papers.arxiv_2403_05734.taxicabIsometryGroupEquiv`,
  `Papers.arxiv_2403_05734.InStandardPosition`,
  `Papers.arxiv_2403_05734.image_isometryEquiv_cassiniSet`,
  `Papers.arxiv_2403_05734.image_smul_cassiniSet`: the isomorphism
  $\mathbb{R}^2 \rtimes D_4 \cong \mathrm{Isom}(\mathbb{R}^2, d)$, standard position, and
  isometric and dilation invariance.

## Source correspondence

* Introduction & Section `\label{backgroundsec}` (Subsections 2.1–2.4) of `arXiv:2403.05734`.
* Section `\label{descriptionsec}` & Section `\label{characterizationsec}` openings of
  `arXiv:2403.05734` (isometry and dilation invariance of $K(p, q; r)$ and $L(p, q; r)$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05734

/-! ### Taxicab plane and Cassini sets -/

/-- The taxicab plane $(\mathbb{R}^2, d)$ modeled as the $\ell^1$ product `WithLp 1 (ℝ × ℝ)`. -/
abbrev TaxicabPlane : Type := WithLp 1 (ℝ × ℝ)

/-- Constructs the point $(x_1, x_2)$ in the taxicab plane. -/
def pt (x₁ x₂ : ℝ) : TaxicabPlane := WithLp.toLp 1 (x₁, x₂)

@[simp] theorem pt_fst (x₁ x₂ : ℝ) : (pt x₁ x₂).fst = x₁ := by rfl
@[simp] theorem pt_snd (x₁ x₂ : ℝ) : (pt x₁ x₂).snd = x₂ := by rfl
@[simp] theorem pt_fst_snd (x : TaxicabPlane) : pt x.fst x.snd = x := by rfl

/-- Two points in the taxicab plane are equal if and only if both coordinates coincide. -/
@[ext] theorem taxicabPlane_ext {x y : TaxicabPlane} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := WithLp.ofLp_injective 1 (Prod.ext h1 h2)

theorem taxicabPlane_eq_iff {x y : TaxicabPlane} : x = y ↔ x.fst = y.fst ∧ x.snd = y.snd :=
  ⟨fun h ↦ ⟨congr_arg WithLp.fst h, congr_arg WithLp.snd h⟩, fun ⟨h1, h2⟩ ↦ taxicabPlane_ext h1 h2⟩

/-- The taxicab distance between $p$ and $q$ equals $|p_1 - q_1| + |p_2 - q_2|$. -/
theorem taxicab_dist_eq (p q : TaxicabPlane) : dist p q = |p.fst - q.fst| + |p.snd - q.snd| := by
  rw [WithLp.prod_dist_eq_of_L1, Real.dist_eq, Real.dist_eq]

/-- The taxicab norm of $p$ equals $|p_1| + |p_2|$. -/
theorem taxicab_norm_eq (p : TaxicabPlane) : ‖p‖ = |p.fst| + |p.snd| := by
  rw [WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs, Real.norm_eq_abs]

/-- The taxicab Cassini set $K(p, q; r) = \{x \in \mathbb{R}^2 : d(x, p) \cdot d(x, q) = r^2\}$. -/
def cassiniSet (p q : TaxicabPlane) (r : ℝ) : Set TaxicabPlane := {x | dist x p * dist x q = r ^ 2}

theorem cassiniSet_def (p q : TaxicabPlane) (r : ℝ) :
    cassiniSet p q r = {x | dist x p * dist x q = r ^ 2} := by rfl
@[simp, grind =] theorem mem_cassiniSet_iff {p q : TaxicabPlane} {r : ℝ} {x : TaxicabPlane} :
    x ∈ cassiniSet p q r ↔ dist x p * dist x q = r ^ 2 := by rfl
/-- A Cassini set is symmetric in its two foci. -/
theorem cassiniSet_comm (p q : TaxicabPlane) (r : ℝ) : cassiniSet p q r = cassiniSet q p r := by
  ext x; simp [mul_comm]
/-- At parameter $r = 0$, the Cassini set reduces to the focal pair $\{p, q\}$. -/
theorem cassiniSet_zero_eq_pair (p q : TaxicabPlane) : cassiniSet p q 0 = {p, q} := by
  ext x; simp [dist_eq_zero]
/-- When the two foci coincide and $r \ge 0$, the Cassini set $K(p, p; r)$ is the taxicab sphere of
radius $r$ centered at $p$. -/
theorem cassiniSet_self {p : TaxicabPlane} {r : ℝ} (hr : 0 ≤ r) :
    cassiniSet p p r = Metric.sphere p r := by
  ext x; simp only [mem_cassiniSet_iff, Metric.mem_sphere, ← sq, sq_eq_sq₀ dist_nonneg hr]
/-- Every taxicab Cassini set is closed. -/
theorem isClosed_cassiniSet (p q : TaxicabPlane) (r : ℝ) : IsClosed (cassiniSet p q r) :=
  isClosed_eq ((continuous_id.dist continuous_const).mul (continuous_id.dist continuous_const))
    continuous_const

/-- Every taxicab Cassini set is compact. -/
theorem isCompact_cassiniSet (p q : TaxicabPlane) (r : ℝ) : IsCompact (cassiniSet p q r) := by
  set B : ℝ := |r| + dist p q
  let box : Set (ℝ × ℝ) := Set.Icc (p.fst - B) (p.fst + B) ×ˢ Set.Icc (p.snd - B) (p.snd + B)
  have hbox : IsCompact ((WithLp.homeomorphProd 1 ℝ ℝ) ⁻¹' box) :=
    (WithLp.homeomorphProd 1 ℝ ℝ).isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  refine hbox.of_isClosed_subset (isClosed_cassiniSet p q r) fun x hx ↦ ?_
  rw [mem_cassiniSet_iff] at hx
  have hdp : dist x p ≤ B := by
    by_cases hle : dist x p ≤ |r|
    · exact hle.trans (le_add_of_nonneg_right dist_nonneg)
    · push Not at hle
      have hdq : dist x q ≤ |r| := by
        by_contra hdq; push Not at hdq
        have hlt : r ^ 2 < dist x p * dist x q := by
          rw [← sq_abs r, sq]; exact mul_lt_mul'' hle hdq (abs_nonneg r) (abs_nonneg r)
        linarith
      linarith [dist_triangle x q p, dist_comm q p]
  have h1 : |x.fst - p.fst| ≤ B := by linarith [taxicab_dist_eq x p, abs_nonneg (x.snd - p.snd)]
  have h2 : |x.snd - p.snd| ≤ B := by linarith [taxicab_dist_eq x p, abs_nonneg (x.fst - p.fst)]
  rw [abs_le] at h1 h2
  change x.fst ∈ Set.Icc (p.fst - B) (p.fst + B) ∧ x.snd ∈ Set.Icc (p.snd - B) (p.snd + B)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every taxicab Cassini set is nonempty. -/
theorem cassiniSet_nonempty (p q : TaxicabPlane) (r : ℝ) : (cassiniSet p q r).Nonempty := by
  let B : ℝ := |r| + dist p q; have hB : 0 ≤ B := add_nonneg (abs_nonneg r) dist_nonneg
  let γ : ℝ → TaxicabPlane := fun t ↦ pt (p.fst + t) p.snd
  have hγ : Continuous γ := (WithLp.prod_continuous_toLp 1 ℝ ℝ).comp
    ((continuous_const.add continuous_id).prodMk continuous_const)
  let f : ℝ → ℝ := fun t ↦ dist (γ t) p * dist (γ t) q
  have hf : Continuous f := (hγ.dist continuous_const).mul (hγ.dist continuous_const)
  have hf0 : f 0 ≤ r ^ 2 := by simp [f, show γ 0 = p by ext <;> simp [γ], sq_nonneg]
  have hfB : r ^ 2 ≤ f B := by
    have hdp : dist (γ B) p = B := by simp [γ, taxicab_dist_eq, abs_of_nonneg hB]
    have hdq : |r| ≤ dist (γ B) q := by
      have htri := dist_triangle (γ B) q p; rw [dist_comm q p, hdp] at htri; linarith
    calc r ^ 2 = |r| * |r| := by rw [← sq, sq_abs]
      _ ≤ B * dist (γ B) q := mul_le_mul (le_add_of_nonneg_right dist_nonneg) hdq (abs_nonneg r) hB
      _ = f B := by simp [f, hdp]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hB hf.continuousOn ⟨hf0, hfB⟩
  exact ⟨γ t, ht⟩

/-- The filled taxicab Cassini set
$L(p, q; r) = \{x \in \mathbb{R}^2 : d(x, p) \cdot d(x, q) < r^2\}$. -/
def filledCassiniSet (p q : TaxicabPlane) (r : ℝ) : Set TaxicabPlane :=
  {x | dist x p * dist x q < r ^ 2}

theorem filledCassiniSet_def (p q : TaxicabPlane) (r : ℝ) :
    filledCassiniSet p q r = {x | dist x p * dist x q < r ^ 2} := by rfl
@[simp, grind =] theorem mem_filledCassiniSet_iff {p q : TaxicabPlane} {r : ℝ} {x : TaxicabPlane} :
    x ∈ filledCassiniSet p q r ↔ dist x p * dist x q < r ^ 2 := by rfl
/-- A filled Cassini set is symmetric in its two foci. -/
theorem filledCassiniSet_comm (p q : TaxicabPlane) (r : ℝ) :
    filledCassiniSet p q r = filledCassiniSet q p r := by ext x; simp [mul_comm]
/-- At parameter $r = 0$, the filled Cassini set is empty. -/
@[simp] theorem filledCassiniSet_zero (p q : TaxicabPlane) : filledCassiniSet p q 0 = ∅ := by
  ext x; simp only [mem_filledCassiniSet_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Set.mem_empty_iff_false, iff_false, not_lt]
  exact mul_nonneg dist_nonneg dist_nonneg
/-- When the two foci coincide and $r > 0$, the filled Cassini set $L(p, p; r)$ is the open
taxicab ball of radius $r$ centered at $p$. -/
theorem filledCassiniSet_self {p : TaxicabPlane} {r : ℝ} (hr : 0 < r) :
    filledCassiniSet p p r = Metric.ball p r := by
  ext x; simp only [mem_filledCassiniSet_iff, Metric.mem_ball, ← sq, sq_lt_sq₀ dist_nonneg hr.le]
/-- Every filled taxicab Cassini set is open. -/
theorem isOpen_filledCassiniSet (p q : TaxicabPlane) (r : ℝ) : IsOpen (filledCassiniSet p q r) :=
  isOpen_lt ((continuous_id.dist continuous_const).mul (continuous_id.dist continuous_const))
    continuous_const

/-- The closed filled taxicab Cassini set
$\{x \in \mathbb{R}^2 : d(x, p) \cdot d(x, q) \le r^2\}$. -/
def closedFilledCassiniSet (p q : TaxicabPlane) (r : ℝ) : Set TaxicabPlane :=
  {x | dist x p * dist x q ≤ r ^ 2}

theorem closedFilledCassiniSet_def (p q : TaxicabPlane) (r : ℝ) :
    closedFilledCassiniSet p q r = {x | dist x p * dist x q ≤ r ^ 2} := by rfl
@[simp, grind =]
theorem mem_closedFilledCassiniSet_iff {p q : TaxicabPlane} {r : ℝ} {x : TaxicabPlane} :
    x ∈ closedFilledCassiniSet p q r ↔ dist x p * dist x q ≤ r ^ 2 := by rfl
/-- The union of the open filled Cassini set and the Cassini set equals the closed filled Cassini
set. -/
theorem filledCassiniSet_union_cassiniSet (p q : TaxicabPlane) (r : ℝ) :
    filledCassiniSet p q r ∪ cassiniSet p q r = closedFilledCassiniSet p q r := by
  ext x; simp [le_iff_lt_or_eq]
/-- When the two foci coincide and $r \ge 0$, the closed filled Cassini set is the closed taxicab
ball of radius $r$ centered at $p$. -/
theorem closedFilledCassiniSet_self {p : TaxicabPlane} {r : ℝ} (hr : 0 ≤ r) :
    closedFilledCassiniSet p p r = Metric.closedBall p r := by
  ext x
  simp only [mem_closedFilledCassiniSet_iff, Metric.mem_closedBall, ← sq, sq_le_sq₀ dist_nonneg hr]
/-- Every closed filled taxicab Cassini set is closed. -/
theorem isClosed_closedFilledCassiniSet (p q : TaxicabPlane) (r : ℝ) :
    IsClosed (closedFilledCassiniSet p q r) :=
  isClosed_le ((continuous_id.dist continuous_const).mul (continuous_id.dist continuous_const))
    continuous_const

/-- The critical radius $r^* = \frac{1}{2} d(p, q)$ at which taxicab Cassini sets transition
between one and two loops. -/
noncomputable def criticalRadius (p q : TaxicabPlane) : ℝ := dist p q / 2

theorem criticalRadius_def (p q : TaxicabPlane) : criticalRadius p q = dist p q / 2 := by rfl
/-- The critical radius is nonnegative. -/
theorem criticalRadius_nonneg (p q : TaxicabPlane) : 0 ≤ criticalRadius p q :=
  div_nonneg dist_nonneg zero_le_two
/-- The critical radius is symmetric in its two arguments. -/
theorem criticalRadius_comm (p q : TaxicabPlane) : criticalRadius p q = criticalRadius q p := by
  simp [criticalRadius, dist_comm]
/-- The critical radius equals zero if and only if the two points coincide. -/
@[simp] theorem criticalRadius_eq_zero_iff {p q : TaxicabPlane} :
    criticalRadius p q = 0 ↔ p = q := by simp [criticalRadius]
/-- The critical radius is strictly positive if and only if the two points are distinct. -/
@[simp] theorem criticalRadius_pos_iff {p q : TaxicabPlane} :
    0 < criticalRadius p q ↔ p ≠ q := by simp [criticalRadius, dist_pos]

/-! ### Coordinate lines, guide lines, complements, and midpoint -/

/-- The vertical coordinate line $cl^1(p) = \{x \in \mathbb{R}^2 : x_1 = p_1\}$ through $p$. -/
def coordLine1 (p : TaxicabPlane) : Set TaxicabPlane := {x | x.fst = p.fst}
/-- The horizontal coordinate line $cl^2(p) = \{x \in \mathbb{R}^2 : x_2 = p_2\}$ through $p$. -/
def coordLine2 (p : TaxicabPlane) : Set TaxicabPlane := {x | x.snd = p.snd}

theorem coordLine1_def (p : TaxicabPlane) : coordLine1 p = {x | x.fst = p.fst} := by rfl
theorem coordLine2_def (p : TaxicabPlane) : coordLine2 p = {x | x.snd = p.snd} := by rfl
@[simp, grind =] theorem mem_coordLine1_iff {p x : TaxicabPlane} :
    x ∈ coordLine1 p ↔ x.fst = p.fst := by rfl
@[simp, grind =] theorem mem_coordLine2_iff {p x : TaxicabPlane} :
    x ∈ coordLine2 p ↔ x.snd = p.snd := by rfl
/-- Every point lies on its own vertical coordinate line. -/
theorem self_mem_coordLine1 (p : TaxicabPlane) : p ∈ coordLine1 p := by rfl
/-- Every point lies on its own horizontal coordinate line. -/
theorem self_mem_coordLine2 (p : TaxicabPlane) : p ∈ coordLine2 p := by rfl

/-- The positive-slope guide line $gl^+(p) = \{x \in \mathbb{R}^2 : x_2 - p_2 = x_1 - p_1\}$
through $p$. -/
def guideLinePos (p : TaxicabPlane) : Set TaxicabPlane := {x | x.snd - p.snd = x.fst - p.fst}
/-- The negative-slope guide line $gl^-(p) = \{x \in \mathbb{R}^2 : x_2 - p_2 = -(x_1 - p_1)\}$
through $p$. -/
def guideLineNeg (p : TaxicabPlane) : Set TaxicabPlane := {x | x.snd - p.snd = -(x.fst - p.fst)}

theorem guideLinePos_def (p : TaxicabPlane) :
    guideLinePos p = {x | x.snd - p.snd = x.fst - p.fst} := by rfl
theorem guideLineNeg_def (p : TaxicabPlane) :
    guideLineNeg p = {x | x.snd - p.snd = -(x.fst - p.fst)} := by rfl
@[simp, grind =] theorem mem_guideLinePos_iff {p x : TaxicabPlane} :
    x ∈ guideLinePos p ↔ x.snd - p.snd = x.fst - p.fst := by rfl
@[simp, grind =] theorem mem_guideLineNeg_iff {p x : TaxicabPlane} :
    x ∈ guideLineNeg p ↔ x.snd - p.snd = -(x.fst - p.fst) := by rfl
/-- Every point lies on its own positive-slope guide line. -/
theorem self_mem_guideLinePos (p : TaxicabPlane) : p ∈ guideLinePos p := by simp
/-- Every point lies on its own negative-slope guide line. -/
theorem self_mem_guideLineNeg (p : TaxicabPlane) : p ∈ guideLineNeg p := by simp

/-- The two guide lines through any point $p$ are distinct sets. -/
theorem guideLinePos_ne_guideLineNeg (p : TaxicabPlane) : guideLinePos p ≠ guideLineNeg p := by
  intro h; have hmem : pt (p.fst + 1) (p.snd + 1) ∈ guideLinePos p := by simp
  rw [h, mem_guideLineNeg_iff] at hmem; simp only [pt_snd, pt_fst] at hmem; linarith

/-- If $q \in gl^+(p)$, then $gl^+(q) = gl^+(p)$. -/
theorem guideLinePos_eq_of_mem {p q : TaxicabPlane} (h : q ∈ guideLinePos p) :
    guideLinePos q = guideLinePos p := by
  rw [mem_guideLinePos_iff] at h
  ext x; simp only [mem_guideLinePos_iff]; exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩
/-- If $q \in gl^-(p)$, then $gl^-(q) = gl^-(p)$. -/
theorem guideLineNeg_eq_of_mem {p q : TaxicabPlane} (h : q ∈ guideLineNeg p) :
    guideLineNeg q = guideLineNeg p := by
  rw [mem_guideLineNeg_iff] at h
  ext x; simp only [mem_guideLineNeg_iff]; exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩

/-- Predicate asserting that $L \subseteq \mathbb{R}^2$ is a guide line of slope $+1$ or $-1$. -/
def IsGuideLine (L : Set TaxicabPlane) : Prop := ∃ p, L = guideLinePos p ∨ L = guideLineNeg p

theorem isGuideLine_def (L : Set TaxicabPlane) :
    IsGuideLine L = (∃ p, L = guideLinePos p ∨ L = guideLineNeg p) := by rfl
theorem isGuideLine_iff {L : Set TaxicabPlane} :
    IsGuideLine L ↔ ∃ p, L = guideLinePos p ∨ L = guideLineNeg p := by rfl

/-- Predicate asserting that $S \subseteq \mathbb{R}^2$ is a guide Cassini set, i.e., a Cassini
set with $r \ge 0$ whose focal points share a guide line. -/
def IsGuideCassiniSet (S : Set TaxicabPlane) : Prop :=
  ∃ p q r, 0 ≤ r ∧ (q ∈ guideLinePos p ∨ q ∈ guideLineNeg p) ∧ S = cassiniSet p q r

theorem isGuideCassiniSet_def (S : Set TaxicabPlane) :
    IsGuideCassiniSet S = (∃ p q r, 0 ≤ r ∧ (q ∈ guideLinePos p ∨ q ∈ guideLineNeg p) ∧
      S = cassiniSet p q r) := by rfl
theorem isGuideCassiniSet_iff {S : Set TaxicabPlane} :
    IsGuideCassiniSet S ↔ ∃ p q r, 0 ≤ r ∧ (q ∈ guideLinePos p ∨ q ∈ guideLineNeg p) ∧
      S = cassiniSet p q r := by rfl

/-- The first coordinate complement $c^1(p, q) = (p_1, q_2)$. -/
def coordCompl1 (p q : TaxicabPlane) : TaxicabPlane := pt p.fst q.snd
/-- The second coordinate complement $c^2(p, q) = (q_1, p_2)$. -/
def coordCompl2 (p q : TaxicabPlane) : TaxicabPlane := pt q.fst p.snd

theorem coordCompl1_def (p q : TaxicabPlane) : coordCompl1 p q = pt p.fst q.snd := by rfl
theorem coordCompl2_def (p q : TaxicabPlane) : coordCompl2 p q = pt q.fst p.snd := by rfl
@[simp] theorem coordCompl1_fst (p q : TaxicabPlane) : (coordCompl1 p q).fst = p.fst := by rfl
@[simp] theorem coordCompl1_snd (p q : TaxicabPlane) : (coordCompl1 p q).snd = q.snd := by rfl
@[simp] theorem coordCompl2_fst (p q : TaxicabPlane) : (coordCompl2 p q).fst = q.fst := by rfl
@[simp] theorem coordCompl2_snd (p q : TaxicabPlane) : (coordCompl2 p q).snd = p.snd := by rfl

/-- The intersection $cl^1(p) \cap cl^2(q)$ is the singleton $\{c^1(p, q)\}$. -/
theorem coordLine1_inter_coordLine2 (p q : TaxicabPlane) :
    coordLine1 p ∩ coordLine2 q = {coordCompl1 p q} := by ext x; simp [taxicabPlane_eq_iff]
/-- The intersection $cl^2(p) \cap cl^1(q)$ is the singleton $\{c^2(p, q)\}$. -/
theorem coordLine2_inter_coordLine1 (p q : TaxicabPlane) :
    coordLine2 p ∩ coordLine1 q = {coordCompl2 p q} := by
  ext x; simp [taxicabPlane_eq_iff, and_comm]

/-- The positive guide complement $g^+(p, q)$, defined as the unique intersection point of
$gl^+(p)$ and $gl^-(q)$. -/
noncomputable def guideComplPos (p q : TaxicabPlane) : TaxicabPlane :=
  pt ((p.fst + q.fst - p.snd + q.snd) / 2) ((-p.fst + q.fst + p.snd + q.snd) / 2)
/-- The negative guide complement $g^-(p, q)$, defined as the unique intersection point of
$gl^-(p)$ and $gl^+(q)$. -/
noncomputable def guideComplNeg (p q : TaxicabPlane) : TaxicabPlane :=
  pt ((p.fst + q.fst + p.snd - q.snd) / 2) ((p.fst - q.fst + p.snd + q.snd) / 2)

theorem guideComplPos_def (p q : TaxicabPlane) : guideComplPos p q =
    pt ((p.fst + q.fst - p.snd + q.snd) / 2) ((-p.fst + q.fst + p.snd + q.snd) / 2) := by rfl
theorem guideComplNeg_def (p q : TaxicabPlane) : guideComplNeg p q =
    pt ((p.fst + q.fst + p.snd - q.snd) / 2) ((p.fst - q.fst + p.snd + q.snd) / 2) := by rfl
@[simp] theorem guideComplPos_fst (p q : TaxicabPlane) :
    (guideComplPos p q).fst = (p.fst + q.fst - p.snd + q.snd) / 2 := by rfl
@[simp] theorem guideComplPos_snd (p q : TaxicabPlane) :
    (guideComplPos p q).snd = (-p.fst + q.fst + p.snd + q.snd) / 2 := by rfl
@[simp] theorem guideComplNeg_fst (p q : TaxicabPlane) :
    (guideComplNeg p q).fst = (p.fst + q.fst + p.snd - q.snd) / 2 := by rfl
@[simp] theorem guideComplNeg_snd (p q : TaxicabPlane) :
    (guideComplNeg p q).snd = (p.fst - q.fst + p.snd + q.snd) / 2 := by rfl

/-- Reversing the arguments swaps the two guide complements: $g^-(p, q) = g^+(q, p)$. -/
theorem guideComplNeg_eq_swap (p q : TaxicabPlane) : guideComplNeg p q = guideComplPos q p := by
  ext <;> simp <;> ring

/-- The positive guide complement $g^+(p, q)$ lies on $gl^+(p)$. -/
theorem guideComplPos_mem_guideLinePos (p q : TaxicabPlane) :
    guideComplPos p q ∈ guideLinePos p := by
  simp only [mem_guideLinePos_iff, guideComplPos_snd, guideComplPos_fst]; ring
/-- The positive guide complement $g^+(p, q)$ lies on $gl^-(q)$. -/
theorem guideComplPos_mem_guideLineNeg (p q : TaxicabPlane) :
    guideComplPos p q ∈ guideLineNeg q := by
  simp only [mem_guideLineNeg_iff, guideComplPos_snd, guideComplPos_fst]; ring
/-- The negative guide complement $g^-(p, q)$ lies on $gl^-(p)$. -/
theorem guideComplNeg_mem_guideLineNeg (p q : TaxicabPlane) :
    guideComplNeg p q ∈ guideLineNeg p := by
  simp only [mem_guideLineNeg_iff, guideComplNeg_snd, guideComplNeg_fst]; ring
/-- The negative guide complement $g^-(p, q)$ lies on $gl^+(q)$. -/
theorem guideComplNeg_mem_guideLinePos (p q : TaxicabPlane) :
    guideComplNeg p q ∈ guideLinePos q := by
  simp only [mem_guideLinePos_iff, guideComplNeg_snd, guideComplNeg_fst]; ring

/-- The intersection $gl^+(p) \cap gl^-(q)$ is the singleton $\{g^+(p, q)\}$. -/
theorem guideLinePos_inter_guideLineNeg (p q : TaxicabPlane) :
    guideLinePos p ∩ guideLineNeg q = {guideComplPos p q} := by
  ext x
  simp only [Set.mem_inter_iff, mem_guideLinePos_iff, mem_guideLineNeg_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ by ext <;> simp <;> linarith,
    fun h ↦ h ▸ ⟨guideComplPos_mem_guideLinePos p q, guideComplPos_mem_guideLineNeg p q⟩⟩
/-- The intersection $gl^-(p) \cap gl^+(q)$ is the singleton $\{g^-(p, q)\}$. -/
theorem guideLineNeg_inter_guideLinePos (p q : TaxicabPlane) :
    guideLineNeg p ∩ guideLinePos q = {guideComplNeg p q} := by
  rw [Set.inter_comm, guideLinePos_inter_guideLineNeg, guideComplNeg_eq_swap]

@[simp] theorem guideLinePos_guideComplPos (p q : TaxicabPlane) :
    guideLinePos (guideComplPos p q) = guideLinePos p :=
  guideLinePos_eq_of_mem (guideComplPos_mem_guideLinePos p q)
@[simp] theorem guideLineNeg_guideComplPos (p q : TaxicabPlane) :
    guideLineNeg (guideComplPos p q) = guideLineNeg q :=
  guideLineNeg_eq_of_mem (guideComplPos_mem_guideLineNeg p q)
@[simp] theorem guideLineNeg_guideComplNeg (p q : TaxicabPlane) :
    guideLineNeg (guideComplNeg p q) = guideLineNeg p :=
  guideLineNeg_eq_of_mem (guideComplNeg_mem_guideLineNeg p q)
@[simp] theorem guideLinePos_guideComplNeg (p q : TaxicabPlane) :
    guideLinePos (guideComplNeg p q) = guideLinePos q :=
  guideLinePos_eq_of_mem (guideComplNeg_mem_guideLinePos p q)

/-- Taking the positive guide complement of $(g^+(p, q), g^-(p, q))$ recovers $p$. -/
@[simp] theorem guideComplPos_guideCompl (p q : TaxicabPlane) :
    guideComplPos (guideComplPos p q) (guideComplNeg p q) = p := by ext <;> simp <;> ring
/-- Taking the negative guide complement of $(g^+(p, q), g^-(p, q))$ recovers $q$. -/
@[simp] theorem guideComplNeg_guideCompl (p q : TaxicabPlane) :
    guideComplNeg (guideComplPos p q) (guideComplNeg p q) = q := by ext <;> simp <;> ring
/-- For opposite foci $(p, -p)$, the positive guide complement is $(-p_2, -p_1)$. -/
theorem guideComplPos_neg (p : TaxicabPlane) : guideComplPos p (-p) = pt (-p.snd) (-p.fst) :=
  taxicabPlane_ext (by simp only [guideComplPos_fst, WithLp.neg_fst, WithLp.neg_snd, pt_fst]; ring)
    (by simp only [guideComplPos_snd, WithLp.neg_fst, WithLp.neg_snd, pt_snd]; ring)
/-- For opposite foci $(p, -p)$, the negative guide complement is $(p_2, p_1)$. -/
theorem guideComplNeg_neg (p : TaxicabPlane) : guideComplNeg p (-p) = pt p.snd p.fst :=
  taxicabPlane_ext (by simp only [guideComplNeg_fst, WithLp.neg_fst, WithLp.neg_snd, pt_fst]; ring)
    (by simp only [guideComplNeg_snd, WithLp.neg_fst, WithLp.neg_snd, pt_snd]; ring)

/-- The taxicab distance between the two guide complements equals the taxicab distance between
$p$ and $q$. -/
@[simp] theorem dist_guideComplPos_guideComplNeg (p q : TaxicabPlane) :
    dist (guideComplPos p q) (guideComplNeg p q) = dist p q := by
  rw [taxicab_dist_eq, taxicab_dist_eq]
  have h1 : (guideComplPos p q).fst - (guideComplNeg p q).fst = -(p.snd - q.snd) := by simp; ring
  have h2 : (guideComplPos p q).snd - (guideComplNeg p q).snd = -(p.fst - q.fst) := by simp; ring
  rw [h1, h2, abs_neg, abs_neg, add_comm]

/-- The midpoint $m(p, q) = \bigl(\frac{p_1 + q_1}{2}, \frac{p_2 + q_2}{2}\bigr)$ of $p$ and $q$
in the taxicab plane. -/
noncomputable def taxicabMidpoint (p q : TaxicabPlane) : TaxicabPlane := midpoint ℝ p q

theorem taxicabMidpoint_def (p q : TaxicabPlane) : taxicabMidpoint p q = midpoint ℝ p q := by rfl
@[simp] theorem taxicabMidpoint_fst (p q : TaxicabPlane) :
    (taxicabMidpoint p q).fst = (p.fst + q.fst) / 2 := by
  simp only [taxicabMidpoint, midpoint_eq_smul_add, WithLp.smul_fst, WithLp.add_fst,
    invOf_eq_inv, smul_eq_mul]; ring
@[simp] theorem taxicabMidpoint_snd (p q : TaxicabPlane) :
    (taxicabMidpoint p q).snd = (p.snd + q.snd) / 2 := by
  simp only [taxicabMidpoint, midpoint_eq_smul_add, WithLp.smul_snd, WithLp.add_snd,
    invOf_eq_inv, smul_eq_mul]; ring
/-- The midpoint is symmetric in its two arguments. -/
theorem taxicabMidpoint_comm (p q : TaxicabPlane) : taxicabMidpoint p q = taxicabMidpoint q p :=
  midpoint_comm p q

/-- The midpoint of $p$ and $q$ is the origin if and only if $q = -p$. -/
theorem taxicabMidpoint_eq_zero_iff {p q : TaxicabPlane} : taxicabMidpoint p q = 0 ↔ q = -p := by
  simp only [taxicabPlane_eq_iff, taxicabMidpoint_fst, taxicabMidpoint_snd,
    WithLp.zero_fst, WithLp.zero_snd, WithLp.neg_fst, WithLp.neg_snd]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-! ### Nine regions, sign functions, and the central rectangle -/

private def boxSet (s₁ s₂ : Set ℝ) : Set TaxicabPlane := {x | x.fst ∈ s₁ ∧ x.snd ∈ s₂}

private lemma interior_boxSet (s₁ s₂ : Set ℝ) :
    interior (boxSet s₁ s₂) = boxSet (interior s₁) (interior s₂) := by
  change interior ((WithLp.homeomorphProd 1 ℝ ℝ) ⁻¹' (s₁ ×ˢ s₂)) =
    (WithLp.homeomorphProd 1 ℝ ℝ) ⁻¹' (interior s₁ ×ˢ interior s₂)
  rw [← (WithLp.homeomorphProd 1 ℝ ℝ).preimage_interior, interior_prod_eq]

/-- The closed upper-right quadrant determined by $p$ and $q$. -/
def quadrantUR (p q : TaxicabPlane) : Set TaxicabPlane :=
  {x | max p.fst q.fst ≤ x.fst ∧ max p.snd q.snd ≤ x.snd}
/-- The closed upper-left quadrant determined by $p$ and $q$. -/
def quadrantUL (p q : TaxicabPlane) : Set TaxicabPlane :=
  {x | x.fst ≤ min p.fst q.fst ∧ max p.snd q.snd ≤ x.snd}
/-- The closed lower-left quadrant determined by $p$ and $q$. -/
def quadrantLL (p q : TaxicabPlane) : Set TaxicabPlane :=
  {x | x.fst ≤ min p.fst q.fst ∧ x.snd ≤ min p.snd q.snd}
/-- The closed lower-right quadrant determined by $p$ and $q$. -/
def quadrantLR (p q : TaxicabPlane) : Set TaxicabPlane :=
  {x | max p.fst q.fst ≤ x.fst ∧ x.snd ≤ min p.snd q.snd}
/-- The family of four closed quadrants determined by $p$ and $q$. -/
def quadrants (p q : TaxicabPlane) : Set (Set TaxicabPlane) :=
  {quadrantUR p q, quadrantUL p q, quadrantLL p q, quadrantLR p q}

theorem quadrantUR_def (p q : TaxicabPlane) :
    quadrantUR p q = {x | max p.fst q.fst ≤ x.fst ∧ max p.snd q.snd ≤ x.snd} := by rfl
theorem quadrantUL_def (p q : TaxicabPlane) :
    quadrantUL p q = {x | x.fst ≤ min p.fst q.fst ∧ max p.snd q.snd ≤ x.snd} := by rfl
theorem quadrantLL_def (p q : TaxicabPlane) :
    quadrantLL p q = {x | x.fst ≤ min p.fst q.fst ∧ x.snd ≤ min p.snd q.snd} := by rfl
theorem quadrantLR_def (p q : TaxicabPlane) :
    quadrantLR p q = {x | max p.fst q.fst ≤ x.fst ∧ x.snd ≤ min p.snd q.snd} := by rfl
theorem quadrants_def (p q : TaxicabPlane) :
    quadrants p q = {quadrantUR p q, quadrantUL p q, quadrantLL p q, quadrantLR p q} := by rfl
@[simp, grind =] theorem mem_quadrantUR_iff {p q x : TaxicabPlane} :
    x ∈ quadrantUR p q ↔ max p.fst q.fst ≤ x.fst ∧ max p.snd q.snd ≤ x.snd := by rfl
@[simp, grind =] theorem mem_quadrantUL_iff {p q x : TaxicabPlane} :
    x ∈ quadrantUL p q ↔ x.fst ≤ min p.fst q.fst ∧ max p.snd q.snd ≤ x.snd := by rfl
@[simp, grind =] theorem mem_quadrantLL_iff {p q x : TaxicabPlane} :
    x ∈ quadrantLL p q ↔ x.fst ≤ min p.fst q.fst ∧ x.snd ≤ min p.snd q.snd := by rfl
@[simp, grind =] theorem mem_quadrantLR_iff {p q x : TaxicabPlane} :
    x ∈ quadrantLR p q ↔ max p.fst q.fst ≤ x.fst ∧ x.snd ≤ min p.snd q.snd := by rfl
@[simp] theorem mem_quadrants_iff {p q : TaxicabPlane} {Q : Set TaxicabPlane} :
    Q ∈ quadrants p q ↔
      Q = quadrantUR p q ∨ Q = quadrantUL p q ∨ Q = quadrantLL p q ∨ Q = quadrantLR p q := by
  simp [quadrants]

/-- The interior of the upper-right quadrant is defined by strict coordinate inequalities. -/
theorem interior_quadrantUR (p q : TaxicabPlane) :
    interior (quadrantUR p q) = {x | max p.fst q.fst < x.fst ∧ max p.snd q.snd < x.snd} := by
  change interior (boxSet (Set.Ici _) (Set.Ici _)) = _
  rw [interior_boxSet, interior_Ici, interior_Ici]; rfl
/-- The interior of the upper-left quadrant is defined by strict coordinate inequalities. -/
theorem interior_quadrantUL (p q : TaxicabPlane) :
    interior (quadrantUL p q) = {x | x.fst < min p.fst q.fst ∧ max p.snd q.snd < x.snd} := by
  change interior (boxSet (Set.Iic _) (Set.Ici _)) = _
  rw [interior_boxSet, interior_Iic, interior_Ici]; rfl
/-- The interior of the lower-left quadrant is defined by strict coordinate inequalities. -/
theorem interior_quadrantLL (p q : TaxicabPlane) :
    interior (quadrantLL p q) = {x | x.fst < min p.fst q.fst ∧ x.snd < min p.snd q.snd} := by
  change interior (boxSet (Set.Iic _) (Set.Iic _)) = _
  rw [interior_boxSet, interior_Iic, interior_Iic]; rfl
/-- The interior of the lower-right quadrant is defined by strict coordinate inequalities. -/
theorem interior_quadrantLR (p q : TaxicabPlane) :
    interior (quadrantLR p q) = {x | max p.fst q.fst < x.fst ∧ x.snd < min p.snd q.snd} := by
  change interior (boxSet (Set.Ici _) (Set.Iic _)) = _
  rw [interior_boxSet, interior_Ici, interior_Iic]; rfl

/-- The closed top half-strip determined by $p$ and $q$. -/
def halfStripTop (p q : TaxicabPlane) : Set TaxicabPlane :=
  {x | x.fst ∈ Set.Icc (min p.fst q.fst) (max p.fst q.fst) ∧ max p.snd q.snd ≤ x.snd}
/-- The closed left half-strip determined by $p$ and $q$. -/
def halfStripLeft (p q : TaxicabPlane) : Set TaxicabPlane :=
  {x | x.fst ≤ min p.fst q.fst ∧ x.snd ∈ Set.Icc (min p.snd q.snd) (max p.snd q.snd)}
/-- The closed right half-strip determined by $p$ and $q$. -/
def halfStripRight (p q : TaxicabPlane) : Set TaxicabPlane :=
  {x | max p.fst q.fst ≤ x.fst ∧ x.snd ∈ Set.Icc (min p.snd q.snd) (max p.snd q.snd)}
/-- The closed bottom half-strip determined by $p$ and $q$. -/
def halfStripBottom (p q : TaxicabPlane) : Set TaxicabPlane :=
  {x | x.fst ∈ Set.Icc (min p.fst q.fst) (max p.fst q.fst) ∧ x.snd ≤ min p.snd q.snd}
/-- The family of four closed half-strips determined by $p$ and $q$. -/
def halfStrips (p q : TaxicabPlane) : Set (Set TaxicabPlane) :=
  {halfStripTop p q, halfStripLeft p q, halfStripRight p q, halfStripBottom p q}

theorem halfStripTop_def (p q : TaxicabPlane) : halfStripTop p q =
    {x | x.fst ∈ Set.Icc (min p.fst q.fst) (max p.fst q.fst) ∧ max p.snd q.snd ≤ x.snd} := by rfl
theorem halfStripLeft_def (p q : TaxicabPlane) : halfStripLeft p q =
    {x | x.fst ≤ min p.fst q.fst ∧ x.snd ∈ Set.Icc (min p.snd q.snd) (max p.snd q.snd)} := by rfl
theorem halfStripRight_def (p q : TaxicabPlane) : halfStripRight p q =
    {x | max p.fst q.fst ≤ x.fst ∧ x.snd ∈ Set.Icc (min p.snd q.snd) (max p.snd q.snd)} := by rfl
theorem halfStripBottom_def (p q : TaxicabPlane) : halfStripBottom p q =
    {x | x.fst ∈ Set.Icc (min p.fst q.fst) (max p.fst q.fst) ∧ x.snd ≤ min p.snd q.snd} := by rfl
theorem halfStrips_def (p q : TaxicabPlane) : halfStrips p q =
    {halfStripTop p q, halfStripLeft p q, halfStripRight p q, halfStripBottom p q} := by rfl
@[simp, grind =] theorem mem_halfStripTop_iff {p q x : TaxicabPlane} : x ∈ halfStripTop p q ↔
    x.fst ∈ Set.Icc (min p.fst q.fst) (max p.fst q.fst) ∧ max p.snd q.snd ≤ x.snd := by rfl
@[simp, grind =] theorem mem_halfStripLeft_iff {p q x : TaxicabPlane} : x ∈ halfStripLeft p q ↔
    x.fst ≤ min p.fst q.fst ∧ x.snd ∈ Set.Icc (min p.snd q.snd) (max p.snd q.snd) := by rfl
@[simp, grind =] theorem mem_halfStripRight_iff {p q x : TaxicabPlane} : x ∈ halfStripRight p q ↔
    max p.fst q.fst ≤ x.fst ∧ x.snd ∈ Set.Icc (min p.snd q.snd) (max p.snd q.snd) := by rfl
@[simp, grind =] theorem mem_halfStripBottom_iff {p q x : TaxicabPlane} : x ∈ halfStripBottom p q ↔
    x.fst ∈ Set.Icc (min p.fst q.fst) (max p.fst q.fst) ∧ x.snd ≤ min p.snd q.snd := by rfl
@[simp] theorem mem_halfStrips_iff {p q : TaxicabPlane} {S : Set TaxicabPlane} :
    S ∈ halfStrips p q ↔ S = halfStripTop p q ∨ S = halfStripLeft p q ∨
      S = halfStripRight p q ∨ S = halfStripBottom p q := by simp [halfStrips]

/-- The interior of the top half-strip is the open horizontal interval above $\max(p_2, q_2)$. -/
theorem interior_halfStripTop (p q : TaxicabPlane) : interior (halfStripTop p q) =
    {x | x.fst ∈ Set.Ioo (min p.fst q.fst) (max p.fst q.fst) ∧ max p.snd q.snd < x.snd} := by
  change interior (boxSet (Set.Icc _ _) (Set.Ici _)) = _
  rw [interior_boxSet, interior_Icc, interior_Ici]; rfl
/-- The interior of the left half-strip is the open vertical interval left of $\min(p_1, q_1)$. -/
theorem interior_halfStripLeft (p q : TaxicabPlane) : interior (halfStripLeft p q) =
    {x | x.fst < min p.fst q.fst ∧ x.snd ∈ Set.Ioo (min p.snd q.snd) (max p.snd q.snd)} := by
  change interior (boxSet (Set.Iic _) (Set.Icc _ _)) = _
  rw [interior_boxSet, interior_Iic, interior_Icc]; rfl
/-- The interior of the right half-strip is the open vertical interval right of $\max(p_1, q_1)$. -/
theorem interior_halfStripRight (p q : TaxicabPlane) : interior (halfStripRight p q) =
    {x | max p.fst q.fst < x.fst ∧ x.snd ∈ Set.Ioo (min p.snd q.snd) (max p.snd q.snd)} := by
  change interior (boxSet (Set.Ici _) (Set.Icc _ _)) = _
  rw [interior_boxSet, interior_Ici, interior_Icc]; rfl
/-- The interior of the bottom half-strip is the open horizontal interval below $\min(p_2, q_2)$. -/
theorem interior_halfStripBottom (p q : TaxicabPlane) : interior (halfStripBottom p q) =
    {x | x.fst ∈ Set.Ioo (min p.fst q.fst) (max p.fst q.fst) ∧ x.snd < min p.snd q.snd} := by
  change interior (boxSet (Set.Icc _ _) (Set.Iic _)) = _
  rw [interior_boxSet, interior_Icc, interior_Iic]; rfl

/-- The closed central coordinate rectangle $R$ determined by $p$ and $q$. -/
def centralRect (p q : TaxicabPlane) : Set TaxicabPlane :=
  {x | x.fst ∈ Set.Icc (min p.fst q.fst) (max p.fst q.fst) ∧
    x.snd ∈ Set.Icc (min p.snd q.snd) (max p.snd q.snd)}

theorem centralRect_def (p q : TaxicabPlane) : centralRect p q =
    {x | x.fst ∈ Set.Icc (min p.fst q.fst) (max p.fst q.fst) ∧
      x.snd ∈ Set.Icc (min p.snd q.snd) (max p.snd q.snd)} := by rfl
@[simp, grind =] theorem mem_centralRect_iff {p q x : TaxicabPlane} :
    x ∈ centralRect p q ↔ x.fst ∈ Set.Icc (min p.fst q.fst) (max p.fst q.fst) ∧
      x.snd ∈ Set.Icc (min p.snd q.snd) (max p.snd q.snd) := by rfl

/-- The interior of the central rectangle is the product of open coordinate intervals. -/
theorem interior_centralRect (p q : TaxicabPlane) : interior (centralRect p q) =
    {x | x.fst ∈ Set.Ioo (min p.fst q.fst) (max p.fst q.fst) ∧
      x.snd ∈ Set.Ioo (min p.snd q.snd) (max p.snd q.snd)} := by
  change interior (boxSet (Set.Icc _ _) (Set.Icc _ _)) = _
  rw [interior_boxSet, interior_Icc, interior_Icc]; rfl

/-- The four quadrants, four half-strips, and central rectangle cover the entire taxicab plane. -/
theorem iUnion_quadrants_union_halfStrips_union_centralRect (p q : TaxicabPlane) :
    (⋃ Q ∈ quadrants p q, Q) ∪ (⋃ S ∈ halfStrips p q, S) ∪ centralRect p q = Set.univ := by
  have hcov : ∀ t a b : ℝ, t ≤ min a b ∨ t ∈ Set.Icc (min a b) (max a b) ∨ max a b ≤ t := by
    intro t a b
    by_cases h1 : t ≤ min a b
    · exact Or.inl h1
    · by_cases h2 : max a b ≤ t
      · exact Or.inr (Or.inr h2)
      · push Not at h1 h2; exact Or.inr (Or.inl ⟨h1.le, h2.le⟩)
  ext x
  simp only [Set.mem_union, Set.mem_iUnion, mem_quadrants_iff, mem_halfStrips_iff,
    Set.mem_univ, iff_true]
  rcases hcov x.fst p.fst q.fst with h1 | h1 | h1 <;>
    rcases hcov x.snd p.snd q.snd with h2 | h2 | h2
  · exact Or.inl (Or.inl ⟨quadrantLL p q, Or.inr (Or.inr (Or.inl rfl)), h1, h2⟩)
  · exact Or.inl (Or.inr ⟨halfStripLeft p q, Or.inr (Or.inl rfl), h1, h2⟩)
  · exact Or.inl (Or.inl ⟨quadrantUL p q, Or.inr (Or.inl rfl), h1, h2⟩)
  · exact Or.inl (Or.inr ⟨halfStripBottom p q, Or.inr (Or.inr (Or.inr rfl)), h1, h2⟩)
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl (Or.inr ⟨halfStripTop p q, Or.inl rfl, h1, h2⟩)
  · exact Or.inl (Or.inl ⟨quadrantLR p q, Or.inr (Or.inr (Or.inr rfl)), h1, h2⟩)
  · exact Or.inl (Or.inr ⟨halfStripRight p q, Or.inr (Or.inr (Or.inl rfl)), h1, h2⟩)
  · exact Or.inl (Or.inl ⟨quadrantUR p q, Or.inl rfl, h1, h2⟩)

private lemma mem_Icc_iff_abs_add_of_le {t a b : ℝ} (hab : a ≤ b) :
    t ∈ Set.Icc a b ↔ |t - a| + |t - b| = b - a := by
  refine ⟨fun ⟨hta, htb⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hta), abs_of_nonpos (sub_nonpos.mpr htb)]; ring
  · refine ⟨?_, ?_⟩ <;> by_contra hlt <;> push Not at hlt
    · linarith [abs_of_neg (sub_neg.mpr hlt), abs_of_neg (sub_neg.mpr (hlt.trans_le hab))]
    · linarith [abs_of_pos (sub_pos.mpr (hab.trans_lt hlt)), abs_of_pos (sub_pos.mpr hlt)]

private lemma mem_Icc_min_max_iff_abs_add {t a b : ℝ} :
    t ∈ Set.Icc (min a b) (max a b) ↔ |t - a| + |t - b| = |a - b| := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    simpa [neg_sub] using mem_Icc_iff_abs_add_of_le hab
  · rw [min_eq_right hab, max_eq_left hab, abs_of_nonneg (sub_nonneg.mpr hab), add_comm]
    exact mem_Icc_iff_abs_add_of_le hab

/-- The central rectangle $R$ equals the locus of points where the taxicab triangle inequality
$d(x, p) + d(x, q) \ge d(p, q)$ holds with equality. -/
theorem centralRect_eq_dist_add (p q : TaxicabPlane) :
    centralRect p q = {x | dist x p + dist x q = dist p q} := by
  ext x
  simp only [mem_centralRect_iff, Set.mem_ofPred_eq, mem_Icc_min_max_iff_abs_add, taxicab_dist_eq]
  have htri1 : |p.fst - q.fst| ≤ |x.fst - p.fst| + |x.fst - q.fst| := by
    simpa only [abs_sub_comm p.fst x.fst] using abs_sub_le p.fst x.fst q.fst
  have htri2 : |p.snd - q.snd| ≤ |x.snd - p.snd| + |x.snd - q.snd| := by
    simpa only [abs_sub_comm p.snd x.snd] using abs_sub_le p.snd x.snd q.snd
  exact ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- The first coordinate sign $\sigma_{p1}(x)$ relative to $p$. -/
noncomputable def coordSign1 (p x : TaxicabPlane) : ℝ :=
  if x.fst = p.fst then 0 else (x.fst - p.fst) / |x.fst - p.fst|
/-- The second coordinate sign $\sigma_{p2}(x)$ relative to $p$. -/
noncomputable def coordSign2 (p x : TaxicabPlane) : ℝ :=
  if x.snd = p.snd then 0 else (x.snd - p.snd) / |x.snd - p.snd|
/-- The coordinate sign pair $\sigma_p(x) = (\sigma_{p1}(x), \sigma_{p2}(x))$. -/
noncomputable def signPair (p x : TaxicabPlane) : ℝ × ℝ := (coordSign1 p x, coordSign2 p x)

theorem coordSign1_def (p x : TaxicabPlane) :
    coordSign1 p x = if x.fst = p.fst then 0 else (x.fst - p.fst) / |x.fst - p.fst| := by rfl
theorem coordSign2_def (p x : TaxicabPlane) :
    coordSign2 p x = if x.snd = p.snd then 0 else (x.snd - p.snd) / |x.snd - p.snd| := by rfl
theorem signPair_def (p x : TaxicabPlane) :
    signPair p x = (coordSign1 p x, coordSign2 p x) := by rfl
@[simp] theorem signPair_fst (p x : TaxicabPlane) : (signPair p x).1 = coordSign1 p x := by rfl
@[simp] theorem signPair_snd (p x : TaxicabPlane) : (signPair p x).2 = coordSign2 p x := by rfl
@[simp] theorem coordSign1_of_eq {p x : TaxicabPlane} (h : x.fst = p.fst) :
    coordSign1 p x = 0 := by simp [coordSign1, h]
/-- The first coordinate sign of $p$ relative to itself is zero. -/
theorem coordSign1_self (p : TaxicabPlane) : coordSign1 p p = 0 := by simp [coordSign1]
@[simp] theorem coordSign1_of_lt {p x : TaxicabPlane} (h : x.fst < p.fst) :
    coordSign1 p x = -1 := by
  have hne : x.fst ≠ p.fst := h.ne
  simp only [coordSign1, hne, ↓reduceIte, abs_of_neg (sub_neg.mpr h)]
  field_simp [sub_ne_zero.mpr hne]
@[simp] theorem coordSign1_of_gt {p x : TaxicabPlane} (h : p.fst < x.fst) : coordSign1 p x = 1 := by
  have hne : x.fst ≠ p.fst := h.ne'
  simp only [coordSign1, hne, ↓reduceIte, abs_of_pos (sub_pos.mpr h),
    div_self (sub_ne_zero.mpr hne)]
@[simp] theorem coordSign2_of_eq {p x : TaxicabPlane} (h : x.snd = p.snd) :
    coordSign2 p x = 0 := by simp [coordSign2, h]
/-- The second coordinate sign of $p$ relative to itself is zero. -/
theorem coordSign2_self (p : TaxicabPlane) : coordSign2 p p = 0 := by simp [coordSign2]
@[simp] theorem coordSign2_of_lt {p x : TaxicabPlane} (h : x.snd < p.snd) :
    coordSign2 p x = -1 := by
  have hne : x.snd ≠ p.snd := h.ne
  simp only [coordSign2, hne, ↓reduceIte, abs_of_neg (sub_neg.mpr h)]
  field_simp [sub_ne_zero.mpr hne]
@[simp] theorem coordSign2_of_gt {p x : TaxicabPlane} (h : p.snd < x.snd) : coordSign2 p x = 1 := by
  have hne : x.snd ≠ p.snd := h.ne'
  simp only [coordSign2, hne, ↓reduceIte, abs_of_pos (sub_pos.mpr h),
    div_self (sub_ne_zero.mpr hne)]

theorem coordSign1_sq_of_ne {p x : TaxicabPlane} (h : x.fst ≠ p.fst) : coordSign1 p x ^ 2 = 1 := by
  rcases lt_or_gt_of_ne h with hlt | hgt <;> simp [*]
theorem coordSign2_sq_of_ne {p x : TaxicabPlane} (h : x.snd ≠ p.snd) : coordSign2 p x ^ 2 = 1 := by
  rcases lt_or_gt_of_ne h with hlt | hgt <;> simp [*]

/-- Multiplying $x_1 - p_1$ by $\sigma_{p1}(x)$ recovers $|x_1 - p_1|$. -/
theorem coordSign1_mul_sub (p x : TaxicabPlane) :
    coordSign1 p x * (x.fst - p.fst) = |x.fst - p.fst| := by
  rcases lt_trichotomy x.fst p.fst with hlt | heq | hgt
  · rw [coordSign1_of_lt hlt, abs_of_neg (sub_neg.mpr hlt)]; ring
  · simp [heq]
  · rw [coordSign1_of_gt hgt, abs_of_pos (sub_pos.mpr hgt), one_mul]

/-- Multiplying $x_2 - p_2$ by $\sigma_{p2}(x)$ recovers $|x_2 - p_2|$. -/
theorem coordSign2_mul_sub (p x : TaxicabPlane) :
    coordSign2 p x * (x.snd - p.snd) = |x.snd - p.snd| := by
  rcases lt_trichotomy x.snd p.snd with hlt | heq | hgt
  · rw [coordSign2_of_lt hlt, abs_of_neg (sub_neg.mpr hlt)]; ring
  · simp [heq]
  · rw [coordSign2_of_gt hgt, abs_of_pos (sub_pos.mpr hgt), one_mul]

/-! ### Relative proximity and covering by guide-line half-planes -/

/-- The equidistant locus $E(p, q) = \{x \in \mathbb{R}^2 : d(x, p) = d(x, q)\}$. -/
def equidistantSet (p q : TaxicabPlane) : Set TaxicabPlane := {x | dist x p = dist x q}
theorem equidistantSet_def (p q : TaxicabPlane) :
    equidistantSet p q = {x | dist x p = dist x q} := by rfl
@[simp, grind =] theorem mem_equidistantSet_iff {p q x : TaxicabPlane} :
    x ∈ equidistantSet p q ↔ dist x p = dist x q := by rfl
/-- The equidistant locus is symmetric in its two foci. -/
theorem equidistantSet_comm (p q : TaxicabPlane) : equidistantSet p q = equidistantSet q p := by
  ext x; simp [eq_comm]

/-- The relative proximity set $H(p, q) = \{x \in \mathbb{R}^2 : d(x, p) \le d(x, q)\}$. -/
def closerHalfPlane (p q : TaxicabPlane) : Set TaxicabPlane := {x | dist x p ≤ dist x q}
theorem closerHalfPlane_def (p q : TaxicabPlane) :
    closerHalfPlane p q = {x | dist x p ≤ dist x q} := by rfl
@[simp, grind =] theorem mem_closerHalfPlane_iff {p q x : TaxicabPlane} :
    x ∈ closerHalfPlane p q ↔ dist x p ≤ dist x q := by rfl

/-- If $b$ and $c$ lie on the two opposite guide lines through $a$, then the relative proximity
sets $H(a, b)$ and $H(a, c)$ cover the entire taxicab plane. -/
theorem closerHalfPlane_union_eq_univ_of_guideLines {a b c : TaxicabPlane}
    (h : (b ∈ guideLinePos a ∧ c ∈ guideLineNeg a) ∨
      (b ∈ guideLineNeg a ∧ c ∈ guideLinePos a)) :
    closerHalfPlane a b ∪ closerHalfPlane a c = Set.univ := by
  suffices hmain : ∀ {b' c' : TaxicabPlane}, b' ∈ guideLinePos a → c' ∈ guideLineNeg a →
      closerHalfPlane a b' ∪ closerHalfPlane a c' = Set.univ by
    rcases h with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · exact hmain hb hc
    · rw [Set.union_comm]; exact hmain hc hb
  intro b' c' hb hc
  rw [mem_guideLinePos_iff] at hb; rw [mem_guideLineNeg_iff] at hc
  ext x
  simp only [Set.mem_union, mem_closerHalfPlane_iff, Set.mem_univ, iff_true, taxicab_dist_eq]
  set u : ℝ := x.fst - a.fst; set v : ℝ := x.snd - a.snd
  set t : ℝ := b'.fst - a.fst; set s : ℝ := c'.fst - a.fst
  have hxb2 : x.snd - b'.snd = v - t := by
    linarith [hb, show v = x.snd - a.snd from rfl, show t = b'.fst - a.fst from rfl]
  have hxc2 : x.snd - c'.snd = v + s := by
    linarith [hc, show v = x.snd - a.snd from rfl, show s = c'.fst - a.fst from rfl]
  rw [show x.fst - b'.fst = u - t by simp [u, t], hxb2,
    show x.fst - c'.fst = u - s by simp [u, s], hxc2]
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · right; rw [abs_of_nonneg hu, abs_of_nonneg hv]
    linarith [le_abs_self (u - s), le_abs_self (v + s)]
  · left; rw [abs_of_nonneg hu, abs_of_nonpos hv]
    linarith [le_abs_self (u - t), neg_le_abs (v - t)]
  · left; rw [abs_of_nonpos hu, abs_of_nonneg hv]
    linarith [neg_le_abs (u - t), le_abs_self (v - t)]
  · right; rw [abs_of_nonpos hu, abs_of_nonpos hv]
    linarith [neg_le_abs (u - s), neg_le_abs (v + s)]

/-- If $b \in L_1$ and $c \in L_2$ lie on distinct guide lines $L_1 \ne L_2$ through $a$, then
$H(a, b) \cup H(a, c) = \mathbb{R}^2$. -/
theorem closerHalfPlane_union_eq_univ {a b c : TaxicabPlane} {L₁ L₂ : Set TaxicabPlane}
    (hL₁ : L₁ = guideLinePos a ∨ L₁ = guideLineNeg a)
    (hL₂ : L₂ = guideLinePos a ∨ L₂ = guideLineNeg a)
    (hne : L₁ ≠ L₂) (hb : b ∈ L₁) (hc : c ∈ L₂) :
    closerHalfPlane a b ∪ closerHalfPlane a c = Set.univ := by
  rcases hL₁ with rfl | rfl <;> rcases hL₂ with rfl | rfl
  · exact (hne rfl).elim
  · exact closerHalfPlane_union_eq_univ_of_guideLines (Or.inl ⟨hb, hc⟩)
  · exact closerHalfPlane_union_eq_univ_of_guideLines (Or.inr ⟨hb, hc⟩)
  · exact (hne rfl).elim

/-! ### Taxicab isometry group, standard position, and invariance -/

private noncomputable def rot90 : TaxicabPlane ≃ₗᵢ[ℝ] TaxicabPlane where
  toFun x := pt (-x.snd) x.fst; invFun x := pt x.snd (-x.fst)
  map_add' _ _ := taxicabPlane_ext (by simp; ring) (by simp)
  map_smul' _ _ := taxicabPlane_ext (by simp) (by simp)
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  norm_map' _ := by simp [taxicab_norm_eq, add_comm]

private noncomputable def reflX : TaxicabPlane ≃ₗᵢ[ℝ] TaxicabPlane where
  toFun x := pt x.fst (-x.snd); invFun x := pt x.fst (-x.snd)
  map_add' _ _ := taxicabPlane_ext (by simp) (by simp; ring)
  map_smul' _ _ := taxicabPlane_ext (by simp) (by simp)
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  norm_map' _ := by simp [taxicab_norm_eq]

@[simp] private lemma rot90_fst (x : TaxicabPlane) : (rot90 x).fst = -x.snd := rfl
@[simp] private lemma rot90_snd (x : TaxicabPlane) : (rot90 x).snd = x.fst := rfl
@[simp] private lemma rot90_symm_fst (x : TaxicabPlane) : (rot90.symm x).fst = x.snd := rfl
@[simp] private lemma rot90_symm_snd (x : TaxicabPlane) : (rot90.symm x).snd = -x.fst := rfl
@[simp] private lemma reflX_fst (x : TaxicabPlane) : (reflX x).fst = x.fst := rfl
@[simp] private lemma reflX_snd (x : TaxicabPlane) : (reflX x).snd = -x.snd := rfl
@[simp] private lemma reflX_symm : reflX.symm = reflX := rfl
private lemma mem_image_linIso (e : TaxicabPlane ≃ₗᵢ[ℝ] TaxicabPlane)
    (s : Set TaxicabPlane) (y : TaxicabPlane) : y ∈ e.toIsometryEquiv '' s ↔ e.symm y ∈ s := by
  rw [← IsometryEquiv.preimage_symm]; rfl
private lemma rot90_pow_four : rot90 ^ 4 = 1 :=
  LinearIsometryEquiv.ext fun x ↦ by ext <;> simp [pow_succ, LinearIsometryEquiv.mul_def]
private lemma rot90_pow_mod_four (n : ℕ) : rot90 ^ (n % 4) = rot90 ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 4]
  rw [pow_add, pow_mul, rot90_pow_four, one_pow, mul_one]
private lemma reflX_mul_reflX : reflX * reflX = 1 := LinearIsometryEquiv.ext fun x ↦ by ext <;> simp
private lemma rot90_pow_val_mul_reflX (i : ZMod 4) :
    rot90 ^ i.val * reflX = reflX * rot90 ^ (-i).val := by
  fin_cases i
  · change rot90 ^ 0 * reflX = reflX * rot90 ^ 0
    exact LinearIsometryEquiv.ext fun x ↦ by ext <;> simp
  · change rot90 ^ 1 * reflX = reflX * rot90 ^ 3
    exact LinearIsometryEquiv.ext fun x ↦ by ext <;> simp [pow_succ, LinearIsometryEquiv.mul_def]
  · change rot90 ^ 2 * reflX = reflX * rot90 ^ 2
    exact LinearIsometryEquiv.ext fun x ↦ by ext <;> simp [pow_succ, LinearIsometryEquiv.mul_def]
  · change rot90 ^ 3 * reflX = reflX * rot90 ^ 1
    exact LinearIsometryEquiv.ext fun x ↦ by ext <;> simp [pow_succ, LinearIsometryEquiv.mul_def]

/-- The faithful representation of the dihedral group $D_4$ (`DihedralGroup 4`) by linear
taxicab isometries, sending `.r 1` to counterclockwise rotation by $\pi/2$ and `.sr 0` to
reflection across the horizontal axis. -/
noncomputable def dihedralLinearIsometryEquiv :
    DihedralGroup 4 →* (TaxicabPlane ≃ₗᵢ[ℝ] TaxicabPlane) where
  toFun | .r i => rot90 ^ i.val | .sr i => reflX * rot90 ^ i.val
  map_one' := by change rot90 ^ (0 : ZMod 4).val = 1; simp
  map_mul' g₁ g₂ := by
    rcases g₁ with i | i <;> rcases g₂ with j | j
    · simp only [DihedralGroup.r_mul_r, ZMod.val_add, rot90_pow_mod_four, pow_add]
    · simp only [DihedralGroup.r_mul_sr]
      rw [sub_eq_neg_add, ZMod.val_add, rot90_pow_mod_four, pow_add, ← mul_assoc,
        ← rot90_pow_val_mul_reflX, mul_assoc]
    · simp only [DihedralGroup.sr_mul_r, ZMod.val_add, rot90_pow_mod_four, pow_add, mul_assoc]
    · simp only [DihedralGroup.sr_mul_sr, sub_eq_neg_add, ZMod.val_add, rot90_pow_mod_four,
        pow_add]
      calc
        rot90 ^ (-i).val * rot90 ^ j.val =
            (reflX * reflX) * (rot90 ^ (-i).val * rot90 ^ j.val) := by rw [reflX_mul_reflX, one_mul]
        _ = reflX * (reflX * rot90 ^ (-i).val) * rot90 ^ j.val := by simp only [mul_assoc]
        _ = reflX * (rot90 ^ i.val * reflX) * rot90 ^ j.val := by rw [← rot90_pow_val_mul_reflX]
        _ = (reflX * rot90 ^ i.val) * (reflX * rot90 ^ j.val) := by simp only [mul_assoc]

private lemma dihedral_r1_apply (x : TaxicabPlane) :
    dihedralLinearIsometryEquiv (.r 1) x = pt (-x.snd) x.fst := by
  change (rot90 ^ 1) x = _; ext <;> simp
private lemma dihedral_r2_apply (x : TaxicabPlane) :
    dihedralLinearIsometryEquiv (.r 2) x = pt (-x.fst) (-x.snd) := by
  change (rot90 ^ 2) x = _; ext <;> simp [pow_succ]
private lemma dihedral_r3_apply (x : TaxicabPlane) :
    dihedralLinearIsometryEquiv (.r 3) x = pt x.snd (-x.fst) := by
  change (rot90 ^ 3) x = _; ext <;> simp [pow_succ]
private lemma dihedral_sr0_apply (x : TaxicabPlane) :
    dihedralLinearIsometryEquiv (.sr 0) x = pt x.fst (-x.snd) := by
  change (reflX * rot90 ^ 0) x = _; ext <;> simp
private lemma dihedral_sr1_apply (x : TaxicabPlane) :
    dihedralLinearIsometryEquiv (.sr 1) x = pt (-x.snd) (-x.fst) := by
  change (reflX * rot90 ^ 1) x = _; ext <;> simp
private lemma dihedral_sr2_apply (x : TaxicabPlane) :
    dihedralLinearIsometryEquiv (.sr 2) x = pt (-x.fst) x.snd := by
  change (reflX * rot90 ^ 2) x = _; ext <;> simp [pow_succ]
private lemma dihedral_sr3_apply (x : TaxicabPlane) :
    dihedralLinearIsometryEquiv (.sr 3) x = pt x.snd x.fst := by
  change (reflX * rot90 ^ 3) x = _; ext <;> simp [pow_succ]

/-- The representation of `DihedralGroup 4` on `TaxicabPlane` is injective. -/
theorem dihedralLinearIsometryEquiv_injective : Function.Injective dihedralLinearIsometryEquiv := by
  rw [injective_iff_map_eq_one]; rintro (i | i) hg <;> fin_cases i
  · rfl
  · have h := congr_arg (fun e ↦ (e (pt 1 0)).fst) hg
    change (dihedralLinearIsometryEquiv (.r 1) (pt 1 0)).fst = 1 at h; simp [dihedral_r1_apply] at h
  · have h := congr_arg (fun e ↦ (e (pt 1 0)).fst) hg
    change (dihedralLinearIsometryEquiv (.r 2) (pt 1 0)).fst = 1 at h
    simp [dihedral_r2_apply] at h; norm_num at h
  · have h := congr_arg (fun e ↦ (e (pt 1 0)).fst) hg
    change (dihedralLinearIsometryEquiv (.r 3) (pt 1 0)).fst = 1 at h; simp [dihedral_r3_apply] at h
  · have h := congr_arg (fun e ↦ (e (pt 0 1)).snd) hg
    change (dihedralLinearIsometryEquiv (.sr 0) (pt 0 1)).snd = 1 at h
    simp [dihedral_sr0_apply] at h; norm_num at h
  · have h := congr_arg (fun e ↦ (e (pt 1 0)).snd) hg
    change (dihedralLinearIsometryEquiv (.sr 1) (pt 1 0)).snd = 0 at h
    simp [dihedral_sr1_apply] at h
  · have h := congr_arg (fun e ↦ (e (pt 1 0)).fst) hg
    change (dihedralLinearIsometryEquiv (.sr 2) (pt 1 0)).fst = 1 at h
    simp [dihedral_sr2_apply] at h; norm_num at h
  · have h := congr_arg (fun e ↦ (e (pt 1 0)).fst) hg
    change (dihedralLinearIsometryEquiv (.sr 3) (pt 1 0)).fst = 1 at h
    simp [dihedral_sr3_apply] at h

private lemma linearIsometryEquiv_ext_basis {L₁ L₂ : TaxicabPlane ≃ₗᵢ[ℝ] TaxicabPlane}
    (h1 : L₁ (pt 1 0) = L₂ (pt 1 0)) (h2 : L₁ (pt 0 1) = L₂ (pt 0 1)) : L₁ = L₂ :=
  LinearIsometryEquiv.ext fun x ↦ by
    have hx : x = x.fst • pt 1 0 + x.snd • pt 0 1 := by ext <;> simp
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [map_add, map_smul, h1, h2]

/-- Every linear taxicab isometry of $(\mathbb{R}^2, d)$ comes from an element of
`DihedralGroup 4`. -/
theorem dihedralLinearIsometryEquiv_surjective :
    Function.Surjective dihedralLinearIsometryEquiv := by
  intro L
  set u := L (pt 1 0); set v := L (pt 0 1)
  set a := u.fst; set b := u.snd; set c := v.fst; set d := v.snd
  have hu_eq : L (pt 1 0) = pt a b := (pt_fst_snd u).symm
  have hv_eq : L (pt 0 1) = pt c d := (pt_fst_snd v).symm
  have hu : |a| + |b| = 1 := by
    have h := L.norm_map (pt 1 0); rw [show L (pt 1 0) = u from rfl, taxicab_norm_eq,
      taxicab_norm_eq] at h; norm_num [a, b] at h; exact h
  have hv : |c| + |d| = 1 := by
    have h := L.norm_map (pt 0 1); rw [show L (pt 0 1) = v from rfl, taxicab_norm_eq,
      taxicab_norm_eq] at h; norm_num [c, d] at h; exact h
  have huv_add : |a + c| + |b + d| = 2 := by
    have h := L.norm_map (pt 1 0 + pt 0 1); rw [map_add L (pt 1 0) (pt 0 1), taxicab_norm_eq,
      taxicab_norm_eq] at h; norm_num [u, v, a, b, c, d] at h; exact h
  have huv_sub : |a - c| + |b - d| = 2 := by
    have h := L.norm_map (pt 1 0 - pt 0 1); rw [map_sub L (pt 1 0) (pt 0 1), taxicab_norm_eq,
      taxicab_norm_eq] at h; norm_num [u, v, a, b, c, d] at h; exact h
  have hac_eq : |a + c| = |a - c| :=
    by linarith [abs_add_le a c, abs_add_le b d, abs_sub a c, abs_sub b d]
  have hbd_eq : |b + d| = |b - d| :=
    by linarith [abs_add_le a c, abs_add_le b d, abs_sub a c, abs_sub b d]
  have hac_zero : a = 0 ∨ c = 0 := mul_eq_zero.mp <| by
    have hsq : (a + c) ^ 2 = (a - c) ^ 2 := by rw [← sq_abs (a + c), ← sq_abs (a - c), hac_eq]
    linarith
  have hbd_zero : b = 0 ∨ d = 0 := mul_eq_zero.mp <| by
    have hsq : (b + d) ^ 2 = (b - d) ^ 2 := by rw [← sq_abs (b + d), ← sq_abs (b - d), hbd_eq]
    linarith
  rcases hac_zero with ha0 | hc0 <;> rcases hbd_zero with hb0 | hd0
  · simp [ha0, hb0] at hu
  · have hb1 : b = 1 ∨ b = -1 := by rw [← abs_eq (by norm_num : (0 : ℝ) ≤ 1)]; simpa [ha0] using hu
    have hc1 : c = 1 ∨ c = -1 := by rw [← abs_eq (by norm_num : (0 : ℝ) ≤ 1)]; simpa [hd0] using hv
    rcases hb1 with hb | hb <;> rcases hc1 with hc | hc
    · exact ⟨.sr 3, linearIsometryEquiv_ext_basis (by simp [dihedral_sr3_apply, hu_eq, ha0, hb])
        (by simp [dihedral_sr3_apply, hv_eq, hc, hd0])⟩
    · exact ⟨.r 1, linearIsometryEquiv_ext_basis (by simp [dihedral_r1_apply, hu_eq, ha0, hb])
        (by simp [dihedral_r1_apply, hv_eq, hc, hd0])⟩
    · exact ⟨.r 3, linearIsometryEquiv_ext_basis (by simp [dihedral_r3_apply, hu_eq, ha0, hb])
        (by simp [dihedral_r3_apply, hv_eq, hc, hd0])⟩
    · exact ⟨.sr 1, linearIsometryEquiv_ext_basis (by simp [dihedral_sr1_apply, hu_eq, ha0, hb])
        (by simp [dihedral_sr1_apply, hv_eq, hc, hd0])⟩
  · have ha1 : a = 1 ∨ a = -1 := by rw [← abs_eq (by norm_num : (0 : ℝ) ≤ 1)]; simpa [hb0] using hu
    have hd1 : d = 1 ∨ d = -1 := by rw [← abs_eq (by norm_num : (0 : ℝ) ≤ 1)]; simpa [hc0] using hv
    rcases ha1 with ha | ha <;> rcases hd1 with hd | hd
    · exact ⟨.r 0, linearIsometryEquiv_ext_basis (by simp [hu_eq, ha, hb0])
        (by simp [hv_eq, hc0, hd])⟩
    · exact ⟨.sr 0, linearIsometryEquiv_ext_basis (by simp [dihedral_sr0_apply, hu_eq, ha, hb0])
        (by simp [dihedral_sr0_apply, hv_eq, hc0, hd])⟩
    · exact ⟨.sr 2, linearIsometryEquiv_ext_basis (by simp [dihedral_sr2_apply, hu_eq, ha, hb0])
        (by simp [dihedral_sr2_apply, hv_eq, hc0, hd])⟩
    · exact ⟨.r 2, linearIsometryEquiv_ext_basis (by simp [dihedral_r2_apply, hu_eq, ha, hb0])
        (by simp [dihedral_r2_apply, hv_eq, hc0, hd])⟩
  · simp [hc0, hd0] at hv

/-- `dihedralLinearIsometryEquiv` is a bijection between `DihedralGroup 4` and the linear taxicab
isometry group. -/
theorem dihedralLinearIsometryEquiv_bijective : Function.Bijective dihedralLinearIsometryEquiv :=
  ⟨dihedralLinearIsometryEquiv_injective, dihedralLinearIsometryEquiv_surjective⟩

/-- Every linear taxicab isometry of $(\mathbb{R}^2, d)$ equals `dihedralLinearIsometryEquiv g` for
a unique $g \in D_4$. -/
theorem existsUnique_dihedralLinearIsometryEquiv (L : TaxicabPlane ≃ₗᵢ[ℝ] TaxicabPlane) :
    ∃! g : DihedralGroup 4, dihedralLinearIsometryEquiv g = L :=
  dihedralLinearIsometryEquiv_bijective.existsUnique L

/-- Group isomorphism $D_4 \cong \mathrm{Isom}_{\mathrm{lin}}(\mathbb{R}^2, d)$. -/
noncomputable def dihedralLinearIsometryMulEquiv :
    DihedralGroup 4 ≃* (TaxicabPlane ≃ₗᵢ[ℝ] TaxicabPlane) :=
  MulEquiv.ofBijective dihedralLinearIsometryEquiv dihedralLinearIsometryEquiv_bijective

/-- Action of `DihedralGroup 4` by group automorphisms on `Multiplicative TaxicabPlane`, induced
by linear taxicab isometries. -/
noncomputable def dihedralMulAut : DihedralGroup 4 →* MulAut (Multiplicative TaxicabPlane) where
  toFun g := AddEquiv.toMultiplicative (dihedralLinearIsometryEquiv g).toLinearEquiv.toAddEquiv
  map_one' := MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective (by simp)
  map_mul' _ _ := MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective (by simp)

@[simp] theorem toAdd_dihedralMulAut_apply (g : DihedralGroup 4) (v : Multiplicative TaxicabPlane) :
    Multiplicative.toAdd (dihedralMulAut g v) =
      dihedralLinearIsometryEquiv g (Multiplicative.toAdd v) := by rfl

private noncomputable def translationMonoidHom :
    Multiplicative TaxicabPlane →* (TaxicabPlane ≃ᵢ TaxicabPlane) where
  toFun v := IsometryEquiv.addRight (Multiplicative.toAdd v)
  map_one' := IsometryEquiv.ext fun x ↦ by simp
  map_mul' v₁ _ := IsometryEquiv.ext fun x ↦ by
    simp [IsometryEquiv.mul_apply, add_assoc, add_comm (Multiplicative.toAdd v₁)]

private noncomputable def dihedralIsometryMonoidHom :
    DihedralGroup 4 →* (TaxicabPlane ≃ᵢ TaxicabPlane) where
  toFun g := (dihedralLinearIsometryEquiv g).toIsometryEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

private noncomputable def taxicabIsometryHom :
    (Multiplicative TaxicabPlane ⋊[dihedralMulAut] DihedralGroup 4) →*
      (TaxicabPlane ≃ᵢ TaxicabPlane) :=
  SemidirectProduct.lift translationMonoidHom dihedralIsometryMonoidHom fun g ↦
    MonoidHom.ext fun v ↦ IsometryEquiv.ext fun p ↦ by
      have hinv : (dihedralLinearIsometryEquiv g)
          ((dihedralLinearIsometryEquiv g).toIsometryEquiv⁻¹ p) = p :=
        (dihedralLinearIsometryEquiv g).apply_symm_apply p
      simp [translationMonoidHom, dihedralIsometryMonoidHom, MulAut.conj_apply,
        IsometryEquiv.mul_apply, hinv]

/-- Group isomorphism $\mathbb{R}^2 \rtimes D_4 \cong \mathrm{Isom}(\mathbb{R}^2, d)$ identifying
the semidirect product of translations and $D_4$ symmetries with the full taxicab isometry group. -/
noncomputable def taxicabIsometryGroupEquiv :
    (Multiplicative TaxicabPlane ⋊[dihedralMulAut] DihedralGroup 4) ≃*
      (TaxicabPlane ≃ᵢ TaxicabPlane) := by
  refine MulEquiv.ofBijective taxicabIsometryHom ⟨fun x y hxy ↦ ?_, fun φ ↦ ?_⟩
  · have happ : ∀ p, dihedralLinearIsometryEquiv x.right p + Multiplicative.toAdd x.left =
        dihedralLinearIsometryEquiv y.right p + Multiplicative.toAdd y.left := fun p ↦ by
      simpa [taxicabIsometryHom, SemidirectProduct.lift, translationMonoidHom,
        dihedralIsometryMonoidHom, IsometryEquiv.mul_apply] using
        congr_arg (fun φ : TaxicabPlane ≃ᵢ TaxicabPlane ↦ φ p) hxy
    have h0 := happ 0; simp only [map_zero, zero_add] at h0
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective h0)
      (dihedralLinearIsometryEquiv_injective <|
        LinearIsometryEquiv.ext fun p ↦ add_right_cancel (h0 ▸ happ p))
  · obtain ⟨g, hg⟩ := dihedralLinearIsometryEquiv_surjective φ.toRealLinearIsometryEquiv
    refine ⟨⟨Multiplicative.ofAdd (φ 0), g⟩, IsometryEquiv.ext fun p ↦ ?_⟩
    simp [taxicabIsometryHom, SemidirectProduct.lift, translationMonoidHom,
      dihedralIsometryMonoidHom, IsometryEquiv.mul_apply, hg]

@[simp] theorem taxicabIsometryGroupEquiv_apply
    (x : Multiplicative TaxicabPlane ⋊[dihedralMulAut] DihedralGroup 4) (p : TaxicabPlane) :
    taxicabIsometryGroupEquiv x p =
      dihedralLinearIsometryEquiv x.right p + Multiplicative.toAdd x.left := by
  simp [taxicabIsometryGroupEquiv, taxicabIsometryHom, SemidirectProduct.lift,
    translationMonoidHom, dihedralIsometryMonoidHom, IsometryEquiv.mul_apply]

private lemma isometryEquiv_induction {P : (TaxicabPlane ≃ᵢ TaxicabPlane) → Prop}
    (hone : P 1) (hmul : ∀ φ₁ φ₂, P φ₁ → P φ₂ → P (φ₁ * φ₂))
    (hadd : ∀ v : TaxicabPlane, P (IsometryEquiv.addRight v))
    (hrot : P rot90.toIsometryEquiv) (hrefl : P reflX.toIsometryEquiv)
    (φ : TaxicabPlane ≃ᵢ TaxicabPlane) : P φ := by
  have hlin_hom : ∀ e₁ e₂ : TaxicabPlane ≃ₗᵢ[ℝ] TaxicabPlane,
      (e₁ * e₂).toIsometryEquiv = e₁.toIsometryEquiv * e₂.toIsometryEquiv := fun _ _ ↦ rfl
  have hrot_pow : ∀ n : ℕ, P ((rot90 ^ n).toIsometryEquiv) := fun n ↦ by
    induction n with
    | zero => exact hone
    | succ n ih => rw [pow_succ, hlin_hom]; exact hmul _ _ ih hrot
  have hdihedral : ∀ g : DihedralGroup 4, P (dihedralLinearIsometryEquiv g).toIsometryEquiv := by
    rintro (i | i)
    · exact hrot_pow i.val
    · change P (reflX * rot90 ^ i.val).toIsometryEquiv
      rw [hlin_hom]; exact hmul _ _ hrefl (hrot_pow i.val)
  obtain ⟨g, hg⟩ := dihedralLinearIsometryEquiv_surjective φ.toRealLinearIsometryEquiv
  have hdecomp :
      φ = IsometryEquiv.addRight (φ 0) * (dihedralLinearIsometryEquiv g).toIsometryEquiv :=
    IsometryEquiv.ext fun p ↦ by simp [IsometryEquiv.mul_apply, hg]
  rw [hdecomp]; exact hmul _ _ (hadd (φ 0)) (hdihedral g)

private lemma preserve_or_swap_induction (A B : TaxicabPlane → Set TaxicabPlane)
    (hadd : ∀ v p, IsometryEquiv.addRight v '' A p = A (p + v) ∧
      IsometryEquiv.addRight v '' B p = B (p + v))
    (hrot : (∀ p, rot90.toIsometryEquiv '' A p = A (rot90 p) ∧
        rot90.toIsometryEquiv '' B p = B (rot90 p)) ∨
      (∀ p, rot90.toIsometryEquiv '' A p = B (rot90 p) ∧
        rot90.toIsometryEquiv '' B p = A (rot90 p)))
    (hrefl : (∀ p, reflX.toIsometryEquiv '' A p = A (reflX p) ∧
        reflX.toIsometryEquiv '' B p = B (reflX p)) ∨
      (∀ p, reflX.toIsometryEquiv '' A p = B (reflX p) ∧
        reflX.toIsometryEquiv '' B p = A (reflX p)))
    (φ : TaxicabPlane ≃ᵢ TaxicabPlane) :
    (∀ p, φ '' A p = A (φ p) ∧ φ '' B p = B (φ p)) ∨
      (∀ p, φ '' A p = B (φ p) ∧ φ '' B p = A (φ p)) := by
  refine isometryEquiv_induction (P := fun ψ ↦
    (∀ p, ψ '' A p = A (ψ p) ∧ ψ '' B p = B (ψ p)) ∨
      (∀ p, ψ '' A p = B (ψ p) ∧ ψ '' B p = A (ψ p))) (Or.inl fun p ↦ by simp)
    ?_ (fun v ↦ Or.inl (hadd v)) hrot hrefl φ
  intro φ₁ φ₂ h₁ h₂
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Or.inl fun p ↦ by
      simp only [IsometryEquiv.coe_mul, Set.image_comp, (h₂ p).1, (h₂ p).2,
        IsometryEquiv.mul_apply]; exact h₁ (φ₂ p)
  · exact Or.inr fun p ↦ by
      simp only [IsometryEquiv.coe_mul, Set.image_comp, (h₂ p).1, (h₂ p).2,
        IsometryEquiv.mul_apply]; exact ⟨(h₁ (φ₂ p)).2, (h₁ (φ₂ p)).1⟩
  · exact Or.inr fun p ↦ by
      simp only [IsometryEquiv.coe_mul, Set.image_comp, (h₂ p).1, (h₂ p).2,
        IsometryEquiv.mul_apply]; exact h₁ (φ₂ p)
  · exact Or.inl fun p ↦ by
      simp only [IsometryEquiv.coe_mul, Set.image_comp, (h₂ p).1, (h₂ p).2,
        IsometryEquiv.mul_apply]; exact ⟨(h₁ (φ₂ p)).2, (h₁ (φ₂ p)).1⟩

/-- Every taxicab isometry either preserves both coordinate-line directions everywhere or swaps the
vertical and horizontal coordinate-line directions everywhere. -/
theorem image_isometryEquiv_coordLines (φ : TaxicabPlane ≃ᵢ TaxicabPlane) :
    (∀ p, φ '' coordLine1 p = coordLine1 (φ p) ∧ φ '' coordLine2 p = coordLine2 (φ p)) ∨
      (∀ p, φ '' coordLine1 p = coordLine2 (φ p) ∧
        φ '' coordLine2 p = coordLine1 (φ p)) := by
  refine preserve_or_swap_induction coordLine1 coordLine2 ?_ ?_ ?_ φ
  · intro v p; constructor <;>
      (ext y; rw [← IsometryEquiv.preimage_symm]; simp [← sub_eq_add_neg, sub_eq_iff_eq_add])
  · right; intro p; refine ⟨by ext y; rw [mem_image_linIso]; simp,
      by ext y; rw [mem_image_linIso]; simp [neg_eq_iff_eq_neg]⟩
  · left; intro p; refine ⟨by ext y; rw [mem_image_linIso]; simp,
      by ext y; rw [mem_image_linIso]; simp [neg_eq_iff_eq_neg]⟩

/-- Any taxicab isometry maps $cl^1(p)$ to either $cl^1(\varphi(p))$ or $cl^2(\varphi(p))$. -/
theorem image_isometryEquiv_coordLine1 (φ : TaxicabPlane ≃ᵢ TaxicabPlane) (p : TaxicabPlane) :
    φ '' coordLine1 p = coordLine1 (φ p) ∨ φ '' coordLine1 p = coordLine2 (φ p) :=
  (image_isometryEquiv_coordLines φ).imp (fun h ↦ (h p).1) (fun h ↦ (h p).1)
/-- Any taxicab isometry maps $cl^2(p)$ to either $cl^1(\varphi(p))$ or $cl^2(\varphi(p))$. -/
theorem image_isometryEquiv_coordLine2 (φ : TaxicabPlane ≃ᵢ TaxicabPlane) (p : TaxicabPlane) :
    φ '' coordLine2 p = coordLine1 (φ p) ∨ φ '' coordLine2 p = coordLine2 (φ p) :=
  (image_isometryEquiv_coordLines φ).symm.imp (fun h ↦ (h p).2) (fun h ↦ (h p).2)

/-- Every taxicab isometry either preserves both guide-line slopes everywhere or swaps the positive
and negative guide-line slopes everywhere. -/
theorem image_isometryEquiv_guideLines (φ : TaxicabPlane ≃ᵢ TaxicabPlane) :
    (∀ p, φ '' guideLinePos p = guideLinePos (φ p) ∧ φ '' guideLineNeg p = guideLineNeg (φ p)) ∨
      (∀ p, φ '' guideLinePos p = guideLineNeg (φ p) ∧
        φ '' guideLineNeg p = guideLinePos (φ p)) := by
  refine preserve_or_swap_induction guideLinePos guideLineNeg ?_ ?_ ?_ φ
  · intro v p; constructor <;> (ext y; rw [← IsometryEquiv.preimage_symm])
    · simp only [IsometryEquiv.addRight_symm, Set.mem_preimage, IsometryEquiv.addRight_apply,
        mem_guideLinePos_iff, WithLp.add_snd, WithLp.neg_snd, WithLp.add_fst, WithLp.neg_fst]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · simp only [IsometryEquiv.addRight_symm, Set.mem_preimage, IsometryEquiv.addRight_apply,
        mem_guideLineNeg_iff, WithLp.add_snd, WithLp.neg_snd, WithLp.add_fst, WithLp.neg_fst]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · right; intro p; constructor <;> (ext y; rw [mem_image_linIso])
    · simp only [mem_guideLinePos_iff, rot90_symm_snd, rot90_symm_fst, mem_guideLineNeg_iff,
        rot90_snd, rot90_fst]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · simp only [mem_guideLineNeg_iff, rot90_symm_snd, rot90_symm_fst, mem_guideLinePos_iff,
        rot90_snd, rot90_fst]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · right; intro p; constructor <;> (ext y; rw [mem_image_linIso])
    · simp only [reflX_symm, mem_guideLinePos_iff, reflX_snd, reflX_fst, mem_guideLineNeg_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · simp only [reflX_symm, mem_guideLineNeg_iff, reflX_snd, reflX_fst, mem_guideLinePos_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Any taxicab isometry maps $gl^+(p)$ to either $gl^+(\varphi(p))$ or $gl^-(\varphi(p))$. -/
theorem image_isometryEquiv_guideLinePos (φ : TaxicabPlane ≃ᵢ TaxicabPlane) (p : TaxicabPlane) :
    φ '' guideLinePos p = guideLinePos (φ p) ∨ φ '' guideLinePos p = guideLineNeg (φ p) :=
  (image_isometryEquiv_guideLines φ).imp (fun h ↦ (h p).1) (fun h ↦ (h p).1)
/-- Any taxicab isometry maps $gl^-(p)$ to either $gl^+(\varphi(p))$ or $gl^-(\varphi(p))$. -/
theorem image_isometryEquiv_guideLineNeg (φ : TaxicabPlane ≃ᵢ TaxicabPlane) (p : TaxicabPlane) :
    φ '' guideLineNeg p = guideLinePos (φ p) ∨ φ '' guideLineNeg p = guideLineNeg (φ p) :=
  (image_isometryEquiv_guideLines φ).symm.imp (fun h ↦ (h p).2) (fun h ↦ (h p).2)
/-- Taxicab isometries preserve the class of guide lines. -/
theorem IsGuideLine.image_isometryEquiv {L : Set TaxicabPlane} (hL : IsGuideLine L)
    (φ : TaxicabPlane ≃ᵢ TaxicabPlane) : IsGuideLine (φ '' L) := by
  rcases hL with ⟨p, rfl | rfl⟩
  exacts [⟨φ p, image_isometryEquiv_guideLinePos φ p⟩,
    ⟨φ p, image_isometryEquiv_guideLineNeg φ p⟩]

/-- Any taxicab isometry either preserves both guide complements or swaps them. -/
theorem map_isometryEquiv_guideCompl (φ : TaxicabPlane ≃ᵢ TaxicabPlane) (p q : TaxicabPlane) :
    (φ (guideComplPos p q) = guideComplPos (φ p) (φ q) ∧
        φ (guideComplNeg p q) = guideComplNeg (φ p) (φ q)) ∨
      (φ (guideComplPos p q) = guideComplNeg (φ p) (φ q) ∧
        φ (guideComplNeg p q) = guideComplPos (φ p) (φ q)) := by
  have hpos := congr_arg (Set.image φ) (guideLinePos_inter_guideLineNeg p q)
  have hneg := congr_arg (Set.image φ) (guideLineNeg_inter_guideLinePos p q)
  rw [Set.image_inter φ.injective, Set.image_singleton] at hpos hneg
  rcases image_isometryEquiv_guideLines φ with h | h
  · rw [(h p).1, (h q).2, guideLinePos_inter_guideLineNeg, Set.singleton_eq_singleton_iff] at hpos
    rw [(h p).2, (h q).1, guideLineNeg_inter_guideLinePos, Set.singleton_eq_singleton_iff] at hneg
    exact Or.inl ⟨hpos.symm, hneg.symm⟩
  · rw [(h p).1, (h q).2, guideLineNeg_inter_guideLinePos, Set.singleton_eq_singleton_iff] at hpos
    rw [(h p).2, (h q).1, guideLinePos_inter_guideLineNeg, Set.singleton_eq_singleton_iff] at hneg
    exact Or.inr ⟨hpos.symm, hneg.symm⟩
/-- Any taxicab isometry maps the pair of guide complements $\{g^+(p, q), g^-(p, q)\}$ onto
$\{g^+(\varphi(p), \varphi(q)), g^-(\varphi(p), \varphi(q))\}$. -/
theorem image_isometryEquiv_guideCompls (φ : TaxicabPlane ≃ᵢ TaxicabPlane) (p q : TaxicabPlane) :
    φ '' {guideComplPos p q, guideComplNeg p q} =
      {guideComplPos (φ p) (φ q), guideComplNeg (φ p) (φ q)} := by
  rw [Set.image_pair]
  rcases map_isometryEquiv_guideCompl φ p q with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Set.pair_comm]

private lemma mem_image_add_const (s : Set ℝ) (c t : ℝ) : t ∈ (· + c) '' s ↔ t - c ∈ s :=
  ⟨fun ⟨_, hu, h⟩ ↦ by rwa [← h, add_sub_cancel_right], fun h ↦ ⟨t - c, h, sub_add_cancel t c⟩⟩
private lemma mem_image_neg_iff (s : Set ℝ) (t : ℝ) : t ∈ Neg.neg '' s ↔ -t ∈ s :=
  ⟨fun ⟨_, hu, h⟩ ↦ by rwa [← h, neg_neg], fun h ↦ ⟨-t, h, neg_neg t⟩⟩
private lemma image_addRight_boxSet (v : TaxicabPlane) (s₁ s₂ : Set ℝ) :
    IsometryEquiv.addRight v '' boxSet s₁ s₂ = boxSet ((· + v.fst) '' s₁) ((· + v.snd) '' s₂) := by
  ext y; rw [← IsometryEquiv.preimage_symm]; simp [boxSet]
private lemma image_rot90_boxSet (s₁ s₂ : Set ℝ) :
    rot90.toIsometryEquiv '' boxSet s₁ s₂ = boxSet (Neg.neg '' s₂) s₁ := by
  ext y; rw [mem_image_linIso]; simp [boxSet, and_comm]
private lemma image_reflX_boxSet (s₁ s₂ : Set ℝ) :
    reflX.toIsometryEquiv '' boxSet s₁ s₂ = boxSet s₁ (Neg.neg '' s₂) := by
  ext y; rw [mem_image_linIso]; simp [boxSet]
private lemma image_add_Ici_max (a b c : ℝ) :
    (· + c) '' Set.Ici (max a b) = Set.Ici (max (a + c) (b + c)) := by
  ext t; simp only [mem_image_add_const, Set.mem_Ici, max_le_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
private lemma image_add_Iic_min (a b c : ℝ) :
    (· + c) '' Set.Iic (min a b) = Set.Iic (min (a + c) (b + c)) := by
  ext t; simp only [mem_image_add_const, Set.mem_Iic, le_min_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
private lemma image_add_Icc_min_max (a b c : ℝ) : (· + c) '' Set.Icc (min a b) (max a b) =
    Set.Icc (min (a + c) (b + c)) (max (a + c) (b + c)) := by
  ext t; simp only [mem_image_add_const, min_add_add_right, max_add_add_right, Set.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
private lemma image_neg_Ici_max (a b : ℝ) :
    Neg.neg '' Set.Ici (max a b) = Set.Iic (min (-a) (-b)) := by
  ext t; simp only [mem_image_neg_iff, Set.mem_Ici, Set.mem_Iic, max_le_iff, le_min_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
private lemma image_neg_Iic_min (a b : ℝ) :
    Neg.neg '' Set.Iic (min a b) = Set.Ici (max (-a) (-b)) := by
  ext t; simp only [mem_image_neg_iff, Set.mem_Iic, Set.mem_Ici, le_min_iff, max_le_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
private lemma image_neg_Icc_min_max (a b : ℝ) :
    Neg.neg '' Set.Icc (min a b) (max a b) = Set.Icc (min (-a) (-b)) (max (-a) (-b)) := by
  ext t; simp only [mem_image_neg_iff, min_neg_neg, max_neg_neg, Set.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
private lemma region_family_induction (F : TaxicabPlane → TaxicabPlane → Set (Set TaxicabPlane))
    (hadd : ∀ v p q, (Set.image (IsometryEquiv.addRight v)) '' F p q = F (p + v) (q + v))
    (hrot : ∀ p q, (Set.image rot90.toIsometryEquiv) '' F p q = F (rot90 p) (rot90 q))
    (hrefl : ∀ p q, (Set.image reflX.toIsometryEquiv) '' F p q = F (reflX p) (reflX q))
    (φ : TaxicabPlane ≃ᵢ TaxicabPlane) (p q : TaxicabPlane) :
    (Set.image φ) '' F p q = F (φ p) (φ q) := by
  revert p q
  refine isometryEquiv_induction (P := fun ψ ↦ ∀ p q, (Set.image ψ) '' F p q = F (ψ p) (ψ q))
    (fun p q ↦ by ext S; simp) ?_ hadd hrot hrefl φ
  intro φ₁ φ₂ h₁ h₂ p q
  have hcomp : Set.image (φ₁ * φ₂) = Set.image φ₁ ∘ Set.image φ₂ := by
    ext S x; simp [IsometryEquiv.mul_apply, Set.mem_image]
  rw [hcomp, Set.image_comp, h₂ p q, h₁ (φ₂ p) (φ₂ q)]; rfl
private lemma quadrants_eq_box (p q : TaxicabPlane) :
    quadrants p q = {boxSet (Set.Ici (max p.fst q.fst)) (Set.Ici (max p.snd q.snd)),
      boxSet (Set.Iic (min p.fst q.fst)) (Set.Ici (max p.snd q.snd)),
      boxSet (Set.Iic (min p.fst q.fst)) (Set.Iic (min p.snd q.snd)),
      boxSet (Set.Ici (max p.fst q.fst)) (Set.Iic (min p.snd q.snd))} := rfl
private lemma halfStrips_eq_box (p q : TaxicabPlane) : halfStrips p q =
    {boxSet (Set.Icc (min p.fst q.fst) (max p.fst q.fst)) (Set.Ici (max p.snd q.snd)),
      boxSet (Set.Iic (min p.fst q.fst)) (Set.Icc (min p.snd q.snd) (max p.snd q.snd)),
      boxSet (Set.Ici (max p.fst q.fst)) (Set.Icc (min p.snd q.snd) (max p.snd q.snd)),
      boxSet (Set.Icc (min p.fst q.fst) (max p.fst q.fst)) (Set.Iic (min p.snd q.snd))} := rfl
private lemma image_four {α β : Type*} (f : α → β) (a b c d : α) :
    f '' {a, b, c, d} = {f a, f b, f c, f d} := by
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]

/-- Any taxicab isometry maps the family of four quadrants of $(p, q)$ onto the family of four
quadrants of $(\varphi(p), \varphi(q))$. -/
theorem image_isometryEquiv_quadrants (φ : TaxicabPlane ≃ᵢ TaxicabPlane) (p q : TaxicabPlane) :
    (Set.image φ) '' quadrants p q = quadrants (φ p) (φ q) := by
  refine region_family_induction quadrants ?_ ?_ ?_ φ p q
  · intro v p q; rw [quadrants_eq_box, quadrants_eq_box, image_four]
    simp only [image_addRight_boxSet, image_add_Ici_max, image_add_Iic_min, WithLp.add_fst,
      WithLp.add_snd]
  · intro p q; rw [quadrants_eq_box, quadrants_eq_box, image_four]
    simp only [image_rot90_boxSet, image_neg_Ici_max, image_neg_Iic_min, rot90_fst, rot90_snd]
    ext Q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · intro p q; rw [quadrants_eq_box, quadrants_eq_box, image_four]
    simp only [image_reflX_boxSet, image_neg_Ici_max, image_neg_Iic_min, reflX_fst, reflX_snd]
    ext Q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
/-- If $Q$ is a quadrant determined by $(p, q)$, then $\varphi(Q)$ is a quadrant determined by
$(\varphi(p), \varphi(q))$. -/
theorem image_isometryEquiv_mem_quadrants {p q : TaxicabPlane} {Q : Set TaxicabPlane}
    (hQ : Q ∈ quadrants p q) (φ : TaxicabPlane ≃ᵢ TaxicabPlane) :
    φ '' Q ∈ quadrants (φ p) (φ q) := by
  rw [← image_isometryEquiv_quadrants φ p q]; exact Set.mem_image_of_mem (Set.image φ) hQ

/-- Any taxicab isometry maps the family of four half-strips of $(p, q)$ onto the family of four
half-strips of $(\varphi(p), \varphi(q))$. -/
theorem image_isometryEquiv_halfStrips (φ : TaxicabPlane ≃ᵢ TaxicabPlane) (p q : TaxicabPlane) :
    (Set.image φ) '' halfStrips p q = halfStrips (φ p) (φ q) := by
  refine region_family_induction halfStrips ?_ ?_ ?_ φ p q
  · intro v p q; rw [halfStrips_eq_box, halfStrips_eq_box, image_four]
    simp only [image_addRight_boxSet, image_add_Ici_max, image_add_Iic_min, image_add_Icc_min_max,
      WithLp.add_fst, WithLp.add_snd]
  · intro p q; rw [halfStrips_eq_box, halfStrips_eq_box, image_four]
    simp only [image_rot90_boxSet, image_neg_Ici_max, image_neg_Iic_min, image_neg_Icc_min_max,
      rot90_fst, rot90_snd]
    ext S; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · intro p q; rw [halfStrips_eq_box, halfStrips_eq_box, image_four]
    simp only [image_reflX_boxSet, image_neg_Ici_max, image_neg_Iic_min, image_neg_Icc_min_max,
      reflX_fst, reflX_snd]
    ext S; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
/-- If $S$ is a half-strip determined by $(p, q)$, then $\varphi(S)$ is a half-strip determined by
$(\varphi(p), \varphi(q))$. -/
theorem image_isometryEquiv_mem_halfStrips {p q : TaxicabPlane} {S : Set TaxicabPlane}
    (hS : S ∈ halfStrips p q) (φ : TaxicabPlane ≃ᵢ TaxicabPlane) :
    φ '' S ∈ halfStrips (φ p) (φ q) := by
  rw [← image_isometryEquiv_halfStrips φ p q]; exact Set.mem_image_of_mem (Set.image φ) hS

private lemma image_isometryEquiv_dist_locus (φ : TaxicabPlane ≃ᵢ TaxicabPlane)
    (P : ℝ → ℝ → Prop) (p q : TaxicabPlane) :
    φ '' {x | P (dist x p) (dist x q)} = {x | P (dist x (φ p)) (dist x (φ q))} := by
  rw [← φ.preimage_symm]; ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [← φ.dist_eq (φ.symm y) p, ← φ.dist_eq (φ.symm y) q, φ.apply_symm_apply]

/-- Taxicab isometries preserve the central rectangle:
$\varphi(R(p, q)) = R(\varphi(p), \varphi(q))$. -/
theorem image_isometryEquiv_centralRect (φ : TaxicabPlane ≃ᵢ TaxicabPlane)
    (p q : TaxicabPlane) : φ '' centralRect p q = centralRect (φ p) (φ q) := by
  rw [centralRect_eq_dist_add, centralRect_eq_dist_add, ← φ.dist_eq p q]
  exact image_isometryEquiv_dist_locus φ (fun a b ↦ a + b = dist (φ p) (φ q)) p q
/-- Taxicab isometries preserve the equidistant locus:
$\varphi(E(p, q)) = E(\varphi(p), \varphi(q))$. -/
theorem image_isometryEquiv_equidistantSet (φ : TaxicabPlane ≃ᵢ TaxicabPlane)
    (p q : TaxicabPlane) : φ '' equidistantSet p q = equidistantSet (φ p) (φ q) :=
  image_isometryEquiv_dist_locus φ Eq p q
/-- Taxicab isometries preserve the relative proximity half-planes:
$\varphi(H(p, q)) = H(\varphi(p), \varphi(q))$. -/
theorem image_isometryEquiv_closerHalfPlane (φ : TaxicabPlane ≃ᵢ TaxicabPlane)
    (p q : TaxicabPlane) : φ '' closerHalfPlane p q = closerHalfPlane (φ p) (φ q) :=
  image_isometryEquiv_dist_locus φ (· ≤ ·) p q
/-- Taxicab isometries commute with taking the midpoint. -/
theorem map_isometryEquiv_taxicabMidpoint (φ : TaxicabPlane ≃ᵢ TaxicabPlane)
    (p q : TaxicabPlane) : φ (taxicabMidpoint p q) = taxicabMidpoint (φ p) (φ q) :=
  φ.map_midpoint p q

/-- Two points $a$ and $b$ are in standard position if $a = 0$ and $0 \le b_2 \le b_1$. -/
def InStandardPosition (a b : TaxicabPlane) : Prop := a = 0 ∧ 0 ≤ b.snd ∧ b.snd ≤ b.fst

theorem inStandardPosition_def (a b : TaxicabPlane) :
    InStandardPosition a b = (a = 0 ∧ 0 ≤ b.snd ∧ b.snd ≤ b.fst) := by rfl
@[simp, grind =] theorem inStandardPosition_iff {a b : TaxicabPlane} :
    InStandardPosition a b ↔ a = 0 ∧ 0 ≤ b.snd ∧ b.snd ≤ b.fst := by rfl

/-- For any two points $a$ and $b$ in the taxicab plane, there exists a taxicab isometry $\varphi$
placing $\varphi(a)$ and $\varphi(b)$ in standard position. -/
theorem exists_isometryEquiv_inStandardPosition (a b : TaxicabPlane) :
    ∃ φ : TaxicabPlane ≃ᵢ TaxicabPlane, InStandardPosition (φ a) (φ b) := by
  let τ : TaxicabPlane ≃ᵢ TaxicabPlane := IsometryEquiv.addRight (-a)
  have hτa : τ a = 0 := by simp [τ]
  set v : TaxicabPlane := τ b
  have hquad : ∃ g₁ : DihedralGroup 4,
      0 ≤ (dihedralLinearIsometryEquiv g₁ v).fst ∧
        0 ≤ (dihedralLinearIsometryEquiv g₁ v).snd := by
    rcases le_total 0 v.fst with hv1 | hv1 <;> rcases le_total 0 v.snd with hv2 | hv2
    · exact ⟨.r 0, by simp [hv1, hv2]⟩
    · refine ⟨.sr 0, ?_⟩; simp only [dihedral_sr0_apply, pt_fst, pt_snd]; exact ⟨hv1, by linarith⟩
    · refine ⟨.sr 2, ?_⟩; simp only [dihedral_sr2_apply, pt_fst, pt_snd]; exact ⟨by linarith, hv2⟩
    · refine ⟨.r 2, ?_⟩
      simp only [dihedral_r2_apply, pt_fst, pt_snd]; exact ⟨by linarith, by linarith⟩
  obtain ⟨g₁, hw1, hw2⟩ := hquad
  set w := dihedralLinearIsometryEquiv g₁ v
  by_cases hle : w.snd ≤ w.fst
  · refine ⟨τ.trans (dihedralLinearIsometryEquiv g₁).toIsometryEquiv, ?_⟩
    simp only [InStandardPosition, IsometryEquiv.trans_apply,
      LinearIsometryEquiv.coe_toIsometryEquiv, hτa, map_zero]; exact ⟨trivial, hw2, hle⟩
  · push Not at hle
    refine ⟨(τ.trans (dihedralLinearIsometryEquiv g₁).toIsometryEquiv).trans
      (dihedralLinearIsometryEquiv (.sr 3)).toIsometryEquiv, ?_⟩
    simp only [InStandardPosition, IsometryEquiv.trans_apply,
      LinearIsometryEquiv.coe_toIsometryEquiv, hτa, map_zero, dihedral_sr3_apply, pt_fst, pt_snd]
    exact ⟨trivial, hw1, hle.le⟩
/-- For any two points $p$ and $q$, there exists a taxicab isometry $\varphi$ placing the midpoint
$m(\varphi(p), \varphi(q))$ and $\varphi(p)$ in standard position, so that
$\varphi(q) = -\varphi(p)$. -/
theorem exists_isometryEquiv_midpoint_inStandardPosition (p q : TaxicabPlane) :
    ∃ φ : TaxicabPlane ≃ᵢ TaxicabPlane,
      InStandardPosition (taxicabMidpoint (φ p) (φ q)) (φ p) ∧ φ q = -φ p := by
  obtain ⟨φ, hφ⟩ := exists_isometryEquiv_inStandardPosition (taxicabMidpoint p q) p
  rw [map_isometryEquiv_taxicabMidpoint] at hφ
  exact ⟨φ, hφ, taxicabMidpoint_eq_zero_iff.mp hφ.1⟩

/-- Taxicab Cassini sets are invariant under taxicab isometries:
$\varphi(K(p, q; r)) = K(\varphi(p), \varphi(q); r)$. -/
theorem image_isometryEquiv_cassiniSet (φ : TaxicabPlane ≃ᵢ TaxicabPlane)
    (p q : TaxicabPlane) (r : ℝ) : φ '' cassiniSet p q r = cassiniSet (φ p) (φ q) r :=
  image_isometryEquiv_dist_locus φ (fun a b ↦ a * b = r ^ 2) p q
/-- Filled taxicab Cassini sets are invariant under taxicab isometries:
$\varphi(L(p, q; r)) = L(\varphi(p), \varphi(q); r)$. -/
theorem image_isometryEquiv_filledCassiniSet (φ : TaxicabPlane ≃ᵢ TaxicabPlane)
    (p q : TaxicabPlane) (r : ℝ) : φ '' filledCassiniSet p q r = filledCassiniSet (φ p) (φ q) r :=
  image_isometryEquiv_dist_locus φ (fun a b ↦ a * b < r ^ 2) p q
/-- Closed filled taxicab Cassini sets are invariant under taxicab isometries. -/
theorem image_isometryEquiv_closedFilledCassiniSet (φ : TaxicabPlane ≃ᵢ TaxicabPlane)
    (p q : TaxicabPlane) (r : ℝ) :
    φ '' closedFilledCassiniSet p q r = closedFilledCassiniSet (φ p) (φ q) r :=
  image_isometryEquiv_dist_locus φ (fun a b ↦ a * b ≤ r ^ 2) p q

private lemma dist_smul_mul {lam : ℝ} (hlam : 0 ≤ lam) (x p q : TaxicabPlane) :
    dist (lam • x) (lam • p) * dist (lam • x) (lam • q) = lam ^ 2 * (dist x p * dist x q) := by
  rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg hlam]; ring

/-- Dilation by a positive factor $\lambda > 0$ scales a Cassini set according to
$\lambda \cdot K(p, q; r) = K(\lambda p, \lambda q; \lambda r)$. -/
theorem image_smul_cassiniSet {lam r : ℝ} (hlam : 0 < lam) (p q : TaxicabPlane) :
    (lam • ·) '' cassiniSet p q r = cassiniSet (lam • p) (lam • q) (lam * r) := by
  have hne : lam ≠ 0 := hlam.ne'
  ext y; simp only [Set.mem_image, mem_cassiniSet_iff]
  refine ⟨?_, fun hy ↦ ⟨lam⁻¹ • y, ?_, smul_inv_smul₀ hne y⟩⟩
  · rintro ⟨x, hx, rfl⟩; rw [dist_smul_mul hlam.le, hx]; ring
  · refine mul_left_cancel₀ (pow_ne_zero 2 hne) ?_
    rw [← dist_smul_mul hlam.le, smul_inv_smul₀ hne y, hy]; ring
/-- Dilation by a nonnegative factor $\lambda \ge 0$ scales a Cassini set according to
$\lambda \cdot K(p, q; r) = K(\lambda p, \lambda q; \lambda r)$. -/
theorem image_smul_cassiniSet_of_nonneg {lam r : ℝ} (hlam : 0 ≤ lam) (p q : TaxicabPlane) :
    (lam • ·) '' cassiniSet p q r = cassiniSet (lam • p) (lam • q) (lam * r) := by
  rcases hlam.eq_or_lt with rfl | hpos
  · simp only [zero_smul, zero_mul, cassiniSet_zero_eq_pair, Set.pair_eq_singleton]
    exact Set.Nonempty.image_const (cassiniSet_nonempty p q r) 0
  · exact image_smul_cassiniSet hpos p q
/-- Dilation by a positive factor $\lambda > 0$ scales a filled Cassini set according to
$\lambda \cdot L(p, q; r) = L(\lambda p, \lambda q; \lambda r)$. -/
theorem image_smul_filledCassiniSet {lam r : ℝ} (hlam : 0 < lam) (p q : TaxicabPlane) :
    (lam • ·) '' filledCassiniSet p q r = filledCassiniSet (lam • p) (lam • q) (lam * r) := by
  have hne : lam ≠ 0 := hlam.ne'
  have hsq : 0 < lam ^ 2 := sq_pos_of_pos hlam
  ext y; simp only [Set.mem_image, mem_filledCassiniSet_iff]
  refine ⟨?_, fun hy ↦ ⟨lam⁻¹ • y, ?_, smul_inv_smul₀ hne y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [dist_smul_mul hlam.le, mul_pow]; exact mul_lt_mul_of_pos_left hx hsq
  · refine lt_of_mul_lt_mul_left ?_ hsq.le
    rw [← dist_smul_mul hlam.le, smul_inv_smul₀ hne y, ← mul_pow]; exact hy

end Papers.arxiv_2403_05734
