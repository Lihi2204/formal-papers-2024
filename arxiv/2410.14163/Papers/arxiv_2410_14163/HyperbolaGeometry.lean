module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu S Dey, Dahye Han, Yang Wang,
   "Aggregation of Bilinear Bipartite Equality Constraints and its Application to Structural
   Model Updating Problem", arXiv:2410.14163, https://arxiv.org/abs/2410.14163v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.RealVectorSpace

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometry of Two-Dimensional Rectangular Hyperbolas

Elementary geometric, topological, convexity, and monotonicity properties of two-dimensional
rectangular hyperbolas $G = \{(x, y) \in \mathbb{R}^2 \mid (x - u)(y - v) = w\}$ and their
intersection with the unit square $[0, 1]^2$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_14163.hyperbolaSet`, `Papers.arxiv_2410_14163.hyperbolaSet_def`,
  `Papers.arxiv_2410_14163.mem_hyperbolaSet_iff`: the rectangular hyperbola
  $G = \{(x, y) \in \mathbb{R}^2 \mid (x - u)(y - v) = w\}$ and its membership characterization.
- `Papers.arxiv_2410_14163.hyperbolaSet_zero_eq`: degenerate hyperbola ($w = 0$) as the union of
  the vertical line $x = u$ and the horizontal line $y = v$.
- `Papers.arxiv_2410_14163.hyperbolaSet_pos_geometry`: decomposition into two connected
  components, convexity, concavity, and strict antitone monotonicity when $w > 0$.
- `Papers.arxiv_2410_14163.hyperbolaSet_neg_geometry`: decomposition into two connected
  components, convexity, concavity, and strict monotone increasing behavior when $w < 0$.
- `Papers.arxiv_2410_14163.hyperbolaSet_unitSquare_single_branch`: when $w \neq 0$ and
  $u \notin (0, 1)$ or $v \notin (0, 1)$, at most one branch of $G$ intersects $[0, 1]^2$.

## Source correspondence

- `aggregation_submit.tex` (`arXiv:2410.14163v1`):
  - `observation:hyperbola_geometry` (`hyperbolaSet`, `hyperbolaSet_zero_eq`,
    `hyperbolaSet_pos_geometry`, `hyperbolaSet_neg_geometry`,
    `hyperbolaSet_unitSquare_single_branch`)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2410_14163

public section

/-- The two-dimensional rectangular hyperbola
$\{(x, y) \in \mathbb{R}^2 \mid (x - u)(y - v) = w\}$. -/
def hyperbolaSet (u v w : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1 - u) * (p.2 - v) = w}

/-- Explicit set-builder characterization of `hyperbolaSet`. -/
theorem hyperbolaSet_def (u v w : ℝ) :
    hyperbolaSet u v w = {p | (p.1 - u) * (p.2 - v) = w} := by
  rfl

/-- Membership in `hyperbolaSet u v w` holds if and only if $(x - u)(y - v) = w$. -/
@[simp]
theorem mem_hyperbolaSet_iff {u v w : ℝ} {p : ℝ × ℝ} :
    p ∈ hyperbolaSet u v w ↔ (p.1 - u) * (p.2 - v) = w := by
  rfl

/-- When $w = 0$, the hyperbola $(x - u)(y - v) = 0$ is the union of the vertical line $x = u$
and the horizontal line $y = v$. -/
theorem hyperbolaSet_zero_eq (u v : ℝ) :
    hyperbolaSet u v 0 = {p | p.1 = u} ∪ {p | p.2 = v} := by
  ext p
  simp [mem_hyperbolaSet_iff, mul_eq_zero, sub_eq_zero]

private theorem convexOn_inv_shift_pos (u v : ℝ) {w : ℝ} (hw : 0 < w) :
    ConvexOn ℝ (Set.Ioi u) (fun x ↦ w / (x - u) + v) := by
  refine ⟨convex_Ioi u, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_Ioi] at hx hy
  have hxu : 0 < x - u := sub_pos.mpr hx
  have hyu : 0 < y - u := sub_pos.mpr hy
  have haux : a * x + b * y - u = a * (x - u) + b * (y - u) := by
    calc a * x + b * y - u = a * x + b * y - (a + b) * u := by rw [hab, one_mul]
      _ = a * (x - u) + b * (y - u) := by ring
  have hxyu : 0 < a * x + b * y - u := by
    rw [haux]
    rcases lt_or_eq_of_le ha with ha' | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hxu) (mul_nonneg hb hyu.le)
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      nlinarith
  simp only [smul_eq_mul]
  have hdiff :
      a * (w / (x - u) + v) + b * (w / (y - u) + v) - (w / (a * x + b * y - u) + v) =
        w * a * b * (x - y) ^ 2 / ((x - u) * (y - u) * (a * x + b * y - u)) := by
    have h1 : x - u ≠ 0 := hxu.ne'
    have h2 : y - u ≠ 0 := hyu.ne'
    have h3 : a * x + b * y - u ≠ 0 := hxyu.ne'
    have hden : (x - u) * (y - u) * (a * x + b * y - u) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h1 h2) h3
    rw [eq_div_iff hden]
    calc
      (a * (w / (x - u) + v) + b * (w / (y - u) + v) - (w / (a * x + b * y - u) + v)) *
          ((x - u) * (y - u) * (a * x + b * y - u))
        = a * (w / (x - u)) * (x - u) * ((y - u) * (a * x + b * y - u)) +
            b * (w / (y - u)) * (y - u) * ((x - u) * (a * x + b * y - u)) -
            w / (a * x + b * y - u) * (a * x + b * y - u) * ((x - u) * (y - u)) +
            (a + b - 1) * v * ((x - u) * (y - u) * (a * x + b * y - u)) := by ring
      _ = a * w * ((y - u) * (a * (x - u) + b * (y - u))) +
            b * w * ((x - u) * (a * (x - u) + b * (y - u))) -
            (a + b) * (a + b) * w * ((x - u) * (y - u)) := by
          rw [mul_assoc a, div_mul_cancel₀ _ h1, mul_assoc b, div_mul_cancel₀ _ h2,
            div_mul_cancel₀ _ h3, haux, hab]
          ring
      _ = w * a * b * (x - y) ^ 2 := by ring
  have hnn : 0 ≤ w * a * b * (x - y) ^ 2 / ((x - u) * (y - u) * (a * x + b * y - u)) := by
    positivity
  linarith

private theorem concaveOn_inv_shift_neg (u v : ℝ) {w : ℝ} (hw : 0 < w) :
    ConcaveOn ℝ (Set.Iio u) (fun x ↦ w / (x - u) + v) := by
  refine ⟨convex_Iio u, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_Iio] at hx hy
  have hxu : 0 < u - x := sub_pos.mpr hx
  have hyu : 0 < u - y := sub_pos.mpr hy
  have haux : u - (a * x + b * y) = a * (u - x) + b * (u - y) := by
    calc u - (a * x + b * y) = (a + b) * u - (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (u - x) + b * (u - y) := by ring
  have hxyu : 0 < u - (a * x + b * y) := by
    rw [haux]
    rcases lt_or_eq_of_le ha with ha' | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hxu) (mul_nonneg hb hyu.le)
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      nlinarith
  simp only [smul_eq_mul]
  have hdiff :
      (w / (a * x + b * y - u) + v) - (a * (w / (x - u) + v) + b * (w / (y - u) + v)) =
        w * a * b * (x - y) ^ 2 / ((u - x) * (u - y) * (u - (a * x + b * y))) := by
    have h1 : x - u ≠ 0 := by linarith
    have h2 : y - u ≠ 0 := by linarith
    have h3 : a * x + b * y - u ≠ 0 := by linarith
    have hden : (u - x) * (u - y) * (u - (a * x + b * y)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hxu.ne' hyu.ne') hxyu.ne'
    rw [eq_div_iff hden]
    have hux : u - x = -(x - u) := by ring
    have huy : u - y = -(y - u) := by ring
    have huxy : u - (a * x + b * y) = -(a * x + b * y - u) := by ring
    calc
      ((w / (a * x + b * y - u) + v) - (a * (w / (x - u) + v) + b * (w / (y - u) + v))) *
          ((u - x) * (u - y) * (u - (a * x + b * y)))
        = -(w / (a * x + b * y - u) * (a * x + b * y - u)) * ((u - x) * (u - y)) +
            a * (w / (x - u) * (x - u)) * ((u - y) * (u - (a * x + b * y))) +
            b * (w / (y - u) * (y - u)) * ((u - x) * (u - (a * x + b * y))) +
            (1 - (a + b)) * v * ((u - x) * (u - y) * (u - (a * x + b * y))) := by
          rw [hux, huy, huxy]; ring
      _ = -(a + b) * (a + b) * w * ((u - x) * (u - y)) +
            a * w * ((u - y) * (a * (u - x) + b * (u - y))) +
            b * w * ((u - x) * (a * (u - x) + b * (u - y))) := by
          rw [div_mul_cancel₀ _ h3, div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h2, haux, hab]
          ring
      _ = w * a * b * (x - y) ^ 2 := by ring
  have hnn : 0 ≤ w * a * b * (x - y) ^ 2 / ((u - x) * (u - y) * (u - (a * x + b * y))) := by
    positivity
  linarith

private theorem strictAntiOn_inv_shift_Ioi (u v : ℝ) {w : ℝ} (hw : 0 < w) :
    StrictAntiOn (fun x ↦ w / (x - u) + v) (Set.Ioi u) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  have hxu : 0 < x - u := sub_pos.mpr hx
  have hdiv : w / (y - u) < w / (x - u) :=
    div_lt_div_of_pos_left hw hxu (sub_lt_sub_right hxy u)
  linarith

private theorem strictAntiOn_inv_shift_Iio (u v : ℝ) {w : ℝ} (hw : 0 < w) :
    StrictAntiOn (fun x ↦ w / (x - u) + v) (Set.Iio u) := by
  intro x hx y hy hxy
  simp only [Set.mem_Iio] at hx hy
  have huy : 0 < u - y := sub_pos.mpr hy
  have hdiv : w / (u - x) < w / (u - y) :=
    div_lt_div_of_pos_left hw huy (sub_lt_sub_left hxy u)
  have heq1 : w / (x - u) = -(w / (u - x)) := by
    rw [← div_neg, neg_sub]
  have heq2 : w / (y - u) = -(w / (u - y)) := by
    rw [← div_neg, neg_sub]
  linarith

private theorem isConnected_hyperbola_graph_Ioi (u v w : ℝ) :
    IsConnected ((fun x : ℝ ↦ (x, w / (x - u) + v)) '' Set.Ioi u) := by
  refine isConnected_Ioi.image _ ?_
  refine ContinuousOn.prodMk continuousOn_id ?_
  refine ContinuousOn.add ?_ continuousOn_const
  refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) ?_
  intro x hx
  exact sub_ne_zero.mpr (ne_of_gt hx)

private theorem isConnected_hyperbola_graph_Iio (u v w : ℝ) :
    IsConnected ((fun x : ℝ ↦ (x, w / (x - u) + v)) '' Set.Iio u) := by
  refine isConnected_Iio.image _ ?_
  refine ContinuousOn.prodMk continuousOn_id ?_
  refine ContinuousOn.add ?_ continuousOn_const
  refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) ?_
  intro x hx
  exact sub_ne_zero.mpr (ne_of_lt hx)

private theorem connectedComponentIn_eq_left_of_union {X : Type*} [TopologicalSpace X]
    {G A B U V : Set X} (hG : G = A ∪ B) (hA : IsConnected A)
    (hU : IsOpen U) (hV : IsOpen V) (hAU : A ⊆ U) (hBV : B ⊆ V) (hUV : Disjoint U V) :
    ∀ p ∈ A, connectedComponentIn G p = A := by
  intro p hp
  have hpG : p ∈ G := hG ▸ Or.inl hp
  have hsub : A ⊆ connectedComponentIn G p :=
    hA.isPreconnected.subset_connectedComponentIn hp (hG ▸ Set.subset_union_left)
  refine Set.Subset.antisymm (fun q hq ↦ ?_) hsub
  have hqG : q ∈ A ∪ B := hG ▸ connectedComponentIn_subset G p hq
  rcases hqG with hqA | hqB
  · exact hqA
  · exfalso
    have hpre : IsPreconnected (connectedComponentIn G p) := isPreconnected_connectedComponentIn
    have hcov : connectedComponentIn G p ⊆ U ∪ V :=
      (connectedComponentIn_subset G p).trans (hG ▸ Set.union_subset_union hAU hBV)
    rcases hpre U V hU hV hcov ⟨p, mem_connectedComponentIn hpG, hAU hp⟩ ⟨q, hq, hBV hqB⟩ with
      ⟨r, _, hrU, hrV⟩
    exact Set.disjoint_left.mp hUV hrU hrV

/-- Geometry of the hyperbola $(x - u)(y - v) = w$ when $w > 0$: it partitions into two disjoint
connected components on $\{x > u, y > v\}$ and $\{x < u, y < v\}$, on which
$x \mapsto w/(x - u) + v$ is strictly decreasing, convex for $x > u$, and concave for $x < u$. -/
theorem hyperbolaSet_pos_geometry {u v w : ℝ} (hw : 0 < w) :
    let B₁ := {p ∈ hyperbolaSet u v w | u < p.1 ∧ v < p.2}
    let B₂ := {p ∈ hyperbolaSet u v w | p.1 < u ∧ p.2 < v}
    hyperbolaSet u v w = B₁ ∪ B₂ ∧ Disjoint B₁ B₂ ∧
      IsConnected B₁ ∧ IsConnected B₂ ∧
      ConvexOn ℝ (Set.Ioi u) (fun x ↦ w / (x - u) + v) ∧
      ConcaveOn ℝ (Set.Iio u) (fun x ↦ w / (x - u) + v) ∧
      StrictAntiOn (fun x ↦ w / (x - u) + v) (Set.Ioi u) ∧
      StrictAntiOn (fun x ↦ w / (x - u) + v) (Set.Iio u) ∧
      (∀ p ∈ B₁, connectedComponentIn (hyperbolaSet u v w) p = B₁) ∧
      (∀ p ∈ B₂, connectedComponentIn (hyperbolaSet u v w) p = B₂) := by
  intro B₁ B₂
  have hB₁_eq : B₁ = (fun x : ℝ ↦ (x, w / (x - u) + v)) '' Set.Ioi u := by
    ext ⟨x, y⟩
    simp only [B₁, Set.mem_ofPred, mem_hyperbolaSet_iff, Set.mem_image, Set.mem_Ioi,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, hxu, _⟩
      refine ⟨x, hxu, rfl, ?_⟩
      have hne : x - u ≠ 0 := sub_ne_zero.mpr hxu.ne'
      have hy_sub : y - v = w / (x - u) := eq_div_of_mul_eq hne (by linarith)
      linarith
    · rintro ⟨x', hx', rfl, rfl⟩
      have hxu : 0 < x' - u := sub_pos.mpr hx'
      refine ⟨?_, hx', by linarith [div_pos hw hxu]⟩
      have hne : x' - u ≠ 0 := hxu.ne'
      calc (x' - u) * (w / (x' - u) + v - v) = (x' - u) * (w / (x' - u)) := by ring
        _ = w := mul_div_cancel₀ w hne
  have hB₂_eq : B₂ = (fun x : ℝ ↦ (x, w / (x - u) + v)) '' Set.Iio u := by
    ext ⟨x, y⟩
    simp only [B₂, Set.mem_ofPred, mem_hyperbolaSet_iff, Set.mem_image, Set.mem_Iio,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, hxu, _⟩
      refine ⟨x, hxu, rfl, ?_⟩
      have hne : x - u ≠ 0 := sub_ne_zero.mpr hxu.ne
      have hy_sub : y - v = w / (x - u) := eq_div_of_mul_eq hne (by linarith)
      linarith
    · rintro ⟨x', hx', rfl, rfl⟩
      have hxu : x' - u < 0 := sub_neg.mpr hx'
      refine ⟨?_, hx', by linarith [div_neg_of_pos_of_neg hw hxu]⟩
      have hne : x' - u ≠ 0 := hxu.ne
      calc (x' - u) * (w / (x' - u) + v - v) = (x' - u) * (w / (x' - u)) := by ring
        _ = w := mul_div_cancel₀ w hne
  have hG_union : hyperbolaSet u v w = B₁ ∪ B₂ := by
    ext ⟨x, y⟩
    simp only [B₁, B₂, Set.mem_union, Set.mem_ofPred, mem_hyperbolaSet_iff]
    constructor
    · intro hxy
      rcases lt_trichotomy x u with hlt | rfl | hgt
      · right
        refine ⟨hxy, hlt, ?_⟩
        by_contra hy
        push Not at hy
        have : (x - u) * (y - v) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        linarith
      · simp at hxy; linarith
      · left
        refine ⟨hxy, hgt, ?_⟩
        by_contra hy
        push Not at hy
        have : (x - u) * (y - v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
    · rintro (⟨hxy, _⟩ | ⟨hxy, _⟩) <;> exact hxy
  have hdisj : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    linarith [hp₁.2.1, hp₂.2.1]
  have hconn₁ : IsConnected B₁ := hB₁_eq ▸ isConnected_hyperbola_graph_Ioi u v w
  have hconn₂ : IsConnected B₂ := hB₂_eq ▸ isConnected_hyperbola_graph_Iio u v w
  have hU : IsOpen (Prod.fst ⁻¹' Set.Ioi u : Set (ℝ × ℝ)) := isOpen_Ioi.preimage continuous_fst
  have hV : IsOpen (Prod.fst ⁻¹' Set.Iio u : Set (ℝ × ℝ)) := isOpen_Iio.preimage continuous_fst
  have hUV : Disjoint (Prod.fst ⁻¹' Set.Ioi u : Set (ℝ × ℝ)) (Prod.fst ⁻¹' Set.Iio u) := by
    rw [Set.disjoint_left]
    intro p hpU hpV
    exact lt_asymm hpU hpV
  have hcomp₁ : ∀ p ∈ B₁, connectedComponentIn (hyperbolaSet u v w) p = B₁ :=
    connectedComponentIn_eq_left_of_union hG_union hconn₁ hU hV
      (fun _ hp ↦ hp.2.1) (fun _ hp ↦ hp.2.1) hUV
  have hcomp₂ : ∀ p ∈ B₂, connectedComponentIn (hyperbolaSet u v w) p = B₂ :=
    connectedComponentIn_eq_left_of_union (hG_union.trans (Set.union_comm B₁ B₂)) hconn₂ hV hU
      (fun _ hp ↦ hp.2.1) (fun _ hp ↦ hp.2.1) hUV.symm
  exact ⟨hG_union, hdisj, hconn₁, hconn₂, convexOn_inv_shift_pos u v hw,
    concaveOn_inv_shift_neg u v hw, strictAntiOn_inv_shift_Ioi u v hw,
    strictAntiOn_inv_shift_Iio u v hw, hcomp₁, hcomp₂⟩

/-- Geometry of the hyperbola $(x - u)(y - v) = w$ when $w < 0$: it partitions into two disjoint
connected components on $\{x < u, y > v\}$ and $\{x > u, y < v\}$, on which
$x \mapsto w/(x - u) + v$ is strictly increasing, convex for $x < u$, and concave for $x > u$. -/
theorem hyperbolaSet_neg_geometry {u v w : ℝ} (hw : w < 0) :
    let B₁ := {p ∈ hyperbolaSet u v w | p.1 < u ∧ v < p.2}
    let B₂ := {p ∈ hyperbolaSet u v w | u < p.1 ∧ p.2 < v}
    hyperbolaSet u v w = B₁ ∪ B₂ ∧ Disjoint B₁ B₂ ∧
      IsConnected B₁ ∧ IsConnected B₂ ∧
      ConvexOn ℝ (Set.Iio u) (fun x ↦ w / (x - u) + v) ∧
      ConcaveOn ℝ (Set.Ioi u) (fun x ↦ w / (x - u) + v) ∧
      StrictMonoOn (fun x ↦ w / (x - u) + v) (Set.Iio u) ∧
      StrictMonoOn (fun x ↦ w / (x - u) + v) (Set.Ioi u) ∧
      (∀ p ∈ B₁, connectedComponentIn (hyperbolaSet u v w) p = B₁) ∧
      (∀ p ∈ B₂, connectedComponentIn (hyperbolaSet u v w) p = B₂) := by
  intro B₁ B₂
  have hw' : 0 < -w := neg_pos.mpr hw
  have hB₁_eq : B₁ = (fun x : ℝ ↦ (x, w / (x - u) + v)) '' Set.Iio u := by
    ext ⟨x, y⟩
    simp only [B₁, Set.mem_ofPred, mem_hyperbolaSet_iff, Set.mem_image, Set.mem_Iio,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, hxu, _⟩
      refine ⟨x, hxu, rfl, ?_⟩
      have hne : x - u ≠ 0 := sub_ne_zero.mpr hxu.ne
      have hy_sub : y - v = w / (x - u) := eq_div_of_mul_eq hne (by linarith)
      linarith
    · rintro ⟨x', hx', rfl, rfl⟩
      have hxu : x' - u < 0 := sub_neg.mpr hx'
      refine ⟨?_, hx', by linarith [div_pos_of_neg_of_neg hw hxu]⟩
      have hne : x' - u ≠ 0 := hxu.ne
      calc (x' - u) * (w / (x' - u) + v - v) = (x' - u) * (w / (x' - u)) := by ring
        _ = w := mul_div_cancel₀ w hne
  have hB₂_eq : B₂ = (fun x : ℝ ↦ (x, w / (x - u) + v)) '' Set.Ioi u := by
    ext ⟨x, y⟩
    simp only [B₂, Set.mem_ofPred, mem_hyperbolaSet_iff, Set.mem_image, Set.mem_Ioi,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, hxu, _⟩
      refine ⟨x, hxu, rfl, ?_⟩
      have hne : x - u ≠ 0 := sub_ne_zero.mpr hxu.ne'
      have hy_sub : y - v = w / (x - u) := eq_div_of_mul_eq hne (by linarith)
      linarith
    · rintro ⟨x', hx', rfl, rfl⟩
      have hxu : 0 < x' - u := sub_pos.mpr hx'
      refine ⟨?_, hx', by linarith [div_neg_of_neg_of_pos hw hxu]⟩
      have hne : x' - u ≠ 0 := hxu.ne'
      calc (x' - u) * (w / (x' - u) + v - v) = (x' - u) * (w / (x' - u)) := by ring
        _ = w := mul_div_cancel₀ w hne
  have hconv : ConvexOn ℝ (Set.Iio u) (fun x ↦ w / (x - u) + v) := by
    have hc := (concaveOn_inv_shift_neg u (-v) hw').neg
    convert hc using 1
    ext x; simp only [Pi.neg_apply]; ring
  have hconc : ConcaveOn ℝ (Set.Ioi u) (fun x ↦ w / (x - u) + v) := by
    have hc := (convexOn_inv_shift_pos u (-v) hw').neg
    convert hc using 1
    ext x; simp only [Pi.neg_apply]; ring
  have hmono₁ : StrictMonoOn (fun x ↦ w / (x - u) + v) (Set.Iio u) := by
    intro x hx y hy hxy
    have := strictAntiOn_inv_shift_Iio u (-v) hw' hx hy hxy
    have h1 : (-w) / (x - u) + -v = -(w / (x - u) + v) := by ring
    have h2 : (-w) / (y - u) + -v = -(w / (y - u) + v) := by ring
    linarith
  have hmono₂ : StrictMonoOn (fun x ↦ w / (x - u) + v) (Set.Ioi u) := by
    intro x hx y hy hxy
    have := strictAntiOn_inv_shift_Ioi u (-v) hw' hx hy hxy
    have h1 : (-w) / (x - u) + -v = -(w / (x - u) + v) := by ring
    have h2 : (-w) / (y - u) + -v = -(w / (y - u) + v) := by ring
    linarith
  have hG_union : hyperbolaSet u v w = B₁ ∪ B₂ := by
    ext ⟨x, y⟩
    simp only [B₁, B₂, Set.mem_union, Set.mem_ofPred, mem_hyperbolaSet_iff]
    constructor
    · intro hxy
      rcases lt_trichotomy x u with hlt | rfl | hgt
      · left
        refine ⟨hxy, hlt, ?_⟩
        by_contra hy
        push Not at hy
        have : 0 ≤ (x - u) * (y - v) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        linarith
      · simp at hxy; linarith
      · right
        refine ⟨hxy, hgt, ?_⟩
        by_contra hy
        push Not at hy
        have : 0 ≤ (x - u) * (y - v) := mul_nonneg (by linarith) (by linarith)
        linarith
    · rintro (⟨hxy, _⟩ | ⟨hxy, _⟩) <;> exact hxy
  have hdisj : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    linarith [hp₁.2.1, hp₂.2.1]
  have hconn₁ : IsConnected B₁ := hB₁_eq ▸ isConnected_hyperbola_graph_Iio u v w
  have hconn₂ : IsConnected B₂ := hB₂_eq ▸ isConnected_hyperbola_graph_Ioi u v w
  have hU : IsOpen (Prod.fst ⁻¹' Set.Iio u : Set (ℝ × ℝ)) := isOpen_Iio.preimage continuous_fst
  have hV : IsOpen (Prod.fst ⁻¹' Set.Ioi u : Set (ℝ × ℝ)) := isOpen_Ioi.preimage continuous_fst
  have hUV : Disjoint (Prod.fst ⁻¹' Set.Iio u : Set (ℝ × ℝ)) (Prod.fst ⁻¹' Set.Ioi u) := by
    rw [Set.disjoint_left]
    intro p hpU hpV
    exact lt_asymm hpU hpV
  have hcomp₁ : ∀ p ∈ B₁, connectedComponentIn (hyperbolaSet u v w) p = B₁ :=
    connectedComponentIn_eq_left_of_union hG_union hconn₁ hU hV
      (fun _ hp ↦ hp.2.1) (fun _ hp ↦ hp.2.1) hUV
  have hcomp₂ : ∀ p ∈ B₂, connectedComponentIn (hyperbolaSet u v w) p = B₂ :=
    connectedComponentIn_eq_left_of_union (hG_union.trans (Set.union_comm B₁ B₂)) hconn₂ hV hU
      (fun _ hp ↦ hp.2.1) (fun _ hp ↦ hp.2.1) hUV.symm
  exact ⟨hG_union, hdisj, hconn₁, hconn₂, hconv, hconc, hmono₁, hmono₂, hcomp₁, hcomp₂⟩

/-- If $w \neq 0$ and at least one of the asymptote coordinates $u, v$ lies outside $(0, 1)$, then
only one branch of the hyperbola $(x - u)(y - v) = w$ can intersect the unit square $[0, 1]^2$. -/
theorem hyperbolaSet_unitSquare_single_branch {u v w : ℝ} (hw : w ≠ 0)
    (huv : u ∉ Set.Ioo (0 : ℝ) 1 ∨ v ∉ Set.Ioo (0 : ℝ) 1) :
    (∀ p ∈ hyperbolaSet u v w ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1), u < p.1) ∨
      (∀ p ∈ hyperbolaSet u v w ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1), p.1 < u) := by
  have hne : ∀ p ∈ hyperbolaSet u v w, p.1 ≠ u ∧ p.2 ≠ v := by
    intro p hp
    rw [mem_hyperbolaSet_iff] at hp
    constructor
    · intro h; rw [h, sub_self, zero_mul] at hp; exact hw hp.symm
    · intro h; rw [h, sub_self, mul_zero] at hp; exact hw hp.symm
  rcases huv with hu | hv
  · simp only [Set.mem_Ioo, not_and_or, not_lt] at hu
    rcases hu with hu0 | hu1
    · left
      intro p hp
      have h0 : 0 ≤ p.1 := hp.2.1.1
      have hne1 : p.1 ≠ u := (hne p hp.1).1
      exact lt_of_le_of_ne (le_trans hu0 h0) hne1.symm
    · right
      intro p hp
      have h1 : p.1 ≤ 1 := hp.2.1.2
      have hne1 : p.1 ≠ u := (hne p hp.1).1
      exact lt_of_le_of_ne (le_trans h1 hu1) hne1
  · simp only [Set.mem_Ioo, not_and_or, not_lt] at hv
    rcases lt_or_gt_of_ne hw with hwneg | hwpos
    · rcases hv with hv0 | hv1
      · right
        intro p hp
        have hy : v < p.2 := lt_of_le_of_ne (le_trans hv0 hp.2.2.1) (hne p hp.1).2.symm
        have heq : (p.1 - u) * (p.2 - v) = w := hp.1
        by_contra h
        push Not at h
        have : 0 ≤ (p.1 - u) * (p.2 - v) := mul_nonneg (by linarith) (by linarith)
        linarith
      · left
        intro p hp
        have hy : p.2 < v := lt_of_le_of_ne (le_trans hp.2.2.2 hv1) (hne p hp.1).2
        have heq : (p.1 - u) * (p.2 - v) = w := hp.1
        by_contra h
        push Not at h
        have : 0 ≤ (p.1 - u) * (p.2 - v) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        linarith
    · rcases hv with hv0 | hv1
      · left
        intro p hp
        have hy : v < p.2 := lt_of_le_of_ne (le_trans hv0 hp.2.2.1) (hne p hp.1).2.symm
        have heq : (p.1 - u) * (p.2 - v) = w := hp.1
        by_contra h
        push Not at h
        have : (p.1 - u) * (p.2 - v) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        linarith
      · right
        intro p hp
        have hy : p.2 < v := lt_of_le_of_ne (le_trans hp.2.2.2 hv1) (hne p hp.1).2
        have heq : (p.1 - u) * (p.2 - v) = w := hp.1
        by_contra h
        push Not at h
        have : (p.1 - u) * (p.2 - v) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith

end

end Papers.arxiv_2410_14163
