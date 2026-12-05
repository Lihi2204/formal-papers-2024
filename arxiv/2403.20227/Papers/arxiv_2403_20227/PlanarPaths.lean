module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Vu Vinh Huy Khoa, Juan
   Enrique Martínez-Legaz, Boris S. Mordukhovich, "Relationships between Global and Local
   Monotonicity of Operators", arXiv:2403.20227, https://arxiv.org/abs/2403.20227. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_20227/README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact

/-!
# Planar Paths with Local Quadrant Comparability

This module develops the extremality, local monotonicity equivalence, and componentwise global
monotonicity theory for injective continuous planar paths $\varphi : [0, 1] \to \mathbb{R}^2$
whose nearby points are comparable with respect to the nonnegative quadrant $\mathbb{R}^2_+$,
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_20227.nonnegQuadrant`: the planar nonnegative quadrant
  $\mathbb{R}^2_+ = \{(x, y) \in \mathbb{R}^2 \mid 0 \le x \wedge 0 \le y\}$.
* `Papers.arxiv_2403_20227.HasLocalQuadrantOrderAt`: local quadrant comparability of a path
  $\varphi$ on $[0, 1]$ around a parameter $\bar{t}$.
* `Papers.arxiv_2403_20227.HasLocalQuadrantOrder`: local quadrant comparability of $\varphi$
  around every $\bar{t} \in [0, 1]$.
* `Papers.arxiv_2403_20227.planar_path_extremal_of_fst_lt`: endpoint extremality and one-sided
  quadrant localization for injective continuous paths with $\varphi_1(0) < \varphi_1(1)$.
* `Papers.arxiv_2403_20227.planar_path_fst_const_of_fst_eq`: constancy of the first coordinate
  on $[0, 1]$ when $\varphi_1(0) = \varphi_1(1)$.
* `Papers.arxiv_2403_20227.hasLocalQuadrantOrderAt_iff_locallyMonotone_image`: equivalence
  between local quadrant comparability around $\bar{t} \in [0, 1]$ and local monotonicity of the
  arc image $\varphi([0, 1])$ around $\varphi(\bar{t})$.
* `Papers.arxiv_2403_20227.planar_path_components_monotone`: global monotonicity (nondecreasing
  or nonincreasing) of both coordinate functions $\varphi_1$ and $\varphi_2$ on $[0, 1]$.
* `Papers.arxiv_2403_20227.parabola_planar_path_example`: non-vacuity witness verifying all
  hypotheses on the nonlinear planar arc $t \mapsto (t, t^2)$.

## Source correspondence

* Section 4 (`arXiv:2403.20227`): planar path preliminaries for univariate
  set-valued monotone operators.
* Local quadrant order: `Papers.arxiv_2403_20227.HasLocalQuadrantOrderAt`,
  `Papers.arxiv_2403_20227.HasLocalQuadrantOrder`.
* Proposition 4.1:
  `Papers.arxiv_2403_20227.planar_path_extremal_of_fst_lt`,
  `Papers.arxiv_2403_20227.planar_path_fst_const_of_fst_eq`.
* Proposition 4.2:
  `Papers.arxiv_2403_20227.hasLocalQuadrantOrderAt_iff_locallyMonotone_image`.
* Proposition 4.3:
  `Papers.arxiv_2403_20227.planar_path_components_monotone`.
-/

@[expose] public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2403_20227

/-! ### Planar nonnegative quadrant and pointwise shifts -/

/-- The nonnegative quadrant $\mathbb{R}^2_+ = \{p \in \mathbb{R} \times \mathbb{R} \mid
0 \le p_1 \wedge 0 \le p_2\}$. -/
def nonnegQuadrant : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

theorem nonnegQuadrant_def :
    nonnegQuadrant = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
  rfl

@[simp, grind =]
theorem mem_nonnegQuadrant_iff {p : ℝ × ℝ} :
    p ∈ nonnegQuadrant ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 :=
  Iff.rfl

/-- The origin $(0, 0)$ belongs to the nonnegative quadrant $\mathbb{R}^2_+$. -/
theorem zero_mem_nonnegQuadrant : (0 : ℝ × ℝ) ∈ nonnegQuadrant :=
  ⟨le_rfl, le_rfl⟩

/-- A point $p \in \mathbb{R}^2$ belongs to $\{q\} + \mathbb{R}^2_+$ if and only if $q$ is
coordinatewise at most $p$. -/
@[grind =]
theorem mem_singleton_add_nonnegQuadrant_iff {p q : ℝ × ℝ} :
    p ∈ ({q} : Set (ℝ × ℝ)) + nonnegQuadrant ↔ q.1 ≤ p.1 ∧ q.2 ≤ p.2 := by
  rw [Set.singleton_add, Set.mem_image]
  constructor
  · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
    exact ⟨le_add_of_nonneg_right hr1, le_add_of_nonneg_right hr2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p - q, ⟨sub_nonneg.mpr h1, sub_nonneg.mpr h2⟩, add_sub_cancel q p⟩

/-- A point $p \in \mathbb{R}^2$ belongs to $\{q\} - \mathbb{R}^2_+$ if and only if $p$ is
coordinatewise at most $q$. -/
@[grind =]
theorem mem_singleton_sub_nonnegQuadrant_iff {p q : ℝ × ℝ} :
    p ∈ ({q} : Set (ℝ × ℝ)) - nonnegQuadrant ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  rw [Set.singleton_sub, Set.mem_image]
  constructor
  · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
    exact ⟨sub_le_self q.1 hr1, sub_le_self q.2 hr2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q - p, ⟨sub_nonneg.mpr h1, sub_nonneg.mpr h2⟩, sub_sub_cancel q p⟩

/-- Membership in $(\{q\} - \mathbb{R}^2_+) \cup (\{q\} + \mathbb{R}^2_+)$ is equivalent to
nonnegativity of the coordinate-difference product $(p_1 - q_1)(p_2 - q_2)$. -/
@[grind =]
theorem mem_quadrant_union_iff_mul_nonneg {p q : ℝ × ℝ} :
    p ∈ (({q} : Set (ℝ × ℝ)) - nonnegQuadrant) ∪ (({q} : Set (ℝ × ℝ)) + nonnegQuadrant) ↔
      0 ≤ (p.1 - q.1) * (p.2 - q.2) := by
  rw [Set.mem_union, mem_singleton_sub_nonnegQuadrant_iff,
    mem_singleton_add_nonnegQuadrant_iff, mul_nonneg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨sub_nonpos.mpr h1, sub_nonpos.mpr h2⟩
    · exact Or.inl ⟨sub_nonneg.mpr h1, sub_nonneg.mpr h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨sub_nonneg.mp h1, sub_nonneg.mp h2⟩
    · exact Or.inl ⟨sub_nonpos.mp h1, sub_nonpos.mp h2⟩

/-! ### Local quadrant comparability along a planar path -/

/-- A planar path $\varphi : \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ has local quadrant
order at $\bar{t}$ if for all parameters $s, t \in [0, 1]$ sufficiently close to $\bar{t}$,
$\varphi(s) \in (\{\varphi(t)\} - \mathbb{R}^2_+) \cup (\{\varphi(t)\} + \mathbb{R}^2_+)$. -/
def HasLocalQuadrantOrderAt (φ : ℝ → ℝ × ℝ) (tBar : ℝ) : Prop :=
  ∃ ε > (0 : ℝ), ∀ ⦃s : ℝ⦄, s ∈ Set.Icc 0 1 → |s - tBar| < ε →
    ∀ ⦃t : ℝ⦄, t ∈ Set.Icc 0 1 → |t - tBar| < ε →
      φ s ∈ (({φ t} : Set (ℝ × ℝ)) - nonnegQuadrant) ∪
        (({φ t} : Set (ℝ × ℝ)) + nonnegQuadrant)

theorem hasLocalQuadrantOrderAt_def (φ : ℝ → ℝ × ℝ) (tBar : ℝ) :
    HasLocalQuadrantOrderAt φ tBar =
      ∃ ε > (0 : ℝ), ∀ ⦃s : ℝ⦄, s ∈ Set.Icc 0 1 → |s - tBar| < ε →
        ∀ ⦃t : ℝ⦄, t ∈ Set.Icc 0 1 → |t - tBar| < ε →
          φ s ∈ (({φ t} : Set (ℝ × ℝ)) - nonnegQuadrant) ∪
            (({φ t} : Set (ℝ × ℝ)) + nonnegQuadrant) :=
  rfl

@[simp, grind =]
theorem hasLocalQuadrantOrderAt_iff {φ : ℝ → ℝ × ℝ} {tBar : ℝ} :
    HasLocalQuadrantOrderAt φ tBar ↔
      ∃ ε > (0 : ℝ), ∀ ⦃s : ℝ⦄, s ∈ Set.Icc 0 1 → |s - tBar| < ε →
        ∀ ⦃t : ℝ⦄, t ∈ Set.Icc 0 1 → |t - tBar| < ε →
          φ s ∈ (({φ t} : Set (ℝ × ℝ)) - nonnegQuadrant) ∪
            (({φ t} : Set (ℝ × ℝ)) + nonnegQuadrant) :=
  Iff.rfl

/-- Filter characterization of `HasLocalQuadrantOrderAt` using the product neighborhood filter on
$[0, 1] \times [0, 1]$ around $(\bar{t}, \bar{t})$. -/
theorem hasLocalQuadrantOrderAt_iff_eventually {φ : ℝ → ℝ × ℝ} {tBar : ℝ} :
    HasLocalQuadrantOrderAt φ tBar ↔
      ∀ᶠ p : ℝ × ℝ in 𝓝[Set.Icc 0 1] tBar ×ˢ 𝓝[Set.Icc 0 1] tBar,
        φ p.1 ∈ (({φ p.2} : Set (ℝ × ℝ)) - nonnegQuadrant) ∪
          (({φ p.2} : Set (ℝ × ℝ)) + nonnegQuadrant) := by
  rw [hasLocalQuadrantOrderAt_iff, Filter.eventually_prod_iff]
  constructor
  · rintro ⟨ε, hε, H⟩
    have hmem : ∀ᶠ s in 𝓝[Set.Icc 0 1] tBar, s ∈ Set.Icc (0 : ℝ) 1 ∧ |s - tBar| < ε := by
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
      refine ⟨ε, hε, fun s ⟨hdist, hs⟩ ↦ ⟨hs, ?_⟩⟩
      simpa only [Metric.mem_ball, Real.dist_eq] using hdist
    exact ⟨_, hmem, _, hmem, fun {s} hs {t} ht ↦ H hs.1 hs.2 ht.1 ht.2⟩
  · rintro ⟨pa, hpa, pb, hpb, H⟩
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hpa hpb
    rcases hpa with ⟨ε₁, hε₁, ha⟩
    rcases hpb with ⟨ε₂, hε₂, hb⟩
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s hs hds t ht hdt ↦ ?_⟩
    have hsa : pa s := ha ⟨by
      simpa only [Metric.mem_ball, Real.dist_eq] using lt_of_lt_of_le hds (min_le_left _ _), hs⟩
    have htb : pb t := hb ⟨by
      simpa only [Metric.mem_ball, Real.dist_eq] using lt_of_lt_of_le hdt (min_le_right _ _), ht⟩
    exact H hsa htb

/-- A planar path $\varphi$ has local quadrant order on $[0, 1]$ if it satisfies
`HasLocalQuadrantOrderAt φ tBar` at every $\bar{t} \in [0, 1]$. -/
def HasLocalQuadrantOrder (φ : ℝ → ℝ × ℝ) : Prop :=
  ∀ tBar ∈ Set.Icc (0 : ℝ) 1, HasLocalQuadrantOrderAt φ tBar

theorem hasLocalQuadrantOrder_def (φ : ℝ → ℝ × ℝ) :
    HasLocalQuadrantOrder φ = ∀ tBar ∈ Set.Icc (0 : ℝ) 1, HasLocalQuadrantOrderAt φ tBar :=
  rfl

@[simp, grind =]
theorem hasLocalQuadrantOrder_iff {φ : ℝ → ℝ × ℝ} :
    HasLocalQuadrantOrder φ ↔ ∀ tBar ∈ Set.Icc (0 : ℝ) 1, HasLocalQuadrantOrderAt φ tBar :=
  Iff.rfl

/-! ### Reparametrization and coordinate symmetries -/

/-- Pointwise negation of a planar path preserves `HasLocalQuadrantOrderAt`. -/
theorem HasLocalQuadrantOrderAt.neg {φ : ℝ → ℝ × ℝ} {tBar : ℝ}
    (h : HasLocalQuadrantOrderAt φ tBar) :
    HasLocalQuadrantOrderAt (fun t ↦ -φ t) tBar := by
  rcases h with ⟨ε, hε, H⟩
  refine ⟨ε, hε, fun s hs hds t ht hdt ↦ ?_⟩
  rw [mem_quadrant_union_iff_mul_nonneg]
  have hst := (mem_quadrant_union_iff_mul_nonneg).mp (H hs hds ht hdt)
  have heq : (-(φ s).1 - -(φ t).1) * (-(φ s).2 - -(φ t).2) =
      ((φ s).1 - (φ t).1) * ((φ s).2 - (φ t).2) := by ring
  change 0 ≤ (-(φ s).1 - -(φ t).1) * (-(φ s).2 - -(φ t).2)
  rw [heq]
  exact hst

/-- Pointwise negation of a planar path preserves `HasLocalQuadrantOrder`. -/
theorem HasLocalQuadrantOrder.neg {φ : ℝ → ℝ × ℝ} (h : HasLocalQuadrantOrder φ) :
    HasLocalQuadrantOrder (fun t ↦ -φ t) :=
  fun tBar htBar ↦ (h tBar htBar).neg

/-- Swapping coordinates of a planar path preserves `HasLocalQuadrantOrderAt`. -/
theorem HasLocalQuadrantOrderAt.swap {φ : ℝ → ℝ × ℝ} {tBar : ℝ}
    (h : HasLocalQuadrantOrderAt φ tBar) :
    HasLocalQuadrantOrderAt (fun t ↦ Prod.swap (φ t)) tBar := by
  rcases h with ⟨ε, hε, H⟩
  refine ⟨ε, hε, fun s hs hds t ht hdt ↦ ?_⟩
  rw [mem_quadrant_union_iff_mul_nonneg]
  have hst := (mem_quadrant_union_iff_mul_nonneg).mp (H hs hds ht hdt)
  simpa only [Prod.fst_swap, Prod.snd_swap, mul_comm] using hst

/-- Swapping coordinates of a planar path preserves `HasLocalQuadrantOrder`. -/
theorem HasLocalQuadrantOrder.swap {φ : ℝ → ℝ × ℝ} (h : HasLocalQuadrantOrder φ) :
    HasLocalQuadrantOrder (fun t ↦ Prod.swap (φ t)) :=
  fun tBar htBar ↦ (h tBar htBar).swap

/-- Negating and swapping coordinates $t \mapsto (-\varphi_2(t), -\varphi_1(t))$ preserves
`HasLocalQuadrantOrderAt`. -/
theorem HasLocalQuadrantOrderAt.neg_swap {φ : ℝ → ℝ × ℝ} {tBar : ℝ}
    (h : HasLocalQuadrantOrderAt φ tBar) :
    HasLocalQuadrantOrderAt (fun t ↦ (-(φ t).2, -(φ t).1)) tBar :=
  h.swap.neg

/-- Negating and swapping coordinates $t \mapsto (-\varphi_2(t), -\varphi_1(t))$ preserves
`HasLocalQuadrantOrder`. -/
theorem HasLocalQuadrantOrder.neg_swap {φ : ℝ → ℝ × ℝ} (h : HasLocalQuadrantOrder φ) :
    HasLocalQuadrantOrder (fun t ↦ (-(φ t).2, -(φ t).1)) :=
  fun tBar htBar ↦ (h tBar htBar).neg_swap

/-- Time reversal $t \mapsto \varphi(1 - t)$ transports `HasLocalQuadrantOrderAt` from
$1 - \bar{t}$ to $\bar{t}$. -/
theorem HasLocalQuadrantOrderAt.comp_one_sub {φ : ℝ → ℝ × ℝ} {tBar : ℝ}
    (h : HasLocalQuadrantOrderAt φ (1 - tBar)) :
    HasLocalQuadrantOrderAt (fun t ↦ φ (1 - t)) tBar := by
  rcases h with ⟨ε, hε, H⟩
  refine ⟨ε, hε, fun s hs hds t ht hdt ↦ ?_⟩
  have hs' : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have hds' : |(1 - s) - (1 - tBar)| < ε := by
    have : (1 - s) - (1 - tBar) = -(s - tBar) := by ring
    rwa [this, abs_neg]
  have hdt' : |(1 - t) - (1 - tBar)| < ε := by
    have : (1 - t) - (1 - tBar) = -(t - tBar) := by ring
    rwa [this, abs_neg]
  exact H hs' hds' ht' hdt'

/-- Time reversal $t \mapsto \varphi(1 - t)$ preserves `HasLocalQuadrantOrder` on $[0, 1]$. -/
theorem HasLocalQuadrantOrder.comp_one_sub {φ : ℝ → ℝ × ℝ} (h : HasLocalQuadrantOrder φ) :
    HasLocalQuadrantOrder (fun t ↦ φ (1 - t)) := by
  intro tBar htBar
  exact (h (1 - tBar) ⟨sub_nonneg.mpr htBar.2, sub_le_self 1 htBar.1⟩).comp_one_sub

private lemma continuousOn_comp_one_sub_Icc {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1)) :
    ContinuousOn (fun t ↦ φ (1 - t)) (Set.Icc 0 1) :=
  hcont.comp (continuous_const.sub continuous_id).continuousOn
    (fun _ ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩)

private lemma injOn_comp_one_sub_Icc {φ : ℝ → ℝ × ℝ}
    (hinj : Set.InjOn φ (Set.Icc 0 1)) :
    Set.InjOn (fun t ↦ φ (1 - t)) (Set.Icc 0 1) := by
  intro s hs t ht hEq
  have hsub : 1 - s = 1 - t :=
    hinj ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩
      ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩ hEq
  linarith

private lemma continuousOn_comp_mul_Icc {φ : ℝ → ℝ × ℝ} {t₂ : ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1)) (ht₂_pos : 0 < t₂) (ht₂_le : t₂ ≤ 1) :
    ContinuousOn (fun t ↦ φ (t₂ * t)) (Set.Icc 0 1) :=
  hcont.comp (continuous_const.mul continuous_id).continuousOn
    (fun _ ht ↦ ⟨mul_nonneg ht₂_pos.le ht.1, (mul_le_of_le_one_left ht.1 ht₂_le).trans ht.2⟩)

private lemma injOn_comp_mul_Icc {φ : ℝ → ℝ × ℝ} {t₂ : ℝ}
    (hinj : Set.InjOn φ (Set.Icc 0 1)) (ht₂_pos : 0 < t₂) (ht₂_le : t₂ ≤ 1) :
    Set.InjOn (fun t ↦ φ (t₂ * t)) (Set.Icc 0 1) := by
  intro s hs t ht hEq
  have hmul : t₂ * s = t₂ * t :=
    hinj ⟨mul_nonneg ht₂_pos.le hs.1, (mul_le_of_le_one_left hs.1 ht₂_le).trans hs.2⟩
      ⟨mul_nonneg ht₂_pos.le ht.1, (mul_le_of_le_one_left ht.1 ht₂_le).trans ht.2⟩ hEq
  exact mul_left_cancel₀ ht₂_pos.ne' hmul

/-- Subinterval scaling $t \mapsto \varphi(t_2 t)$ for $0 < t_2 \le 1$ preserves
`HasLocalQuadrantOrder` on $[0, 1]$. -/
theorem HasLocalQuadrantOrder.comp_mul {φ : ℝ → ℝ × ℝ} {t₂ : ℝ}
    (h : HasLocalQuadrantOrder φ) (ht₂_pos : 0 < t₂) (ht₂_le : t₂ ≤ 1) :
    HasLocalQuadrantOrder (fun t ↦ φ (t₂ * t)) := by
  intro tBar htBar
  have htBar' : t₂ * tBar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ht₂_pos.le htBar.1, (mul_le_of_le_one_left htBar.1 ht₂_le).trans htBar.2⟩
  rcases h (t₂ * tBar) htBar' with ⟨ε, hε, H⟩
  refine ⟨ε / t₂, div_pos hε ht₂_pos, fun s hs hds t ht hdt ↦ ?_⟩
  have hs' : t₂ * s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ht₂_pos.le hs.1, (mul_le_of_le_one_left hs.1 ht₂_le).trans hs.2⟩
  have ht' : t₂ * t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ht₂_pos.le ht.1, (mul_le_of_le_one_left ht.1 ht₂_le).trans ht.2⟩
  have hds' : |t₂ * s - t₂ * tBar| < ε := by
    rw [← mul_sub, abs_mul, abs_of_pos ht₂_pos]
    exact (lt_div_iff₀' ht₂_pos).mp hds
  have hdt' : |t₂ * t - t₂ * tBar| < ε := by
    rw [← mul_sub, abs_mul, abs_of_pos ht₂_pos]
    exact (lt_div_iff₀' ht₂_pos).mp hdt
  exact H hs' hds' ht' hdt'

/-! ### Endpoint extremality and constancy (Proposition 4.1) -/

private lemma exists_lexMin_on_Icc {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1)) :
    ∃ t₁ ∈ Set.Icc (0 : ℝ) 1,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (φ t₁).1 ≤ (φ t).1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, (φ t).1 = (φ t₁).1 → (φ t₁).2 ≤ (φ t).2) := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  have hf₁ : ContinuousOn (fun t ↦ (φ t).1) (Set.Icc 0 1) :=
    continuous_fst.comp_continuousOn hcont
  obtain ⟨t₀, ht₀, hmin₁⟩ := isCompact_Icc.exists_isMinOn hne hf₁
  let K₁ : Set ℝ := Set.Icc 0 1 ∩ (fun t ↦ (φ t).1) ⁻¹' {(φ t₀).1}
  have hK₁_closed : IsClosed K₁ :=
    hf₁.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hK₁_compact : IsCompact K₁ :=
    isCompact_Icc.of_isClosed_subset hK₁_closed Set.inter_subset_left
  have hK₁_ne : K₁.Nonempty := ⟨t₀, ht₀, rfl⟩
  have hf₂ : ContinuousOn (fun t ↦ (φ t).2) K₁ :=
    (continuous_snd.comp_continuousOn hcont).mono Set.inter_subset_left
  obtain ⟨t₁, ⟨ht₁, ht₁_eq⟩, hmin₂⟩ := hK₁_compact.exists_isMinOn hK₁_ne hf₂
  change (φ t₁).1 = (φ t₀).1 at ht₁_eq
  refine ⟨t₁, ht₁, fun t ht ↦ ?_, fun t ht hEq ↦ ?_⟩
  · rw [ht₁_eq]
    exact hmin₁ ht
  · exact hmin₂ ⟨ht, hEq.trans ht₁_eq⟩

private lemma lexMin_coord_le_of_mem_quadrant_union {p q : ℝ × ℝ}
    (h1 : p.1 ≤ q.1) (h2 : q.1 = p.1 → p.2 ≤ q.2)
    (hmem : p ∈ (({q} : Set (ℝ × ℝ)) - nonnegQuadrant) ∪
      (({q} : Set (ℝ × ℝ)) + nonnegQuadrant)) :
    p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  rw [Set.mem_union, mem_singleton_sub_nonnegQuadrant_iff,
    mem_singleton_add_nonnegQuadrant_iff] at hmem
  rcases hmem with hsub | hadd
  · exact hsub
  · exact ⟨h1, h2 (le_antisymm hadd.1 h1)⟩

private lemma eq_of_mem_quadrant_union_of_sum_sub_eq_zero {p q : ℝ × ℝ}
    (hmem : p ∈ (({q} : Set (ℝ × ℝ)) - nonnegQuadrant) ∪
      (({q} : Set (ℝ × ℝ)) + nonnegQuadrant))
    (hsum : (p.1 - q.1) + (p.2 - q.2) = 0) :
    p = q := by
  rw [Set.mem_union, mem_singleton_sub_nonnegQuadrant_iff,
    mem_singleton_add_nonnegQuadrant_iff] at hmem
  rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact Prod.ext (by linarith) (by linarith)

private lemma sum_sub_lt_zero_of_coord_le_of_ne {p q : ℝ × ℝ}
    (hle : p.1 ≤ q.1 ∧ p.2 ≤ q.2) (hne : p ≠ q) :
    (p.1 - q.1) + (p.2 - q.2) < 0 := by
  rcases hle with ⟨h1, h2⟩
  by_contra hnot
  apply hne
  exact Prod.ext (by linarith) (by linarith)

private lemma not_mem_Ioo_of_lexMin {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hmin₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, (φ t₁).1 ≤ (φ t).1)
    (hmin₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, (φ t).1 = (φ t₁).1 → (φ t₁).2 ≤ (φ t).2) :
    False := by
  rcases hloc t₁ ⟨ht₁.1.le, ht₁.2.le⟩ with ⟨δ, hδ, H⟩
  let ε : ℝ := min (δ / 2) (min (t₁ / 2) ((1 - t₁) / 2))
  have hε_pos : 0 < ε :=
    lt_min (half_pos hδ) (lt_min (half_pos ht₁.1) (half_pos (sub_pos.mpr ht₁.2)))
  have hε_lt_δ : ε < δ :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hε_le_t₁ : ε ≤ t₁ / 2 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le_one : ε ≤ (1 - t₁) / 2 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hsub_Icc : Set.Icc (t₁ - ε) (t₁ + ε) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun s hs ↦ ⟨by linarith [hs.1, ht₁.1], by linarith [hs.2, ht₁.2]⟩
  have hnear : ∀ ⦃s : ℝ⦄, s ∈ Set.Icc (t₁ - ε) (t₁ + ε) →
      ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (t₁ - ε) (t₁ + ε) →
        φ s ∈ (({φ t} : Set (ℝ × ℝ)) - nonnegQuadrant) ∪
          (({φ t} : Set (ℝ × ℝ)) + nonnegQuadrant) := by
    intro s hs t ht
    have hds : |s - t₁| < δ := by
      rw [abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdt : |t - t₁| < δ := by
      rw [abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact H (hsub_Icc hs) hds (hsub_Icc ht) hdt
  have hm_mem : t₁ - ε ∈ Set.Icc (t₁ - ε) (t₁ + ε) := ⟨le_rfl, by linarith⟩
  have hc_mem : t₁ ∈ Set.Icc (t₁ - ε) (t₁ + ε) := ⟨by linarith, by linarith⟩
  have hp_mem : t₁ + ε ∈ Set.Icc (t₁ - ε) (t₁ + ε) := ⟨by linarith, le_rfl⟩
  have hb_le_a : (φ t₁).1 ≤ (φ (t₁ - ε)).1 ∧ (φ t₁).2 ≤ (φ (t₁ - ε)).2 :=
    lexMin_coord_le_of_mem_quadrant_union (hmin₁ _ (hsub_Icc hm_mem))
      (hmin₂ _ (hsub_Icc hm_mem)) (hnear hc_mem hm_mem)
  have hb_le_c : (φ t₁).1 ≤ (φ (t₁ + ε)).1 ∧ (φ t₁).2 ≤ (φ (t₁ + ε)).2 :=
    lexMin_coord_le_of_mem_quadrant_union (hmin₁ _ (hsub_Icc hp_mem))
      (hmin₂ _ (hsub_Icc hp_mem)) (hnear hc_mem hp_mem)
  have hba_ne : φ t₁ ≠ φ (t₁ - ε) := fun hEq ↦ by
    have := hinj (hsub_Icc hc_mem) (hsub_Icc hm_mem) hEq
    linarith
  have hbc_ne : φ t₁ ≠ φ (t₁ + ε) := fun hEq ↦ by
    have := hinj (hsub_Icc hc_mem) (hsub_Icc hp_mem) hEq
    linarith
  have hac_ne : φ (t₁ - ε) ≠ φ (t₁ + ε) := fun hEq ↦ by
    have := hinj (hsub_Icc hm_mem) (hsub_Icc hp_mem) hEq
    linarith
  have hac_comp := hnear hm_mem hp_mem
  rw [Set.mem_union, mem_singleton_sub_nonnegQuadrant_iff,
    mem_singleton_add_nonnegQuadrant_iff] at hac_comp
  rcases hac_comp with hac_le | hca_le
  · let L : ℝ → ℝ := fun t ↦ ((φ t).1 - (φ (t₁ - ε)).1) + ((φ t).2 - (φ (t₁ - ε)).2)
    have hL_cont : ContinuousOn L (Set.Icc t₁ (t₁ + ε)) := by
      have hφ_sub : ContinuousOn φ (Set.Icc t₁ (t₁ + ε)) :=
        hcont.mono (fun s hs ↦ hsub_Icc ⟨by linarith [hs.1], hs.2⟩)
      exact ((continuous_fst.comp_continuousOn hφ_sub).sub continuousOn_const).add
        ((continuous_snd.comp_continuousOn hφ_sub).sub continuousOn_const)
    have hLt₁ : L t₁ < 0 := sum_sub_lt_zero_of_coord_le_of_ne hb_le_a hba_ne
    have hLt₁ε : 0 < L (t₁ + ε) := by
      have := sum_sub_lt_zero_of_coord_le_of_ne hac_le hac_ne
      dsimp only [L]
      linarith
    obtain ⟨tTilde, htTilde, hL0⟩ :=
      intermediate_value_Icc (by linarith : t₁ ≤ t₁ + ε) hL_cont ⟨hLt₁.le, hLt₁ε.le⟩
    have htTilde_mem : tTilde ∈ Set.Icc (t₁ - ε) (t₁ + ε) :=
      ⟨by linarith [htTilde.1], htTilde.2⟩
    have hEq_φ : φ tTilde = φ (t₁ - ε) :=
      eq_of_mem_quadrant_union_of_sum_sub_eq_zero (hnear htTilde_mem hm_mem) hL0
    have hEq_t : tTilde = t₁ - ε :=
      hinj (hsub_Icc htTilde_mem) (hsub_Icc hm_mem) hEq_φ
    linarith [htTilde.1]
  · let L' : ℝ → ℝ := fun t ↦ ((φ t).1 - (φ (t₁ + ε)).1) + ((φ t).2 - (φ (t₁ + ε)).2)
    have hL'_cont : ContinuousOn L' (Set.Icc (t₁ - ε) t₁) := by
      have hφ_sub : ContinuousOn φ (Set.Icc (t₁ - ε) t₁) :=
        hcont.mono (fun s hs ↦ hsub_Icc ⟨hs.1, by linarith [hs.2]⟩)
      exact ((continuous_fst.comp_continuousOn hφ_sub).sub continuousOn_const).add
        ((continuous_snd.comp_continuousOn hφ_sub).sub continuousOn_const)
    have hL't₁ : L' t₁ < 0 := sum_sub_lt_zero_of_coord_le_of_ne hb_le_c hbc_ne
    have hL't₁ε : 0 < L' (t₁ - ε) := by
      have := sum_sub_lt_zero_of_coord_le_of_ne hca_le hac_ne.symm
      dsimp only [L']
      linarith
    obtain ⟨tTilde, htTilde, hL'0⟩ :=
      intermediate_value_Icc' (by linarith : t₁ - ε ≤ t₁) hL'_cont ⟨hL't₁.le, hL't₁ε.le⟩
    have htTilde_mem : tTilde ∈ Set.Icc (t₁ - ε) (t₁ + ε) :=
      ⟨htTilde.1, by linarith [htTilde.2]⟩
    have hEq_φ : φ tTilde = φ (t₁ + ε) :=
      eq_of_mem_quadrant_union_of_sum_sub_eq_zero (hnear htTilde_mem hp_mem) hL'0
    have hEq_t : tTilde = t₁ + ε :=
      hinj (hsub_Icc htTilde_mem) (hsub_Icc hp_mem) hEq_φ
    linarith [htTilde.2]

private lemma fst_zero_le_and_eventually_add_of_fst_lt {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ)
    (h01 : (φ 0).1 < (φ 1).1) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (φ 0).1 ≤ (φ t).1) ∧
      (∀ᶠ t in 𝓝[Set.Ioc 0 1] 0, φ t ∈ ({φ 0} : Set (ℝ × ℝ)) + nonnegQuadrant) := by
  obtain ⟨t₁, ht₁, hmin₁, hmin₂⟩ := exists_lexMin_on_Icc hcont
  have ht₁_ne_one : t₁ ≠ 1 := by
    intro h1
    subst h1
    exact lt_irrefl _ (lt_of_le_of_lt (hmin₁ 0 ⟨le_rfl, zero_le_one⟩) h01)
  have ht₁_lt_one : t₁ < 1 := lt_of_le_of_ne ht₁.2 ht₁_ne_one
  have ht₁_eq_zero : t₁ = 0 := by
    by_contra hne0
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1 (Ne.symm hne0)
    exact not_mem_Ioo_of_lexMin hcont hinj hloc ⟨ht₁_pos, ht₁_lt_one⟩ hmin₁ hmin₂
  subst ht₁_eq_zero
  refine ⟨hmin₁, ?_⟩
  rcases hloc 0 ⟨le_rfl, zero_le_one⟩ with ⟨ε, hε, H⟩
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
  refine ⟨ε, hε, fun t ⟨hdist, ht⟩ ↦ ?_⟩
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hdt : |t - 0| < ε := by simpa only [Metric.mem_ball, Real.dist_eq] using hdist
  have hd0 : |(0 : ℝ) - 0| < ε := by simpa only [sub_self, abs_zero] using hε
  have hmem := H ⟨le_rfl, zero_le_one⟩ hd0 ht_Icc hdt
  have hle := lexMin_coord_le_of_mem_quadrant_union (hmin₁ t ht_Icc) (hmin₂ t ht_Icc) hmem
  exact (mem_singleton_add_nonnegQuadrant_iff).mpr hle

/-- If $\varphi$ is an injective continuous planar path on $[0, 1]$ with local quadrant order and
$\varphi_1(0) < \varphi_1(1)$, then $\varphi_1(0) \le \varphi_1(t)$ for every $t \in [0, 1]$. -/
theorem planar_path_fst_zero_le_of_fst_lt {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ)
    (h01 : (φ 0).1 < (φ 1).1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (φ 0).1 ≤ (φ t).1 :=
  (fst_zero_le_and_eventually_add_of_fst_lt hcont hinj hloc h01).1

/-- If $\varphi$ is an injective continuous planar path on $[0, 1]$ with local quadrant order and
$\varphi_1(0) < \varphi_1(1)$, then $\varphi_1(0)$ is the minimum of $\varphi_1([0, 1])$. -/
theorem planar_path_isLeast_fst_of_fst_lt {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ)
    (h01 : (φ 0).1 < (φ 1).1) :
    IsLeast ((fun p ↦ p.1) '' (φ '' Set.Icc 0 1)) (φ 0).1 := by
  refine ⟨⟨φ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  exact planar_path_fst_zero_le_of_fst_lt hcont hinj hloc h01 t ht

/-- If $\varphi$ is an injective continuous planar path on $[0, 1]$ with local quadrant order and
$\varphi_1(0) < \varphi_1(1)$, then $\varphi(t) \in \{\varphi(0)\} + \mathbb{R}^2_+$ for all
$t \in (0, 1]$ sufficiently close to $0$. -/
theorem planar_path_eventually_mem_add_nonnegQuadrant_zero {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ)
    (h01 : (φ 0).1 < (φ 1).1) :
    ∀ᶠ t in 𝓝[Set.Ioc 0 1] 0, φ t ∈ ({φ 0} : Set (ℝ × ℝ)) + nonnegQuadrant :=
  (fst_zero_le_and_eventually_add_of_fst_lt hcont hinj hloc h01).2

private lemma neg_comp_one_sub_hypotheses {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ)
    (h01 : (φ 0).1 < (φ 1).1) :
    ContinuousOn (fun t ↦ -φ (1 - t)) (Set.Icc 0 1) ∧
      Set.InjOn (fun t ↦ -φ (1 - t)) (Set.Icc 0 1) ∧
      HasLocalQuadrantOrder (fun t ↦ -φ (1 - t)) ∧
      ((fun t ↦ -φ (1 - t)) 0).1 < ((fun t ↦ -φ (1 - t)) 1).1 := by
  refine ⟨continuous_neg.comp_continuousOn (continuousOn_comp_one_sub_Icc hcont),
    fun s hs t ht hEq ↦ injOn_comp_one_sub_Icc hinj hs ht (neg_inj.mp hEq),
    hloc.comp_one_sub.neg, ?_⟩
  simpa only [sub_zero, sub_self, Prod.fst_neg, neg_lt_neg_iff] using h01

/-- If $\varphi$ is an injective continuous planar path on $[0, 1]$ with local quadrant order and
$\varphi_1(0) < \varphi_1(1)$, then $\varphi_1(t) \le \varphi_1(1)$ for every $t \in [0, 1]$. -/
theorem planar_path_fst_le_one_of_fst_lt {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ)
    (h01 : (φ 0).1 < (φ 1).1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (φ t).1 ≤ (φ 1).1 := by
  rcases neg_comp_one_sub_hypotheses hcont hinj hloc h01 with ⟨hcont', hinj', hloc', h01'⟩
  intro t ht
  have hle := planar_path_fst_zero_le_of_fst_lt hcont' hinj' hloc' h01'
    (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  simpa only [sub_zero, sub_sub_cancel, Prod.fst_neg, neg_le_neg_iff] using hle

/-- If $\varphi$ is an injective continuous planar path on $[0, 1]$ with local quadrant order and
$\varphi_1(0) < \varphi_1(1)$, then $\varphi_1(1)$ is the maximum of $\varphi_1([0, 1])$. -/
theorem planar_path_isGreatest_fst_of_fst_lt {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ)
    (h01 : (φ 0).1 < (φ 1).1) :
    IsGreatest ((fun p ↦ p.1) '' (φ '' Set.Icc 0 1)) (φ 1).1 := by
  refine ⟨⟨φ 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  exact planar_path_fst_le_one_of_fst_lt hcont hinj hloc h01 t ht

/-- If $\varphi$ is an injective continuous planar path on $[0, 1]$ with local quadrant order and
$\varphi_1(0) < \varphi_1(1)$, then $\varphi(t) \in \{\varphi(1)\} - \mathbb{R}^2_+$ for all
$t \in [0, 1)$ sufficiently close to $1$. -/
theorem planar_path_eventually_mem_sub_nonnegQuadrant_one {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ)
    (h01 : (φ 0).1 < (φ 1).1) :
    ∀ᶠ t in 𝓝[Set.Ico 0 1] 1, φ t ∈ ({φ 1} : Set (ℝ × ℝ)) - nonnegQuadrant := by
  rcases neg_comp_one_sub_hypotheses hcont hinj hloc h01 with ⟨hcont', hinj', hloc', h01'⟩
  have hev := planar_path_eventually_mem_add_nonnegQuadrant_zero hcont' hinj' hloc' h01'
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev ⊢
  rcases hev with ⟨ε, hε, H⟩
  refine ⟨ε, hε, fun t ⟨hdist, ht⟩ ↦ ?_⟩
  have hs_Ioc : 1 - t ∈ Set.Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self 1 ht.1⟩
  have hs_ball : 1 - t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_sub_comm]
    simpa only [Metric.mem_ball, Real.dist_eq] using hdist
  have hmem := H ⟨hs_ball, hs_Ioc⟩
  rw [Set.mem_ofPred_eq, mem_singleton_add_nonnegQuadrant_iff] at hmem
  rw [Set.mem_ofPred_eq, mem_singleton_sub_nonnegQuadrant_iff]
  simpa only [sub_zero, sub_sub_cancel, Prod.fst_neg, Prod.snd_neg, neg_le_neg_iff] using hmem

/-- If $\varphi$ is an injective continuous planar path on $[0, 1]$ with local quadrant order and
$\varphi_1(0) < \varphi_1(1)$, then $\varphi(t) \notin \{\varphi(1)\} + \mathbb{R}^2_+$ for all
$t \in [0, 1)$ sufficiently close to $1$. -/
theorem planar_path_eventually_notMem_add_nonnegQuadrant_one {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ)
    (h01 : (φ 0).1 < (φ 1).1) :
    ∀ᶠ t in 𝓝[Set.Ico 0 1] 1, φ t ∉ ({φ 1} : Set (ℝ × ℝ)) + nonnegQuadrant := by
  filter_upwards [planar_path_eventually_mem_sub_nonnegQuadrant_one hcont hinj hloc h01,
    self_mem_nhdsWithin] with t hsub ht hadd
  rw [mem_singleton_sub_nonnegQuadrant_iff] at hsub
  rw [mem_singleton_add_nonnegQuadrant_iff] at hadd
  have hEq : φ t = φ 1 := Prod.ext (le_antisymm hsub.1 hadd.1) (le_antisymm hsub.2 hadd.2)
  have ht1 : t = 1 := hinj ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ hEq
  exact ht.2.ne ht1

/-- Complete endpoint extremality and one-sided quadrant localization for an injective continuous
planar path $\varphi : [0, 1] \to \mathbb{R}^2$ with local quadrant order satisfying
$\varphi_1(0) < \varphi_1(1)$. -/
theorem planar_path_extremal_of_fst_lt {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ)
    (h01 : (φ 0).1 < (φ 1).1) :
    IsLeast ((fun p ↦ p.1) '' (φ '' Set.Icc 0 1)) (φ 0).1 ∧
      IsGreatest ((fun p ↦ p.1) '' (φ '' Set.Icc 0 1)) (φ 1).1 ∧
      (∀ᶠ t in 𝓝[Set.Ioc 0 1] 0, φ t ∈ ({φ 0} : Set (ℝ × ℝ)) + nonnegQuadrant) ∧
      (∀ᶠ t in 𝓝[Set.Ico 0 1] 1, φ t ∈ ({φ 1} : Set (ℝ × ℝ)) - nonnegQuadrant) ∧
      (∀ᶠ t in 𝓝[Set.Ico 0 1] 1, φ t ∉ ({φ 1} : Set (ℝ × ℝ)) + nonnegQuadrant) :=
  ⟨planar_path_isLeast_fst_of_fst_lt hcont hinj hloc h01,
    planar_path_isGreatest_fst_of_fst_lt hcont hinj hloc h01,
    planar_path_eventually_mem_add_nonnegQuadrant_zero hcont hinj hloc h01,
    planar_path_eventually_mem_sub_nonnegQuadrant_one hcont hinj hloc h01,
    planar_path_eventually_notMem_add_nonnegQuadrant_one hcont hinj hloc h01⟩

/-- If $\varphi$ is an injective continuous planar path on $[0, 1]$ with local quadrant order and
$\varphi_1(0) = \varphi_1(1)$, then $\varphi_1$ is constant on $[0, 1]$. -/
theorem planar_path_fst_const_of_fst_eq {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ)
    (h01 : (φ 0).1 = (φ 1).1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (φ t).1 = (φ 0).1 := by
  have hlt_false : ∀ {ψ : ℝ → ℝ × ℝ},
      ContinuousOn ψ (Set.Icc 0 1) → Set.InjOn ψ (Set.Icc 0 1) → HasLocalQuadrantOrder ψ →
        (ψ 0).1 = (ψ 1).1 → ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, ¬ (ψ t₀).1 < (ψ 0).1 := by
    intro ψ hcontψ hinjψ hlocψ h01ψ t₀ ht₀ hlt
    obtain ⟨t₁, ht₁, hmin₁, hmin₂⟩ := exists_lexMin_on_Icc hcontψ
    have ht₁_lt_0 : (ψ t₁).1 < (ψ 0).1 := lt_of_le_of_lt (hmin₁ t₀ ht₀) hlt
    have ht₁_ne_0 : t₁ ≠ 0 := fun h0 ↦ lt_irrefl _ (h0 ▸ ht₁_lt_0)
    have ht₁_ne_1 : t₁ ≠ 1 := fun h1 ↦ lt_irrefl _ (h01ψ ▸ h1 ▸ ht₁_lt_0)
    have ht₁_Ioo : t₁ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht₁.1 (Ne.symm ht₁_ne_0), lt_of_le_of_ne ht₁.2 ht₁_ne_1⟩
    exact not_mem_Ioo_of_lexMin hcontψ hinjψ hlocψ ht₁_Ioo hmin₁ hmin₂
  intro t ht
  rcases lt_trichotomy (φ t).1 (φ 0).1 with hlt | hEq | hgt
  · exact False.elim (hlt_false hcont hinj hloc h01 t ht hlt)
  · exact hEq
  · have hcont' : ContinuousOn (fun s ↦ -φ s) (Set.Icc 0 1) :=
      continuous_neg.comp_continuousOn hcont
    have hinj' : Set.InjOn (fun s ↦ -φ s) (Set.Icc 0 1) :=
      fun s hs u hu hEq ↦ hinj hs hu (neg_inj.mp hEq)
    have h01' : (-(φ 0)).1 = (-(φ 1)).1 := by simp only [Prod.fst_neg, h01]
    have hlt' : (-(φ t)).1 < (-(φ 0)).1 := neg_lt_neg hgt
    exact False.elim (hlt_false hcont' hinj' hloc.neg h01' t ht hlt')

/-! ### Equivalence with local monotonicity of the arc image (Proposition 4.2) -/

/-- For an injective continuous planar path $\varphi : [0, 1] \to \mathbb{R}^2$ and a parameter
$\bar{t} \in [0, 1]$, `HasLocalQuadrantOrderAt φ tBar` holds if and only if the image
$\varphi([0, 1])$ is locally monotone around $\varphi(\bar{t})$. -/
theorem hasLocalQuadrantOrderAt_iff_locallyMonotone_image {φ : ℝ → ℝ × ℝ} {tBar : ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (htBar : tBar ∈ Set.Icc (0 : ℝ) 1) :
    HasLocalQuadrantOrderAt φ tBar ↔
      ∃ W ∈ 𝓝 (φ tBar),
        ∀ ⦃p₁ : ℝ × ℝ⦄, p₁ ∈ W ∩ φ '' Set.Icc 0 1 →
          ∀ ⦃p₂ : ℝ × ℝ⦄, p₂ ∈ W ∩ φ '' Set.Icc 0 1 →
            0 ≤ (p₁.1 - p₂.1) * (p₁.2 - p₂.2) := by
  constructor
  · rintro ⟨ε, hε, H⟩
    let K : Set ℝ := Set.Icc 0 1 \ Metric.ball tBar ε
    have hK_compact : IsCompact K := isCompact_Icc.diff Metric.isOpen_ball
    have himg_compact : IsCompact (φ '' K) :=
      hK_compact.image_of_continuousOn (hcont.mono Set.sdiff_subset)
    have hW_open : IsOpen (φ '' K)ᶜ := himg_compact.isClosed.isOpen_compl
    have hmem_W : φ tBar ∈ (φ '' K)ᶜ := by
      rintro ⟨s, ⟨hs_Icc, hs_not_ball⟩, hs_eq⟩
      have hs_eq_tBar : s = tBar := hinj hs_Icc htBar hs_eq
      exact hs_not_ball (hs_eq_tBar ▸ Metric.mem_ball_self hε)
    refine ⟨(φ '' K)ᶜ, hW_open.mem_nhds hmem_W, ?_⟩
    rintro p₁ ⟨hp₁W, s, hs_Icc, rfl⟩ p₂ ⟨hp₂W, t, ht_Icc, rfl⟩
    have hs_ball : s ∈ Metric.ball tBar ε := by
      by_contra hs_not
      exact hp₁W ⟨s, ⟨hs_Icc, hs_not⟩, rfl⟩
    have ht_ball : t ∈ Metric.ball tBar ε := by
      by_contra ht_not
      exact hp₂W ⟨t, ⟨ht_Icc, ht_not⟩, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq] at hs_ball ht_ball
    exact (mem_quadrant_union_iff_mul_nonneg).mp (H hs_Icc hs_ball ht_Icc ht_ball)
  · rintro ⟨W, hW, hmono⟩
    have hpre : φ ⁻¹' W ∈ 𝓝[Set.Icc 0 1] tBar :=
      (hcont tBar htBar).preimage_mem_nhdsWithin hW
    rw [Metric.mem_nhdsWithin_iff] at hpre
    rcases hpre with ⟨ε, hε, hsub⟩
    refine ⟨ε, hε, fun s hs hds t ht hdt ↦ ?_⟩
    have hsW : φ s ∈ W := hsub ⟨by simpa only [Metric.mem_ball, Real.dist_eq] using hds, hs⟩
    have htW : φ t ∈ W := hsub ⟨by simpa only [Metric.mem_ball, Real.dist_eq] using hdt, ht⟩
    rw [mem_quadrant_union_iff_mul_nonneg]
    exact hmono ⟨hsW, s, hs, rfl⟩ ⟨htW, t, ht, rfl⟩

/-! ### Componentwise global monotonicity (Proposition 4.3) -/

/-- If $\varphi$ is an injective continuous planar path on $[0, 1]$ with local quadrant order and
$\varphi_1(0) \le \varphi_1(1)$, then $\varphi_1$ is nondecreasing on $[0, 1]$. -/
theorem planar_path_fst_monotoneOn_of_fst_le {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ)
    (hle : (φ 0).1 ≤ (φ 1).1) :
    MonotoneOn (fun t ↦ (φ t).1) (Set.Icc 0 1) := by
  rcases eq_or_lt_of_le hle with hEq | hlt
  · intro t₁ ht₁ t₂ ht₂ _
    dsimp only
    rw [planar_path_fst_const_of_fst_eq hcont hinj hloc hEq t₁ ht₁,
      planar_path_fst_const_of_fst_eq hcont hinj hloc hEq t₂ ht₂]
  · intro t₁ ht₁ t₂ ht₂ ht₁₂
    rcases eq_or_lt_of_le ht₁₂ with rfl | ht₁_lt_t₂
    · exact le_rfl
    · have ht₂_pos : 0 < t₂ := lt_of_le_of_lt ht₁.1 ht₁_lt_t₂
      let η : ℝ → ℝ × ℝ := fun t ↦ φ (t₂ * t)
      have hη_cont : ContinuousOn η (Set.Icc 0 1) :=
        continuousOn_comp_mul_Icc hcont ht₂_pos ht₂.2
      have hη_inj : Set.InjOn η (Set.Icc 0 1) :=
        injOn_comp_mul_Icc hinj ht₂_pos ht₂.2
      have hη_loc : HasLocalQuadrantOrder η :=
        hloc.comp_mul ht₂_pos ht₂.2
      have h0_le_t₂ : (η 0).1 ≤ (η 1).1 := by
        simpa only [η, mul_zero, mul_one] using
          planar_path_fst_zero_le_of_fst_lt hcont hinj hloc hlt t₂ ht₂
      have hs_Icc : t₁ / t₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht₁.1 ht₂_pos.le, (div_le_one ht₂_pos).mpr ht₁₂⟩
      have hηs : η (t₁ / t₂) = φ t₁ := by
        simp only [η, mul_div_cancel₀ t₁ ht₂_pos.ne']
      rcases eq_or_lt_of_le h0_le_t₂ with hη_eq | hη_lt
      · have hconst := planar_path_fst_const_of_fst_eq hη_cont hη_inj hη_loc hη_eq
          (t₁ / t₂) hs_Icc
        rw [hηs, hη_eq] at hconst
        simpa only [η, mul_one] using hconst.le
      · have hmax := planar_path_fst_le_one_of_fst_lt hη_cont hη_inj hη_loc hη_lt
          (t₁ / t₂) hs_Icc
        rw [hηs] at hmax
        simpa only [η, mul_one] using hmax

/-- If $\varphi$ is an injective continuous planar path on $[0, 1]$ with local quadrant order and
$\varphi_1(1) \le \varphi_1(0)$, then $\varphi_1$ is nonincreasing on $[0, 1]$. -/
theorem planar_path_fst_antitoneOn_of_fst_ge {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ)
    (hge : (φ 1).1 ≤ (φ 0).1) :
    AntitoneOn (fun t ↦ (φ t).1) (Set.Icc 0 1) := by
  have hcont' : ContinuousOn (fun t ↦ -φ t) (Set.Icc 0 1) :=
    continuous_neg.comp_continuousOn hcont
  have hinj' : Set.InjOn (fun t ↦ -φ t) (Set.Icc 0 1) :=
    fun s hs t ht hEq ↦ hinj hs ht (neg_inj.mp hEq)
  have hle' : ((fun t ↦ -φ t) 0).1 ≤ ((fun t ↦ -φ t) 1).1 := neg_le_neg hge
  have hmono := planar_path_fst_monotoneOn_of_fst_le hcont' hinj' hloc.neg hle'
  intro s hs t ht hst
  exact neg_le_neg_iff.mp (hmono hs ht hst)

/-- If $\varphi$ is an injective continuous planar path on $[0, 1]$ with local quadrant order and
$\varphi_2(0) \le \varphi_2(1)$, then $\varphi_2$ is nondecreasing on $[0, 1]$. -/
theorem planar_path_snd_monotoneOn_of_snd_le {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ)
    (hle : (φ 0).2 ≤ (φ 1).2) :
    MonotoneOn (fun t ↦ (φ t).2) (Set.Icc 0 1) := by
  have hcont' : ContinuousOn (fun t ↦ Prod.swap (φ t)) (Set.Icc 0 1) :=
    continuous_swap.comp_continuousOn hcont
  have hinj' : Set.InjOn (fun t ↦ Prod.swap (φ t)) (Set.Icc 0 1) :=
    fun s hs t ht hEq ↦ hinj hs ht (Prod.swap_injective hEq)
  exact planar_path_fst_monotoneOn_of_fst_le hcont' hinj' hloc.swap hle

/-- If $\varphi$ is an injective continuous planar path on $[0, 1]$ with local quadrant order and
$\varphi_2(1) \le \varphi_2(0)$, then $\varphi_2$ is nonincreasing on $[0, 1]$. -/
theorem planar_path_snd_antitoneOn_of_snd_ge {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ)
    (hge : (φ 1).2 ≤ (φ 0).2) :
    AntitoneOn (fun t ↦ (φ t).2) (Set.Icc 0 1) := by
  have hcont' : ContinuousOn (fun t ↦ Prod.swap (φ t)) (Set.Icc 0 1) :=
    continuous_swap.comp_continuousOn hcont
  have hinj' : Set.InjOn (fun t ↦ Prod.swap (φ t)) (Set.Icc 0 1) :=
    fun s hs t ht hEq ↦ hinj hs ht (Prod.swap_injective hEq)
  exact planar_path_fst_antitoneOn_of_fst_ge hcont' hinj' hloc.swap hge

/-- Both coordinate functions of an injective continuous planar path $\varphi : [0, 1] \to
\mathbb{R}^2$ with local quadrant order are globally monotone (either nondecreasing or
nonincreasing) on $[0, 1]$. -/
theorem planar_path_components_monotone {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ) :
    (MonotoneOn (fun t ↦ (φ t).1) (Set.Icc 0 1) ∨
        AntitoneOn (fun t ↦ (φ t).1) (Set.Icc 0 1)) ∧
      (MonotoneOn (fun t ↦ (φ t).2) (Set.Icc 0 1) ∨
        AntitoneOn (fun t ↦ (φ t).2) (Set.Icc 0 1)) := by
  refine ⟨?_, ?_⟩
  · rcases le_total (φ 0).1 (φ 1).1 with hle | hge
    · exact Or.inl (planar_path_fst_monotoneOn_of_fst_le hcont hinj hloc hle)
    · exact Or.inr (planar_path_fst_antitoneOn_of_fst_ge hcont hinj hloc hge)
  · rcases le_total (φ 0).2 (φ 1).2 with hle | hge
    · exact Or.inl (planar_path_snd_monotoneOn_of_snd_le hcont hinj hloc hle)
    · exact Or.inr (planar_path_snd_antitoneOn_of_snd_ge hcont hinj hloc hge)

/-! ### Non-vacuity witness -/

/-- The parabolic arc $t \mapsto (t, t^2)$ on $[0, 1]$ is continuous, injective, satisfies
`HasLocalQuadrantOrder`, and has strictly increasing first coordinate between its endpoints. -/
theorem parabola_planar_path_example :
    ContinuousOn (fun t : ℝ ↦ (t, t ^ 2)) (Set.Icc 0 1) ∧
      Set.InjOn (fun t : ℝ ↦ (t, t ^ 2)) (Set.Icc 0 1) ∧
      HasLocalQuadrantOrder (fun t : ℝ ↦ (t, t ^ 2)) ∧
      ((fun t : ℝ ↦ (t, t ^ 2)) 0).1 < ((fun t : ℝ ↦ (t, t ^ 2)) 1).1 := by
  refine ⟨(continuous_id.prodMk (continuous_pow 2)).continuousOn,
    fun _ _ _ _ h ↦ congrArg Prod.fst h, ?_, zero_lt_one⟩
  intro tBar _
  refine ⟨1, zero_lt_one, fun s hs _ t ht _ ↦ ?_⟩
  rw [mem_quadrant_union_iff_mul_nonneg]
  have hfac : (s - t) * (s ^ 2 - t ^ 2) = (s - t) ^ 2 * (s + t) := by ring
  change 0 ≤ (s - t) * (s ^ 2 - t ^ 2)
  rw [hfac]
  exact mul_nonneg (sq_nonneg (s - t)) (add_nonneg hs.1 ht.1)

end Papers.arxiv_2403_20227
