module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Bonerath, Martin Nöllenburg, Soeren
   Terziadis, Markus Wallinger, Jules Wulms, "Boundary Labeling in a Circular Orbit",
   arXiv:2403.19052, https://arxiv.org/abs/2403.19052. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19052.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euclidean `po`-Boundary Labeling Definitions & Crossing Characterization

Genuine Euclidean definitions for one-sided `po`-Boundary Labeling (`paper.md:162–181`) on
`Plane = EuclideanSpace ℝ (Fin 2)`: vertical/horizontal segment membership, `po`-leader traces,
exact coordinate characterization of Euclidean disjointness, `PoInstance`, and binary split trees
`PoTree` used by the `O(m³)` Benkert et al. [5] dynamic program in `PoBoundaryLabeling.lean`.

## Main definitions

* `Papers.arxiv_2403_19052.planePt`: point `(x, y)` in `Plane = EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2403_19052.poLeaderTrace`: Euclidean trace of a `po`-leader from `(x, y)`
  vertically to `(x, yPort)` and horizontally to `(xV, yPort)`.
* `Papers.arxiv_2403_19052.PoInstance`: one-sided `po`-Boundary Labeling instance with boundary
  `x = xV`, `m` features with distinct `x ≤ xV`, strictly increasing port heights, and arbitrary
  badness function `bad : Fin m → Fin m → WithTop ℝ`.
* `Papers.arxiv_2403_19052.PoTree`: binary split tree reconstructing an assignment in `O(1)` per
  DP transition.
* `Papers.arxiv_2403_19052.inPoStrip`: open vertical strip predicate for port interval `[a, b)`.

## Main results

* `Papers.arxiv_2403_19052.disjoint_poLeaderTrace_iff`: exact coordinate characterization of
  Euclidean disjointness of two `po`-leaders with distinct `x`-coordinates and port heights.
* `Papers.arxiv_2403_19052.PoInstance.isCrossingFree_iff_coords`: coordinate characterization of
  strictly crossing-free port-to-feature bijections.
-/

public section

namespace Papers.arxiv_2403_19052

/-! ### Genuine Euclidean `po`-Leaders on `Plane = EuclideanSpace ℝ (Fin 2)` -/

/-- The point `(x, y)` in `Plane = EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planePt (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

/-- First coordinate of `planePt x y` is `x`. -/
theorem planePt_apply_zero (x y : ℝ) : planePt x y 0 = x := by
  unfold planePt; rfl

/-- Second coordinate of `planePt x y` is `y`. -/
theorem planePt_apply_one (x y : ℝ) : planePt x y 1 = y := by
  unfold planePt; rfl

/-- Extensionality for `planePt`. -/
theorem planePt_eq_iff {x₁ y₁ x₂ y₂ : ℝ} :
    planePt x₁ y₁ = planePt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa only [planePt_apply_zero] using congrFun (congrArg WithLp.ofLp h) 0,
      by simpa only [planePt_apply_one] using congrFun (congrArg WithLp.ofLp h) 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Euclidean trace of a `po`-leader from feature `(x, y)` to port `(xV, yPort)` on the vertical
line `x = xV`: union of the parallel (vertical) segment `(x, y) — (x, yPort)` and the orthogonal
(horizontal) segment `(x, yPort) — (xV, yPort)`. -/
noncomputable def poLeaderTrace (xV x y yPort : ℝ) : Set Plane :=
  segment ℝ (planePt x y) (planePt x yPort) ∪ segment ℝ (planePt x yPort) (planePt xV yPort)

/-- Semantic equation for `poLeaderTrace`. -/
theorem poLeaderTrace_eq (xV x y yPort : ℝ) :
    poLeaderTrace xV x y yPort =
      segment ℝ (planePt x y) (planePt x yPort) ∪
      segment ℝ (planePt x yPort) (planePt xV yPort) := by
  unfold poLeaderTrace; rfl

/-- Membership characterization for a vertical Euclidean segment `segment ℝ (x, y₁) (x, y₂)`. -/
theorem mem_vertical_segment_iff {x y₁ y₂ : ℝ} {q : Plane} :
    q ∈ segment ℝ (planePt x y₁) (planePt x y₂) ↔
      q 0 = x ∧ min y₁ y₂ ≤ q 1 ∧ q 1 ≤ max y₁ y₂ := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_apply_zero,
      planePt_apply_one]
    refine ⟨by ring, ?_, ?_⟩
    · have h1 := min_le_left y₁ y₂
      have h2 := min_le_right y₁ y₂
      nlinarith
    · have h1 := le_max_left y₁ y₂
      have h2 := le_max_right y₁ y₂
      nlinarith
  · rintro ⟨hq0, hlo, hhi⟩
    by_cases heq : y₁ = y₂
    · subst heq
      have hq1 : q 1 = y₁ := le_antisymm (by simpa using hhi) (by simpa using hlo)
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      ext i; fin_cases i
      · change (1 - (0 : ℝ)) * planePt x y₁ 0 + 0 * planePt x y₁ 0 = q 0
        rw [planePt_apply_zero, hq0]; ring
      · change (1 - (0 : ℝ)) * planePt x y₁ 1 + 0 * planePt x y₁ 1 = q 1
        rw [planePt_apply_one, hq1]; ring
    · by_cases hlt : y₁ < y₂
      · rw [min_eq_left hlt.le] at hlo
        rw [max_eq_right hlt.le] at hhi
        set t := (q 1 - y₁) / (y₂ - y₁)
        have hd : 0 < y₂ - y₁ := by linarith
        refine ⟨t, ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩, ?_⟩
        ext i; fin_cases i
        · change (1 - t) * planePt x y₁ 0 + t * planePt x y₂ 0 = q 0
          rw [planePt_apply_zero, planePt_apply_zero, hq0]; ring
        · change (1 - t) * planePt x y₁ 1 + t * planePt x y₂ 1 = q 1
          rw [planePt_apply_one, planePt_apply_one]
          have hmul : t * (y₂ - y₁) = q 1 - y₁ := div_mul_cancel₀ _ hd.ne'
          linarith
      · have hgt : y₂ < y₁ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        rw [min_eq_right hgt.le] at hlo
        rw [max_eq_left hgt.le] at hhi
        set t := (y₁ - q 1) / (y₁ - y₂)
        have hd : 0 < y₁ - y₂ := by linarith
        refine ⟨t, ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩, ?_⟩
        ext i; fin_cases i
        · change (1 - t) * planePt x y₁ 0 + t * planePt x y₂ 0 = q 0
          rw [planePt_apply_zero, planePt_apply_zero, hq0]; ring
        · change (1 - t) * planePt x y₁ 1 + t * planePt x y₂ 1 = q 1
          rw [planePt_apply_one, planePt_apply_one]
          have hmul : t * (y₁ - y₂) = y₁ - q 1 := div_mul_cancel₀ _ hd.ne'
          linarith

/-- Membership characterization for a horizontal Euclidean segment `segment ℝ (x₁, y) (x₂, y)`
with `x₁ ≤ x₂`. -/
theorem mem_horizontal_segment_iff {x₁ x₂ y : ℝ} (hle : x₁ ≤ x₂) {q : Plane} :
    q ∈ segment ℝ (planePt x₁ y) (planePt x₂ y) ↔
      x₁ ≤ q 0 ∧ q 0 ≤ x₂ ∧ q 1 = y := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_apply_zero,
      planePt_apply_one]
    exact ⟨by nlinarith, by nlinarith, by ring⟩
  · rintro ⟨hlo, hhi, hq1⟩
    by_cases heq : x₁ = x₂
    · subst heq
      have hq0 : q 0 = x₁ := le_antisymm hhi hlo
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      ext i; fin_cases i
      · change (1 - (0 : ℝ)) * planePt x₁ y 0 + 0 * planePt x₁ y 0 = q 0
        rw [planePt_apply_zero, hq0]; ring
      · change (1 - (0 : ℝ)) * planePt x₁ y 1 + 0 * planePt x₁ y 1 = q 1
        rw [planePt_apply_one, hq1]; ring
    · have hlt : x₁ < x₂ := lt_of_le_of_ne hle heq
      set t := (q 0 - x₁) / (x₂ - x₁)
      have hd : 0 < x₂ - x₁ := by linarith
      refine ⟨t, ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩, ?_⟩
      ext i; fin_cases i
      · change (1 - t) * planePt x₁ y 0 + t * planePt x₂ y 0 = q 0
        rw [planePt_apply_zero, planePt_apply_zero]
        have hmul : t * (x₂ - x₁) = q 0 - x₁ := div_mul_cancel₀ _ hd.ne'
        linarith
      · change (1 - t) * planePt x₁ y 1 + t * planePt x₂ y 1 = q 1
        rw [planePt_apply_one, planePt_apply_one, hq1]; ring

/-- **Exact Euclidean disjointness criterion for two `po`-leaders**:
For two features `(x₁, y₁)` and `(x₂, y₂)` with `x₁ < x₂ ≤ xV` connected to distinct ports
`v₁ ≠ v₂` on `x = xV`, their `po`-leader traces are Euclidean disjoint iff `(v₁ < v₂ → v₁ < y₂)`
and `(v₂ < v₁ → y₂ < v₁)`. -/
theorem disjoint_poLeaderTrace_iff {xV x₁ y₁ v₁ x₂ y₂ v₂ : ℝ}
    (hx : x₁ < x₂) (hx₂ : x₂ ≤ xV) (hv : v₁ ≠ v₂) :
    Disjoint (poLeaderTrace xV x₁ y₁ v₁) (poLeaderTrace xV x₂ y₂ v₂) ↔
      (v₁ < v₂ → v₁ < y₂) ∧ (v₂ < v₁ → y₂ < v₁) := by
  have hx₁ : x₁ ≤ xV := hx.le.trans hx₂
  rw [poLeaderTrace_eq, poLeaderTrace_eq, Set.disjoint_left]
  constructor
  · intro hdisj
    have hnot : ¬ (min y₂ v₂ ≤ v₁ ∧ v₁ ≤ max y₂ v₂) := by
      intro hmem
      have h1 : planePt x₂ v₁ ∈ segment ℝ (planePt x₁ y₁) (planePt x₁ v₁) ∪
          segment ℝ (planePt x₁ v₁) (planePt xV v₁) := by
        right
        rw [mem_horizontal_segment_iff hx₁, planePt_apply_zero, planePt_apply_one]
        exact ⟨hx.le, hx₂, rfl⟩
      have h2 : planePt x₂ v₁ ∈ segment ℝ (planePt x₂ y₂) (planePt x₂ v₂) ∪
          segment ℝ (planePt x₂ v₂) (planePt xV v₂) := by
        left
        rw [mem_vertical_segment_iff, planePt_apply_zero, planePt_apply_one]
        exact ⟨rfl, hmem.1, hmem.2⟩
      exact hdisj h1 h2
    constructor
    · intro hlt
      by_contra hle; push Not at hle
      exact hnot ⟨min_le_of_left_le hle, le_max_of_le_right hlt.le⟩
    · intro hgt
      by_contra hge; push Not at hge
      exact hnot ⟨min_le_of_right_le hgt.le, le_max_of_le_left hge⟩
  · rintro ⟨h1, h2⟩ q hq1 hq2
    rcases hq1 with hq1v | hq1h <;> rcases hq2 with hq2v | hq2h
    · rw [mem_vertical_segment_iff] at hq1v hq2v; linarith
    · rw [mem_vertical_segment_iff] at hq1v
      rw [mem_horizontal_segment_iff hx₂] at hq2h
      linarith
    · rw [mem_horizontal_segment_iff hx₁] at hq1h
      rw [mem_vertical_segment_iff] at hq2v
      rw [hq1h.2.2] at hq2v
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · have hy := h1 hlt
        have hmin : v₁ < min y₂ v₂ := lt_min hy hlt
        linarith [hq2v.2.1]
      · have hy := h2 hgt
        have hmax : max y₂ v₂ < v₁ := max_lt hy hgt
        linarith [hq2v.2.2]
    · rw [mem_horizontal_segment_iff hx₁] at hq1h
      rw [mem_horizontal_segment_iff hx₂] at hq2h
      exact hv (hq1h.2.2.symm.trans hq2h.2.2)

/-! ### `po`-Boundary Labeling Instances and Crossing-Free Assignments -/

/-- A one-sided `po`-Boundary Labeling instance (`paper.md:162–181`) with `m` features to the left
of a vertical line `x = xV`, strictly distinct feature `x`-coordinates (`≤ xV`), strictly
increasing port heights `portY 0 < ... < portY (m - 1)`, and an arbitrary badness function
`bad : Fin m → Fin m → WithTop ℝ` (taking `⊤` for forbidden `(feature, port)` pairs). -/
structure PoInstance (m : ℕ) where
  /-- Horizontal coordinate of the vertical boundary line `V`. -/
  xV : ℝ
  /-- Horizontal coordinates of the `m` features. -/
  featX : Fin m → ℝ
  /-- Vertical coordinates of the `m` features. -/
  featY : Fin m → ℝ
  /-- All features lie on or to the left of `V`. -/
  featX_le : ∀ i : Fin m, featX i ≤ xV
  /-- Pairwise distinct feature `x`-coordinates (general position). -/
  featX_inj : Function.Injective featX
  /-- Vertical coordinates of the `m` ports along `V`. -/
  portY : Fin m → ℝ
  /-- Ports are ordered strictly from bottom to top along `V`. -/
  portY_strictMono : StrictMono portY
  /-- Badness `bad i k` of connecting feature `i` to port `k` (`⊤` forbids the leader). -/
  bad : Fin m → Fin m → WithTop ℝ

namespace PoInstance

/-- The Euclidean `po`-leader trace connecting feature `i` to port `k`. -/
noncomputable def leaderTrace {m : ℕ} (P : PoInstance m) (i k : Fin m) : Set Plane :=
  poLeaderTrace P.xV (P.featX i) (P.featY i) (P.portY k)

/-- Semantic equation for `PoInstance.leaderTrace`. -/
theorem leaderTrace_eq {m : ℕ} (P : PoInstance m) (i k : Fin m) :
    P.leaderTrace i k = poLeaderTrace P.xV (P.featX i) (P.featY i) (P.portY k) := by
  unfold leaderTrace; rfl

/-- A port-to-feature bijection `π : Equiv.Perm (Fin m)` (assigning port `k` to feature `π k`)
is strictly crossing-free iff every pair of distinct ports has Euclidean-disjoint `po`-leaders. -/
def IsCrossingFree {m : ℕ} (P : PoInstance m) (π : Equiv.Perm (Fin m)) : Prop :=
  ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → Disjoint (P.leaderTrace (π k₁) k₁) (P.leaderTrace (π k₂) k₂)

/-- Characterization of `PoInstance.IsCrossingFree`. -/
theorem isCrossingFree_iff {m : ℕ} (P : PoInstance m) (π : Equiv.Perm (Fin m)) :
    P.IsCrossingFree π ↔
      ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → Disjoint (P.leaderTrace (π k₁) k₁) (P.leaderTrace (π k₂) k₂) := by
  unfold IsCrossingFree; rfl

/-- Total `WithTop ℝ` badness of a port-to-feature bijection `π`. -/
noncomputable def totalBad {m : ℕ} (P : PoInstance m) (π : Equiv.Perm (Fin m)) : WithTop ℝ :=
  ∑ k : Fin m, P.bad (π k) k

/-- Semantic equation for `PoInstance.totalBad`. -/
theorem totalBad_eq {m : ℕ} (P : PoInstance m) (π : Equiv.Perm (Fin m)) :
    P.totalBad π = ∑ k : Fin m, P.bad (π k) k := by
  unfold totalBad; rfl

/-- Coordinate characterization of `PoInstance.IsCrossingFree`: `π` is crossing-free iff whenever
`featX (π k₁) < featX (π k₂)`, `k₁ < k₂` implies `portY k₁ < featY (π k₂)` and `k₂ < k₁` implies
`featY (π k₂) < portY k₁`. -/
theorem isCrossingFree_iff_coords {m : ℕ} (P : PoInstance m) (π : Equiv.Perm (Fin m)) :
    P.IsCrossingFree π ↔
      ∀ k₁ k₂ : Fin m, P.featX (π k₁) < P.featX (π k₂) →
        (k₁ < k₂ → P.portY k₁ < P.featY (π k₂)) ∧ (k₂ < k₁ → P.featY (π k₂) < P.portY k₁) := by
  rw [isCrossingFree_iff]
  constructor
  · intro hcf k₁ k₂ hx
    have hne : k₁ ≠ k₂ := fun h => by subst h; exact lt_irrefl _ hx
    have hdisj := hcf k₁ k₂ hne
    rw [leaderTrace_eq, leaderTrace_eq,
      disjoint_poLeaderTrace_iff hx (P.featX_le _) (P.portY_strictMono.injective.ne hne)] at hdisj
    exact ⟨fun h => hdisj.1 (P.portY_strictMono h), fun h => hdisj.2 (P.portY_strictMono h)⟩
  · intro h k₁ k₂ hne
    have hne_x : P.featX (π k₁) ≠ P.featX (π k₂) :=
      fun heq => hne (π.injective (P.featX_inj heq))
    rw [leaderTrace_eq, leaderTrace_eq]
    rcases lt_or_gt_of_ne hne_x with hx | hx
    · rw [disjoint_poLeaderTrace_iff hx (P.featX_le _) (P.portY_strictMono.injective.ne hne)]
      have hc := h k₁ k₂ hx
      exact ⟨fun hv => hc.1 (P.portY_strictMono.lt_iff_lt.mp hv),
        fun hv => hc.2 (P.portY_strictMono.lt_iff_lt.mp hv)⟩
    · exact ((disjoint_poLeaderTrace_iff hx (P.featX_le _)
        (P.portY_strictMono.injective.ne hne.symm)).mpr
        ⟨fun hv => (h k₂ k₁ hx).1 (P.portY_strictMono.lt_iff_lt.mp hv),
         fun hv => (h k₂ k₁ hx).2 (P.portY_strictMono.lt_iff_lt.mp hv)⟩).symm

end PoInstance

/-- Binary split tree recording a crossing-free `po`-labeling on a port interval `[a, b)`:
each internal node assigns the unique leftmost active feature `feat` to port `port`, with
disjoint sub-trees on `[a, port)` and `[port + 1, b)`. -/
inductive PoTree (m : ℕ) where
  | empty : PoTree m
  | node (feat : Fin m) (port : Fin m) (left right : PoTree m) : PoTree m

/-- List of `(port, feature)` pairs stored in a `PoTree`. -/
def PoTree.pairs {m : ℕ} : PoTree m → List (Fin m × Fin m)
  | .empty => []
  | .node feat port l r => (port, feat) :: (l.pairs ++ r.pairs)

/-- `PoTree.pairs` of an empty split tree is empty. -/
theorem PoTree.pairs_empty {m : ℕ} : (PoTree.empty : PoTree m).pairs = [] := by
  unfold PoTree.pairs; rfl

/-- `PoTree.pairs` of a node prepends `(port, feat)` to the concatenated child pairs. -/
theorem PoTree.pairs_node {m : ℕ} (feat port : Fin m) (l r : PoTree m) :
    (PoTree.node feat port l r).pairs = (port, feat) :: (l.pairs ++ r.pairs) := by
  conv_lhs => unfold PoTree.pairs

/-- Predicate stating that feature `i` lies in the open vertical strip bounded by ports `a - 1`
(when `a > 0`) and `b` (when `b < m`). -/
def inPoStrip {m : ℕ} (P : PoInstance m) (a b : ℕ) (i : Fin m) : Prop :=
  (0 < a → ∀ hlt : a - 1 < m, P.portY ⟨a - 1, hlt⟩ < P.featY i) ∧
  (∀ hb : b < m, P.featY i < P.portY ⟨b, hb⟩)

/-- Characterization of `inPoStrip`. -/
theorem inPoStrip_iff {m : ℕ} (P : PoInstance m) (a b : ℕ) (i : Fin m) :
    inPoStrip P a b i ↔
      (0 < a → ∀ hlt : a - 1 < m, P.portY ⟨a - 1, hlt⟩ < P.featY i) ∧
      (∀ hb : b < m, P.featY i < P.portY ⟨b, hb⟩) := by
  unfold inPoStrip; rfl

end Papers.arxiv_2403_19052
