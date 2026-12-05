module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Paszkiewicz, "The Convex Peano Curve
   Does Exist", arXiv:2407.03016, https://arxiv.org/abs/2407.03016v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2407_03016.Defs

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Global Characterizations of Planar $\varrho$-Convexity

Boundary partitions $(\partial^+ \Delta, \partial^- \Delta)$, minimal-distance projections $P_s x$,
tangent $\varrho$-discs $B(s, x)$, excised components $E(s, x)$, $\varrho$-cuts $C(s, x)$, and the
cut-intersection implications $(\gamma) \Rightarrow (\beta) \Rightarrow (\alpha)$ together with
segment-interior and non-$\varrho$-convexity criteria inside a compact convex body
$T \in \mathcal{T}$, formalized under standard Lean axioms.

## Main declarations

* `posFrontier`, `negFrontier`, `subBodies`: boundary components
  $\partial^+ \Delta = (\partial \Delta) \cap \Delta$,
  $\partial^- \Delta = (\partial \Delta) \setminus \Delta$, and
  $\mathcal{F} = \{ t \in \mathcal{T} : t \subseteq T \}$.
* `minDistProj`, `tangentDisc`: minimal-distance projection $P_s x$ and unique tangent disc
  $B(s, x) \in \mathcal{B}_\varrho$ satisfying $P_{B(s, x)} x = P_s x$.
* `excisedComponent`, `rhoCut`, `rhoCutFamily`: excised connected component $E(s, x)$ of
  $T \setminus B(s, x)$, its complement $C(s, x) = T \setminus E(s, x)$, and $\mathcal{C}_\varrho$.
* `exists_biInter_rhoCutFamily_and_mem_rhoConvexFamily`, `biInter_rhoCutFamily_mem_rhoConvexFamily`,
  `segment_sdiff_endpoints_subset_interior`,
  `not_isRhoConvexAt_of_closedBall_inter_subset_of_not_subset`: cut-family representation and
  local obstruction lemmas for $\mathcal{F}_\varrho$.

## Source correspondence

* `posFrontier`, `negFrontier`: `main.tex` lines 1850–1854.
* `subBodies`, `minDistProj`, `tangentDisc`, `excisedComponent`, `rhoCut`, `rhoCutFamily`:
  `main.tex` lines 1945–1958.
* `exists_biInter_rhoCutFamily_and_mem_rhoConvexFamily`:  in
  `main.tex` lines 1971–1981.
* `segment_sdiff_endpoints_subset_interior`:  in
  `main.tex` lines 1986–1996.
* `not_isRhoConvexAt_of_closedBall_inter_subset_of_not_subset`:  in
  `main.tex` lines 2001–2016.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2407_03016

/-! ### 1. Positive and negative boundary components and sub-bodies ($\mathcal{F}$) -/

/-- Positive boundary component $\partial^+ \Delta = (\partial \Delta) \cap \Delta$. -/
def posFrontier (Δ : Set Plane) : Set Plane := frontier Δ ∩ Δ
/-- Negative boundary component $\partial^- \Delta = (\partial \Delta) \setminus \Delta$. -/
def negFrontier (Δ : Set Plane) : Set Plane := frontier Δ \ Δ

theorem posFrontier_def (Δ : Set Plane) : posFrontier Δ = frontier Δ ∩ Δ := by rfl
theorem negFrontier_def (Δ : Set Plane) : negFrontier Δ = frontier Δ \ Δ := by rfl
@[simp, grind =] theorem mem_posFrontier_iff {Δ : Set Plane} {x : Plane} :
    x ∈ posFrontier Δ ↔ x ∈ frontier Δ ∧ x ∈ Δ := by rfl
@[simp, grind =] theorem mem_negFrontier_iff {Δ : Set Plane} {x : Plane} :
    x ∈ negFrontier Δ ↔ x ∈ frontier Δ ∧ x ∉ Δ := by rfl

/-- Identification of $\partial^+ \Delta$ with $\Delta \setminus \mathrm{int}(\Delta)$. -/
theorem posFrontier_eq_sdiff_interior (Δ : Set Plane) : posFrontier Δ = Δ \ interior Δ := by
  ext x; simp only [mem_posFrontier_iff, frontier, Set.mem_sdiff]
  exact ⟨fun ⟨⟨_, hni⟩, hx⟩ ↦ ⟨hx, hni⟩, fun ⟨hx, hni⟩ ↦ ⟨⟨subset_closure hx, hni⟩, hx⟩⟩

/-- Identification of $\partial^- \Delta$ with $\overline{\Delta} \setminus \Delta$. -/
theorem negFrontier_eq_closure_sdiff (Δ : Set Plane) : negFrontier Δ = closure Δ \ Δ := by
  ext x; simp only [mem_negFrontier_iff, frontier, Set.mem_sdiff]
  exact ⟨fun ⟨⟨hcl, _⟩, hnx⟩ ↦ ⟨hcl, hnx⟩,
    fun ⟨hcl, hnx⟩ ↦ ⟨⟨hcl, fun hi ↦ hnx (interior_subset hi)⟩, hnx⟩⟩

/-- Partition of $\partial \Delta$ into $\partial^+ \Delta \cup \partial^- \Delta$. -/
theorem frontier_eq_posFrontier_union_negFrontier (Δ : Set Plane) :
    frontier Δ = posFrontier Δ ∪ negFrontier Δ := by
  ext x; simp only [Set.mem_union, mem_posFrontier_iff, mem_negFrontier_iff]; tauto

/-- A planar subset is closed if and only if its negative boundary $\partial^- \Delta$ is empty. -/
theorem negFrontier_eq_empty_iff_isClosed {Δ : Set Plane} : negFrontier Δ = ∅ ↔ IsClosed Δ := by
  rw [negFrontier_eq_closure_sdiff, Set.sdiff_eq_empty, closure_subset_iff_isClosed]

/-- Family $\mathcal{F} = \{ t \in \mathcal{T} : t \subseteq T \}$ of compact convex sub-bodies. -/
def subBodies (T : Set Plane) : Set (Set Plane) := { t ∈ compactConvexBodies | t ⊆ T }

theorem subBodies_def (T : Set Plane) : subBodies T = { t ∈ compactConvexBodies | t ⊆ T } := by rfl
@[simp, grind =] theorem mem_subBodies_iff {T t : Set Plane} :
    t ∈ subBodies T ↔ t ∈ compactConvexBodies ∧ t ⊆ T := by rfl

/-- Every $\varrho$-convex sub-body $t \in \mathcal{F}_\varrho$ belongs to $\mathcal{F}$. -/
theorem rhoConvexFamily_subset_subBodies {T : Set Plane} {ρ : ℝ} :
    rhoConvexFamily T ρ ⊆ subBodies T := fun _ ht ↦
  let ⟨hb, hs, _⟩ := mem_rhoConvexFamily_iff.mp ht; mem_subBodies_iff.mpr ⟨hb, hs⟩

/-! ### 2. Minimal-distance projection $P_s x$ and tangent disc $B(s, x)$ -/

/-- Minimal-distance projection $P_s x$ of $x \in \mathbb{R}^2$ onto $s \subseteq \mathbb{R}^2$. -/
noncomputable def minDistProj (s : Set Plane) (x : Plane) : Plane := Metric.nearestPointProj s x

theorem minDistProj_def (s : Set Plane) (x : Plane) :
    minDistProj s x = Metric.nearestPointProj s x := by rfl

private theorem mem_unpSet_of_closed_convex {s : Set Plane} (hne : s.Nonempty) (hcl : IsClosed s)
    (hcv : Convex ℝ s) (x : Plane) : x ∈ Metric.unpSet s := by
  rw [Metric.unpSet_eq_univ_of_isClosed_convex hne hcl hcv]; trivial

/-- For a nonempty closed convex set $s$, $P_s x \in s$. -/
theorem minDistProj_mem {s : Set Plane} (hne : s.Nonempty) (hcl : IsClosed s) (hcv : Convex ℝ s)
    (x : Plane) : minDistProj s x ∈ s :=
  Metric.nearestPointProj_mem_of_mem_unpSet (mem_unpSet_of_closed_convex hne hcl hcv x)

/-- For a nonempty closed convex set $s$ and any $z \in s$, $\|x - P_s x\| \le \|x - z\|$. -/
theorem norm_sub_minDistProj_le {s : Set Plane} (hne : s.Nonempty) (hcl : IsClosed s)
    (hcv : Convex ℝ s) (x : Plane) {z : Plane} (hz : z ∈ s) :
    ‖x - minDistProj s x‖ ≤ ‖x - z‖ :=
  (Metric.mem_metricProjSet_iff_norm.mp (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet
    (mem_unpSet_of_closed_convex hne hcl hcv x))).2 z hz

/-- For a nonempty closed convex set $s$, $d(x, P_s x) = \mathrm{infDist}(x, s)$. -/
theorem dist_minDistProj_eq_infDist {s : Set Plane} (hne : s.Nonempty) (hcl : IsClosed s)
    (hcv : Convex ℝ s) (x : Plane) : dist x (minDistProj s x) = Metric.infDist x s :=
  Metric.dist_nearestPointProj_of_mem_unpSet (mem_unpSet_of_closed_convex hne hcl hcv x)

/-- Characterization $P_s x = y \iff y \in s \wedge \forall z \in s,\; \|x - y\| \le \|x - z\|$ on
nonempty closed convex sets. -/
theorem minDistProj_eq_iff {s : Set Plane} (hne : s.Nonempty) (hcl : IsClosed s)
    (hcv : Convex ℝ s) {x y : Plane} :
    minDistProj s x = y ↔ y ∈ s ∧ ∀ z ∈ s, ‖x - y‖ ≤ ‖x - z‖ := by
  rw [← Metric.mem_metricProjSet_iff_norm, minDistProj_def]
  have hunp := mem_unpSet_of_closed_convex hne hcl hcv x
  exact ⟨fun h ↦ h ▸ Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp,
    fun hy ↦ (Metric.eq_nearestPointProj_of_mem_unpSet hunp hy).symm⟩

/-- Variational inequality $\langle x - P_s x, z - P_s x \rangle \le 0$ for $z \in s$. -/
theorem inner_sub_minDistProj_le_zero {s : Set Plane} (hne : s.Nonempty) (hcl : IsClosed s)
    (hcv : Convex ℝ s) (x : Plane) {z : Plane} (hz : z ∈ s) :
    ⟪x - minDistProj s x, z - minDistProj s x⟫ ≤ 0 :=
  ((Metric.mem_metricProjSet_iff_inner_le_zero hcv).mp
    (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet
      (mem_unpSet_of_closed_convex hne hcl hcv x))).2 z hz

/-- On $s$ itself, $P_s x = x$. -/
theorem minDistProj_of_mem {s : Set Plane} {x : Plane} (hx : x ∈ s) : minDistProj s x = x :=
  Metric.nearestPointProj_of_mem hx

/-- Minimal-distance projection onto a singleton $\{y\}$ equals $y$. -/
@[simp] theorem minDistProj_singleton (y x : Plane) : minDistProj ({y} : Set Plane) x = y := by
  rw [minDistProj_eq_iff (Set.singleton_nonempty y) isClosed_singleton (convex_singleton y)]; simp

/-- For $x \notin s$ with $s$ nonempty closed convex, $P_s x \ne x$. -/
theorem minDistProj_ne_self_of_notMem {s : Set Plane} (hne : s.Nonempty) (hcl : IsClosed s)
    (hcv : Convex ℝ s) {x : Plane} (hx : x ∉ s) : minDistProj s x ≠ x :=
  fun heq ↦ hx (heq ▸ minDistProj_mem hne hcl hcv x)

/-- For $x \notin s$ with $s$ nonempty closed convex, $P_s x \in \partial s$. -/
theorem minDistProj_mem_frontier_of_notMem {s : Set Plane} (hne : s.Nonempty) (hcl : IsClosed s)
    (hcv : Convex ℝ s) {x : Plane} (hx : x ∉ s) : minDistProj s x ∈ frontier s := by
  set y := minDistProj s x
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (minDistProj_ne_self_of_notMem hne hcl hcv hx).symm)
  refine ⟨subset_closure (minDistProj_mem hne hcl hcv x), fun hy_int ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
  let τ : ℝ := min (1 / 2) (δ / (2 * ‖x - y‖))
  have hτ_pos : 0 < τ := by positivity
  have hτ_lt : τ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hzs : y + τ • (x - y) ∈ s := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hτ_pos.le]
    have hle := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (δ / (2 * ‖x - y‖))) hpos.le
    have hsimp : δ / (2 * ‖x - y‖) * ‖x - y‖ = δ / 2 := by field_simp
    linarith
  have hmin := norm_sub_minDistProj_le hne hcl hcv x hzs
  have hxz : x - (y + τ • (x - y)) = (1 - τ) • (x - y) := by rw [sub_smul, one_smul]; abel
  rw [hxz, norm_smul, Real.norm_of_nonneg (by linarith)] at hmin; nlinarith

/-- Explicit formula for the minimal-distance projection onto $\overline{B}(c, \varrho)$ for
$x \notin \overline{B}(c, \varrho)$. -/
theorem minDistProj_closedBall_of_notMem {c x : Plane} {ρ : ℝ} (hρ : 0 < ρ)
    (hx : x ∉ Metric.closedBall c ρ) :
    minDistProj (Metric.closedBall c ρ) x = c + (ρ / ‖x - c‖) • (x - c) := by
  have hxc : ρ < ‖x - c‖ := not_le.mp (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)
  have hxc_pos : 0 < ‖x - c‖ := hρ.trans hxc
  have hB := closedBall_mem_compactConvexBodies c hρ
  have hB_cv := convex_of_mem_compactConvexBodies hB
  rw [minDistProj_eq_iff (nonempty_of_mem_compactConvexBodies hB)
      (isClosed_of_mem_compactConvexBodies hB) hB_cv,
    ← Metric.mem_metricProjSet_iff_norm, Metric.mem_metricProjSet_iff_inner_le_zero hB_cv]
  set p : Plane := c + (ρ / ‖x - c‖) • (x - c)
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ ρ hxc_pos.ne']
  · rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hxp : x - p = (1 - ρ / ‖x - c‖) • (x - c) := by
      dsimp only [p]; rw [sub_smul, one_smul]; abel
    have hzp : z - p = (z - c) - (ρ / ‖x - c‖) • (x - c) := by dsimp only [p]; abel
    have hcoeff : 0 < 1 - ρ / ‖x - c‖ := sub_pos.mpr ((div_lt_one hxc_pos).mpr hxc)
    rw [hxp, hzp, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hprod : ρ / ‖x - c‖ * ‖x - c‖ ^ 2 = ρ * ‖x - c‖ := by field_simp
    rw [hprod]
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff.le
      (by nlinarith [real_inner_le_norm (x - c) (z - c)])

/-- Tangent $\varrho$-disc $B(s, x) = \overline{B}(P_s x - \frac{\varrho}{\|x - P_s x\|}(x - P_s x),
\varrho)$. -/
noncomputable def tangentDisc (ρ : ℝ) (s : Set Plane) (x : Plane) : Set Plane :=
  let y := minDistProj s x
  Metric.closedBall (y - (ρ / ‖x - y‖) • (x - y)) ρ

theorem tangentDisc_def (ρ : ℝ) (s : Set Plane) (x : Plane) : tangentDisc ρ s x =
    Metric.closedBall (minDistProj s x -
      (ρ / ‖x - minDistProj s x‖) • (x - minDistProj s x)) ρ := by rfl

/-- Every tangent disc $B(s, x)$ belongs to $\mathcal{B}_\varrho$. -/
theorem tangentDisc_mem_discsOfRadius (ρ : ℝ) (s : Set Plane) (x : Plane) :
    tangentDisc ρ s x ∈ discsOfRadius ρ := mem_discsOfRadius_iff.mpr ⟨_, rfl⟩

/-- For $x \notin s$ ($s$ nonempty closed convex) and $\varrho > 0$, $x \notin B(s, x)$. -/
theorem notMem_tangentDisc_self {ρ : ℝ} (hρ : 0 < ρ) {s : Set Plane} (hne : s.Nonempty)
    (hcl : IsClosed s) (hcv : Convex ℝ s) {x : Plane} (hx : x ∉ s) : x ∉ tangentDisc ρ s x := by
  rw [tangentDisc_def, Metric.mem_closedBall, dist_eq_norm]
  set y := minDistProj s x
  have hxy : 0 < ‖x - y‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (minDistProj_ne_self_of_notMem hne hcl hcv hx).symm)
  have hsub : x - (y - (ρ / ‖x - y‖) • (x - y)) = (1 + ρ / ‖x - y‖) • (x - y) := by
    rw [add_smul, one_smul]; abel
  rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hval : (1 + ρ / ‖x - y‖) * ‖x - y‖ = ‖x - y‖ + ρ := by field_simp
  rw [hval]; linarith

/-- Unique characterization $B = B(s, x) \iff B \in \mathcal{B}_\varrho \wedge P_B x = P_s x$ for
$\varrho > 0$, nonempty closed convex $s$, and $x \notin s$. -/
theorem eq_tangentDisc_iff {ρ : ℝ} (hρ : 0 < ρ) {s : Set Plane} (hne : s.Nonempty)
    (hcl : IsClosed s) (hcv : Convex ℝ s) {x : Plane} (hx : x ∉ s) {B : Set Plane} :
    B = tangentDisc ρ s x ↔ B ∈ discsOfRadius ρ ∧ minDistProj B x = minDistProj s x := by
  set y := minDistProj s x
  have hxy_ne : y ≠ x := minDistProj_ne_self_of_notMem hne hcl hcv hx
  have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy_ne.symm)
  constructor
  · rintro rfl
    refine ⟨tangentDisc_mem_discsOfRadius ρ s x, ?_⟩
    have hnot := notMem_tangentDisc_self hρ hne hcl hcv hx
    rw [tangentDisc_def, minDistProj_closedBall_of_notMem hρ hnot]
    set c : Plane := y - (ρ / ‖x - y‖) • (x - y)
    have hxc : x - c = ((‖x - y‖ + ρ) / ‖x - y‖) • (x - y) := by
      dsimp only [c]; have h1 : (‖x - y‖ + ρ) / ‖x - y‖ = 1 + ρ / ‖x - y‖ := by field_simp
      rw [h1, add_smul, one_smul]; abel
    have hnorm : ‖x - c‖ = ‖x - y‖ + ρ := by
      rw [hxc, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hxy.ne']
    rw [hnorm, hxc, smul_smul]
    have hrat : ρ / (‖x - y‖ + ρ) * ((‖x - y‖ + ρ) / ‖x - y‖) = ρ / ‖x - y‖ := by field_simp
    rw [hrat]; dsimp only [c]; abel
  · rintro ⟨hB_mem, hproj⟩
    rcases mem_discsOfRadius_iff.mp hB_mem with ⟨c', rfl⟩
    have hx_not : x ∉ Metric.closedBall c' ρ := fun hmem ↦
      hxy_ne (hproj.symm.trans (minDistProj_of_mem hmem))
    rw [minDistProj_closedBall_of_notMem hρ hx_not] at hproj
    have hxc' : ρ < ‖x - c'‖ :=
      not_le.mp (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_not)
    have hxc'_pos : 0 < ‖x - c'‖ := hρ.trans hxc'
    have hxy_eq : x - y = ((‖x - c'‖ - ρ) / ‖x - c'‖) • (x - c') := by
      have h1 : (‖x - c'‖ - ρ) / ‖x - c'‖ = 1 - ρ / ‖x - c'‖ := by field_simp
      rw [h1, sub_smul, one_smul, ← hproj]; abel
    have hnorm_xy : ‖x - y‖ = ‖x - c'‖ - ρ := by
      rw [hxy_eq, norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hxc'.le) hxc'_pos.le),
        div_mul_cancel₀ _ hxc'_pos.ne']
    have hsmul_eq : (ρ / ‖x - y‖) • (x - y) = (ρ / ‖x - c'‖) • (x - c') := by
      rw [hnorm_xy, hxy_eq, smul_smul]; congr 1
      have hne_sub : ‖x - c'‖ - ρ ≠ 0 := sub_ne_zero.mpr hxc'.ne'
      field_simp
    rw [tangentDisc_def]; congr 1; change c' = y - (ρ / ‖x - y‖) • (x - y)
    rw [hsmul_eq, ← hproj]; abel

/-- For $\varrho > 0$, nonempty closed convex $s$, and $x \notin s$,
$P_s x \in \partial B(s, x)$. -/
theorem minDistProj_mem_frontier_tangentDisc {ρ : ℝ} (hρ : 0 < ρ) {s : Set Plane}
    (hne : s.Nonempty) (hcl : IsClosed s) (hcv : Convex ℝ s) {x : Plane} (hx : x ∉ s) :
    minDistProj s x ∈ frontier (tangentDisc ρ s x) := by
  rw [← ((eq_tangentDisc_iff hρ hne hcl hcv hx).mp rfl).2]
  have hB : tangentDisc ρ s x ∈ compactConvexBodies := by
    rw [tangentDisc_def]; exact closedBall_mem_compactConvexBodies _ hρ
  exact minDistProj_mem_frontier_of_notMem (nonempty_of_mem_compactConvexBodies hB)
    (isClosed_of_mem_compactConvexBodies hB) (convex_of_mem_compactConvexBodies hB)
    (notMem_tangentDisc_self hρ hne hcl hcv hx)

/-- For $\varrho > 0$, nonempty closed convex $s$, and $x \notin s$, $P_s x \in B(s, x)$. -/
theorem minDistProj_mem_tangentDisc {ρ : ℝ} (hρ : 0 < ρ) {s : Set Plane} (hne : s.Nonempty)
    (hcl : IsClosed s) (hcv : Convex ℝ s) {x : Plane} (hx : x ∉ s) :
    minDistProj s x ∈ tangentDisc ρ s x := by
  have hclB : IsClosed (tangentDisc ρ s x) := by
    rw [tangentDisc_def]; exact Metric.isClosed_closedBall
  exact hclB.closure_eq ▸ frontier_subset_closure
    (minDistProj_mem_frontier_tangentDisc hρ hne hcl hcv hx)

/-- Every $z \in B(s, x)$ satisfies $\langle x - P_s x, z - P_s x \rangle \le 0$. -/
theorem inner_sub_minDistProj_le_zero_of_mem_tangentDisc {ρ : ℝ} (hρ : 0 < ρ) {s : Set Plane}
    (hne : s.Nonempty) (hcl : IsClosed s) (hcv : Convex ℝ s) {x : Plane} (hx : x ∉ s)
    {z : Plane} (hz : z ∈ tangentDisc ρ s x) : ⟪x - minDistProj s x, z - minDistProj s x⟫ ≤ 0 := by
  have hB : tangentDisc ρ s x ∈ compactConvexBodies := by
    rw [tangentDisc_def]; exact closedBall_mem_compactConvexBodies _ hρ
  rw [← ((eq_tangentDisc_iff hρ hne hcl hcv hx).mp rfl).2]
  exact inner_sub_minDistProj_le_zero (nonempty_of_mem_compactConvexBodies hB)
    (isClosed_of_mem_compactConvexBodies hB) (convex_of_mem_compactConvexBodies hB) x hz

/-- Monotonicity $B_{\varrho_1}(s, x) \subseteq B_{\varrho_2}(s, x)$ for $\varrho_1 \le
\varrho_2$. -/
theorem tangentDisc_subset_tangentDisc {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) {s : Set Plane}
    (hne : s.Nonempty) (hcl : IsClosed s) (hcv : Convex ℝ s) {x : Plane} (hx : x ∉ s) :
    tangentDisc ρ₁ s x ⊆ tangentDisc ρ₂ s x := fun z hz ↦ by
  set y := minDistProj s x
  have hxy : 0 < ‖x - y‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (minDistProj_ne_self_of_notMem hne hcl hcv hx).symm)
  rw [tangentDisc_def, Metric.mem_closedBall, dist_eq_norm] at hz ⊢
  let u : Plane := (‖x - y‖)⁻¹ • (x - y)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hxy.ne']
  have hc (r : ℝ) : y - (r / ‖x - y‖) • (x - y) = y - r • u := by
    dsimp only [u]; rw [smul_smul, div_eq_mul_inv, mul_comm]
  rw [hc ρ₁] at hz; rw [hc ρ₂]
  have hdecomp : z - (y - ρ₂ • u) = (z - (y - ρ₁ • u)) + (ρ₂ - ρ₁) • u := by rw [sub_smul]; abel
  rw [hdecomp]
  calc ‖(z - (y - ρ₁ • u)) + (ρ₂ - ρ₁) • u‖
      ≤ ‖z - (y - ρ₁ • u)‖ + ‖(ρ₂ - ρ₁) • u‖ := norm_add_le _ _
    _ = ‖z - (y - ρ₁ • u)‖ + (ρ₂ - ρ₁) := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hρ), hu, mul_one]
    _ ≤ ρ₂ := by linarith

/-! ### 3. Excised components $E(s, x)$, $\varrho$-cuts $C(s, x)$, and $\mathcal{C}_\varrho$ -/

private theorem combo_sub_center (y w c : Plane) (τ : ℝ) :
    (1 - τ) • y + τ • w - c = (y - c) + τ • (w - y) := by rw [sub_smul, one_smul, smul_sub]; abel

private theorem combo_mem_interior {s : Set Plane} (hs : Convex ℝ s) {y w : Plane}
    (hy : y ∈ s) (hw : w ∈ interior s) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) :
    (1 - τ) • y + τ • w ∈ interior s := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨τ * r, by positivity, ?_⟩)
  intro q hq
  rw [Metric.mem_ball, dist_eq_norm] at hq
  let w' : Plane := w + τ⁻¹ • (q - ((1 - τ) • y + τ • w))
  have hw' : w' ∈ s := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_lt_iff₀ hτ₀).mpr hq
  have hcomb : (1 - τ) • y + τ • w' = q := by
    dsimp only [w']; rw [smul_add, smul_smul, mul_inv_cancel₀ hτ₀.ne', one_smul]; abel
  exact hcomb ▸ hs hy hw' (sub_nonneg.mpr hτ₁) hτ₀.le (sub_add_cancel 1 τ)

private theorem exists_inter_ball_subset_connectedComponentIn {T B : Set Plane} (hT : Convex ℝ T)
    (hB : IsClosed B) {x z : Plane} (hz : z ∈ connectedComponentIn (T \ B) x) :
    ∃ r > 0, T ∩ Metric.ball z r ⊆ connectedComponentIn (T \ B) x := by
  have hzTB : z ∈ T \ B := connectedComponentIn_subset (T \ B) x hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hB.isOpen_compl z hzTB.2
  have hsub : T ∩ Metric.ball z r ⊆ T \ B := fun p ⟨hpT, hpB⟩ ↦ ⟨hpT, hball hpB⟩
  have heq : connectedComponentIn (T \ B) x = connectedComponentIn (T \ B) z :=
    connectedComponentIn_eq hz
  exact ⟨r, hr, heq ▸ (hT.inter (convex_ball z r)).isPreconnected.subset_connectedComponentIn
    ⟨hzTB.1, Metric.mem_ball_self hr⟩ hsub⟩

private theorem isClosed_sdiff_connectedComponentIn {T B : Set Plane} (hT_cl : IsClosed T)
    (hT_cv : Convex ℝ T) (hB : IsClosed B) (x : Plane) :
    IsClosed (T \ connectedComponentIn (T \ B) x) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro w hw
  by_cases hwT : w ∈ T
  · have hwE : w ∈ connectedComponentIn (T \ B) x := by by_contra hnot; exact hw ⟨hwT, hnot⟩
    obtain ⟨r, hr, hsub⟩ := exists_inter_ball_subset_connectedComponentIn hT_cv hB hwE
    exact ⟨r, hr, fun q hq ⟨hqT, hqE⟩ ↦ hqE (hsub ⟨hqT, hq⟩)⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hT_cl.isOpen_compl w hwT
    exact ⟨r, hr, fun q hq ⟨hqT, _⟩ ↦ hball hq hqT⟩

private theorem negFrontier_connectedComponentIn_subset {T B : Set Plane} (hT_cl : IsClosed T)
    (hT_cv : Convex ℝ T) (hB : IsClosed B) {x : Plane} :
    negFrontier (connectedComponentIn (T \ B) x) ⊆ T ∩ frontier B := by
  rintro z hz
  rw [negFrontier_eq_closure_sdiff] at hz
  rcases hz with ⟨hz_cl, hz_notE⟩
  have hE_sub := connectedComponentIn_subset (T \ B) x
  have hzT : z ∈ T := hT_cl.closure_eq ▸ closure_mono (hE_sub.trans Set.sdiff_subset) hz_cl
  have hzB : z ∈ B := by
    by_contra hz_notB
    obtain ⟨r, hr, hsub⟩ := exists_inter_ball_subset_connectedComponentIn hT_cv hB
      (mem_connectedComponentIn ⟨hzT, hz_notB⟩)
    obtain ⟨w, hwE, hw_ball⟩ := Metric.mem_closure_iff.mp hz_cl r hr
    have hw_in_z := hsub ⟨(hE_sub hwE).1, Metric.mem_ball_comm.mp hw_ball⟩
    have heq := (connectedComponentIn_eq hw_in_z).trans (connectedComponentIn_eq hwE).symm
    exact hz_notE (heq ▸ mem_connectedComponentIn ⟨hzT, hz_notB⟩)
  refine ⟨hzT, subset_closure hzB, fun hz_intB ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_intB)
  obtain ⟨w, hwE, hw_ball⟩ := Metric.mem_closure_iff.mp hz_cl r hr
  exact (hE_sub hwE).2 (hball (Metric.mem_ball_comm.mp hw_ball))

private theorem convex_sdiff_connectedComponentIn {T B : Set Plane} (hT : Convex ℝ T)
    (hB : Convex ℝ B) (x : Plane) : Convex ℝ (T \ connectedComponentIn (T \ B) x) := by
  set E := connectedComponentIn (T \ B) x
  rintro p ⟨hpT, hpE⟩ q ⟨hqT, hqE⟩ a b ha hb hab
  refine ⟨hT hpT hqT ha hb hab, fun hzE ↦ ?_⟩
  set z : Plane := a • p + b • q
  have hzTB : z ∈ T \ B := connectedComponentIn_subset (T \ B) x hzE
  have ha_pos : 0 < a := lt_of_le_of_ne ha fun ha0 ↦ by
    subst ha0; simp only [zero_add] at hab; subst hab
    simp only [zero_smul, one_smul, zero_add, z] at hzE; exact hqE hzE
  have hb_pos : 0 < b := lt_of_le_of_ne hb fun hb0 ↦ by
    subst hb0; simp only [add_zero] at hab; subst hab
    simp only [one_smul, zero_smul, add_zero, z] at hzE; exact hpE hzE
  have hseg : segment ℝ p z ⊆ T \ B ∨ segment ℝ z q ⊆ T \ B := by
    by_contra hnot; push Not at hnot
    obtain ⟨u, ⟨α₁, α₂, hα₁, hα₂, hα, rfl⟩, huB⟩ := Set.not_subset.mp hnot.1
    obtain ⟨v, ⟨β₁, β₂, hβ₁, hβ₂, hβ, rfl⟩, hvB⟩ := Set.not_subset.mp hnot.2
    have huB' : α₁ • p + α₂ • z ∈ B := by
      by_contra hunB; exact huB ⟨hT hpT hzTB.1 hα₁ hα₂ hα, hunB⟩
    have hvB' : β₁ • z + β₂ • q ∈ B := by
      by_contra hvnB; exact hvB ⟨hT hzTB.1 hqT hβ₁ hβ₂ hβ, hvnB⟩
    have hpz : p - z = -b • (q - p) := by
      dsimp only [z]
      calc p - (a • p + b • q) = (a + b) • p - (a • p + b • q) := by rw [hab, one_smul]
        _ = -b • (q - p) := by rw [add_smul, neg_smul, smul_sub]; abel
    have huz : α₁ • p + α₂ • z - z = -(α₁ * b) • (q - p) := by
      calc α₁ • p + α₂ • z - z = α₁ • p + α₂ • z - (α₁ + α₂) • z := by rw [hα, one_smul]
        _ = α₁ • (p - z) := by rw [add_smul, smul_sub]; abel
        _ = -(α₁ * b) • (q - p) := by rw [hpz, neg_smul, smul_neg, smul_smul, neg_smul]
    have hqz : q - z = a • (q - p) := by
      dsimp only [z]
      calc q - (a • p + b • q) = (a + b) • q - (a • p + b • q) := by rw [hab, one_smul]
        _ = a • (q - p) := by rw [add_smul, smul_sub]; abel
    have hvz : β₁ • z + β₂ • q - z = (β₂ * a) • (q - p) := by
      calc β₁ • z + β₂ • q - z = β₁ • z + β₂ • q - (β₁ + β₂) • z := by rw [hβ, one_smul]
        _ = β₂ • (q - z) := by rw [add_smul, smul_sub]; abel
        _ = (β₂ * a) • (q - p) := by rw [hqz, smul_smul]
    set s : ℝ := α₁ * b; set t_w : ℝ := β₂ * a
    have hs : 0 ≤ s := mul_nonneg hα₁ hb
    have ht_w : 0 ≤ t_w := mul_nonneg hβ₂ ha
    by_cases hst : s + t_w = 0
    · have hα₁0 : α₁ = 0 := (mul_eq_zero.mp (by linarith : s = 0)).resolve_right hb_pos.ne'
      subst hα₁0; simp only [zero_add] at hα; subst hα
      simp only [zero_smul, one_smul, zero_add] at huB'; exact hzTB.2 huB'
    · have hst_pos : 0 < s + t_w := lt_of_le_of_ne (add_nonneg hs ht_w) (Ne.symm hst)
      have hz_comb : (t_w / (s + t_w)) • (α₁ • p + α₂ • z) +
          (s / (s + t_w)) • (β₁ • z + β₂ • q) = z := by
        have hdiff : (t_w / (s + t_w)) • (α₁ • p + α₂ • z - z) +
            (s / (s + t_w)) • (β₁ • z + β₂ • q - z) = 0 := by
          rw [huz, hvz, neg_smul, smul_neg, smul_smul, smul_smul]
          have hcoeff : t_w / (s + t_w) * s = s / (s + t_w) * t_w := by ring
          rw [hcoeff, neg_add_cancel]
        have hsum : t_w / (s + t_w) + s / (s + t_w) = 1 := by
          rw [← add_div, add_comm, div_self hst_pos.ne']
        calc (t_w / (s + t_w)) • (α₁ • p + α₂ • z) + (s / (s + t_w)) • (β₁ • z + β₂ • q)
            = (t_w / (s + t_w)) • (α₁ • p + α₂ • z - z) +
                (s / (s + t_w)) • (β₁ • z + β₂ • q - z) +
                (t_w / (s + t_w) + s / (s + t_w)) • z := by rw [smul_sub, smul_sub, add_smul]; abel
          _ = z := by rw [hdiff, hsum, zero_add, one_smul]
      exact hzTB.2 (hz_comb ▸ hB huB' hvB' (by positivity) (by positivity)
        (by rw [← add_div, add_comm, div_self hst_pos.ne']))
  have heq : connectedComponentIn (T \ B) z = E := (connectedComponentIn_eq hzE).symm
  rcases hseg with hpz | hzq
  · exact hpE (heq ▸ (convex_segment p z).isPreconnected.subset_connectedComponentIn
      (right_mem_segment ℝ p z) hpz (left_mem_segment ℝ p z))
  · exact hqE (heq ▸ (convex_segment z q).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ z q) hzq (right_mem_segment ℝ z q))

/-- Connected component $E(s, x)$ of $T \setminus B(s, x)$ containing $x$. -/
noncomputable def excisedComponent (T : Set Plane) (ρ : ℝ) (s : Set Plane) (x : Plane) :
    Set Plane := connectedComponentIn (T \ tangentDisc ρ s x) x

/-- Relative complement $C(s, x) = T \setminus E(s, x)$ inside $T$. -/
noncomputable def rhoCut (T : Set Plane) (ρ : ℝ) (s : Set Plane) (x : Plane) : Set Plane :=
  T \ excisedComponent T ρ s x

/-- Family $\mathcal{C}_\varrho$ of sets $T \setminus E$ where $E$ is a nonempty connected
component of $T \setminus B$ for some $B \in \mathcal{B}_\varrho$ with
$\mathrm{int}(T \cap B) \ne \emptyset$ and $T \setminus B \ne \emptyset$. -/
def rhoCutFamily (T : Set Plane) (ρ : ℝ) : Set (Set Plane) :=
  { C | ∃ B ∈ discsOfRadius ρ, (interior (T ∩ B)).Nonempty ∧ (T \ B).Nonempty ∧
    ∃ x ∈ T \ B, C = T \ connectedComponentIn (T \ B) x }

theorem excisedComponent_def (T : Set Plane) (ρ : ℝ) (s : Set Plane) (x : Plane) :
    excisedComponent T ρ s x = connectedComponentIn (T \ tangentDisc ρ s x) x := by rfl
theorem rhoCut_def (T : Set Plane) (ρ : ℝ) (s : Set Plane) (x : Plane) :
    rhoCut T ρ s x = T \ excisedComponent T ρ s x := by rfl
theorem rhoCutFamily_def (T : Set Plane) (ρ : ℝ) : rhoCutFamily T ρ =
    { C | ∃ B ∈ discsOfRadius ρ, (interior (T ∩ B)).Nonempty ∧ (T \ B).Nonempty ∧
      ∃ x ∈ T \ B, C = T \ connectedComponentIn (T \ B) x } := by rfl

@[simp, grind =] theorem mem_rhoCut_iff {T : Set Plane} {ρ : ℝ} {s : Set Plane} {x z : Plane} :
    z ∈ rhoCut T ρ s x ↔ z ∈ T ∧ z ∉ excisedComponent T ρ s x := by rfl
@[simp, grind =] theorem mem_rhoCutFamily_iff {T : Set Plane} {ρ : ℝ} {C : Set Plane} :
    C ∈ rhoCutFamily T ρ ↔ ∃ B ∈ discsOfRadius ρ, (interior (T ∩ B)).Nonempty ∧
      (T \ B).Nonempty ∧ ∃ x ∈ T \ B, C = T \ connectedComponentIn (T \ B) x := by rfl

/-- For $\varrho > 0$, nonempty closed convex $s$, and $x \in T \setminus s$, $x \in E(s, x)$. -/
theorem self_mem_excisedComponent {T : Set Plane} {ρ : ℝ} (hρ : 0 < ρ) {s : Set Plane}
    (hne : s.Nonempty) (hcl : IsClosed s) (hcv : Convex ℝ s) {x : Plane} (hx : x ∈ T \ s) :
    x ∈ excisedComponent T ρ s x :=
  mem_connectedComponentIn ⟨hx.1, notMem_tangentDisc_self hρ hne hcl hcv hx.2⟩

/-- Every excised component $E(s, x)$ lies in $T \setminus B(s, x)$. -/
theorem excisedComponent_subset_sdiff (T : Set Plane) (ρ : ℝ) (s : Set Plane) (x : Plane) :
    excisedComponent T ρ s x ⊆ T \ tangentDisc ρ s x := connectedComponentIn_subset _ _

/-- Every $\varrho$-cut $C(s, x)$ is contained in $T$. -/
theorem rhoCut_subset (T : Set Plane) (ρ : ℝ) (s : Set Plane) (x : Plane) :
    rhoCut T ρ s x ⊆ T := Set.sdiff_subset

/-- The intersection $T \cap B(s, x)$ is contained in $C(s, x)$. -/
theorem inter_tangentDisc_subset_rhoCut (T : Set Plane) (ρ : ℝ) (s : Set Plane) (x : Plane) :
    T ∩ tangentDisc ρ s x ⊆ rhoCut T ρ s x :=
  fun _ ⟨hzT, hzB⟩ ↦ ⟨hzT, fun hzE ↦ (excisedComponent_subset_sdiff T ρ s x hzE).2 hzB⟩

/-- Antitonicity $E_{\varrho_2}(s, x) \subseteq E_{\varrho_1}(s, x)$ for $\varrho_1 \le
\varrho_2$. -/
theorem excisedComponent_subset_excisedComponent {T : Set Plane} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    {s : Set Plane} (hne : s.Nonempty) (hcl : IsClosed s) (hcv : Convex ℝ s) {x : Plane}
    (hx : x ∉ s) : excisedComponent T ρ₂ s x ⊆ excisedComponent T ρ₁ s x :=
  connectedComponentIn_mono x
    (Set.sdiff_subset_sdiff_right (tangentDisc_subset_tangentDisc hρ hne hcl hcv hx))

/-- Monotonicity $C_{\varrho_1}(s, x) \subseteq C_{\varrho_2}(s, x)$ for $\varrho_1 \le
\varrho_2$. -/
theorem rhoCut_subset_rhoCut {T : Set Plane} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    {s : Set Plane} (hne : s.Nonempty) (hcl : IsClosed s) (hcv : Convex ℝ s) {x : Plane}
    (hx : x ∉ s) : rhoCut T ρ₁ s x ⊆ rhoCut T ρ₂ s x :=
  Set.sdiff_subset_sdiff_right (excisedComponent_subset_excisedComponent hρ hne hcl hcv hx)

/-- Every $\varrho$-cut $C \in \mathcal{C}_\varrho$ is a compact convex sub-body in
$\mathcal{F}$. -/
theorem rhoCutFamily_subset_subBodies {T : Set Plane} (hT : T ∈ compactConvexBodies) {ρ : ℝ}
    {C : Set Plane} (hC : C ∈ rhoCutFamily T ρ) : C ∈ subBodies T := by
  rcases mem_rhoCutFamily_iff.mp hC with ⟨B, hB_mem, hint, _, x, _, rfl⟩
  rcases mem_discsOfRadius_iff.mp hB_mem with ⟨c, rfl⟩
  have hT_cv := convex_of_mem_compactConvexBodies hT
  have hcl : IsClosed (T \ connectedComponentIn (T \ Metric.closedBall c ρ) x) :=
    isClosed_sdiff_connectedComponentIn (isClosed_of_mem_compactConvexBodies hT) hT_cv
      (Metric.isClosed_closedBall : IsClosed (Metric.closedBall c ρ)) x
  have hsub_int : T ∩ Metric.closedBall c ρ ⊆
      T \ connectedComponentIn (T \ Metric.closedBall c ρ) x :=
    fun _ ⟨hzT, hzB⟩ ↦ ⟨hzT, fun hzE ↦ (connectedComponentIn_subset _ x hzE).2 hzB⟩
  exact mem_subBodies_iff.mpr ⟨mem_compactConvexBodies_iff.mpr
    ⟨(isCompact_of_mem_compactConvexBodies hT).of_isClosed_subset hcl Set.sdiff_subset,
      convex_sdiff_connectedComponentIn hT_cv (convex_closedBall c ρ) x,
      hint.mono (interior_mono hsub_int)⟩, Set.sdiff_subset⟩

/-- For $\varrho > 0$, $s \in \mathcal{F}$, and $x \in T \setminus s$, $C(s, x) \in
\mathcal{C}_\varrho$. -/
theorem rhoCut_mem_rhoCutFamily {T : Set Plane} {ρ : ℝ} (hρ : 0 < ρ) {s : Set Plane}
    (hs : s ∈ subBodies T) {x : Plane} (hx : x ∈ T \ s) : rhoCut T ρ s x ∈ rhoCutFamily T ρ := by
  rcases mem_subBodies_iff.mp hs with ⟨hs_body, hs_sub⟩
  have hs_ne := nonempty_of_mem_compactConvexBodies hs_body
  have hs_cl := isClosed_of_mem_compactConvexBodies hs_body
  have hs_cv := convex_of_mem_compactConvexBodies hs_body
  have hx_notB : x ∈ T \ tangentDisc ρ s x :=
    ⟨hx.1, notMem_tangentDisc_self hρ hs_ne hs_cl hs_cv hx.2⟩
  refine mem_rhoCutFamily_iff.mpr
    ⟨tangentDisc ρ s x, tangentDisc_mem_discsOfRadius ρ s x, ?_, ⟨x, hx_notB⟩, x, hx_notB, rfl⟩
  set y := minDistProj s x
  have hys : y ∈ s := minDistProj_mem hs_ne hs_cl hs_cv x
  have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (minDistProj_ne_self_of_notMem hs_ne hs_cl hs_cv hx.2).symm)
  obtain ⟨w₀, hw₀⟩ := interior_nonempty_of_mem_compactConvexBodies hs_body
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw₀)
  let w : Plane := w₀ - (δ / (2 * ‖x - y‖)) • (x - y)
  have hw_int : w ∈ interior s := interior_maximal hball Metric.isOpen_ball <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have hsimp : δ / (2 * ‖x - y‖) * ‖x - y‖ = δ / 2 := by field_simp
    linarith
  have hw_in : ⟪x - y, w - y⟫ < 0 := by
    have hw₀_in := inner_sub_minDistProj_le_zero hs_ne hs_cl hs_cv x (interior_subset hw₀)
    have hsub : w - y = (w₀ - y) - (δ / (2 * ‖x - y‖)) • (x - y) := by dsimp only [w]; abel
    rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith [show 0 < δ / (2 * ‖x - y‖) * ‖x - y‖ ^ 2 by positivity]
  let c : Plane := y - (ρ / ‖x - y‖) • (x - y)
  have hyc : y - c = (ρ / ‖x - y‖) • (x - y) := sub_sub_cancel _ _
  have hyc_norm : ‖y - c‖ = ρ := by
    rw [hyc, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ ρ hxy.ne']
  have hyc_in : ⟪y - c, w - y⟫ < 0 := by
    rw [hyc, real_inner_smul_left]; exact mul_neg_of_pos_of_neg (by positivity) hw_in
  let τ : ℝ := min 1 (-⟪y - c, w - y⟫ / (‖w - y‖ ^ 2 + 1))
  have hτ₀ : 0 < τ := lt_min zero_lt_one (div_pos (neg_pos.mpr hyc_in) (by positivity))
  have hτ₁ : τ ≤ 1 := min_le_left _ _
  let z : Plane := (1 - τ) • y + τ • w
  have hz_ball : z ∈ Metric.ball c ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖z - c‖ ^ 2 < ρ ^ 2 := by
      rw [combo_sub_center y w c τ, norm_add_sq_real, hyc_norm, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg hτ₀.le, mul_pow]
      have hτ_le : τ * (‖w - y‖ ^ 2 + 1) ≤ -⟪y - c, w - y⟫ :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      nlinarith
    nlinarith [norm_nonneg (z - c)]
  rw [interior_inter]
  exact ⟨z, interior_mono hs_sub (combo_mem_interior hs_cv hys hw_int hτ₀ hτ₁),
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball hz_ball⟩

/-! ### 4. Affine isometries, Lemma 3.3.25, Lemma 3.3.26, and Lemma 3.3.27 -/

private noncomputable def rotLIE (c₀ s₀ : ℝ) (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) :
    Plane ≃ₗᵢ[ℝ] Plane where
  toFun p := pt (p 0 * c₀ - p 1 * s₀) (p 0 * s₀ + p 1 * c₀)
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r p := by ext i; fin_cases i <;> simp <;> ring
  invFun p := pt (p 0 * c₀ + p 1 * s₀) (-p 0 * s₀ + p 1 * c₀)
  left_inv p := by
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, pt_zero, pt_one]
    · linear_combination p 0 * hcs
    · linear_combination p 1 * hcs
  right_inv p := by
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, pt_zero, pt_one]
    · linear_combination p 0 * hcs
    · linear_combination p 1 * hcs
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖pt (p 0 * c₀ - p 1 * s₀) (p 0 * s₀ + p 1 * c₀)‖ ^ 2 = ‖p‖ ^ 2
    rw [norm_sq_pt, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * hcs

@[simp] private theorem rotLIE_coord_zero (c₀ s₀ : ℝ) (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) (p : Plane) :
    rotLIE c₀ s₀ hcs p 0 = p 0 * c₀ - p 1 * s₀ := pt_zero _ _
@[simp] private theorem rotLIE_coord_one (c₀ s₀ : ℝ) (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) (p : Plane) :
    rotLIE c₀ s₀ hcs p 1 = p 0 * s₀ + p 1 * c₀ := pt_one _ _

private noncomputable def affHomeo (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) : Plane ≃ₜ Plane :=
  e.toHomeomorph.trans (Homeomorph.addLeft m)

@[simp] private theorem affHomeo_apply (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) (p : Plane) :
    affHomeo m e p = m + e p := by rfl
@[simp] private theorem affHomeo_symm_apply (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) (q : Plane) :
    (affHomeo m e).symm q = e.symm (q - m) := by
  change e.symm (-m + q) = e.symm (q - m); congr 1; abel
private theorem isometry_affHomeo (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) :
    Isometry (affHomeo m e) := (isometry_add_left m).comp e.isometry
private theorem affHomeo_image_closedBall (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) (c : Plane)
    (r : ℝ) : affHomeo m e '' Metric.closedBall c r = Metric.closedBall (affHomeo m e c) r := by
  ext q; simp only [Set.mem_image, Metric.mem_closedBall]
  refine ⟨fun ⟨p, hp, hpe⟩ ↦ hpe ▸ ((isometry_affHomeo m e).dist_eq p c).trans_le hp,
    fun hq ↦ ⟨(affHomeo m e).symm q, ?_, (affHomeo m e).apply_symm_apply q⟩⟩
  rw [← (isometry_affHomeo m e).dist_eq, (affHomeo m e).apply_symm_apply]; exact hq

private theorem isPreconnected_origin_closedBall_sdiff {ε d ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hd : ε < d) :
    IsPreconnected (Metric.closedBall (0 : Plane) ε \ Metric.closedBall (pt 0 (-d)) ρ) := by
  set S₀ : Set Plane := Metric.closedBall 0 ε \ Metric.closedBall (pt 0 (-d)) ρ
  rcases S₀.eq_empty_or_nonempty with h_emp | ⟨p₀, hp₀_in, hp₀_out⟩
  · rw [h_emp]; exact isPreconnected_empty
  have hN_mem : pt 0 ε ∈ S₀ := by
    rw [Metric.mem_closedBall, dist_zero_right] at hp₀_in
    rw [Metric.mem_closedBall, not_le] at hp₀_out
    have hsq_p₀ : p₀ 0 ^ 2 + p₀ 1 ^ 2 ≤ ε ^ 2 := by
      have h1 : ‖p₀‖ ^ 2 ≤ ε ^ 2 := by gcongr
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
    have hv_le : p₀ 1 ≤ ε := (le_abs_self _).trans ((abs_coord_one_le_norm p₀).trans hp₀_in)
    have hout_sq : ρ ^ 2 < p₀ 0 ^ 2 + (p₀ 1 + d) ^ 2 := by
      have h1 : ρ ^ 2 < dist p₀ (pt 0 (-d)) ^ 2 := by gcongr
      rw [← pt_eta p₀, dist_sq_pt] at h1; simpa [sub_neg_eq_add] using h1
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact ((sq_eq_sq₀ (norm_nonneg _) hε.le).mp (by rw [norm_sq_pt]; ring)).le
    · rw [Metric.mem_closedBall, not_le]
      have hdN : dist (pt 0 ε) (pt 0 (-d)) = ε + d :=
        (sq_eq_sq₀ dist_nonneg (by linarith)).mp (by rw [dist_sq_pt]; ring)
      rw [hdN]; refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
      linarith [mul_le_mul_of_nonneg_left hv_le (by linarith : 0 ≤ 2 * d)]
  let piece (p : Plane) : Set Plane :=
    segment ℝ p (pt (p 0) (Real.sqrt (ε ^ 2 - p 0 ^ 2))) ∪
      (fun s : ℝ ↦ pt s (Real.sqrt (ε ^ 2 - s ^ 2))) '' Set.uIcc 0 (p 0)
  have hpiece_sub : ∀ p ∈ S₀, piece p ⊆ S₀ := fun p ⟨hp_in, hp_out⟩ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hp_in
    rw [Metric.mem_closedBall, not_le] at hp_out
    have hp_sq : p 0 ^ 2 + p 1 ^ 2 ≤ ε ^ 2 := by
      have h1 : ‖p‖ ^ 2 ≤ ε ^ 2 := by gcongr
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
    have hp_out_sq : ρ ^ 2 < p 0 ^ 2 + (p 1 + d) ^ 2 := by
      have h1 : ρ ^ 2 < dist p (pt 0 (-d)) ^ 2 := by gcongr
      rw [← pt_eta p, dist_sq_pt] at h1; simpa [sub_neg_eq_add] using h1
    set vTop : ℝ := Real.sqrt (ε ^ 2 - p 0 ^ 2)
    have hvTop_sq : vTop ^ 2 = ε ^ 2 - p 0 ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg (p 1)])
    have hp1_abs : |p 1| ≤ vTop :=
      (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [sq_abs, hvTop_sq]; linarith)
    have hp1_le : p 1 ≤ vTop := (le_abs_self _).trans hp1_abs
    have hpos_pd : 0 < p 1 + d := by
      linarith [neg_le.mp ((neg_le_abs _).trans ((abs_coord_one_le_norm p).trans hp_in))]
    rintro q (⟨a, b, ha, hb, hab, rfl⟩ | ⟨s, hs_mem, rfl⟩)
    · have hq0 : (a • p + b • pt (p 0) vTop) 0 = p 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, pt_zero, smul_eq_mul]
        linear_combination p 0 * hab
      set w : ℝ := (a • p + b • pt (p 0) vTop) 1
      have hw_eq : w = a * p 1 + b * vTop := by
        simp [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hw_lo : p 1 ≤ w := by
        calc p 1 = a * p 1 + b * p 1 := by linear_combination p 1 * hab.symm
          _ ≤ a * p 1 + b * vTop := by gcongr
          _ = w := hw_eq.symm
      have hw_hi : w ≤ vTop := by
        calc w = a * p 1 + b * vTop := hw_eq
          _ ≤ a * vTop + b * vTop := by gcongr
          _ = vTop := by linear_combination vTop * hab
      have hw_sq : w ^ 2 ≤ vTop ^ 2 := sq_abs w ▸ (sq_le_sq₀ (abs_nonneg w)
        (Real.sqrt_nonneg _)).mpr (abs_le.mpr ⟨(neg_le_of_abs_le hp1_abs).trans hw_lo, hw_hi⟩)
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (sq_le_sq₀ (norm_nonneg _) hε.le).mp <| by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hq0]
          change p 0 ^ 2 + w ^ 2 ≤ ε ^ 2; linarith
      · rw [Metric.mem_closedBall, not_le]
        have hpd_le := (sq_le_sq₀ hpos_pd.le (by linarith : 0 ≤ w + d)).mpr (by linarith)
        refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
        rw [← pt_eta (a • p + b • pt (p 0) vTop), hq0]
        change ρ ^ 2 < dist (pt (p 0) w) (pt 0 (-d)) ^ 2
        rw [dist_sq_pt]; simp only [sub_zero, sub_neg_eq_add]; linarith
    · have hs_abs : |s| ≤ |p 0| := by
        rcases le_total 0 (p 0) with hp0 | hp0
        · rw [Set.uIcc_of_le hp0] at hs_mem
          rw [abs_of_nonneg hs_mem.1, abs_of_nonneg hp0]; exact hs_mem.2
        · rw [Set.uIcc_of_ge hp0] at hs_mem
          rw [abs_of_nonpos hs_mem.2, abs_of_nonpos hp0]; linarith [hs_mem.1]
      have hs_sq : s ^ 2 ≤ p 0 ^ 2 := by
        rw [← sq_abs s, ← sq_abs (p 0)]
        exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hs_abs
      have hs_rad : 0 ≤ ε ^ 2 - s ^ 2 := by linarith [sq_nonneg (p 1)]
      have hsqrt_le : vTop ≤ Real.sqrt (ε ^ 2 - s ^ 2) := Real.sqrt_le_sqrt (by linarith)
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (sq_le_sq₀ (norm_nonneg _) hε.le).mp
          (by rw [norm_sq_pt, Real.sq_sqrt hs_rad]; linarith)
      · rw [Metric.mem_closedBall, not_le]
        have hvTop_pd := (sq_le_sq₀ hpos_pd.le (by linarith : 0 ≤ vTop + d)).mpr (by linarith)
        have hsq_s := Real.sq_sqrt hs_rad
        have hmul_d := mul_le_mul_of_nonneg_left hsqrt_le (by linarith : 0 ≤ 2 * d)
        refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
        rw [dist_sq_pt]; simp only [sub_zero, sub_neg_eq_add]; linarith
  have hpiece : ∀ p : Plane, IsPreconnected (piece p) := fun p ↦ by
    have hcont : Continuous fun s : ℝ ↦ pt s (Real.sqrt (ε ^ 2 - s ^ 2)) :=
      continuous_pt.comp (continuous_id.prodMk
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))))
    exact (convex_segment p (pt (p 0) (Real.sqrt (ε ^ 2 - p 0 ^ 2)))).isPreconnected.union'
      ⟨pt (p 0) (Real.sqrt (ε ^ 2 - p 0 ^ 2)), right_mem_segment ℝ _ _,
        ⟨p 0, Set.right_mem_uIcc, rfl⟩⟩ (isPreconnected_uIcc.image _ hcont.continuousOn)
  have hN_in : ∀ p : Plane, pt 0 ε ∈ piece p := fun p ↦
    Or.inr ⟨0, Set.left_mem_uIcc, by simp [Real.sqrt_sq hε.le]⟩
  intro U V hU hV hUV ⟨a, haS, haU⟩ ⟨b, hbS, hbV⟩
  rcases hUV hN_mem with hNU | hNV
  · obtain ⟨w, hw, hwUV⟩ := (hpiece b) U V hU hV ((hpiece_sub b hbS).trans hUV)
      ⟨pt 0 ε, hN_in b, hNU⟩ ⟨b, Or.inl (left_mem_segment ℝ _ _), hbV⟩
    exact ⟨w, hpiece_sub b hbS hw, hwUV⟩
  · obtain ⟨w, hw, hwUV⟩ := (hpiece a) U V hU hV ((hpiece_sub a haS).trans hUV)
      ⟨a, Or.inl (left_mem_segment ℝ _ _), haU⟩ ⟨pt 0 ε, hN_in a, hNV⟩
    exact ⟨w, hpiece_sub a haS hw, hwUV⟩

private theorem isPreconnected_closedBall_sdiff_closedBall {x₀ c : Plane} {ε ρ : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hd : ε < dist x₀ c) :
    IsPreconnected (Metric.closedBall x₀ ε \ Metric.closedBall c ρ) := by
  set d := dist x₀ c
  have hd_pos : 0 < d := hε.trans hd
  let u₂ : Plane := d⁻¹ • (x₀ - c)
  have hu₂ : u₂ 0 ^ 2 + u₂ 1 ^ 2 = 1 := by
    have hn : ‖u₂‖ = 1 := by
      dsimp only [u₂]; rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,
        inv_mul_cancel₀ hd_pos.ne']
    have hsq : ‖u₂‖ ^ 2 = 1 := by rw [hn, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
  let e : Plane ≃ₗᵢ[ℝ] Plane := rotLIE (u₂ 1) (-u₂ 0) (by linear_combination hu₂)
  have hec : affHomeo x₀ e (pt 0 (-d)) = c := by
    ext i; fin_cases i
    · change x₀ 0 + e (pt 0 (-d)) 0 = c 0
      simp only [e, rotLIE_coord_zero, pt_zero, pt_one, u₂, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]; field_simp [hd_pos.ne']; ring
    · change x₀ 1 + e (pt 0 (-d)) 1 = c 1
      simp only [e, rotLIE_coord_one, pt_zero, pt_one, u₂, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]; field_simp [hd_pos.ne']; ring
  have himg : affHomeo x₀ e '' (Metric.closedBall 0 ε \ Metric.closedBall (pt 0 (-d)) ρ) =
      Metric.closedBall x₀ ε \ Metric.closedBall c ρ := by
    rw [Set.image_sdiff (affHomeo x₀ e).injective, affHomeo_image_closedBall,
      affHomeo_image_closedBall, hec]
    simp
  rw [← himg]
  exact (isPreconnected_origin_closedBall_sdiff hε hρ hd).image _
    (affHomeo x₀ e).continuous.continuousOn

/-- Condition $(\gamma)$ implies $(\beta)$: if $t \subseteq C(t, x)$ for all $x \in T \setminus t$,
then $t = \bigcap_{C \in \mathcal{D} \cup \{T\}} C$ for some $\mathcal{D} \subseteq
\mathcal{C}_\varrho$. -/
theorem exists_biInter_rhoCutFamily_of_forall_subset_rhoCut {T : Set Plane} {ρ : ℝ} (hρ : 0 < ρ)
    {t : Set Plane} (ht : t ∈ subBodies T) (hγ : ∀ x ∈ T \ t, t ⊆ rhoCut T ρ t x) :
    ∃ D ⊆ rhoCutFamily T ρ, t = ⋂ C ∈ D ∪ {T}, C := by
  rcases mem_subBodies_iff.mp ht with ⟨ht_body, ht_sub⟩
  refine ⟨(fun x ↦ rhoCut T ρ t x) '' (T \ t), ?_,
    Set.Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)⟩
  · rintro _ ⟨x, hx, rfl⟩; exact rhoCut_mem_rhoCutFamily hρ ht hx
  · rw [Set.mem_iInter₂]; rintro C (⟨x, hx, rfl⟩ | rfl); exacts [hγ x hx hz, ht_sub hz]
  · rw [Set.mem_iInter₂] at hz
    have hzT : z ∈ T := hz T (Or.inr rfl)
    by_contra hzt
    exact (hz (rhoCut T ρ t z) (Or.inl ⟨z, ⟨hzT, hzt⟩, rfl⟩)).2 (self_mem_excisedComponent hρ
      (nonempty_of_mem_compactConvexBodies ht_body) (isClosed_of_mem_compactConvexBodies ht_body)
      (convex_of_mem_compactConvexBodies ht_body) ⟨hzT, hzt⟩)

private theorem seg_meet_closedBall_abs_le {E : Type*} [PseudoMetricSpace E] {x₀ y c w : E}
    {ρ δ : ℝ} (hx₀_w : dist x₀ w < δ) (hy_x₀ : dist y x₀ < δ) (hw_c : dist w c ≤ ρ)
    (hy_c : ρ < dist y c) : |dist x₀ c - ρ| ≤ δ := by
  have h1 := dist_triangle x₀ w c
  have h2 := dist_triangle y x₀ c
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private theorem seg_subset_ball_of_dist_lt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {x₀ y : E} {δ : ℝ} (hy : dist y x₀ < δ) :
    segment ℝ x₀ y ⊆ Metric.ball x₀ δ := by
  rintro p ⟨a, b, ha, hb, hab, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : a • x₀ + b • y - x₀ = b • (y - x₀) := by
    calc a • x₀ + b • y - x₀ = a • x₀ + b • y - (a + b) • x₀ := by rw [hab, one_smul]
      _ = b • (y - x₀) := by rw [add_smul, smul_sub]; abel
  rw [hsub, norm_smul, Real.norm_of_nonneg hb, ← dist_eq_norm]
  calc b * dist y x₀ ≤ 1 * dist y x₀ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ = dist y x₀ := one_mul _
    _ < δ := hy

private theorem seg_meet_closedBall_of_not_connected {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {T : Set E} {x₀ y c : E} {ρ ε δ : ℝ} (hδ_le : δ ≤ ε)
    (hcb_sub_T : Metric.closedBall x₀ ε ⊆ T)
    (hx₀_not : x₀ ∉ connectedComponentIn (T \ Metric.closedBall c ρ) y)
    (hseg_T : segment ℝ x₀ y ⊆ Metric.ball x₀ δ) :
    (segment ℝ x₀ y ∩ Metric.closedBall c ρ).Nonempty := by
  by_contra hempty
  have hseg_sdiff : segment ℝ x₀ y ⊆ T \ Metric.closedBall c ρ := fun p hp ↦
    ⟨hcb_sub_T (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (hseg_T hp)).le.trans hδ_le)),
      fun hpB ↦ hempty ⟨p, hp, hpB⟩⟩
  exact hx₀_not ((convex_segment x₀ y).isPreconnected.subset_connectedComponentIn
    (right_mem_segment ℝ x₀ y) hseg_sdiff (left_mem_segment ℝ x₀ y))

private theorem cut_witness_metric_step {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : Set E} {x₀ y c : E} {ρ ε δ : ℝ} (hδ_le : δ ≤ ε)
    (hcb_sub_T : Metric.closedBall x₀ ε ⊆ T) (hx₀_t : x₀ ∈ t) (hy_ball : dist y x₀ < δ)
    (hy_sdiff : y ∈ T \ Metric.closedBall c ρ)
    (htC : t ⊆ T \ connectedComponentIn (T \ Metric.closedBall c ρ) y) :
    |dist x₀ c - ρ| ≤ δ ∧ c ∈ Metric.closedBall x₀ (ρ + ε) := by
  have hy_not_cb : ρ < dist y c := not_le.mp (Metric.mem_closedBall.not.mp hy_sdiff.2)
  have hseg_T : segment ℝ x₀ y ⊆ Metric.ball x₀ δ := seg_subset_ball_of_dist_lt hy_ball
  obtain ⟨w, hw_seg, hw_B⟩ :=
    seg_meet_closedBall_of_not_connected hδ_le hcb_sub_T (htC hx₀_t).2 hseg_T
  have habs : |dist x₀ c - ρ| ≤ δ := seg_meet_closedBall_abs_le
    (Metric.mem_ball'.mp (hseg_T hw_seg)) hy_ball (Metric.mem_closedBall.mp hw_B) hy_not_cb
  refine ⟨habs, ?_⟩
  rw [Metric.mem_closedBall, dist_comm]
  have h1 : dist x₀ c - ρ ≤ δ := (abs_sub_le_iff.mp habs).1
  linarith

private theorem cut_witness_from_biInter {T t : Set Plane} {D : Set (Set Plane)} {ρ ε δ : ℝ}
    {x₀ : Plane} (hδ : 0 < δ) (hδ_le : δ ≤ ε) (hcb_sub_T : Metric.closedBall x₀ ε ⊆ T)
    (hx₀_fr : x₀ ∈ frontier t) (hD_sub : D ⊆ rhoCutFamily T ρ)
    (ht_eq : t = ⋂ C ∈ D ∪ {T}, C) :
    ∃ y c : Plane, dist y x₀ < δ ∧ y ∈ T \ Metric.closedBall c ρ ∧
      t ⊆ T \ connectedComponentIn (T \ Metric.closedBall c ρ) y := by
  have hnot_ball : ¬ Metric.ball x₀ δ ⊆ t := fun hsub ↦
    hx₀_fr.2 (interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hδ))
  obtain ⟨y, hy_ball, hyt⟩ := Set.not_subset.mp hnot_ball
  have hyT : y ∈ T :=
    hcb_sub_T (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hy_ball).le.trans hδ_le))
  have hyC_all : ¬ ∀ C ∈ D ∪ {T}, y ∈ C := by
    intro h; exact hyt (ht_eq ▸ Set.mem_iInter₂.mpr h)
  push Not at hyC_all
  obtain ⟨C, hCD, hyC⟩ := hyC_all
  have hCD' : C ∈ D := hCD.resolve_right fun hCT ↦ hyC (hCT ▸ hyT)
  obtain ⟨B, hB_mem, _, _, q, _, hC_eq⟩ := mem_rhoCutFamily_iff.mp (hD_sub hCD')
  obtain ⟨c, hB_eq⟩ := mem_discsOfRadius_iff.mp hB_mem
  have hC_eq' : C = T \ connectedComponentIn (T \ Metric.closedBall c ρ) q := hB_eq ▸ hC_eq
  have hyE : y ∈ connectedComponentIn (T \ Metric.closedBall c ρ) q := by
    by_contra hnot; exact hyC (hC_eq'.symm ▸ ⟨hyT, hnot⟩)
  refine ⟨y, c, Metric.mem_ball.mp hy_ball, connectedComponentIn_subset _ q hyE, ?_⟩
  rw [(connectedComponentIn_eq hyE).symm]
  intro z hzt
  have hzC : z ∈ C := (Set.mem_iInter₂.mp (ht_eq ▸ hzt)) C (Or.inl hCD')
  exact hC_eq' ▸ hzC

private theorem cut_witness_near_point {T t : Set Plane} {D : Set (Set Plane)} {ρ ε δ : ℝ}
    {x₀ : Plane} (hδ : 0 < δ) (hδ_le : δ ≤ ε) (hcb_sub_T : Metric.closedBall x₀ ε ⊆ T)
    (hx₀_t : x₀ ∈ t) (hx₀_fr : x₀ ∈ frontier t) (hD_sub : D ⊆ rhoCutFamily T ρ)
    (ht_eq : t = ⋂ C ∈ D ∪ {T}, C) :
    ∃ y c : Plane, dist y x₀ < δ ∧ y ∈ T \ Metric.closedBall c ρ ∧
      t ⊆ T \ connectedComponentIn (T \ Metric.closedBall c ρ) y ∧
      |dist x₀ c - ρ| ≤ δ ∧ c ∈ Metric.closedBall x₀ (ρ + ε) := by
  obtain ⟨y, c, hy_ball, hy_sdiff, htC⟩ :=
    cut_witness_from_biInter hδ hδ_le hcb_sub_T hx₀_fr hD_sub ht_eq
  obtain ⟨habs, hc_cb⟩ := cut_witness_metric_step hδ_le hcb_sub_T hx₀_t hy_ball hy_sdiff htC
  exact ⟨y, c, hy_ball, hy_sdiff, htC, habs, hc_cb⟩

/-- Condition $(\beta)$ implies $(\alpha)$: if $t \in \mathcal{F}$ equals
$\bigcap_{C \in \mathcal{D} \cup \{T\}} C$ for some $\mathcal{D} \subseteq \mathcal{C}_\varrho$,
then $t \in \mathcal{F}_\varrho$. -/
theorem mem_rhoConvexFamily_of_biInter_rhoCutFamily {T : Set Plane} {ρ : ℝ} (hρ : 0 < ρ)
    {t : Set Plane} (ht : t ∈ subBodies T)
    (hβ : ∃ D ⊆ rhoCutFamily T ρ, t = ⋂ C ∈ D ∪ {T}, C) :
    t ∈ rhoConvexFamily T ρ := by
  rcases mem_subBodies_iff.mp ht with ⟨ht_body, ht_sub⟩
  rcases hβ with ⟨D, hD_sub, ht_eq⟩
  refine mem_rhoConvexFamily_iff.mpr ⟨ht_body, ht_sub, ?_⟩
  rintro x₀ ⟨hx₀_fr, hx₀_intT⟩
  have hx₀_t : x₀ ∈ t :=
    (isClosed_of_mem_compactConvexBodies ht_body).closure_eq ▸ frontier_subset_closure hx₀_fr
  obtain ⟨r₀, hr₀, hballT⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_intT)
  set ε : ℝ := min (r₀ / 2) (ρ / 3)
  have hε : 0 < ε := by positivity
  have hε_ρ : ε ≤ ρ / 3 := min_le_right _ _
  have hcb_sub_T : Metric.closedBall x₀ ε ⊆ T := fun p hp ↦ hballT <|
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hp).trans_lt
      ((min_le_left _ _).trans_lt (by linarith)))
  choose y c hseq using fun n : ℕ ↦
    cut_witness_near_point (show 0 < ε * (1 / 2 : ℝ) ^ (n + 1) by positivity)
      (mul_le_of_le_one_right hε.le (pow_le_one₀ (by norm_num) (by norm_num)))
      hcb_sub_T hx₀_t hx₀_fr hD_sub ht_eq
  have hK := isCompact_of_mem_compactConvexBodies
    (closedBall_mem_compactConvexBodies x₀ (by positivity : 0 < ρ + ε))
  obtain ⟨c₀, _, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq (fun n ↦ (hseq n).2.2.2.2)
  have hx₀c₀ : dist x₀ c₀ = ρ := by
    by_contra hne
    set η : ℝ := |dist x₀ c₀ - ρ| / 3
    have hη : 0 < η := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    have hp0 : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (φ k + 1)) Filter.atTop (nhds 0) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        ((Filter.tendsto_add_atTop_iff_nat 1).mpr Filter.tendsto_id)).comp hφ_mono.tendsto_atTop
    obtain ⟨k, hk1, hk2⟩ := (((Metric.tendsto_nhds.mp hφ_tend) η hη).and
      ((Metric.tendsto_nhds.mp hp0) (η / ε) (div_pos hη hε))).exists
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk2
    have hck : |dist x₀ (c (φ k)) - ρ| < η := (hseq (φ k)).2.2.2.1.trans_lt
      ((mul_lt_mul_of_pos_left hk2 hε).trans_eq (mul_div_cancel₀ η hε.ne'))
    have hk1' : dist (c (φ k)) c₀ < η := hk1
    have htri1 := dist_triangle x₀ (c (φ k)) c₀
    have htri2 := dist_triangle x₀ c₀ (c (φ k)); rw [dist_comm c₀] at htri2
    have habs := abs_sub_lt_iff.mp hck
    have htarget : |dist x₀ c₀ - ρ| < 2 * η :=
      abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have h3 : |dist x₀ c₀ - ρ| = 3 * η := by dsimp only [η]; ring
    linarith [abs_pos.mpr (sub_ne_zero.mpr hne)]
  refine isRhoConvexAt_iff.mpr ⟨hx₀_fr, Metric.closedBall c₀ ρ,
    mem_discsOfRadius_iff.mpr ⟨c₀, rfl⟩, ε, hε, ?_, ?_⟩
  · rw [frontier_closedBall_eq_sphere c₀ hρ, Metric.mem_sphere]; exact hx₀c₀
  · rintro z ⟨hz_cb, hzt⟩
    rw [Metric.mem_closedBall]
    by_contra hgt; push Not at hgt
    set η : ℝ := min ((dist z c₀ - ρ) / 2) ((ρ - ε) / 2)
    have hη : 0 < η := lt_min (by linarith) (by linarith)
    obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hφ_tend) η hη).exists
    have hk_c₀ : dist (c (φ k)) c₀ < (dist z c₀ - ρ) / 2 := hk.trans_le (min_le_left _ _)
    have hk_ρ : dist (c (φ k)) c₀ < (ρ - ε) / 2 := hk.trans_le (min_le_right _ _)
    have hk_gt : ε < dist x₀ (c (φ k)) := by linarith [dist_triangle x₀ (c (φ k)) c₀]
    have hz_out : ρ < dist z (c (φ k)) := by linarith [dist_triangle z (c (φ k)) c₀]
    have hp : (1 / 2 : ℝ) ^ (φ k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hy_cb : y (φ k) ∈ Metric.closedBall x₀ ε :=
      Metric.mem_closedBall.mpr ((hseq (φ k)).1.le.trans (by nlinarith))
    have hzE : z ∈ connectedComponentIn (T \ Metric.closedBall (c (φ k)) ρ) (y (φ k)) :=
      (isPreconnected_closedBall_sdiff_closedBall hε hρ hk_gt).subset_connectedComponentIn
        ⟨hy_cb, (hseq (φ k)).2.1.2⟩ (Set.sdiff_subset_sdiff_left hcb_sub_T)
        ⟨hz_cb, Metric.mem_closedBall.not.mpr hz_out.not_ge⟩
    exact ((hseq (φ k)).2.2.1 hzt).2 hzE

/-- For any $t \in \mathcal{F}$, $(\gamma) \Rightarrow (\beta)$ and $(\beta) \Rightarrow
(\alpha)$ ($\varrho \ge 1$). -/
theorem exists_biInter_rhoCutFamily_and_mem_rhoConvexFamily {T : Set Plane} {ρ : ℝ} (hρ : 1 ≤ ρ)
    {t : Set Plane} (ht : t ∈ subBodies T) :
    ((∀ x ∈ T \ t, t ⊆ rhoCut T ρ t x) → ∃ D ⊆ rhoCutFamily T ρ, t = ⋂ C ∈ D ∪ {T}, C) ∧
      ((∃ D ⊆ rhoCutFamily T ρ, t = ⋂ C ∈ D ∪ {T}, C) → t ∈ rhoConvexFamily T ρ) :=
  ⟨exists_biInter_rhoCutFamily_of_forall_subset_rhoCut (zero_lt_one.trans_le hρ) ht,
    mem_rhoConvexFamily_of_biInter_rhoCutFamily (zero_lt_one.trans_le hρ) ht⟩

/-- Any intersection $\bigcap_{C \in \mathcal{D} \cup \{T\}} C$ ($\mathcal{D} \subseteq
\mathcal{C}_\varrho$, $\varrho > 0$) with nonempty interior belongs to $\mathcal{F}_\varrho$. -/
theorem biInter_rhoCutFamily_mem_rhoConvexFamily {T : Set Plane} (hT : T ∈ compactConvexBodies)
    {ρ : ℝ} (hρ : 0 < ρ) {D : Set (Set Plane)} (hD : D ⊆ rhoCutFamily T ρ)
    (hint : (interior (⋂ C ∈ D ∪ {T}, C)).Nonempty) :
    (⋂ C ∈ D ∪ {T}, C) ∈ rhoConvexFamily T ρ := by
  set s := ⋂ C ∈ D ∪ {T}, C
  have hs_sub : s ⊆ T := Set.biInter_subset_of_mem (Or.inr rfl)
  have hs_cl : IsClosed s := isClosed_biInter fun C hC ↦ hC.elim
    (fun hCD ↦ isClosed_of_mem_compactConvexBodies
      (mem_subBodies_iff.mp (rhoCutFamily_subset_subBodies hT (hD hCD))).1)
    (fun hCT ↦ hCT ▸ isClosed_of_mem_compactConvexBodies hT)
  have hs_cv : Convex ℝ s := convex_iInter₂ fun C hC ↦ hC.elim
    (fun hCD ↦ convex_of_mem_compactConvexBodies
      (mem_subBodies_iff.mp (rhoCutFamily_subset_subBodies hT (hD hCD))).1)
    (fun hCT ↦ hCT ▸ convex_of_mem_compactConvexBodies hT)
  exact mem_rhoConvexFamily_of_biInter_rhoCutFamily hρ (mem_subBodies_iff.mpr
    ⟨mem_compactConvexBodies_iff.mpr
      ⟨(isCompact_of_mem_compactConvexBodies hT).of_isClosed_subset hs_cl hs_sub, hs_cv, hint⟩,
      hs_sub⟩) ⟨D, hD, rfl⟩

/-- If $t \in \mathcal{F}_\varrho$ ($\varrho > 0$), $x, y \in t$, and $x \in \mathrm{int}(T)$,
then $[x, y] \setminus \{x, y\} \subseteq \mathrm{int}(t)$. -/
theorem segment_sdiff_endpoints_subset_interior {T : Set Plane} (hT : T ∈ compactConvexBodies)
    {ρ : ℝ} (hρ : 0 < ρ) {t : Set Plane} (ht : t ∈ rhoConvexFamily T ρ) {x y : Plane}
    (hx : x ∈ t) (hy : y ∈ t) (hxT : x ∈ interior T) :
    segment ℝ x y \ {x, y} ⊆ interior t := by
  rcases mem_rhoConvexFamily_iff.mp ht with ⟨ht_body, ht_sub, ht_rho⟩
  rintro z ⟨⟨a, b, ha, hb, hab, rfl⟩, hz_not⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz_not
  rcases hz_not with ⟨hzx, hzy⟩
  have ha_pos : 0 < a := lt_of_le_of_ne ha fun ha0 ↦ by
    subst ha0; simp only [zero_add] at hab; subst hab
    simp only [zero_smul, one_smul, zero_add, not_true_eq_false] at hzy
  have hb_pos : 0 < b := lt_of_le_of_ne hb fun hb0 ↦ by
    subst hb0; simp only [add_zero] at hab; subst hab
    simp only [one_smul, zero_smul, add_zero, not_true_eq_false] at hzx
  have hxy_ne : y - x ≠ 0 := sub_ne_zero.mpr fun hyx ↦ by
    subst hyx; rw [← add_smul, hab, one_smul] at hzx; exact hzx rfl
  have hz_intT : a • x + b • y ∈ interior T := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq, add_comm]
    exact combo_mem_interior (convex_of_mem_compactConvexBodies hT) (ht_sub hy) hxT ha_pos
      (by linarith)
  have ht_cv := convex_of_mem_compactConvexBodies ht_body
  by_contra hz_not_int
  rcases isRhoConvexAt_iff.mp (ht_rho _ ⟨⟨subset_closure (ht_cv hx hy ha hb hab), hz_not_int⟩,
    hz_intT⟩) with ⟨_, B, hB_mem, ε, hε, hz_frB, hsub⟩
  rcases mem_discsOfRadius_iff.mp hB_mem with ⟨c, rfl⟩
  rw [frontier_closedBall_eq_sphere c hρ, Metric.mem_sphere, dist_eq_norm] at hz_frB
  set z : Plane := a • x + b • y
  have hxy_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr hxy_ne
  let δ : ℝ := min (min (a / 2) (b / 2)) (ε / (2 * ‖y - x‖))
  have hδ : 0 < δ := by positivity
  have hδ_a : δ < a := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hδ_b : δ < b := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hδ_ε : δ * ‖y - x‖ ≤ ε := by
    have hle : δ * ‖y - x‖ ≤ ε / (2 * ‖y - x‖) * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hxy_pos.le
    have hsimp : ε / (2 * ‖y - x‖) * ‖y - x‖ = ε / 2 := by field_simp
    linarith
  let z₁ : Plane := z + δ • (y - x); let z₂ : Plane := z - δ • (y - x)
  have hz₁_t : z₁ ∈ t := by
    have heq : z₁ = (a - δ) • x + (b + δ) • y := by
      dsimp only [z₁, z]; rw [sub_smul, add_smul, smul_sub]; abel
    exact heq ▸ ht_cv hx hy (by linarith) (by linarith) (by linarith)
  have hz₂_t : z₂ ∈ t := by
    have heq : z₂ = (a + δ) • x + (b - δ) • y := by
      dsimp only [z₂, z]; rw [add_smul, sub_smul, smul_sub]; abel
    exact heq ▸ ht_cv hx hy (by linarith) (by linarith) (by linarith)
  have hz₁_B : ‖z₁ - c‖ ≤ ρ := Metric.mem_closedBall.mp (hsub ⟨by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ.le]; exact hδ_ε, hz₁_t⟩)
  have hz₂_B : ‖z₂ - c‖ ≤ ρ := Metric.mem_closedBall.mp (hsub ⟨by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ.le]; exact hδ_ε, hz₂_t⟩)
  have hsq₁ : ‖z₁ - c‖ ^ 2 ≤ ρ ^ 2 := by gcongr
  have hsq₂ : ‖z₂ - c‖ ^ 2 ≤ ρ ^ 2 := by gcongr
  have hpar : ‖z₁ - c‖ ^ 2 + ‖z₂ - c‖ ^ 2 = 2 * ρ ^ 2 + 2 * δ ^ 2 * ‖y - x‖ ^ 2 := by
    have h1 : z₁ - c = (z - c) + δ • (y - x) := by dsimp only [z₁]; abel
    have h2 : z₂ - c = (z - c) - δ • (y - x) := by dsimp only [z₂]; abel
    rw [h1, h2, norm_add_sq_real (z - c) (δ • (y - x)), norm_sub_sq_real (z - c) (δ • (y - x)),
      hz_frB, norm_smul, Real.norm_of_nonneg hδ.le, mul_pow]; ring
  linarith [show 0 < 2 * δ ^ 2 * ‖y - x‖ ^ 2 by positivity]

/-- If $B \in \mathcal{B}_\varrho$ ($\varrho > 0$), $x \in \partial B \cap \partial t$,
$\overline{B}(x, \varepsilon_1) \cap B \subseteq t$ for some $\varepsilon_1 > 0$, and
$\overline{B}(x, \varepsilon) \cap t \not\subseteq B$ for every $\varepsilon > 0$, then $t$ is not
$\varrho$-convex at $x$. -/
theorem not_isRhoConvexAt_of_closedBall_inter_subset_of_not_subset {ρ : ℝ} (hρ : 0 < ρ)
    {B t : Set Plane} (hB : B ∈ discsOfRadius ρ) {x : Plane} (hx : x ∈ frontier B ∩ frontier t)
    (h₁ : ∃ ε₁ > 0, Metric.closedBall x ε₁ ∩ B ⊆ t)
    (h₂ : ∀ ε > 0, ¬ Metric.closedBall x ε ∩ t ⊆ B) : ¬ IsRhoConvexAt ρ t x := by
  rcases mem_discsOfRadius_iff.mp hB with ⟨c, rfl⟩
  rcases h₁ with ⟨ε₁, hε₁, hsub₁⟩
  intro hrho
  rcases isRhoConvexAt_iff.mp hrho with ⟨_, B₁, hB₁_mem, ε₂, hε₂, hx_frB₁, hsub₂⟩
  rcases mem_discsOfRadius_iff.mp hB₁_mem with ⟨c₁, rfl⟩
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  by_cases hcc : c₁ = c
  · subst hcc
    exact h₂ ε hε (Set.Subset.trans
      (Set.inter_subset_inter_left t (Metric.closedBall_subset_closedBall (min_le_right _ _)))
      hsub₂)
  · have hxc : ‖x - c‖ = ρ := by
      have hx1 := hx.1
      rwa [frontier_closedBall_eq_sphere c hρ, Metric.mem_sphere, dist_eq_norm] at hx1
    rw [frontier_closedBall_eq_sphere c₁ hρ, Metric.mem_sphere, dist_eq_norm] at hx_frB₁
    set u : Plane := c - c₁
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hcc))
    have hinner : 2 * ⟪x - c, u⟫ = -‖u‖ ^ 2 := by
      have hdecomp : x - c₁ = (x - c) + u := by dsimp only [u]; abel
      have hsq : ‖x - c₁‖ ^ 2 = ‖x - c‖ ^ 2 + 2 * ⟪x - c, u⟫ + ‖u‖ ^ 2 := by
        rw [hdecomp, norm_add_sq_real]
      rw [hx_frB₁, hxc] at hsq; linarith
    let τ : ℝ := min 1 (ε / ‖u‖)
    have hτ_pos : 0 < τ := by positivity
    have hτ_le : τ ≤ 1 := min_le_left _ _
    let w : Plane := x + τ • u
    have hw_cb : w ∈ Metric.closedBall x ε := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hτ_pos.le]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hu_pos.le).trans_eq
        (div_mul_cancel₀ ε hu_pos.ne')
    have hw_B : w ∈ Metric.closedBall c ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hwc : w - c = (x - c) + τ • u := by dsimp only [w]; abel
      have hsq : ‖w - c‖ ^ 2 ≤ ρ ^ 2 := by
        rw [hwc, norm_add_sq_real, hxc, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg hτ_pos.le, mul_pow]
        have hlin : 2 * (τ * ⟪x - c, u⟫) = -τ * ‖u‖ ^ 2 := by linear_combination τ * hinner
        nlinarith [mul_nonneg hτ_pos.le (sub_nonneg.mpr hτ_le), sq_pos_of_pos hu_pos]
      nlinarith [norm_nonneg (w - c)]
    have hw_t : w ∈ t := hsub₁
      ⟨Metric.closedBall_subset_closedBall (min_le_left _ _) hw_cb, hw_B⟩
    have hw_B₁ : ‖w - c₁‖ ≤ ρ := Metric.mem_closedBall.mp
      (hsub₂ ⟨Metric.closedBall_subset_closedBall (min_le_right _ _) hw_cb, hw_t⟩)
    have hw_B₁_sq : ‖w - c₁‖ ^ 2 ≤ ρ ^ 2 := by gcongr
    have hgt : ρ ^ 2 < ‖w - c₁‖ ^ 2 := by
      have hwc₁ : w - c₁ = (x - c) + (1 + τ) • u := by
        dsimp only [w, u]; rw [add_smul, one_smul]; abel
      rw [hwc₁, norm_add_sq_real, hxc, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_pow]
      have hlin : 2 * ((1 + τ) * ⟪x - c, u⟫) = -(1 + τ) * ‖u‖ ^ 2 := by
        linear_combination (1 + τ) * hinner
      have hexp : ρ ^ 2 + 2 * ((1 + τ) * ⟪x - c, u⟫) + (1 + τ) ^ 2 * ‖u‖ ^ 2 =
          ρ ^ 2 + τ * (1 + τ) * ‖u‖ ^ 2 := by linear_combination hlin
      rw [hexp]; linarith [show 0 < τ * (1 + τ) * ‖u‖ ^ 2 by positivity]
    linarith

end Papers.arxiv_2407_03016
