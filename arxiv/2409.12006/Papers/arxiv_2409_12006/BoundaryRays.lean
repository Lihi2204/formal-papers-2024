module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjun Liu, Ling Xia, Shasha Yan,
   "Quasihyperbolic metric and Gromov hyperbolic spaces I", arXiv:2409.12006,
   https://arxiv.org/abs/2409.12006. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12006.ShortArcExistence

/-!
# Quasihyperbolic Boundary Rays and Length-Map Stability

This module formalizes Section 3.1 (Claim 3.1 and Lemma 3.1) of Hongjun Liu,
Ling Xia, and Shasha Yan, *Quasihyperbolic metric and Gromov hyperbolic spaces I*
(`arXiv:2409.12006`):

- **Arc reversal and equal-coordinate short-arc stability (`QuasihyperbolicArc.reverse`,
  `shortArc_equalCoord_dist_le`)**: reversing the orientation of a quasihyperbolic arc preserves
  $h$-shortness, and points at equal arc-length distance from a common initial vertex $x$ on two
  quasihyperbolic $h$-short arcs $\alpha : x \curvearrowright y_1$ and
  $\beta : x \curvearrowright y_2$ satisfy $k_s(v, u) \le 4\delta + 2h$ whenever
  $k_s(x, u) \le (y_1 \mid y_2)_x$.
- **Boundary rays (`QuasihyperbolicBoundaryRay`, `exists_quasihyperbolicBoundaryRay`)**: for any
  Gromov $\delta$-hyperbolic quasihyperbolic domain $s \subsetneq M$ in a metric space $M$,
  basepoint $x \in s$, boundary point $a \in \partial_\infty s$, and $h > 0$, there exists a
  sequence of quasihyperbolic $h$-short arcs $\beta_m : x \curvearrowright x_m$ with
  $\{x_m\} \in a$, strictly increasing lengths $l_{k_s}(\beta_m) = m + 1 \to \infty$, and length
  maps $f_{mn} : \beta_m \to \beta_n$ ($m \le n$) fixing $x$ with
  $k_s(f_{mn}(z), z) \le 4\delta + 2h$ for all $z \in \beta_m$.

## Main declarations

- `Papers.arxiv_2409_12006.QuasihyperbolicArc.reverse`: orientation-reversed quasihyperbolic arc
  $\bar{\alpha} : y \curvearrowright x$.
- `Papers.arxiv_2409_12006.shortArc_equalCoord_dist_le`: uniform $4\delta + 2h$ distance bound
  between equal-coordinate points on two quasihyperbolic $h$-short arcs with common start point.
- `Papers.arxiv_2409_12006.QuasihyperbolicBoundaryRay`: package witnessing the ray sequence
  $\beta_m : x \curvearrowright x_m$, $\{x_m\} \in a$, and length maps $f_{mn}$ of Lemma 3.1.
- `Papers.arxiv_2409_12006.exists_quasihyperbolicBoundaryRay`: existence of a
  `QuasihyperbolicBoundaryRay` for any $x \in s$, $a \in \partial_\infty s$, and $h > 0$
  (Lemma 3.1).

## Source correspondence

Read against `main.tex` (`arXiv:2409.12006`):

- Section 3.1, Claim 3.1 (lines 547–598): `exists_quasihyperbolicBoundaryRay`
  (`endPt_isGromovSeq` and `endPt_mem_boundary`).
- Section 3.1, Lemma 3.1 (lines 494–693): `shortArc_equalCoord_dist_le`,
  `QuasihyperbolicBoundaryRay`, `exists_quasihyperbolicBoundaryRay`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_12006

open Filter MeasureTheory Set TauCeti Topology

section ArcReversalAndShortArcStability

variable {M : Type*} [MetricSpace M]

/-- Orientation-reversed quasihyperbolic arc $\bar{\alpha} : y \curvearrowright x$ of
$\alpha : x \curvearrowright y$. -/
noncomputable def QuasihyperbolicArc.reverse {s : Set M} {x y : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x y) : QuasihyperbolicArc s y x :=
  α.subarc ⟨y, α.end_mem_carrier⟩ ⟨x, α.start_mem_carrier⟩

@[simp]
theorem QuasihyperbolicArc.length_reverse {s : Set M} [hs : Fact (IsOpen s)]
    [hne : Fact sᶜ.Nonempty] {x y : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x y) : α.reverse.length = α.length := by
  rw [QuasihyperbolicArc.reverse, QuasihyperbolicArc.length_subarc, α.subarcLength_comm]
  exact α.subarcLength_start_end

theorem QuasihyperbolicArc.mem_carrier_reverse_iff {s : Set M} {x y : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x y) (p : QuasihyperbolicPoint s) :
    p ∈ α.reverse.carrier ↔ p ∈ α.carrier := by
  have hdom_rev : α.reverse.domEnd = α.domEnd := by
    rw [QuasihyperbolicArc.reverse, QuasihyperbolicArc.domEnd_subarc, α.domCoord_start,
      α.domCoord_end, zero_sub, abs_neg, abs_of_nonneg α.domEnd_nonneg]
  constructor
  · intro hp
    obtain ⟨τ, hτ, hparam⟩ := α.reverse.mem_carrier_iff.mp hp
    rw [hdom_rev] at hτ
    rw [QuasihyperbolicArc.reverse, QuasihyperbolicArc.param_subarc] at hparam
    simp only [α.domCoord_end, α.domCoord_start] at hparam
    by_cases hL0 : α.domEnd ≤ 0
    · have hL : α.domEnd = 0 := le_antisymm hL0 α.domEnd_nonneg
      simp only [hL0, ↓reduceIte] at hparam
      rw [hL, zero_add] at hparam
      exact α.mem_carrier_iff.mpr ⟨τ, ⟨hτ.1, hL ▸ hτ.2⟩, hparam⟩
    · simp only [hL0, ↓reduceIte] at hparam
      exact α.mem_carrier_iff.mpr ⟨α.domEnd - τ, ⟨sub_nonneg.mpr hτ.2, sub_le_self _ hτ.1⟩,
        hparam⟩
  · intro hp
    obtain ⟨t, ht, hparam⟩ := α.mem_carrier_iff.mp hp
    refine α.reverse.mem_carrier_iff.mpr ⟨α.domEnd - t, ?_, ?_⟩
    · rw [hdom_rev]
      exact ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    · rw [QuasihyperbolicArc.reverse, QuasihyperbolicArc.param_subarc]
      simp only [α.domCoord_end, α.domCoord_start]
      by_cases hL0 : α.domEnd ≤ 0
      · have hL : α.domEnd = 0 := le_antisymm hL0 α.domEnd_nonneg
        have ht0 : t = 0 := le_antisymm (hL ▸ ht.2) ht.1
        simp only [hL0, ↓reduceIte]
        rw [hL, ht0, sub_self, zero_add, ← ht0]
        exact hparam
      · simp only [hL0, ↓reduceIte, sub_sub_cancel]
        exact hparam

theorem QuasihyperbolicArc.coord_reverse {s : Set M} [hs : Fact (IsOpen s)]
    [hne : Fact sᶜ.Nonempty] {x y : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x y) (u : α.carrier) :
    α.reverse.coord ⟨u.1, (α.mem_carrier_reverse_iff u.1).mpr u.2⟩ = α.length - α.coord u := by
  have hdom_rev : α.reverse.domEnd = α.domEnd := by
    rw [QuasihyperbolicArc.reverse, QuasihyperbolicArc.domEnd_subarc, α.domCoord_start,
      α.domCoord_end, zero_sub, abs_neg, abs_of_nonneg α.domEnd_nonneg]
  by_cases hL0 : α.domEnd ≤ 0
  · have hL : α.domEnd = 0 := le_antisymm hL0 α.domEnd_nonneg
    have hlen0 : α.length = 0 := by rw [α.length_eq, hL, quasihyperbolicCurveLength_self]
    have hc0 : α.coord u = 0 := le_antisymm (hlen0 ▸ α.coord_le_length u) (α.coord_nonneg u)
    have hrev_len0 : α.reverse.length = 0 := by rw [α.length_reverse, hlen0]
    have hrev_c0 : α.reverse.coord ⟨u.1, (α.mem_carrier_reverse_iff u.1).mpr u.2⟩ = 0 :=
      le_antisymm (hrev_len0 ▸ α.reverse.coord_le_length _) (α.reverse.coord_nonneg _)
    linarith
  · have hdom_eq : α.reverse.domCoord ⟨u.1, (α.mem_carrier_reverse_iff u.1).mpr u.2⟩ =
        α.domEnd - α.domCoord u := by
      refine α.reverse.domCoord_eq_of_param_eq ?_ ?_
      · rw [hdom_rev]
        exact ⟨sub_nonneg.mpr (α.domCoord_le_domEnd u), sub_le_self _ (α.domCoord_nonneg u)⟩
      · dsimp only [QuasihyperbolicArc.reverse]
        rw [QuasihyperbolicArc.param_subarc]
        simp only [α.domCoord_end, α.domCoord_start, hL0, ↓reduceIte, sub_sub_cancel]
        exact α.param_domCoord u
    have hrev_param : α.reverse.param = fun τ ↦ α.param (α.domEnd - τ) := funext fun τ ↦ by
      dsimp only [QuasihyperbolicArc.reverse]
      rw [QuasihyperbolicArc.param_subarc]
      simp only [α.domCoord_end, α.domCoord_start, hL0, ↓reduceIte]
    rw [α.reverse.coord_eq, hdom_eq, hrev_param,
      quasihyperbolicCurveLength_comp_sub_left s (α.domCoord_le_domEnd u)
        (α.continuousOn.mono (Icc_subset_Icc (α.domCoord_nonneg u) le_rfl))
        (α.boundedVariationOn.mono (Icc_subset_Icc (α.domCoord_nonneg u) le_rfl))]
    have hadd := quasihyperbolicCurveLength_add s hs.out hne.out α.continuousOn α.boundedVariationOn
      α.mapsTo le_rfl (α.domCoord_nonneg u) (α.domCoord_le_domEnd u) le_rfl
    rw [← α.coord_eq u, ← α.length_eq] at hadd
    linarith

theorem IsQuasihyperbolicShortArc.reverse {s : Set M} [hs : Fact (IsOpen s)]
    [hconn : Fact (IsRectifiablyConnected s)] [hne : Fact sᶜ.Nonempty]
    {x y : QuasihyperbolicPoint s} {α : QuasihyperbolicArc s x y} {h : ℝ}
    (hα : IsQuasihyperbolicShortArc α h) :
    IsQuasihyperbolicShortArc α.reverse h :=
  hα.subarc ⟨y, α.end_mem_carrier⟩ ⟨x, α.start_mem_carrier⟩

/-- A point $z \in (\alpha|_{[x, w]}).\mathrm{carrier}$ on a prefix subarc starting at $x$ belongs
to $\alpha.\mathrm{carrier}$ with the same arc-length coordinate. -/
theorem QuasihyperbolicArc.mem_carrier_of_mem_prefix {s : Set M} {x y : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x y) (w : α.carrier)
    (z : (α.subarc ⟨x, α.start_mem_carrier⟩ w).carrier) :
    z.1 ∈ α.carrier ∧
      α.coord ⟨z.1, by
        obtain ⟨τ, hτ, hp⟩ := (α.subarc ⟨x, α.start_mem_carrier⟩ w).mem_carrier_iff.mp z.2
        rw [QuasihyperbolicArc.domEnd_subarc, α.domCoord_start, sub_zero,
          abs_of_nonneg (α.domCoord_nonneg w)] at hτ
        rw [QuasihyperbolicArc.param_subarc] at hp
        simp only [α.domCoord_start, α.domCoord_nonneg w, zero_add, ↓reduceIte] at hp
        exact α.mem_carrier_iff.mpr
          ⟨τ, ⟨hτ.1, hτ.2.trans (α.domCoord_le_domEnd w)⟩, hp⟩⟩ =
      (α.subarc ⟨x, α.start_mem_carrier⟩ w).coord z := by
  let β := α.subarc ⟨x, α.start_mem_carrier⟩ w
  have hβ_dom : β.domEnd = α.domCoord w := by
    rw [QuasihyperbolicArc.domEnd_subarc, α.domCoord_start, sub_zero,
      abs_of_nonneg (α.domCoord_nonneg w)]
  have hβ_param : β.param = α.param := funext fun τ ↦ by
    dsimp only [β]
    rw [QuasihyperbolicArc.param_subarc]
    simp [α.domCoord_nonneg w]
  have hz_mem : z.1 ∈ α.carrier := by
    obtain ⟨τ, hτ, hp⟩ := β.mem_carrier_iff.mp z.2
    rw [hβ_dom] at hτ
    rw [hβ_param] at hp
    exact α.mem_carrier_iff.mpr ⟨τ, ⟨hτ.1, hτ.2.trans (α.domCoord_le_domEnd w)⟩, hp⟩
  have hz_dom : α.domCoord ⟨z.1, hz_mem⟩ = β.domCoord z := by
    refine α.domCoord_eq_of_param_eq ?_ ?_
    · exact ⟨β.domCoord_nonneg z, (β.domCoord_le_domEnd z).trans (hβ_dom ▸ α.domCoord_le_domEnd w)⟩
    · rw [← hβ_param]
      exact β.param_domCoord z
  refine ⟨hz_mem, ?_⟩
  rw [α.coord_eq, β.coord_eq, hz_dom, hβ_param]

/-- **Core distance estimate of Lemma 3.1(3) (also used in Theorem 1.4 Cases 1–2)**:
if $\alpha : x \curvearrowright y_1$ and $\beta : x \curvearrowright y_2$ are quasihyperbolic
$h$-short arcs starting at $x$ in a Gromov $\delta$-hyperbolic domain $s$, and points
$u \in \alpha.\mathrm{carrier}$ and $v \in \beta.\mathrm{carrier}$ satisfy
$\alpha.\mathrm{coord}\ u = \beta.\mathrm{coord}\ v$ and $k_s(x, u) \le (y_1 \mid y_2)_x$, then
$k_s(v, u) \le 4\delta + 2h$. -/
theorem shortArc_equalCoord_dist_le {s : Set M} [hs : Fact (IsOpen s)]
    [hconn : Fact (IsRectifiablyConnected s)] [hne : Fact sᶜ.Nonempty]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ (QuasihyperbolicPoint s))
    {x y₁ y₂ : QuasihyperbolicPoint s}
    {α : QuasihyperbolicArc s x y₁} {β : QuasihyperbolicArc s x y₂} {h : ℝ}
    (hα : IsQuasihyperbolicShortArc α h) (hβ : IsQuasihyperbolicShortArc β h)
    (u : α.carrier) (v : β.carrier)
    (hcoord : α.coord u = β.coord v)
    (hle : dist x u.1 ≤ Metric.gromovProduct x y₁ y₂) :
    dist v.1 u.1 ≤ 4 * δ + 2 * h := by
  have hxu_le_coord : dist x u.1 ≤ α.coord u := by
    simpa using α.dist_le_subarcLength ⟨x, α.start_mem_carrier⟩ u
  have hxu_le_y₂ : dist x u.1 ≤ dist x y₂ :=
    hle.trans (Metric.gromovProduct_le_dist_right x y₁ y₂)
  let φ : ℝ → ℝ := fun t ↦
    dist x (β.pointAt (projIcc 0 β.length β.length_nonneg t).1
      (projIcc 0 β.length β.length_nonneg t).2).1
  have hpointAt_lip : LipschitzWith 1 (fun t : Icc 0 β.length ↦ (β.pointAt t.1 t.2).1) := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    simp only [NNReal.coe_one, one_mul]
    refine (β.dist_le_subarcLength (β.pointAt t₁.1 t₁.2) (β.pointAt t₂.1 t₂.2)).trans_eq ?_
    simp [QuasihyperbolicArc.subarcLength_def, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  have hφ_cont : Continuous φ :=
    continuous_const.dist (hpointAt_lip.continuous.comp continuous_projIcc)
  have h0_mem : (0 : ℝ) ∈ Icc 0 β.length := left_mem_Icc.mpr β.length_nonneg
  have hL_mem : β.length ∈ Icc 0 β.length := right_mem_Icc.mpr β.length_nonneg
  have hφ0 : φ 0 ≤ dist x u.1 := by
    have hp0 : projIcc 0 β.length β.length_nonneg 0 = ⟨0, h0_mem⟩ :=
      projIcc_left β.length_nonneg
    dsimp [φ]
    rw [hp0]
    dsimp only
    rw [β.pointAt_zero, dist_self]
    exact dist_nonneg (x := x)
  have hφL : dist x u.1 ≤ φ β.length := by
    have hpL : projIcc (0 : ℝ) β.length β.length_nonneg β.length = ⟨β.length, hL_mem⟩ :=
      projIcc_of_mem β.length_nonneg hL_mem
    dsimp only [φ]
    rw [hpL]
    have hptL : (β.pointAt β.length hL_mem).1 = y₂ := β.pointAt_length
    rwa [hptL]
  obtain ⟨τ', hτ', hτ'_eq⟩ :=
    intermediate_value_Icc β.length_nonneg hφ_cont.continuousOn ⟨hφ0, hφL⟩
  have hproj_eq : projIcc 0 β.length β.length_nonneg τ' = ⟨τ', hτ'⟩ :=
    projIcc_of_mem β.length_nonneg hτ'
  let z' : β.carrier := β.pointAt τ' hτ'
  have hxz' : dist x z'.1 = dist x u.1 := by
    have h1 : φ τ' = dist x u.1 := hτ'_eq
    dsimp [φ] at h1
    rwa [hproj_eq] at h1
  have hg1 : dist x u.1 - h / 2 ≤ Metric.gromovProduct x u.1 y₁ :=
    hα.dist_sub_half_le_gromovProduct u
  have hg2 : dist x z'.1 - h / 2 ≤ Metric.gromovProduct x z'.1 y₂ :=
    hβ.dist_sub_half_le_gromovProduct z'
  have hp1 : dist x u.1 - h / 2 - δ ≤ Metric.gromovProduct x u.1 y₂ := by
    have h4 := hδ.le_gromovProduct x u.1 y₁ y₂
    have hle' : dist x u.1 - h / 2 ≤ Metric.gromovProduct x y₁ y₂ := by linarith [hα.nonneg]
    linarith [le_min hg1 hle']
  have hp2 : dist x u.1 - h / 2 - 2 * δ ≤ Metric.gromovProduct x u.1 z'.1 := by
    have h4 := hδ.le_gromovProduct x u.1 y₂ z'.1
    have hg2' : dist x u.1 - h / 2 - δ ≤ Metric.gromovProduct x y₂ z'.1 := by
      rw [Metric.gromovProduct_comm x z'.1 y₂, hxz'] at hg2
      linarith [hδ.nonneg]
    linarith [le_min hp1 hg2']
  have hdz'u : dist z'.1 u.1 ≤ 4 * δ + h := by
    rw [dist_comm]
    have hgp : Metric.gromovProduct x u.1 z'.1 =
        (dist x u.1 + dist x z'.1 - dist u.1 z'.1) / 2 :=
      Metric.gromovProduct_eq x u.1 z'.1
    linarith
  have hα_sub : IsQuasihyperbolicShortArc (α.subarc ⟨x, α.start_mem_carrier⟩ u) h :=
    hα.subarc ⟨x, α.start_mem_carrier⟩ u
  have hβ_sub : IsQuasihyperbolicShortArc (β.subarc ⟨x, β.start_mem_carrier⟩ z') h :=
    hβ.subarc ⟨x, β.start_mem_carrier⟩ z'
  have hcoord_u_le : α.coord u ≤ dist x u.1 + h := by
    simpa using hα_sub.length_le
  have hcoord_z'_le : τ' ≤ dist x u.1 + h := by
    have h1 : β.coord z' ≤ dist x z'.1 + h := by
      simpa using hβ_sub.length_le
    rw [β.coord_pointAt, hxz'] at h1
    exact h1
  have hxz'_le_t' : dist x u.1 ≤ τ' := by
    have h1 : dist x z'.1 ≤ β.coord z' := by
      simpa using β.dist_le_subarcLength ⟨x, β.start_mem_carrier⟩ z'
    rw [β.coord_pointAt, hxz'] at h1
    exact h1
  have hvz'_dist : dist z'.1 v.1 ≤ h := by
    have h1 : dist z'.1 v.1 ≤ β.subarcLength z' v := β.dist_le_subarcLength z' v
    rw [β.subarcLength_def, β.coord_pointAt, ← hcoord] at h1
    exact h1.trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  calc dist v.1 u.1
      ≤ dist v.1 z'.1 + dist z'.1 u.1 := dist_triangle _ _ _
    _ = dist z'.1 v.1 + dist z'.1 u.1 := by rw [dist_comm v.1 z'.1]
    _ ≤ h + (4 * δ + h) := add_le_add hvz'_dist hdz'u
    _ = 4 * δ + 2 * h := by ring

end ArcReversalAndShortArcStability

section BoundaryRays

variable {M : Type*} [MetricSpace M]
variable {s : Set M} [hs : Fact (IsOpen s)] [hconn : Fact (IsRectifiablyConnected s)]
variable [hne : Fact sᶜ.Nonempty]

/-- Package of quasihyperbolic $h$-short arcs $\beta_m : x \curvearrowright x_m$ converging to a
boundary point $a \in \partial_\infty s$ together with length maps $f_{mn} : \beta_m \to \beta_n$
fixing $x$ (Section 3.1, Lemma 3.1). -/
structure QuasihyperbolicBoundaryRay
    [Metric.IsGromovHyperbolic (QuasihyperbolicPoint s)]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ (QuasihyperbolicPoint s))
    (x o : QuasihyperbolicPoint s) (a : Metric.GromovBoundary o) (h : ℝ) where
  /-- Terminal endpoints $x_m \in s$ of the ray arcs $\beta_m$. -/
  endPt : ℕ → QuasihyperbolicPoint s
  /-- Claim 3.1: $\{x_m\}$ is a Gromov sequence in $(s, k_s)$. -/
  endPt_isGromovSeq : Metric.IsGromovSeq o endPt
  /-- Equivalence class membership $\{x_m\} \in a \in \partial_\infty s$. -/
  endPt_mem_boundary : Metric.GromovBoundary.mk endPt endPt_isGromovSeq = a
  /-- Sequence $\bar{\beta}$ of quasihyperbolic arcs $\beta_m : x \curvearrowright x_m$. -/
  arc : ∀ m : ℕ, QuasihyperbolicArc s x (endPt m)
  /-- Lemma 3.1(1): each $\beta_m$ is a quasihyperbolic $h$-short arc. -/
  arc_short : ∀ m : ℕ, IsQuasihyperbolicShortArc (arc m) h
  /-- Lemma 3.1(2a): the sequence of quasihyperbolic lengths $l_{k_s}(\beta_m)$ is strictly
  increasing. -/
  length_strictMono : StrictMono fun m ↦ (arc m).length
  /-- Lemma 3.1(2b): $l_{k_s}(\beta_m) \to \infty$ as $m \to \infty$. -/
  length_tendsto : Tendsto (fun m ↦ (arc m).length) atTop atTop
  /-- Lemma 3.1(3), map family: length maps $f_{mn} : \beta_m \to \beta_n$ for $m \le n$. -/
  lengthMap : ∀ {m n : ℕ}, m ≤ n → (arc m).carrier → (arc n).carrier
  /-- Each $f_{mn}$ is a length map. -/
  lengthMap_isLengthMap : ∀ {m n : ℕ} (hmn : m ≤ n), IsLengthMap (arc m) (arc n) (lengthMap hmn)
  /-- Each $f_{mn}$ fixes the initial point $x$. -/
  lengthMap_start :
    ∀ {m n : ℕ} (hmn : m ≤ n), (lengthMap hmn ⟨x, (arc m).start_mem_carrier⟩).1 = x
  /-- Lemma 3.1(3), estimate: $k_s(f_{mn}(z), z) \le 4\delta + 2h$ for all $z \in \beta_m$. -/
  dist_lengthMap_le :
    ∀ {m n : ℕ} (hmn : m ≤ n) (z : (arc m).carrier),
      dist (lengthMap hmn z).1 z.1 ≤ 4 * δ + 2 * h

/-- **Lemma 3.1 (including Claim 3.1)**: in a Gromov $\delta$-hyperbolic
quasihyperbolic domain $s \subsetneq M$ in a metric space $M$, for every $x \in s$,
$a \in \partial_\infty s$, and $h > 0$, there exists a sequence $\bar{\beta}$ of quasihyperbolic
$h$-short arcs $\beta_m : x \curvearrowright x_m$ with $\{x_m\} \in a$, strictly increasing lengths
$l_{k_s}(\beta_m) \to \infty$, and length maps $f_{mn} : \beta_m \to \beta_n$ ($m \le n$) fixing
$x$ with $k_s(f_{mn}(z), z) \le 4\delta + 2h$ for all $z \in \beta_m$. -/
theorem exists_quasihyperbolicBoundaryRay
    [Metric.IsGromovHyperbolic (QuasihyperbolicPoint s)]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ (QuasihyperbolicPoint s))
    (x o : QuasihyperbolicPoint s) (a : Metric.GromovBoundary o) {h : ℝ} (hh : 0 < h) :
    Nonempty (QuasihyperbolicBoundaryRay hδ x o a h) := by
  obtain ⟨u, hu, hu_eq⟩ := a.exists_rep
  have hu_x : Metric.IsGromovSeq x u := (isGromovSeq_changeBasepoint_iff o x u).mp hu
  choose α hα_short using fun k : ℕ ↦ exists_quasihyperbolicShortArc x (u k) hh
  let N : ℕ → ℕ := Nat.rec
    (Classical.choose (hu_x (1 : ℝ)))
    fun m prev ↦ max (prev + 1) (Classical.choose (hu_x (((m + 2 : ℕ) : ℝ))))
  have hN_spec : ∀ (m : ℕ) {i j : ℕ}, N m ≤ i → N m ≤ j →
      ((m + 1 : ℕ) : ℝ) ≤ Metric.gromovProduct x (u i) (u j) := by
    intro m
    cases m with
    | zero =>
      intro i j hi hj
      simpa using Classical.choose_spec (hu_x (1 : ℝ)) i hi j hj
    | succ m =>
      intro i j hi hj
      have hmax : Classical.choose (hu_x (((m + 2 : ℕ) : ℝ))) ≤ N (m + 1) := le_max_right _ _
      exact Classical.choose_spec (hu_x (((m + 2 : ℕ) : ℝ))) i (hmax.trans hi) j (hmax.trans hj)
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun m ↦ by
    dsimp [N]
    exact lt_of_lt_of_le (Nat.lt_succ_self (N m)) (le_max_left _ _)
  have hN_ge_self : ∀ m : ℕ, m ≤ N m := hN_strict.id_le
  have hα_len_ge : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ≤ (α (N m)).length := by
    intro m
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ Metric.gromovProduct x (u (N m)) (u (N m)) :=
      hN_spec m le_rfl le_rfl
    rw [Metric.gromovProduct_self] at h1
    exact h1.trans (α (N m)).dist_endpoints_le_length
  let xm_pt : ∀ m : ℕ, (α (N m)).carrier := fun m ↦
    (α (N m)).pointAt ((m + 1 : ℕ) : ℝ) ⟨Nat.cast_nonneg (m + 1), hα_len_ge m⟩
  let xSeq : ℕ → QuasihyperbolicPoint s := fun m ↦ (xm_pt m).1
  let β : ∀ m : ℕ, QuasihyperbolicArc s x (xSeq m) := fun m ↦
    (α (N m)).subarc ⟨x, (α (N m)).start_mem_carrier⟩ (xm_pt m)
  have hβ_len : ∀ m : ℕ, (β m).length = ((m + 1 : ℕ) : ℝ) := fun m ↦ by
    simp [β, xm_pt]
  have hβ_short : ∀ m : ℕ, IsQuasihyperbolicShortArc (β m) h := fun m ↦
    (hα_short (N m)).subarc ⟨x, (α (N m)).start_mem_carrier⟩ (xm_pt m)
  have hxm_diag : Tendsto (fun m : ℕ ↦ Metric.gromovProduct x (xSeq m) (u (N m))) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (M + 3 * h / 2)
    refine ⟨K, fun m hm ↦ ?_⟩
    have h1 : dist x (xSeq m) - h / 2 ≤ Metric.gromovProduct x (xSeq m) (u (N m)) :=
      (hα_short (N m)).dist_sub_half_le_gromovProduct (xm_pt m)
    have h2 : (β m).length ≤ dist x (xSeq m) + h := (hβ_short m).length_le
    rw [hβ_len m] at h2
    have hm' : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    push_cast at h2
    linarith
  have huN_isGromov : Metric.IsGromovSeq x (u ∘ N) := hu_x.comp_tendsto hN_strict.tendsto_atTop
  have hxSeq_isGromov_x : Metric.IsGromovSeq x xSeq := by
    intro M
    obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hxm_diag (M + 2 * δ)
    obtain ⟨N₂, hN₂⟩ := huN_isGromov (M + 2 * δ)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have h1 := hN₁ m ((le_max_left _ _).trans hm)
    have h2 := hN₂ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
    dsimp only [Function.comp_apply] at h2
    have h3 : M + δ ≤ Metric.gromovProduct x (u (N n)) (xSeq n) := by
      have h3' := hN₁ n ((le_max_left _ _).trans hn)
      rw [Metric.gromovProduct_comm x (xSeq n) (u (N n))] at h3'
      linarith [hδ.nonneg]
    have g1 := hδ.le_gromovProduct x (xSeq m) (u (N m)) (u (N n))
    have g2 := hδ.le_gromovProduct x (xSeq m) (u (N n)) (xSeq n)
    have hm_uNn : M + δ ≤ Metric.gromovProduct x (xSeq m) (u (N n)) := by
      linarith [le_min h1 h2]
    linarith [le_min hm_uNn h3]
  have hxSeq_equiv_uN : Metric.GromovSeqEquiv x xSeq (u ∘ N) :=
    (gromovSeqEquiv_iff_tendsto_diag hxSeq_isGromov_x huN_isGromov).mpr hxm_diag
  have huN_equiv_u : Metric.GromovSeqEquiv x (u ∘ N) u := by
    intro M
    obtain ⟨K, hK⟩ := hu_x M
    exact ⟨K, fun m hm n hn ↦ hK (N m) (hm.trans (hN_ge_self m)) n hn⟩
  have hxSeq_equiv_u : Metric.GromovSeqEquiv x xSeq u := hxSeq_equiv_uN.trans huN_equiv_u
  have hxSeq_isGromov_o : Metric.IsGromovSeq o xSeq :=
    (isGromovSeq_changeBasepoint_iff x o xSeq).mp hxSeq_isGromov_x
  have hxSeq_mem_a : Metric.GromovBoundary.mk xSeq hxSeq_isGromov_o = a :=
    ((Metric.GromovBoundary.mk_eq_mk_iff hxSeq_isGromov_o hu).mpr
      ((gromovSeqEquiv_changeBasepoint_iff x o xSeq u).mp hxSeq_equiv_u)).trans hu_eq
  have hβ_mono : StrictMono fun m ↦ (β m).length := by
    intro m n hmn
    dsimp only
    rw [hβ_len m, hβ_len n]
    exact Nat.cast_lt.mpr (Nat.add_lt_add_right hmn 1)
  have hβ_tendsto : Tendsto (fun m ↦ (β m).length) atTop atTop := by
    have h_eq : (fun m : ℕ ↦ (β m).length) = fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) := funext hβ_len
    rw [h_eq]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  let f : ∀ {m n : ℕ}, m ≤ n → (β m).carrier → (β n).carrier := fun {m n} hmn ↦
    (β m).forwardLengthMap (β n) (hβ_mono.monotone hmn)
  refine ⟨{
    endPt := xSeq
    endPt_isGromovSeq := hxSeq_isGromov_o
    endPt_mem_boundary := hxSeq_mem_a
    arc := β
    arc_short := hβ_short
    length_strictMono := hβ_mono
    length_tendsto := hβ_tendsto
    lengthMap := fun hmn ↦ f hmn
    lengthMap_isLengthMap := fun {m n} hmn ↦ (β m).isLengthMap_forwardLengthMap (β n) _
    lengthMap_start := fun {m n} hmn ↦ (β m).forwardLengthMap_start (β n) _
    dist_lengthMap_le := fun {m n} hmn z ↦ ?_
  }⟩
  have hz_pref := (α (N m)).mem_carrier_of_mem_prefix (xm_pt m) z
  have hfz_pref := (α (N n)).mem_carrier_of_mem_prefix (xm_pt n) (f hmn z)
  let z_α : (α (N m)).carrier := ⟨z.1, hz_pref.1⟩
  let fz_α : (α (N n)).carrier := ⟨(f hmn z).1, hfz_pref.1⟩
  have hcoord_eq : (α (N m)).coord z_α = (α (N n)).coord fz_α := by
    have h1 : (α (N m)).coord z_α = (β m).coord z := hz_pref.2
    have h2 : (α (N n)).coord fz_α = (β n).coord (f hmn z) := hfz_pref.2
    rw [h1, h2]
    exact ((β m).coord_forwardLengthMap (β n) (hβ_mono.monotone hmn) z).symm
  have hxz_le : dist x z.1 ≤ Metric.gromovProduct x (u (N m)) (u (N n)) := by
    have h1 : dist x z.1 ≤ (β m).subarcLength ⟨x, (β m).start_mem_carrier⟩ z :=
      (β m).dist_le_subarcLength ⟨x, (β m).start_mem_carrier⟩ z
    rw [(β m).subarcLength_start_left] at h1
    have h2 : (β m).coord z ≤ (β m).length := (β m).coord_le_length z
    rw [hβ_len m] at h2
    exact (h1.trans h2).trans (hN_spec m le_rfl (hN_strict.monotone hmn))
  exact shortArc_equalCoord_dist_le hδ (hα_short (N m)) (hα_short (N n)) z_α fz_α hcoord_eq hxz_le

attribute [nolint defsWithUnderscore] QuasihyperbolicArc.reverse
  QuasihyperbolicBoundaryRay.endPt QuasihyperbolicBoundaryRay.arc
  QuasihyperbolicBoundaryRay.lengthMap

end BoundaryRays

end Papers.arxiv_2409_12006
