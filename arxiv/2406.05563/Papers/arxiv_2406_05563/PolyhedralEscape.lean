module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Montgomery, "The negative energy N-body problem has finite diameter", arXiv:2406.05563,
https://arxiv.org/abs/2406.05563. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Escape Game Definitions and the Polyhedral Cone Escape Theorem

Formalization of the escape game definitions in Section 3 and the polyhedral convex cone escape
theorem in Sections 5.4–5.5 of Richard Montgomery, *The negative energy N-body problem has finite
diameter* (`arXiv:2406.05563`).

## Main declarations

* Closed `t`-neighborhoods (Section 3, eq. `N_t(\Delta)`):
  `Papers.arxiv_2406_05563.distNeighborhood`,
  `Papers.arxiv_2406_05563.distNeighborhood_def`,
  `Papers.arxiv_2406_05563.mem_distNeighborhood_iff`,
  `Papers.arxiv_2406_05563.isClosed_distNeighborhood`,
  `Papers.arxiv_2406_05563.distNeighborhood_mono`,
  `Papers.arxiv_2406_05563.subset_distNeighborhood_of_nonneg`,
  `Papers.arxiv_2406_05563.interior_distNeighborhood_superset`,
  `Papers.arxiv_2406_05563.frontier_distNeighborhood_subset`.
* Escape paths, escape rates, and cone escape rates (Definitions 3.1–3.3, Remark 3.1, and
  Section 5.4):
  `Papers.arxiv_2406_05563.IsUnitSpeedEscaperFrom`,
  `Papers.arxiv_2406_05563.isUnitSpeedEscaperFrom_def`,
  `Papers.arxiv_2406_05563.IsCurveEscaper`,
  `Papers.arxiv_2406_05563.isCurveEscaper_def`,
  `Papers.arxiv_2406_05563.HasGlobalEscapeRateAtLeast`,
  `Papers.arxiv_2406_05563.hasGlobalEscapeRateAtLeast_def`,
  `Papers.arxiv_2406_05563.HasGlobalEscapeRateAtLeast.interior_eq_empty`,
  `Papers.arxiv_2406_05563.HasGlobalEscapeRateAtLeast.exists_curveEscaper`,
  `Papers.arxiv_2406_05563.HasConeEscapeRateAtLeast`,
  `Papers.arxiv_2406_05563.hasConeEscapeRateAtLeast_def`.
* Polyhedral convex cones, equidistant polyhedra, distance to the cone boundary, and the
  polyhedral escape theorem (Sections 5.4–5.5, eqs. `(6)`–`(8)` and Theorem 5.2):
  `Papers.arxiv_2406_05563.polyhedralCone`,
  `Papers.arxiv_2406_05563.polyhedralConeEquidistant`,
  `Papers.arxiv_2406_05563.interior_polyhedralCone_eq`,
  `Papers.arxiv_2406_05563.frontier_polyhedralCone_eq`,
  `Papers.arxiv_2406_05563.infDist_frontier_polyhedralCone_eq`,
  `Papers.arxiv_2406_05563.polyhedralConeEquidistant_eq_inter`,
  `Papers.arxiv_2406_05563.frontier_polyhedralConeEquidistant_eq`,
  `Papers.arxiv_2406_05563.frontier_polyhedralConeEquidistant_eq_level`,
  `Papers.arxiv_2406_05563.polyhedralConeEquidistant_one_nonempty`,
  `Papers.arxiv_2406_05563.exists_closest_polyhedralConeEquidistant_one`,
  `Papers.arxiv_2406_05563.exists_polyhedralCone_escape`,
  `Papers.arxiv_2406_05563.polyhedralCone_escape_rate_le`,
  `Papers.arxiv_2406_05563.polyhedralCone_coneEscapeRate_le`,
  `Papers.arxiv_2406_05563.isGreatest_coneEscapeRate_polyhedralCone`.

## Source correspondence

From `DiameterL.tex`:
* Section 3 (`\section{A game of escape}`, lines 422–460): closed `t`-neighborhood
  `N_t(\Delta) = \{q : \mathrm{dist}(q, \Delta) \le t\}`, `t`-escapers, Remark 3.1 on empty
  interior, escape rate of an escaper, and global escape rate from `\Delta`.
* Section 5.4 (`\subsection{Reduction to a Convex polyhedral cone}`, lines 627–643):
  escape rate into a convex cone `K` with nonempty interior and statement of Theorem 5.2.
* Section 5.5 (`\subsection{Proving the polyhedral escape theorem}`, lines 659–743):
  half-space representation `K = \{q : \ell_i(q) \ge 0\}`, distance to `\partial K` formula
  `\mathrm{dist}(q, \partial K) = \min_{i \in [m]} \ell_i(q)`, equidistant polyhedra `K_t`,
  translational ray escapers `p + s v`, exact optimal escape rate `1 / \mathrm{dist}(0, K_1)` via
  the closest point `q_* \in K_1` to `0`, and optimality of `c = 1 / \mathrm{dist}(0, K_1)`.
-/

public section

namespace Papers.arxiv_2406_05563

/-! ### Section 3: Closed `t`-Neighborhoods and Escape Game Definitions -/

section EscapeDefinitions

/-- The closed `t`-neighborhood `N_t(Δ) = {q | Metric.infDist q Δ ≤ t}` of a subset `Δ` in a
pseudometric space. -/
@[expose]
def distNeighborhood {E : Type*} [PseudoMetricSpace E] (Δ : Set E) (t : ℝ) : Set E :=
  {q | Metric.infDist q Δ ≤ t}

/-- Definitional equation for `distNeighborhood`. -/
theorem distNeighborhood_def {E : Type*} [PseudoMetricSpace E] (Δ : Set E) (t : ℝ) :
    distNeighborhood Δ t = {q | Metric.infDist q Δ ≤ t} :=
  rfl

/-- Membership characterization for `distNeighborhood`. -/
@[simp]
theorem mem_distNeighborhood_iff {E : Type*} [PseudoMetricSpace E] {Δ : Set E} {t : ℝ} {q : E} :
    q ∈ distNeighborhood Δ t ↔ Metric.infDist q Δ ≤ t :=
  Iff.rfl

/-- Every closed `t`-neighborhood `distNeighborhood Δ t` is a closed set. -/
theorem isClosed_distNeighborhood {E : Type*} [PseudoMetricSpace E] (Δ : Set E) (t : ℝ) :
    IsClosed (distNeighborhood Δ t) :=
  isClosed_Iic.preimage (Metric.continuous_infDist_pt Δ)

/-- If `Δ₁ ⊆ Δ₂` and `Δ₁` is nonempty, then `distNeighborhood Δ₁ t ⊆ distNeighborhood Δ₂ t`. -/
theorem distNeighborhood_mono {E : Type*} [PseudoMetricSpace E]
    {Δ₁ Δ₂ : Set E} (hsub : Δ₁ ⊆ Δ₂) (hne : Δ₁.Nonempty) (t : ℝ) :
    distNeighborhood Δ₁ t ⊆ distNeighborhood Δ₂ t := fun _ hq ↦
  (Metric.infDist_le_infDist_of_subset hsub hne).trans hq

/-- For `t ≥ 0`, `Δ` is contained in `distNeighborhood Δ t`. -/
theorem subset_distNeighborhood_of_nonneg {E : Type*} [PseudoMetricSpace E]
    (Δ : Set E) {t : ℝ} (ht : 0 ≤ t) :
    Δ ⊆ distNeighborhood Δ t := fun q hq ↦ by
  rw [mem_distNeighborhood_iff, Metric.infDist_zero_of_mem hq]
  exact ht

/-- The open sublevel set `{q | Metric.infDist q Δ < t}` lies inside
`interior (distNeighborhood Δ t)`. -/
theorem interior_distNeighborhood_superset {E : Type*} [PseudoMetricSpace E]
    (Δ : Set E) (t : ℝ) :
    {q | Metric.infDist q Δ < t} ⊆ interior (distNeighborhood Δ t) := by
  have hopen : IsOpen {q | Metric.infDist q Δ < t} :=
    isOpen_Iio.preimage (Metric.continuous_infDist_pt Δ)
  exact hopen.subset_interior_iff.mpr fun _ hq ↦ mem_distNeighborhood_iff.mpr (le_of_lt hq)

/-- The topological frontier of `distNeighborhood Δ t` is always contained in the level set
`{q | Metric.infDist q Δ = t}`. -/
theorem frontier_distNeighborhood_subset {E : Type*} [PseudoMetricSpace E]
    (Δ : Set E) (t : ℝ) :
    frontier (distNeighborhood Δ t) ⊆ {q | Metric.infDist q Δ = t} := by
  intro q hq
  have hcl : q ∈ distNeighborhood Δ t := (isClosed_distNeighborhood Δ t).closure_eq ▸ hq.1
  have hnot_lt : ¬ Metric.infDist q Δ < t := fun hlt ↦
    hq.2 (interior_distNeighborhood_superset Δ t hlt)
  exact le_antisymm hcl (not_lt.mp hnot_lt)

/-- A unit vector `v` defines a unit-speed ray escaper `s ↦ p + s • v` (`s ≥ 0`) from `Δ` starting
at `p` with escape rate at least `c` if `‖v‖ = 1` and
`Metric.infDist p Δ + c * s ≤ Metric.infDist (p + s • v) Δ` for all `s ≥ 0`. -/
@[expose]
def IsUnitSpeedEscaperFrom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Δ : Set E) (p : E) (c : ℝ) (v : E) : Prop :=
  ‖v‖ = 1 ∧ ∀ s : ℝ, 0 ≤ s → Metric.infDist p Δ + c * s ≤ Metric.infDist (p + s • v) Δ

/-- Definitional characterization of `IsUnitSpeedEscaperFrom`. -/
theorem isUnitSpeedEscaperFrom_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Δ : Set E) (p : E) (c : ℝ) (v : E) :
    IsUnitSpeedEscaperFrom Δ p c v ↔
      ‖v‖ = 1 ∧ ∀ s : ℝ, 0 ≤ s → Metric.infDist p Δ + c * s ≤ Metric.infDist (p + s • v) Δ :=
  Iff.rfl

/-- A unit-speed ray escaper starting inside `distNeighborhood Δ t` with rate `c > 0` exits
`distNeighborhood Δ t` for every `s > t / c`. -/
theorem IsUnitSpeedEscaperFrom.exits_distNeighborhood {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Δ : Set E} {p v : E} {c t s : ℝ}
    (hesc : IsUnitSpeedEscaperFrom Δ p c v) (hc : 0 < c)
    (hp : p ∈ distNeighborhood Δ t) (hs : t / c < s) :
    p + s • v ∉ distNeighborhood Δ t := by
  have hs0 : 0 ≤ s := by
    have h0 : 0 ≤ Metric.infDist p Δ := Metric.infDist_nonneg
    have ht0 : 0 ≤ t := h0.trans hp
    exact (div_nonneg ht0 hc.le).trans hs.le
  have hts : t < c * s := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp hs
  have h1 : Metric.infDist p Δ + c * s ≤ Metric.infDist (p + s • v) Δ := hesc.2 s hs0
  have h2 : 0 ≤ Metric.infDist p Δ := Metric.infDist_nonneg
  rw [mem_distNeighborhood_iff, not_le]
  linarith

/-- Any unit-speed ray escaper has escape rate `c ≤ 1`. -/
theorem IsUnitSpeedEscaperFrom.rate_le_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Δ : Set E} {p v : E} {c : ℝ}
    (hesc : IsUnitSpeedEscaperFrom Δ p c v) :
    c ≤ 1 := by
  have h1 := hesc.2 1 zero_le_one
  have h2 : Metric.infDist (p + (1 : ℝ) • v) Δ ≤ Metric.infDist p Δ + dist (p + (1 : ℝ) • v) p :=
    Metric.infDist_le_infDist_add_dist
  have hdist : dist (p + (1 : ℝ) • v) p = 1 := by
    rw [dist_eq_norm, add_sub_cancel_left, one_smul, hesc.1]
  linarith

/-- A `1`-Lipschitz curve `γ : ℝ → E` on `[0, T]` (`T > 0`) is a curve escaper from `Δ` with escape
rate at least `c > 0` if `dist (γ s) (γ 0) ≤ s` and
`Metric.infDist (γ 0) Δ + c * s ≤ Metric.infDist (γ s) Δ` for all `s ∈ Set.Icc 0 T`. -/
@[expose]
def IsCurveEscaper {E : Type*} [PseudoMetricSpace E]
    (Δ : Set E) (γ : ℝ → E) (T c : ℝ) : Prop :=
  0 < T ∧ 0 < c ∧
    (∀ s ∈ Set.Icc 0 T, dist (γ s) (γ 0) ≤ s) ∧
    (∀ s ∈ Set.Icc 0 T, Metric.infDist (γ 0) Δ + c * s ≤ Metric.infDist (γ s) Δ)

/-- Definitional characterization of `IsCurveEscaper`. -/
theorem isCurveEscaper_def {E : Type*} [PseudoMetricSpace E]
    (Δ : Set E) (γ : ℝ → E) (T c : ℝ) :
    IsCurveEscaper Δ γ T c ↔
      0 < T ∧ 0 < c ∧
        (∀ s ∈ Set.Icc 0 T, dist (γ s) (γ 0) ≤ s) ∧
        (∀ s ∈ Set.Icc 0 T, Metric.infDist (γ 0) Δ + c * s ≤ Metric.infDist (γ s) Δ) :=
  Iff.rfl

/-- Every unit-speed ray escaper with rate `c > 0` restricts to a `IsCurveEscaper` on `[0, T]` for
every `T > 0`. -/
theorem IsUnitSpeedEscaperFrom.isCurveEscaper {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Δ : Set E} {p v : E} {c T : ℝ}
    (hesc : IsUnitSpeedEscaperFrom Δ p c v) (hc : 0 < c) (hT : 0 < T) :
    IsCurveEscaper Δ (fun s ↦ p + s • v) T c := by
  refine ⟨hT, hc, ?_, ?_⟩
  · intro s hs
    dsimp only
    rw [zero_smul, add_zero, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1, hesc.1, mul_one]
  · intro s hs
    simpa [zero_smul, add_zero] using hesc.2 s hs.1

/-- Any `1`-Lipschitz curve escaper has escape rate `c ≤ 1`. -/
theorem IsCurveEscaper.rate_le_one {E : Type*} [PseudoMetricSpace E]
    {Δ : Set E} {γ : ℝ → E} {T c : ℝ}
    (hesc : IsCurveEscaper Δ γ T c) :
    c ≤ 1 := by
  rcases hesc with ⟨hT, _, hlip, hrate⟩
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have h1 := hrate T hT_mem
  have h2 : Metric.infDist (γ T) Δ ≤ Metric.infDist (γ 0) Δ + dist (γ T) (γ 0) :=
    Metric.infDist_le_infDist_add_dist
  have h3 := hlip T hT_mem
  have h4 : c * T ≤ 1 * T := by linarith
  exact le_of_mul_le_mul_right h4 hT

/-- A subset `Δ` of a real normed space has global unit-ray escape rate at least `c > 0` if for
every `t > 0` and every `p ∈ distNeighborhood Δ t`, there exists a unit-speed ray escaper starting
at `p` with escape rate at least `c`. -/
@[expose]
def HasGlobalEscapeRateAtLeast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Δ : Set E) (c : ℝ) : Prop :=
  0 < c ∧ ∀ t : ℝ, 0 < t → ∀ p ∈ distNeighborhood Δ t,
    ∃ v : E, IsUnitSpeedEscaperFrom Δ p c v

/-- Definitional characterization of `HasGlobalEscapeRateAtLeast`. -/
theorem hasGlobalEscapeRateAtLeast_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Δ : Set E) (c : ℝ) :
    HasGlobalEscapeRateAtLeast Δ c ↔
      0 < c ∧ ∀ t : ℝ, 0 < t → ∀ p ∈ distNeighborhood Δ t,
        ∃ v : E, IsUnitSpeedEscaperFrom Δ p c v :=
  Iff.rfl

/-- Remark 3.1 of `DiameterL.tex`: if `Δ` admits a positive global escape rate `c > 0`, then
`interior Δ = ∅`. -/
theorem HasGlobalEscapeRateAtLeast.interior_eq_empty {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Δ : Set E} {c : ℝ} (hglob : HasGlobalEscapeRateAtLeast Δ c) :
    interior Δ = ∅ := by
  ext q
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hq_int
  have hq_mem : q ∈ Δ := interior_subset hq_int
  have hq_nbhd : q ∈ distNeighborhood Δ 1 :=
    subset_distNeighborhood_of_nonneg Δ zero_le_one hq_mem
  obtain ⟨v, hv⟩ := hglob.2 1 zero_lt_one q hq_nbhd
  obtain ⟨r, hr_pos, hr_ball⟩ := (Metric.mem_nhds_iff).mp (isOpen_interior.mem_nhds hq_int)
  have hs_pos : 0 < r / 2 := half_pos hr_pos
  have hball_mem : q + (r / 2) • v ∈ Metric.ball q r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs_pos.le, hv.1, mul_one]
    exact half_lt_self hr_pos
  have hinf_zero : Metric.infDist (q + (r / 2) • v) Δ = 0 :=
    Metric.infDist_zero_of_mem (interior_subset (hr_ball hball_mem))
  have hbound := hv.2 (r / 2) hs_pos.le
  rw [Metric.infDist_zero_of_mem hq_mem, hinf_zero, zero_add] at hbound
  linarith [mul_pos hglob.1 hs_pos]

/-- If `HasGlobalEscapeRateAtLeast Δ c` holds, then for every `t > 0` and `p ∈ distNeighborhood Δ t`
there exists a curve escaper `γ` starting at `p` with rate `c` that exits `distNeighborhood Δ t`. -/
theorem HasGlobalEscapeRateAtLeast.exists_curveEscaper {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Δ : Set E} {c : ℝ} (hglob : HasGlobalEscapeRateAtLeast Δ c)
    {t : ℝ} (ht : 0 < t) {p : E} (hp : p ∈ distNeighborhood Δ t) :
    ∃ (γ : ℝ → E) (T : ℝ), γ 0 = p ∧ IsCurveEscaper Δ γ T c ∧ γ T ∉ distNeighborhood Δ t := by
  obtain ⟨v, hv⟩ := hglob.2 t ht p hp
  let T : ℝ := (t + 1) / c
  have hT_pos : 0 < T := div_pos (by linarith) hglob.1
  have hT_gt : t / c < T := div_lt_div_of_pos_right (by linarith) hglob.1
  refine ⟨fun s ↦ p + s • v, T, by simp, hv.isCurveEscaper hglob.1 hT_pos, ?_⟩
  exact hv.exits_distNeighborhood hglob.1 hp hT_gt

/-- Definition 5.1 of `DiameterL.tex`: a convex cone `K` has inward escape rate at least `c > 0`
if for every `t > 0` and every `p ∈ K ∩ distNeighborhood (frontier K) t`, there exists a unit
vector `v` such that the ray `s ↦ p + s • v` (`s ≥ 0`) remains in `K` and escapes `frontier K` at
rate at least `c`. -/
@[expose]
def HasConeEscapeRateAtLeast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (c : ℝ) : Prop :=
  0 < c ∧ ∀ t : ℝ, 0 < t → ∀ p ∈ K ∩ distNeighborhood (frontier K) t,
    ∃ v : E, (∀ s : ℝ, 0 ≤ s → p + s • v ∈ K) ∧ IsUnitSpeedEscaperFrom (frontier K) p c v

/-- Definitional characterization of `HasConeEscapeRateAtLeast`. -/
theorem hasConeEscapeRateAtLeast_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (c : ℝ) :
    HasConeEscapeRateAtLeast K c ↔
      0 < c ∧ ∀ t : ℝ, 0 < t → ∀ p ∈ K ∩ distNeighborhood (frontier K) t,
        ∃ v : E, (∀ s : ℝ, 0 ≤ s → p + s • v ∈ K) ∧ IsUnitSpeedEscaperFrom (frontier K) p c v :=
  Iff.rfl

/-- When `HasConeEscapeRateAtLeast K c` holds, for every `p ∈ K` within distance `t > 0` of
`frontier K`, the escape ray `s ↦ p + s • v` enters `interior K` for all `s > 0`. -/
theorem HasConeEscapeRateAtLeast.exists_ray_mem_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {c : ℝ} (hcone : HasConeEscapeRateAtLeast K c)
    {t : ℝ} (ht : 0 < t) {p : E} (hp : p ∈ K ∩ distNeighborhood (frontier K) t) :
    ∃ v : E, (∀ s : ℝ, 0 < s → p + s • v ∈ interior K) ∧
      IsUnitSpeedEscaperFrom (frontier K) p c v := by
  obtain ⟨v, hvK, hesc⟩ := hcone.2 t ht p hp
  refine ⟨v, fun s hs ↦ ?_, hesc⟩
  have hmemK : p + s • v ∈ K := hvK s hs.le
  have hnot_fr : p + s • v ∉ frontier K := by
    intro hfr
    have hinf0 : Metric.infDist (p + s • v) (frontier K) = 0 := Metric.infDist_zero_of_mem hfr
    have hbound := hesc.2 s hs.le
    have hp0 : 0 ≤ Metric.infDist p (frontier K) := Metric.infDist_nonneg
    rw [hinf0] at hbound
    linarith [mul_pos hcone.1 hs]
  by_contra hnot_int
  exact hnot_fr ⟨subset_closure hmemK, hnot_int⟩

end EscapeDefinitions

/-! ### Sections 5.4–5.5: Polyhedral Convex Cones and Theorem 5.2 -/

section PolyhedralCone

/-- The closed polyhedral convex cone `K = {q | ∀ i, 0 ≤ ⟪n i, q⟫}` defined by a finite family of
inward normal vectors `n : Fin m → E`. -/
@[expose]
def polyhedralCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (n : Fin m → E) : Set E :=
  {q | ∀ i : Fin m, 0 ≤ inner ℝ (n i) q}

/-- Definitional equation for `polyhedralCone`. -/
theorem polyhedralCone_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (n : Fin m → E) :
    polyhedralCone n = {q | ∀ i : Fin m, 0 ≤ inner ℝ (n i) q} :=
  rfl

/-- Membership characterization for `polyhedralCone`. -/
@[simp]
theorem mem_polyhedralCone_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {n : Fin m → E} {q : E} :
    q ∈ polyhedralCone n ↔ ∀ i : Fin m, 0 ≤ inner ℝ (n i) q :=
  Iff.rfl

/-- The `t`-equidistant polyhedron `K_t = {q | ∀ i, t ≤ ⟪n i, q⟫}` associated to
`polyhedralCone n`. -/
@[expose]
def polyhedralConeEquidistant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (n : Fin m → E) (t : ℝ) : Set E :=
  {q | ∀ i : Fin m, t ≤ inner ℝ (n i) q}

/-- Definitional equation for `polyhedralConeEquidistant`. -/
theorem polyhedralConeEquidistant_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (n : Fin m → E) (t : ℝ) :
    polyhedralConeEquidistant n t = {q | ∀ i : Fin m, t ≤ inner ℝ (n i) q} :=
  rfl

/-- Membership characterization for `polyhedralConeEquidistant`. -/
@[simp]
theorem mem_polyhedralConeEquidistant_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {n : Fin m → E} {t : ℝ} {q : E} :
    q ∈ polyhedralConeEquidistant n t ↔ ∀ i : Fin m, t ≤ inner ℝ (n i) q :=
  Iff.rfl

/-- At `t = 0`, `polyhedralConeEquidistant n 0` coincides with `polyhedralCone n`. -/
@[simp]
theorem polyhedralConeEquidistant_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (n : Fin m → E) :
    polyhedralConeEquidistant n 0 = polyhedralCone n :=
  rfl

/-- For `0 ≤ t`, `polyhedralConeEquidistant n t` is contained in `polyhedralCone n`. -/
theorem polyhedralConeEquidistant_subset_polyhedralCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (n : Fin m → E) {t : ℝ} (ht : 0 ≤ t) :
    polyhedralConeEquidistant n t ⊆ polyhedralCone n := fun _ hq i ↦
  ht.trans (hq i)

/-- The origin `0` belongs to `polyhedralCone n`. -/
theorem zero_mem_polyhedralCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (n : Fin m → E) :
    (0 : E) ∈ polyhedralCone n := by
  intro i
  simp

/-- `polyhedralCone n` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_polyhedralCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {n : Fin m → E} {r : ℝ} {q : E} (hr : 0 ≤ r) (hq : q ∈ polyhedralCone n) :
    r • q ∈ polyhedralCone n := by
  intro i
  rw [inner_smul_right]
  exact mul_nonneg hr (hq i)

/-- Every polyhedral cone `polyhedralCone n` is closed. -/
theorem isClosed_polyhedralCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (n : Fin m → E) :
    IsClosed (polyhedralCone n) := by
  have heq : polyhedralCone n = ⋂ i : Fin m, {q | 0 ≤ inner ℝ (n i) q} := by
    ext q
    simp
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun q : E ↦ inner ℝ (n i) q) := continuous_const.inner continuous_id
  exact isClosed_Ici.preimage hcont

/-- Every polyhedral cone `polyhedralCone n` is convex. -/
theorem convex_polyhedralCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (n : Fin m → E) :
    Convex ℝ (polyhedralCone n) := by
  intro x hx y hy a b ha hb _ i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Every equidistant polyhedron `polyhedralConeEquidistant n t` is closed. -/
theorem isClosed_polyhedralConeEquidistant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (n : Fin m → E) (t : ℝ) :
    IsClosed (polyhedralConeEquidistant n t) := by
  have heq : polyhedralConeEquidistant n t = ⋂ i : Fin m, {q | t ≤ inner ℝ (n i) q} := by
    ext q
    simp
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun q : E ↦ inner ℝ (n i) q) := continuous_const.inner continuous_id
  exact isClosed_Ici.preimage hcont

/-- Every equidistant polyhedron `polyhedralConeEquidistant n t` is convex. -/
theorem convex_polyhedralConeEquidistant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (n : Fin m → E) (t : ℝ) :
    Convex ℝ (polyhedralConeEquidistant n t) := by
  intro x hx y hy a b ha hb hab i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc
    t = (a + b) * t := by rw [hab, one_mul]
    _ = a * t + b * t := add_mul a b t
    _ ≤ a * inner ℝ (n i) x + b * inner ℝ (n i) y :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)

/-- When the normals `n i` are unit vectors, the interior of `polyhedralCone n` equals
`{q | ∀ i, 0 < ⟪n i, q⟫}`. -/
theorem interior_polyhedralCone_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {n : Fin m → E} (hn : ∀ i : Fin m, ‖n i‖ = 1) :
    interior (polyhedralCone n) = {q | ∀ i : Fin m, 0 < inner ℝ (n i) q} := by
  ext q
  constructor
  · intro hq_int i
    obtain ⟨r, hr_pos, hr_ball⟩ := (Metric.mem_nhds_iff).mp (isOpen_interior.mem_nhds hq_int)
    have hq_nonneg : 0 ≤ inner ℝ (n i) q := interior_subset hq_int i
    by_contra hnot_pos
    have hq_zero : inner ℝ (n i) q = 0 := le_antisymm (not_lt.mp hnot_pos) hq_nonneg
    have hball_mem : q - (r / 2) • n i ∈ Metric.ball q r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (half_pos hr_pos).le, hn i, mul_one]
      exact half_lt_self hr_pos
    have hmem := interior_subset (hr_ball hball_mem) i
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn i, one_pow, mul_one,
      hq_zero, zero_sub] at hmem
    linarith [half_pos hr_pos]
  · intro hq_pos
    have hsub : {x | ∀ i : Fin m, 0 < inner ℝ (n i) x} ⊆ polyhedralCone n := fun x hx i ↦
      (hx i).le
    have hopen : IsOpen {x | ∀ i : Fin m, 0 < inner ℝ (n i) x} := by
      have heq : {x | ∀ i : Fin m, 0 < inner ℝ (n i) x} =
          ⋂ i : Fin m, {x | 0 < inner ℝ (n i) x} := by
        ext x
        simp
      rw [heq]
      refine isOpen_iInter_of_finite fun i ↦ ?_
      have hcont : Continuous (fun x : E ↦ inner ℝ (n i) x) := continuous_const.inner continuous_id
      exact isOpen_Ioi.preimage hcont
    exact hopen.subset_interior_iff.mpr hsub hq_pos

/-- Characterization of the boundary `frontier (polyhedralCone n)` for unit normals `n`. -/
theorem frontier_polyhedralCone_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {n : Fin m → E} (hn : ∀ i : Fin m, ‖n i‖ = 1) :
    frontier (polyhedralCone n) = {q ∈ polyhedralCone n | ∃ i : Fin m, inner ℝ (n i) q = 0} := by
  ext q
  rw [frontier, (isClosed_polyhedralCone n).closure_eq, interior_polyhedralCone_eq hn]
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_forall, not_lt]
  refine ⟨fun ⟨hq, i, hi⟩ ↦ ⟨hq, i, le_antisymm hi (hq i)⟩,
    fun ⟨hq, i, hi⟩ ↦ ⟨hq, i, le_of_eq hi⟩⟩

/-- When `0 < m` and `n` consists of unit vectors, `0 ∈ frontier (polyhedralCone n)` and hence
`frontier (polyhedralCone n)` is nonempty. -/
theorem frontier_polyhedralCone_nonempty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (hm : 0 < m) {n : Fin m → E} (hn : ∀ i : Fin m, ‖n i‖ = 1) :
    (frontier (polyhedralCone n)).Nonempty := by
  refine ⟨0, ?_⟩
  rw [frontier_polyhedralCone_eq hn]
  exact ⟨zero_mem_polyhedralCone n, ⟨0, hm⟩, by simp⟩

/-- Equation `(7)` of `DiameterL.tex`: for any `q ∈ polyhedralCone n`
with `0 < m` and unit inward normals `n : Fin m → E`, the Euclidean distance from `q` to
`frontier (polyhedralCone n)` equals `min_i ⟪n i, q⟫`. -/
theorem infDist_frontier_polyhedralCone_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (hm : 0 < m) {n : Fin m → E}
    (hn : ∀ i : Fin m, ‖n i‖ = 1) {q : E} (hq : q ∈ polyhedralCone n) :
    Metric.infDist q (frontier (polyhedralCone n)) =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun i ↦ inner ℝ (n i) q) := by
  let hne_idx : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne_idx (fun i ↦ inner ℝ (n i) q)
  set d : ℝ := Finset.univ.inf' hne_idx (fun i ↦ inner ℝ (n i) q)
  have hd_nonneg : 0 ≤ d := (Finset.le_inf'_iff hne_idx _).mpr fun i _ ↦ hq i
  refine le_antisymm ?_ ?_
  · let z : ℝ → E := fun s ↦ q - (s * d) • n i₀
    let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | z s ∈ polyhedralCone n}
    have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [z] using hq⟩
    have hS_bdd : BddAbove S := ⟨1, fun _ hs ↦ hs.1.2⟩
    have hz_cont : Continuous z :=
      continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const)
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter ((isClosed_polyhedralCone n).preimage hz_cont)
    set s₀ : ℝ := sSup S
    have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hs₀_nonneg : 0 ≤ s₀ := hs₀_mem.1.1
    have hs₀_le_one : s₀ ≤ 1 := hs₀_mem.1.2
    have hzs₀_mem : z s₀ ∈ polyhedralCone n := hs₀_mem.2
    have hzs₀_not_int : z s₀ ∉ interior (polyhedralCone n) := by
      intro hint
      rcases eq_or_lt_of_le hs₀_le_one with hs₀_eq | hs₀_lt
      · have hint_set : z s₀ ∈ {x | ∀ i : Fin m, 0 < inner ℝ (n i) x} :=
          interior_polyhedralCone_eq hn ▸ hint
        have hpos := hint_set i₀
        have hzero : inner ℝ (n i₀) (z s₀) = 0 := by
          simp [z, hs₀_eq, inner_sub_right, inner_smul_right, hn i₀, ← hi₀]
        linarith
      · have hopen_pre : IsOpen (z ⁻¹' interior (polyhedralCone n)) :=
          isOpen_interior.preimage hz_cont
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hopen_pre.mem_nhds hint)
        let s' : ℝ := min 1 (s₀ + δ / 2)
        have hs₀_lt_s' : s₀ < s' := lt_min hs₀_lt (lt_add_of_pos_right s₀ (half_pos hδ_pos))
        have hs'_mem_Icc : s' ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨hs₀_nonneg.trans hs₀_lt_s'.le, min_le_left _ _⟩
        have hs'_ball : s' ∈ Metric.ball s₀ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs₀_lt_s')]
          have hle : s' - s₀ ≤ δ / 2 := by
            have : s' ≤ s₀ + δ / 2 := min_le_right _ _
            linarith
          linarith [half_lt_self hδ_pos]
        have hs'_mem_S : s' ∈ S := ⟨hs'_mem_Icc, interior_subset (hδ_ball hs'_ball)⟩
        exact not_lt_of_ge (le_csSup hS_bdd hs'_mem_S) hs₀_lt_s'
    have hzs₀_fr : z s₀ ∈ frontier (polyhedralCone n) :=
      ⟨subset_closure hzs₀_mem, hzs₀_not_int⟩
    calc
      Metric.infDist q (frontier (polyhedralCone n)) ≤ dist q (z s₀) :=
        Metric.infDist_le_dist_of_mem hzs₀_fr
      _ = ‖q - (q - (s₀ * d) • n i₀)‖ := dist_eq_norm _ _
      _ = ‖(s₀ * d) • n i₀‖ := by rw [sub_sub_cancel]
      _ = (s₀ * d) * ‖n i₀‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs₀_nonneg hd_nonneg)]
      _ = s₀ * d := by rw [hn i₀, mul_one]
      _ ≤ 1 * d := mul_le_mul_of_nonneg_right hs₀_le_one hd_nonneg
      _ = d := one_mul d
  · refine (Metric.le_infDist (frontier_polyhedralCone_nonempty hm hn)).mpr fun y hy ↦ ?_
    have hy_set : y ∈ {x ∈ polyhedralCone n | ∃ i : Fin m, inner ℝ (n i) x = 0} :=
      frontier_polyhedralCone_eq hn ▸ hy
    obtain ⟨_, i, hi_zero⟩ := hy_set
    calc
      d ≤ inner ℝ (n i) q := Finset.inf'_le _ (Finset.mem_univ i)
      _ = inner ℝ (n i) (q - y) := by rw [inner_sub_right, hi_zero, sub_zero]
      _ ≤ ‖n i‖ * ‖q - y‖ := real_inner_le_norm (n i) (q - y)
      _ = dist q y := by rw [hn i, one_mul, dist_eq_norm]

/-- For `t ≥ 0`, the equidistant polyhedron `polyhedralConeEquidistant n t` equals
`{q ∈ polyhedralCone n | t ≤ Metric.infDist q (frontier (polyhedralCone n))}` (line 691 of
`DiameterL.tex`). -/
theorem polyhedralConeEquidistant_eq_inter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (hm : 0 < m) {n : Fin m → E}
    (hn : ∀ i : Fin m, ‖n i‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    polyhedralConeEquidistant n t =
      {q ∈ polyhedralCone n | t ≤ Metric.infDist q (frontier (polyhedralCone n))} := by
  ext q
  simp only [mem_polyhedralConeEquidistant_iff, Set.mem_ofPred_eq]
  constructor
  · intro hq
    have hqK : q ∈ polyhedralCone n := fun i ↦ ht.trans (hq i)
    refine ⟨hqK, ?_⟩
    rw [infDist_frontier_polyhedralCone_eq hm hn hqK]
    exact (Finset.le_inf'_iff _ _).mpr fun i _ ↦ hq i
  · rintro ⟨hqK, hdist⟩ i
    rw [infDist_frontier_polyhedralCone_eq hm hn hqK] at hdist
    exact hdist.trans (Finset.inf'_le _ (Finset.mem_univ i))

/-- Characterization of the boundary `frontier (polyhedralConeEquidistant n t)` for unit
normals `n`. -/
theorem frontier_polyhedralConeEquidistant_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {n : Fin m → E} (hn : ∀ i : Fin m, ‖n i‖ = 1) (t : ℝ) :
    frontier (polyhedralConeEquidistant n t) =
      {q ∈ polyhedralConeEquidistant n t | ∃ i : Fin m, inner ℝ (n i) q = t} := by
  have hint : interior (polyhedralConeEquidistant n t) =
      {q | ∀ i : Fin m, t < inner ℝ (n i) q} := by
    ext q
    constructor
    · intro hq_int i
      obtain ⟨r, hr_pos, hr_ball⟩ := (Metric.mem_nhds_iff).mp (isOpen_interior.mem_nhds hq_int)
      have hq_ge : t ≤ inner ℝ (n i) q := interior_subset hq_int i
      by_contra hnot_gt
      have hq_eq : inner ℝ (n i) q = t := le_antisymm (not_lt.mp hnot_gt) hq_ge
      have hball_mem : q - (r / 2) • n i ∈ Metric.ball q r := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (half_pos hr_pos).le, hn i, mul_one]
        exact half_lt_self hr_pos
      have hmem := interior_subset (hr_ball hball_mem) i
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn i, one_pow, mul_one,
        hq_eq] at hmem
      linarith [half_pos hr_pos]
    · intro hq_gt
      have hsub : {x | ∀ i : Fin m, t < inner ℝ (n i) x} ⊆ polyhedralConeEquidistant n t :=
        fun x hx i ↦ (hx i).le
      have hopen : IsOpen {x | ∀ i : Fin m, t < inner ℝ (n i) x} := by
        have heq : {x | ∀ i : Fin m, t < inner ℝ (n i) x} =
            ⋂ i : Fin m, {x | t < inner ℝ (n i) x} := by
          ext x
          simp
        rw [heq]
        refine isOpen_iInter_of_finite fun i ↦ ?_
        have hcont : Continuous (fun x : E ↦ inner ℝ (n i) x) :=
          continuous_const.inner continuous_id
        exact isOpen_Ioi.preimage hcont
      exact hopen.subset_interior_iff.mpr hsub hq_gt
  ext q
  rw [frontier, (isClosed_polyhedralConeEquidistant n t).closure_eq, hint]
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_forall, not_lt]
  refine ⟨fun ⟨hq, i, hi⟩ ↦ ⟨hq, i, le_antisymm hi (hq i)⟩,
    fun ⟨hq, i, hi⟩ ↦ ⟨hq, i, le_of_eq hi⟩⟩

/-- For `t ≥ 0` and `0 < m` with unit normals `n`, the boundary of `polyhedralConeEquidistant n t`
coincides with the distance level set `{q ∈ polyhedralCone n | Metric.infDist q (frontier K) = t}`
(line 692 of `DiameterL.tex`). -/
theorem frontier_polyhedralConeEquidistant_eq_level {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (hm : 0 < m) {n : Fin m → E}
    (hn : ∀ i : Fin m, ‖n i‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    frontier (polyhedralConeEquidistant n t) =
      {q ∈ polyhedralCone n | Metric.infDist q (frontier (polyhedralCone n)) = t} := by
  ext q
  rw [frontier_polyhedralConeEquidistant_eq hn t]
  simp only [Set.mem_ofPred_eq, mem_polyhedralConeEquidistant_iff]
  let hne_idx : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  constructor
  · rintro ⟨hq, i₀, hi₀⟩
    have hqK : q ∈ polyhedralCone n := fun i ↦ ht.trans (hq i)
    refine ⟨hqK, ?_⟩
    rw [infDist_frontier_polyhedralCone_eq hm hn hqK]
    exact le_antisymm (hi₀ ▸ Finset.inf'_le _ (Finset.mem_univ i₀))
      ((Finset.le_inf'_iff hne_idx _).mpr fun i _ ↦ hq i)
  · rintro ⟨hqK, hdist⟩
    rw [infDist_frontier_polyhedralCone_eq hm hn hqK] at hdist
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne_idx (fun i ↦ inner ℝ (n i) q)
    refine ⟨fun i ↦ ?_, i₀, hi₀.symm.trans hdist⟩
    rw [← hdist]
    exact Finset.inf'_le _ (Finset.mem_univ i)

/-- When `0 < m`, `n` consists of unit normals, and `interior (polyhedralCone n)` is nonempty,
the unit equidistant polyhedron `polyhedralConeEquidistant n 1` is nonempty. -/
theorem polyhedralConeEquidistant_one_nonempty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (hm : 0 < m) {n : Fin m → E}
    (hn : ∀ i : Fin m, ‖n i‖ = 1) (hne_int : (interior (polyhedralCone n)).Nonempty) :
    (polyhedralConeEquidistant n 1).Nonempty := by
  obtain ⟨q₀, hq₀_int⟩ := hne_int
  have hq₀_set : q₀ ∈ {q | ∀ i : Fin m, 0 < inner ℝ (n i) q} :=
    interior_polyhedralCone_eq hn ▸ hq₀_int
  have hq₀_pos : ∀ i : Fin m, 0 < inner ℝ (n i) q₀ := hq₀_set
  let hne_idx : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  set δ : ℝ := Finset.univ.inf' hne_idx (fun i ↦ inner ℝ (n i) q₀)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne_idx).mpr fun i _ ↦ hq₀_pos i
  refine ⟨δ⁻¹ • q₀, fun i ↦ ?_⟩
  rw [inner_smul_right]
  have hle : δ ≤ inner ℝ (n i) q₀ := Finset.inf'_le _ (Finset.mem_univ i)
  calc
    (1 : ℝ) = δ⁻¹ * δ := (inv_mul_cancel₀ hδ_pos.ne').symm
    _ ≤ δ⁻¹ * inner ℝ (n i) q₀ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδ_pos.le)

/-- The origin `0` does not belong to `polyhedralConeEquidistant n 1` when `0 < m`. -/
theorem zero_notMem_polyhedralConeEquidistant_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (hm : 0 < m) (n : Fin m → E) :
    (0 : E) ∉ polyhedralConeEquidistant n 1 := by
  intro h0
  have hle := h0 ⟨0, hm⟩
  simp at hle
  linarith

/-- In a finite-dimensional real inner-product space, there exists a closest point
`q_* ∈ polyhedralConeEquidistant n 1` to the origin `0`, and its norm
`Metric.infDist 0 (polyhedralConeEquidistant n 1)` is strictly positive. -/
theorem exists_closest_polyhedralConeEquidistant_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} (hm : 0 < m) {n : Fin m → E}
    (hn : ∀ i : Fin m, ‖n i‖ = 1) (hne_int : (interior (polyhedralCone n)).Nonempty) :
    ∃ q_star ∈ polyhedralConeEquidistant n 1,
      ‖q_star‖ = Metric.infDist 0 (polyhedralConeEquidistant n 1) ∧
      0 < Metric.infDist 0 (polyhedralConeEquidistant n 1) := by
  have hne : (polyhedralConeEquidistant n 1).Nonempty :=
    polyhedralConeEquidistant_one_nonempty hm hn hne_int
  have hcomp : IsComplete (polyhedralConeEquidistant n 1) :=
    (isClosed_polyhedralConeEquidistant n 1).isComplete
  have hconv : Convex ℝ (polyhedralConeEquidistant n 1) :=
    convex_polyhedralConeEquidistant n 1
  obtain ⟨q_star, hq_mem, hq_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hcomp hconv (0 : E)
  have hnorm_eq : ‖q_star‖ = Metric.infDist 0 (polyhedralConeEquidistant n 1) := by
    rw [Metric.infDist_eq_iInf]
    simpa [dist_eq_norm] using hq_min
  have hq_ne : q_star ≠ 0 := by
    intro h0
    subst h0
    exact zero_notMem_polyhedralConeEquidistant_one hm n hq_mem
  have hdist_pos : 0 < Metric.infDist 0 (polyhedralConeEquidistant n 1) := by
    rw [← hnorm_eq]
    exact norm_pos_iff.mpr hq_ne
  exact ⟨q_star, hq_mem, hnorm_eq, hdist_pos⟩

/-- Theorem 5.2 (`\label{prop: polyhedral escape}`, lines 635–735 of `DiameterL.tex`): for a closed
polyhedral cone `K = polyhedralCone n` with nonempty interior in a finite-dimensional real
inner-product space, the unit vector `v_* = q_* / ‖q_*‖` (where `q_* ∈ K_1` minimizes distance to
`0`) yields translational unit-speed ray escapers `p + s • v_*` (`s ≥ 0`) throughout `K` with
inward escape rate `c_* = (Metric.infDist 0 (polyhedralConeEquidistant n 1))⁻¹ > 0`. -/
theorem exists_polyhedralCone_escape {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} (hm : 0 < m) {n : Fin m → E}
    (hn : ∀ i : Fin m, ‖n i‖ = 1) (hne_int : (interior (polyhedralCone n)).Nonempty) :
    let c_star : ℝ := (Metric.infDist 0 (polyhedralConeEquidistant n 1))⁻¹
    0 < c_star ∧
      ∃ v_star : E,
        ‖v_star‖ = 1 ∧
        (∀ i : Fin m, c_star ≤ inner ℝ (n i) v_star) ∧
        (∀ p ∈ polyhedralCone n, ∀ s : ℝ, 0 ≤ s →
          p + s • v_star ∈ polyhedralCone n ∧
          Metric.infDist p (frontier (polyhedralCone n)) + c_star * s ≤
            Metric.infDist (p + s • v_star) (frontier (polyhedralCone n))) ∧
        HasConeEscapeRateAtLeast (polyhedralCone n) c_star := by
  dsimp only
  obtain ⟨q_star, hq_mem, hq_norm, hd_pos⟩ :=
    exists_closest_polyhedralConeEquidistant_one hm hn hne_int
  set d : ℝ := Metric.infDist 0 (polyhedralConeEquidistant n 1)
  have hc_pos : 0 < d⁻¹ := inv_pos.mpr hd_pos
  have hq_norm_pos : 0 < ‖q_star‖ := hq_norm.symm ▸ hd_pos
  let v_star : E := ‖q_star‖⁻¹ • q_star
  have hv_norm : ‖v_star‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hq_norm_pos.le),
      inv_mul_cancel₀ hq_norm_pos.ne']
  have hv_inner : ∀ i : Fin m, d⁻¹ ≤ inner ℝ (n i) v_star := by
    intro i
    rw [inner_smul_right, hq_norm]
    calc
      d⁻¹ = d⁻¹ * 1 := (mul_one _).symm
      _ ≤ d⁻¹ * inner ℝ (n i) q_star := mul_le_mul_of_nonneg_left (hq_mem i) hc_pos.le
  have hv_trans : ∀ p ∈ polyhedralCone n, ∀ s : ℝ, 0 ≤ s →
      p + s • v_star ∈ polyhedralCone n ∧
      Metric.infDist p (frontier (polyhedralCone n)) + d⁻¹ * s ≤
        Metric.infDist (p + s • v_star) (frontier (polyhedralCone n)) := by
    intro p hp s hs
    have hps_mem : p + s • v_star ∈ polyhedralCone n := by
      intro i
      rw [inner_add_right, inner_smul_right]
      exact add_nonneg (hp i) (mul_nonneg hs (hc_pos.le.trans (hv_inner i)))
    refine ⟨hps_mem, ?_⟩
    rw [infDist_frontier_polyhedralCone_eq hm hn hp,
      infDist_frontier_polyhedralCone_eq hm hn hps_mem]
    refine (Finset.le_inf'_iff _ _).mpr fun i _ ↦ ?_
    rw [inner_add_right, inner_smul_right]
    have hpi : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun j ↦ inner ℝ (n j) p) ≤ inner ℝ (n i) p :=
      Finset.inf'_le _ (Finset.mem_univ i)
    have hsi : d⁻¹ * s ≤ s * inner ℝ (n i) v_star := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hv_inner i) hs
    linarith
  have hcone : HasConeEscapeRateAtLeast (polyhedralCone n) d⁻¹ := by
    refine ⟨hc_pos, fun t _ p hp ↦ ?_⟩
    refine ⟨v_star, fun s hs ↦ (hv_trans p hp.1 s hs).1, hv_norm, ?_⟩
    intro s hs
    exact (hv_trans p hp.1 s hs).2
  exact ⟨hc_pos, v_star, hv_norm, hv_inner, hv_trans, hcone⟩

/-- Sharpness of Theorem 5.2 (lines 736–740 of `DiameterL.tex`): any curve `γ` starting at `0` with
`dist (γ T) (γ 0) ≤ T` (`T > 0`) that remains in `polyhedralCone n` and satisfies
`c * T ≤ Metric.infDist (γ T) (frontier (polyhedralCone n))` (`c > 0`) has
`c ≤ (Metric.infDist 0 (polyhedralConeEquidistant n 1))⁻¹`. -/
theorem polyhedralCone_escape_rate_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (hm : 0 < m) {n : Fin m → E}
    (hn : ∀ i : Fin m, ‖n i‖ = 1) (γ : ℝ → E) (hγ0 : γ 0 = 0)
    {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (hlip : dist (γ T) (γ 0) ≤ T)
    (hmem : γ T ∈ polyhedralCone n)
    (hrate : c * T ≤ Metric.infDist (γ T) (frontier (polyhedralCone n))) :
    c ≤ (Metric.infDist 0 (polyhedralConeEquidistant n 1))⁻¹ := by
  rw [hγ0] at hlip
  let α : ℝ := c * T
  have hα_pos : 0 < α := mul_pos hc hT
  have hw_mem : α⁻¹ • γ T ∈ polyhedralConeEquidistant n 1 := by
    intro i
    rw [inner_smul_right]
    have hinf_le : Metric.infDist (γ T) (frontier (polyhedralCone n)) ≤ inner ℝ (n i) (γ T) := by
      rw [infDist_frontier_polyhedralCone_eq hm hn hmem]
      exact Finset.inf'_le _ (Finset.mem_univ i)
    calc
      (1 : ℝ) = α⁻¹ * α := (inv_mul_cancel₀ hα_pos.ne').symm
      _ ≤ α⁻¹ * inner ℝ (n i) (γ T) :=
        mul_le_mul_of_nonneg_left (hrate.trans hinf_le) (inv_nonneg.mpr hα_pos.le)
  have hd_le : Metric.infDist 0 (polyhedralConeEquidistant n 1) ≤ c⁻¹ := by
    calc
      Metric.infDist 0 (polyhedralConeEquidistant n 1) ≤ dist 0 (α⁻¹ • γ T) :=
        Metric.infDist_le_dist_of_mem hw_mem
      _ = ‖α⁻¹ • γ T‖ := by rw [dist_zero_left]
      _ = α⁻¹ * dist (γ T) 0 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hα_pos.le), dist_zero_right]
      _ ≤ α⁻¹ * T := mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hα_pos.le)
      _ = c⁻¹ := by
        dsimp [α]
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ hT.ne', mul_one]
  have hd_pos : 0 < Metric.infDist 0 (polyhedralConeEquidistant n 1) := by
    by_contra hnot_pos
    have hd_zero : Metric.infDist 0 (polyhedralConeEquidistant n 1) = 0 :=
      le_antisymm (not_lt.mp hnot_pos) Metric.infDist_nonneg
    have hcl : (0 : E) ∈ closure (polyhedralConeEquidistant n 1) :=
      (Metric.mem_closure_iff_infDist_zero ⟨α⁻¹ • γ T, hw_mem⟩).mpr hd_zero
    rw [(isClosed_polyhedralConeEquidistant n 1).closure_eq] at hcl
    exact zero_notMem_polyhedralConeEquidistant_one hm n hcl
  calc
    c = (c⁻¹)⁻¹ := (inv_inv c).symm
    _ ≤ (Metric.infDist 0 (polyhedralConeEquidistant n 1))⁻¹ :=
      inv_anti₀ hd_pos hd_le

/-- No inward cone escape rate `c` for `polyhedralCone n` can exceed
`(Metric.infDist 0 (polyhedralConeEquidistant n 1))⁻¹`. -/
theorem polyhedralCone_coneEscapeRate_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (hm : 0 < m) {n : Fin m → E}
    (hn : ∀ i : Fin m, ‖n i‖ = 1) {c : ℝ}
    (hcone : HasConeEscapeRateAtLeast (polyhedralCone n) c) :
    c ≤ (Metric.infDist 0 (polyhedralConeEquidistant n 1))⁻¹ := by
  have h0_mem : (0 : E) ∈ polyhedralCone n ∩ distNeighborhood (frontier (polyhedralCone n)) 1 := by
    refine ⟨zero_mem_polyhedralCone n, ?_⟩
    rw [mem_distNeighborhood_iff, Metric.infDist_zero_of_mem]
    · exact zero_le_one
    · rw [frontier_polyhedralCone_eq hn]
      exact ⟨zero_mem_polyhedralCone n, ⟨0, hm⟩, by simp⟩
  obtain ⟨v, hvK, hesc⟩ := hcone.2 1 zero_lt_one 0 h0_mem
  refine polyhedralCone_escape_rate_le hm hn (fun s ↦ s • v) (zero_smul ℝ v) zero_lt_one hcone.1
    ?_ ?_ ?_
  · rw [zero_smul, one_smul, dist_zero_right, hesc.1]
  · simpa using hvK 1 zero_le_one
  · have hbound := hesc.2 1 zero_le_one
    have hp0 : 0 ≤ Metric.infDist (0 : E) (frontier (polyhedralCone n)) := Metric.infDist_nonneg
    simpa [mul_one] using le_add_of_nonneg_of_le hp0 hbound

/-- The exact inward cone escape rate of `polyhedralCone n` is attained at
`c_* = (Metric.infDist 0 (polyhedralConeEquidistant n 1))⁻¹`. -/
theorem isGreatest_coneEscapeRate_polyhedralCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} (hm : 0 < m) {n : Fin m → E}
    (hn : ∀ i : Fin m, ‖n i‖ = 1) (hne_int : (interior (polyhedralCone n)).Nonempty) :
    IsGreatest {c : ℝ | HasConeEscapeRateAtLeast (polyhedralCone n) c}
      (Metric.infDist 0 (polyhedralConeEquidistant n 1))⁻¹ := by
  refine ⟨?_, fun _ hc ↦ polyhedralCone_coneEscapeRate_le hm hn hc⟩
  obtain ⟨_, _, _, _, _, hcone⟩ := exists_polyhedralCone_escape hm hn hne_int
  exact hcone

end PolyhedralCone

end Papers.arxiv_2406_05563
