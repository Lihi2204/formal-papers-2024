module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Johnny, Shahrokh Valaee, "Reflection
   Map Construction: Enhancing and Speeding Up Indoor Localization", arXiv:2406.00563 (v1),
   https://arxiv.org/abs/2406.00563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2406_00563.SystemModel

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.BoundedVariation.Isoperimetric
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# User Placement Strategy for Reflection Map Construction

This module formalizes Section III (`\label{reconstructionstage}`, `main.tex:495-570`) of Johnny
and Valaee (`arXiv:2406.00563v1`):

- **Definition 1** (`RegionOfLocalization`): a localization region (RoL) $\mathcal{R} \subseteq
  \mathbb{R}^2$ (`Set Point2D`).
- **Definition 2** (`IsFirstOrderReflectionLink`, `effectiveReflectorSet`): first-order reflection
  paths in an environment with obstacle set $\mathcal{O}$ and fixed reflector set $\mathcal{M}_s$,
  and the set $\mathcal{M}_s^{(\mathcal{R})}$ of effective reflector points for an RoL
  $\mathcal{R}$.
- **Definition 3** (`IsLineOfSightLink`, `IsBlindSpot`, `blindSpotSet`): blind spots inside an RoL
  having neither zero-order (LoS) nor first-order reflection paths to the receiver.
- **Definition 4** (`IsTestPoint`): test points within or on the boundary of an RoL.
- **Lemma 2** (`\label{lemma2}`, `segment_inter_frontier_nonempty`,
  `effectiveReflectorSet_subset_frontier`, `effectiveReflectorSet_eq_frontier`,
  `boundary_testPoint_recovers_effectiveReflector`,
  `boundary_testPoint_recovers_effectiveReflector_of_convex`): any segment from a point
  $\mathbf{p}_u \in \mathcal{R}$ inside an RoL to an external reflector $\mathbf{p}_s \notin
  \mathcal{R}$ intersects the topological boundary $\partial \mathcal{R} = \mathrm{frontier}\;
  \mathcal{R}$, and traversing the boundary $\partial \mathcal{R}$ recovers every effective
  reflector $\mathbf{p}_s \in \mathcal{M}_s^{(\mathcal{R})}$ via `reflectorMap` whenever the
  post-reflector ray $\{t \mathbf{p}_s \mid t \ge 1\}$ avoids $\partial \mathcal{R}$ (which holds
  automatically whenever $\mathcal{R}$ is convex with $0 \in \mathrm{closure}\;\mathcal{R}$).
- **Lemma 3** (`\label{subregionsreflectors}`, `effectiveReflectorSet_mono`,
  `effectiveReflectorSet_subset_frontier_of_subset`): for any two localization regions
  $\mathcal{R}_1 \subseteq \mathcal{R}_2$, their effective reflector sets satisfy
  $\mathcal{M}_s^{(\mathcal{R}_1)} \subseteq \mathcal{M}_s^{(\mathcal{R}_2)}$.
- **Lemma 4** (`innerErosionRegion`, `innerBoundaryContour`,
  `effectiveReflectorSet_interior_eq_iUnion_innerBoundaryContour`,
  `effectiveReflectorSet_interior_eq_iUnion_innerBoundaryContour_Ioo`): moving a transmitter along
  the inner $\zeta$-boundary contours $\mathcal{C}_\zeta$ for $\zeta \in (0, \zeta_0)$ identifies
  all effective reflector points across the interior of the environment.
- **Lemma 5** (`radioMapTestPoints`, `boundaryGridTestPoints`, `regionShapeGamma`,
  `two_mul_delta_max_le_perimeter_of_span`, `two_mul_pred_mul_delta_max_le_perimeter`,
  `two_sqrt_pi_le_regionShapeGamma_of_convex`, `boundaryGridTestPoints_le_perimeter_div_delta`,
  `boundaryGridTestPoints_le_two_mul_gamma_mul_sqrt`, `regionShapeGamma_circle`,
  `regionShapeGamma_square`): for any bounded convex RoL $\mathcal{R} \subseteq \mathbb{R}^2$ with
  nonempty interior, horizontal/vertical span projections lower-bound the boundary perimeter by
  $2\delta \max(m, k) \le l_{\mathcal{R}}$ and TauCeti's 2D Euclidean isoperimetric inequality
  establishes $2\sqrt{\pi} \le \gamma = \frac{l_{\mathcal{R}}}{\sqrt{S_A}}$, yielding $n' =
  2(m + k) \le \frac{2 l_{\mathcal{R}}}{\delta} = 2\gamma\sqrt{n}$ (and similarly $2((m - 1) +
  (k - 1)) \le 2\gamma\sqrt{n}$ for any $m$ vertical and $k$ horizontal $\delta$-spaced grid lines
  intersecting $\mathrm{closure}\;\mathcal{R}$).

## Main declarations

- `Papers.arxiv_2406_00563.RegionOfLocalization`: localization region $\mathcal{R} \subseteq
  \mathbb{R}^2$ (Definition 1).
- `Papers.arxiv_2406_00563.IsFirstOrderReflectionLink`,
  `Papers.arxiv_2406_00563.effectiveReflectorSet`: effective reflector points and the set
  $\mathcal{M}_s^{(\mathcal{R})}$ (Definition 2).
- `Papers.arxiv_2406_00563.IsBlindSpot`, `Papers.arxiv_2406_00563.blindSpotSet`: blind spots in
  an RoL (Definition 3).
- `Papers.arxiv_2406_00563.IsTestPoint`: test points on or within an RoL (Definition 4).
- `Papers.arxiv_2406_00563.segment_inter_frontier_nonempty`,
  `Papers.arxiv_2406_00563.effectiveReflectorSet_eq_frontier`,
  `Papers.arxiv_2406_00563.boundary_testPoint_recovers_effectiveReflector`,
  `Papers.arxiv_2406_00563.boundary_testPoint_recovers_effectiveReflector_of_convex`: boundary
  sufficiency for identifying all effective reflectors (Lemma 2).
- `Papers.arxiv_2406_00563.effectiveReflectorSet_mono`: subregion monotonicity
  $\mathcal{R}_1 \subseteq \mathcal{R}_2 \implies \mathcal{M}_s^{(\mathcal{R}_1)} \subseteq
  \mathcal{M}_s^{(\mathcal{R}_2)}$ (Lemma 3).
- `Papers.arxiv_2406_00563.effectiveReflectorSet_interior_eq_iUnion_innerBoundaryContour_Ioo`:
  asymptotic $\zeta \to 0^+$ boundary-contour identification of all effective reflectors (Lemma 4).
- `Papers.arxiv_2406_00563.two_mul_delta_max_le_perimeter_of_span`,
  `Papers.arxiv_2406_00563.two_sqrt_pi_le_regionShapeGamma_of_convex`,
  `Papers.arxiv_2406_00563.boundaryGridTestPoints_le_two_mul_gamma_mul_sqrt`: non-smuggled convex
  perimeter and isoperimetric proof of $n' \le 2\gamma\sqrt{n}$ (Lemma 5).

## Source correspondence

- `\label{reconstructionstage}` (`main.tex:495-523`, Definitions 1–4):
  `RegionOfLocalization`, `IsFirstOrderReflectionLink`, `effectiveReflectorSet`,
  `IsLineOfSightLink`, `IsBlindSpot`, `blindSpotSet`, `IsTestPoint`.
- `\label{lemma2}` (`main.tex:524-532`, Lemma 2):
  `segment_inter_frontier_nonempty`, `effectiveReflectorSet_subset_frontier`,
  `effectiveReflectorSet_eq_frontier`, `boundary_testPoint_recovers_effectiveReflector`,
  `boundary_testPoint_recovers_effectiveReflector_of_convex`.
- `\label{subregionsreflectors}` (`main.tex:533-539`, Lemma 3):
  `effectiveReflectorSet_mono`, `effectiveReflectorSet_subset_frontier_of_subset`.
- Lemma 4 (`main.tex:542-547`):
  `innerErosionRegion`, `innerBoundaryContour`, `innerErosionRegion_anti`,
  `exists_pos_mem_innerErosionRegion_of_mem_interior`,
  `effectiveReflectorSet_interior_eq_iUnion_innerBoundaryContour`,
  `effectiveReflectorSet_interior_eq_iUnion_innerBoundaryContour_Ioo`,
  `eventually_mem_effectiveReflectorSet_innerBoundaryContour`,
  `exists_threshold_subset_effectiveReflectorSet_innerBoundaryContour`.
- Lemma 5 (`main.tex:556-569`):
  `radioMapTestPoints`, `boundaryGridTestPoints`, `regionShapeGamma`,
  `two_mul_delta_max_le_perimeter_of_span`, `two_mul_pred_mul_delta_max_le_perimeter`,
  `two_sqrt_pi_le_regionShapeGamma_of_convex`, `boundaryGridTestPoints_le_perimeter_div_delta`,
  `boundaryGridTestPoints_le_two_mul_gamma_mul_sqrt`, `gridLines_boundaryGridTestPoints_le`,
  `regionShapeGamma_circle`, `regionShapeGamma_square`, `placementStrategy_nonvacuous`.

## Formalization notes

None (the prose typo $m + k < 2 \max(m, k)$ at `main.tex:566` should read
$m + k \le 2 \max(m, k)$ when $m = k$, and Figure `matrix-c.pdf`'s caption writes $\max(m, n)$ for
$\max(m, k)$ while the figure itself labels the bounding grid dimensions $k\delta \times m\delta$).
-/

public section

open MeasureTheory Module

namespace Papers.arxiv_2406_00563

/-! ### Definitions 1–4: Regions of localization, effective reflectors, blind spots, test points -/

/-- A Region of Localization (RoL) $\mathcal{R} \subseteq \mathbb{R}^2$ is a subset of the
two-dimensional Euclidean localization plane (Definition 1). -/
abbrev RegionOfLocalization : Type := Set Point2D

/-- A zero-order (Line-of-Sight) propagation link between a transmitter at $\mathbf{p}_u$ and the
receiver at $\mathbf{p}_b$ in an environment with obstructing set $\mathcal{O} \subseteq
\mathbb{R}^2$ holds when the propagation segment between $\mathbf{p}_u$ and $\mathbf{p}_b$ is
disjoint from $\mathcal{O}$. -/
def IsLineOfSightLink (O : Set Point2D) (p_b p_u : Point2D) : Prop :=
  Disjoint (segment ℝ p_u p_b) O

theorem isLineOfSightLink_def (O : Set Point2D) (p_b p_u : Point2D) :
    IsLineOfSightLink O p_b p_u ↔ Disjoint (segment ℝ p_u p_b) O := by
  unfold IsLineOfSightLink; rfl

/-- A first-order reflection link from a transmitter at $\mathbf{p}_u$ to the receiver at
$\mathbf{p}_b$ via a reflector point $\mathbf{p}_s$ in an environment with obstructing set
$\mathcal{O} \subseteq \mathbb{R}^2$ holds when both ray segments $[\mathbf{p}_u, \mathbf{p}_s]$
and $[\mathbf{p}_s, \mathbf{p}_b]$ are unobstructed by $\mathcal{O}$ (Definition 2). -/
def IsFirstOrderReflectionLink (O : Set Point2D) (p_b p_u p_s : Point2D) : Prop :=
  Disjoint (segment ℝ p_u p_s) O ∧ Disjoint (segment ℝ p_s p_b) O

theorem isFirstOrderReflectionLink_def (O : Set Point2D) (p_b p_u p_s : Point2D) :
    IsFirstOrderReflectionLink O p_b p_u p_s ↔
      Disjoint (segment ℝ p_u p_s) O ∧ Disjoint (segment ℝ p_s p_b) O := by
  unfold IsFirstOrderReflectionLink; rfl

/-- The set $\mathcal{M}_s^{(\mathcal{R})}$ of effective reflector points for a localization region
$\mathcal{R}$, consisting of all environmental reflectors $\mathbf{p}_s \in \mathcal{M}_s$ that
reflect a signal from at least one transmitter position $\mathbf{p}_u \in \mathcal{R}$ to the
receiver $\mathbf{p}_b$ along an unobstructed first-order path (Definition 2). -/
def effectiveReflectorSet (O M_s : Set Point2D) (p_b : Point2D)
    (R : RegionOfLocalization) : Set Point2D :=
  {p_s ∈ M_s | ∃ p_u ∈ R, IsFirstOrderReflectionLink O p_b p_u p_s}

theorem effectiveReflectorSet_def (O M_s : Set Point2D) (p_b : Point2D)
    (R : RegionOfLocalization) :
    effectiveReflectorSet O M_s p_b R =
      {p_s ∈ M_s | ∃ p_u ∈ R, IsFirstOrderReflectionLink O p_b p_u p_s} := by
  unfold effectiveReflectorSet; rfl

@[simp]
theorem mem_effectiveReflectorSet_iff (O M_s : Set Point2D) (p_b : Point2D)
    (R : RegionOfLocalization) (p_s : Point2D) :
    p_s ∈ effectiveReflectorSet O M_s p_b R ↔
      p_s ∈ M_s ∧ ∃ p_u ∈ R, IsFirstOrderReflectionLink O p_b p_u p_s := by
  unfold effectiveReflectorSet; rfl

/-- Every effective reflector of a localization region $\mathcal{R}$ belongs to the ambient
environmental reflector set $\mathcal{M}_s$. -/
theorem effectiveReflectorSet_subset (O M_s : Set Point2D) (p_b : Point2D)
    (R : RegionOfLocalization) :
    effectiveReflectorSet O M_s p_b R ⊆ M_s :=
  fun _ hp ↦ hp.1

/-- A point $\mathbf{p}_u$ inside an RoL $\mathcal{R}$ is a blind spot if it belongs to
$\mathcal{R}$ and has neither a zero-order (LoS) link nor a first-order reflection link via any
$\mathbf{p}_s \in \mathcal{M}_s$ to the receiver $\mathbf{p}_b$ (Definition 3). -/
def IsBlindSpot (O M_s : Set Point2D) (p_b : Point2D) (R : RegionOfLocalization)
    (p_u : Point2D) : Prop :=
  p_u ∈ R ∧ ¬IsLineOfSightLink O p_b p_u ∧
    ∀ p_s ∈ M_s, ¬IsFirstOrderReflectionLink O p_b p_u p_s

theorem isBlindSpot_def (O M_s : Set Point2D) (p_b : Point2D) (R : RegionOfLocalization)
    (p_u : Point2D) :
    IsBlindSpot O M_s p_b R p_u ↔
      p_u ∈ R ∧ ¬IsLineOfSightLink O p_b p_u ∧
        ∀ p_s ∈ M_s, ¬IsFirstOrderReflectionLink O p_b p_u p_s := by
  unfold IsBlindSpot; rfl

/-- The set of all blind spots within a localization region $\mathcal{R}$ (Definition 3). -/
def blindSpotSet (O M_s : Set Point2D) (p_b : Point2D)
    (R : RegionOfLocalization) : Set Point2D :=
  {p_u : Point2D | IsBlindSpot O M_s p_b R p_u}

@[simp]
theorem mem_blindSpotSet_iff (O M_s : Set Point2D) (p_b : Point2D)
    (R : RegionOfLocalization) (p_u : Point2D) :
    p_u ∈ blindSpotSet O M_s p_b R ↔ IsBlindSpot O M_s p_b R p_u := by
  unfold blindSpotSet; rfl

/-- Any transmitter position $\mathbf{p}_u \in \mathcal{R}$ that is not in a blind spot and has no
zero-order LoS link activates at least one effective reflector in
$\mathcal{M}_s^{(\mathcal{R})}$. -/
theorem exists_effectiveReflector_of_not_blindSpot {O M_s : Set Point2D} {p_b : Point2D}
    {R : RegionOfLocalization} {p_u : Point2D} (hp_u : p_u ∈ R)
    (hnot_blind : p_u ∉ blindSpotSet O M_s p_b R) (hnot_los : ¬IsLineOfSightLink O p_b p_u) :
    ∃ p_s ∈ effectiveReflectorSet O M_s p_b R, IsFirstOrderReflectionLink O p_b p_u p_s := by
  rw [mem_blindSpotSet_iff, IsBlindSpot] at hnot_blind
  push Not at hnot_blind
  obtain ⟨p_s, hp_s, hlink⟩ := hnot_blind hp_u hnot_los
  exact ⟨p_s, ⟨hp_s, p_u, hp_u, hlink⟩, hlink⟩

/-- A test point for a localization region $\mathcal{R}$ is a point located within $\mathcal{R}$ or
on its boundary $\partial \mathcal{R} = \mathrm{frontier}\;\mathcal{R}$ (Definition 4). -/
def IsTestPoint (R : RegionOfLocalization) (p_t : Point2D) : Prop :=
  p_t ∈ R ∪ frontier R

theorem isTestPoint_def (R : RegionOfLocalization) (p_t : Point2D) :
    IsTestPoint R p_t ↔ p_t ∈ R ∪ frontier R := by
  unfold IsTestPoint; rfl

/-- Every point on the topological boundary `frontier R` of an RoL $\mathcal{R}$ is a valid test
point for $\mathcal{R}$. -/
theorem isTestPoint_of_mem_frontier {R : RegionOfLocalization} {p_t : Point2D}
    (hp_t : p_t ∈ frontier R) : IsTestPoint R p_t :=
  Or.inr hp_t

/-! ### Lemma 2: Boundary ray interception and boundary test-point sufficiency -/

/-- Any line segment `segment ℝ p_u p_s` connecting a point $\mathbf{p}_u \in \mathcal{R}$ inside a
region $\mathcal{R} \subseteq \mathbb{R}^2$ to an external point $\mathbf{p}_s \notin \mathcal{R}$
intersects the topological boundary `frontier R` at least at one point. -/
theorem segment_inter_frontier_nonempty {R : RegionOfLocalization} {p_u p_s : Point2D}
    (hpu : p_u ∈ R) (hps : p_s ∉ R) :
    (segment ℝ p_u p_s ∩ frontier R).Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have h_sub : segment ℝ p_u p_s ⊆ interior R ∪ (closure R)ᶜ := by
    intro z hz
    have hz_not_front : z ∉ frontier R := by
      intro hzf
      have hmem : z ∈ segment ℝ p_u p_s ∩ frontier R := ⟨hz, hzf⟩
      rw [h_empty] at hmem
      exact hmem
    rw [frontier, Set.mem_sdiff, not_and_or, not_not] at hz_not_front
    rcases hz_not_front with hz_not_cl | hz_int
    · exact Or.inr hz_not_cl
    · exact Or.inl hz_int
  have hpu_seg : p_u ∈ segment ℝ p_u p_s := left_mem_segment ℝ p_u p_s
  have hpu_int : p_u ∈ interior R := by
    rcases h_sub hpu_seg with h_int | h_not_cl
    · exact h_int
    · exact False.elim (h_not_cl (subset_closure hpu))
  have hps_seg : p_s ∈ segment ℝ p_u p_s := right_mem_segment ℝ p_u p_s
  have hps_compl : p_s ∈ (closure R)ᶜ := by
    rcases h_sub hps_seg with h_int | h_not_cl
    · exact False.elim (hps (interior_subset h_int))
    · exact h_not_cl
  have h_conn : IsPreconnected (segment ℝ p_u p_s) := (convex_segment p_u p_s).isPreconnected
  obtain ⟨z, _, hz_int, hz_compl⟩ :=
    h_conn (interior R) (closure R)ᶜ isOpen_interior isClosed_closure.isOpen_compl h_sub
      ⟨p_u, hpu_seg, hpu_int⟩ ⟨p_s, hps_seg, hps_compl⟩
  exact hz_compl (interior_subset_closure hz_int)

/-- If $\mathbf{p}_f$ lies on the closed segment `segment ℝ p_u p_s`, then the subsegment
`segment ℝ p_f p_s` is contained in `segment ℝ p_u p_s`. -/
private theorem segment_subset_segment_of_mem_segment {p_u p_s p_f : Point2D}
    (hpf : p_f ∈ segment ℝ p_u p_s) :
    segment ℝ p_f p_s ⊆ segment ℝ p_u p_s :=
  (convex_segment p_u p_s).segment_subset hpf (right_mem_segment ℝ p_u p_s)

/-- In an empty (unobstructed) RoL $\mathcal{R}$ whose reflectors $\mathcal{M}_s$ lie outside
$\mathcal{R}$, every effective reflector of $\mathcal{R}$ is intercepted and activated by a test
point on the topological boundary `frontier R` ($\partial \mathcal{R}$, Lemma 2). -/
theorem effectiveReflectorSet_subset_frontier {O M_s : Set Point2D} {p_b : Point2D}
    {R : RegionOfLocalization} (hM_disj : Disjoint M_s R) :
    effectiveReflectorSet O M_s p_b R ⊆ effectiveReflectorSet O M_s p_b (frontier R) := by
  rintro p_s ⟨hp_s, p_u, hp_u, hlink_u, hlink_b⟩
  have hps_not_R : p_s ∉ R := Set.disjoint_left.mp hM_disj hp_s
  obtain ⟨p_f, hp_f_seg, hp_f_front⟩ := segment_inter_frontier_nonempty hp_u hps_not_R
  refine ⟨hp_s, p_f, hp_f_front, ?_, hlink_b⟩
  exact hlink_u.mono_left (segment_subset_segment_of_mem_segment hp_f_seg)

/-- For a closed empty RoL $\mathcal{R}$ with reflectors outside the interior of $\mathcal{R}$ (or
disjoint from $\mathcal{R}$), the set of effective reflectors activated from the boundary
`frontier R` equals the set of effective reflectors of the entire region $\mathcal{R}$ (Lemma 2). -/
theorem effectiveReflectorSet_eq_frontier {O M_s : Set Point2D} {p_b : Point2D}
    {R : RegionOfLocalization} (hR_closed : IsClosed R)
    (hM_disj : Disjoint M_s (interior R)) :
    effectiveReflectorSet O M_s p_b R = effectiveReflectorSet O M_s p_b (frontier R) := by
  apply Set.Subset.antisymm
  · rintro p_s ⟨hp_s, p_u, hp_u, hlink_u, hlink_b⟩
    by_cases hpu_int : p_u ∈ interior R
    · have hps_not_int : p_s ∉ interior R := Set.disjoint_left.mp hM_disj hp_s
      obtain ⟨p_f, hp_f_seg, hp_f_front_int⟩ :=
        segment_inter_frontier_nonempty hpu_int hps_not_int
      have hp_f_front : p_f ∈ frontier R := by
        refine ⟨closure_mono interior_subset hp_f_front_int.1, ?_⟩
        rw [← interior_interior]
        exact hp_f_front_int.2
      refine ⟨hp_s, p_f, hp_f_front, ?_, hlink_b⟩
      exact hlink_u.mono_left (segment_subset_segment_of_mem_segment hp_f_seg)
    · have hpu_front : p_u ∈ frontier R := ⟨subset_closure hp_u, hpu_int⟩
      exact ⟨hp_s, p_u, hpu_front, hlink_u, hlink_b⟩
  · rintro p_s ⟨hp_s, p_u, hp_u, hlink⟩
    exact ⟨hp_s, p_u, hR_closed.frontier_subset hp_u, hlink⟩

private theorem norm_lt_norm_sub_add_norm_of_not_ray {p_f p_s : Point2D} (hps0 : p_s ≠ 0)
    (hps_ne : p_s ≠ p_f) (hnot_ray : ∀ t : ℝ, 1 ≤ t → p_f ≠ t • p_s) :
    ‖p_f‖ < ‖p_s - p_f‖ + ‖p_s‖ := by
  have hle : ‖p_f‖ ≤ ‖p_s - p_f‖ + ‖p_s‖ := by
    calc
      ‖p_f‖ = ‖p_s + (p_f - p_s)‖ := by rw [add_sub_cancel]
      _ ≤ ‖p_s‖ + ‖p_f - p_s‖ := norm_add_le _ _
      _ = ‖p_s - p_f‖ + ‖p_s‖ := by rw [norm_sub_rev, add_comm]
  by_contra hnot
  push Not at hnot
  have heq : ‖p_f‖ = ‖p_s‖ + ‖p_f - p_s‖ := by
    rw [norm_sub_rev, add_comm] at hle
    exact le_antisymm hle (by linarith [norm_sub_rev p_s p_f])
  have hsq : ‖p_s + (p_f - p_s)‖ ^ 2 = (‖p_s‖ + ‖p_f - p_s‖) ^ 2 := by
    rw [add_sub_cancel, heq]
  rw [norm_add_sq_real] at hsq
  have hinner : @inner ℝ Point2D _ p_s (p_f - p_s) = ‖p_s‖ * ‖p_f - p_s‖ := by linarith
  have hcol_sq : ‖‖p_f - p_s‖ • p_s - ‖p_s‖ • (p_f - p_s)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (norm_nonneg _), real_inner_smul_left, real_inner_smul_right, hinner]
    ring
  have hcol : ‖p_f - p_s‖ • p_s = ‖p_s‖ • (p_f - p_s) :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hcol_sq))
  have hps_pos : 0 < ‖p_s‖ := norm_pos_iff.mpr hps0
  have hdiff_pos : 0 < ‖p_f - p_s‖ := norm_sub_pos_iff.mpr hps_ne.symm
  have hpf_eq : p_f = (1 + ‖p_f - p_s‖ / ‖p_s‖) • p_s := by
    calc
      p_f = p_s + (p_f - p_s) := (add_sub_cancel p_s p_f).symm
      _ = (1 : ℝ) • p_s + (‖p_s‖⁻¹ • (‖p_s‖ • (p_f - p_s))) := by
        rw [one_smul, inv_smul_smul₀ (ne_of_gt hps_pos)]
      _ = (1 : ℝ) • p_s + (‖p_s‖⁻¹ • (‖p_f - p_s‖ • p_s)) := by rw [← hcol]
      _ = (1 + ‖p_f - p_s‖ / ‖p_s‖) • p_s := by rw [smul_smul, ← add_smul, div_eq_inv_mul]
  exact hnot_ray (1 + ‖p_f - p_s‖ / ‖p_s‖) (by linarith [div_pos hdiff_pos hps_pos]) hpf_eq

/-- Moving a transmitter along the boundary `frontier R` of an empty RoL $\mathcal{R}$ (with
reflectors outside $\mathrm{closure}\;\mathcal{R}$ and such that the post-reflector AoA ray
$\{t \mathbf{p}_s \mid t \ge 1\}$ avoids `frontier R`, the exact non-degeneracy condition for
$\lVert \mathbf{p}_f \rVert < c_0 \tau$) and measuring AoA $\theta$ and ToA $\tau$ at the receiver
$\mathbf{p}_b = 0$ suffices to reconstruct every effective reflector $\mathbf{p}_s \in
\mathcal{M}_s^{(\mathcal{R})}$ via `reflectorMap` (Lemma 2). -/
theorem boundary_testPoint_recovers_effectiveReflector {O M_s : Set Point2D}
    {R : RegionOfLocalization} (hM_disj : Disjoint M_s (closure R)) {c0 : ℝ} (hc0 : 0 < c0)
    {p_s : Point2D} (hps : p_s ∈ effectiveReflectorSet O M_s 0 R)
    (hnot_ray : ∀ t : ℝ, 1 ≤ t → t • p_s ∉ frontier R)
    {θ : ℝ} (hray : p_s ∈ aoaRayLocus 0 θ) :
    ∃ p_f ∈ frontier R,
      IsFirstOrderReflectionLink O 0 p_f p_s ∧
        let τ := (‖p_s - p_f‖ + ‖p_s‖) / c0
        p_s = reflectorMap c0 τ θ p_f := by
  have hM_disj_R : Disjoint M_s R := hM_disj.mono_right subset_closure
  have hps_front : p_s ∈ effectiveReflectorSet O M_s 0 (frontier R) :=
    effectiveReflectorSet_subset_frontier hM_disj_R hps
  rcases hps_front with ⟨hp_s_mem, p_f, hp_f_front, hlink⟩
  refine ⟨p_f, hp_f_front, hlink, ?_⟩
  dsimp only
  set τ := (‖p_s - p_f‖ + ‖p_s‖) / c0
  have hc0τ : c0 * τ = ‖p_s - p_f‖ + ‖p_s‖ := mul_div_cancel₀ _ (ne_of_gt hc0)
  have hray' := hray
  rw [mem_aoaRayLocus_iff] at hray'
  obtain ⟨r, hr_pos, hps_eq⟩ := hray'
  rw [zero_add] at hps_eq
  have hps0 : p_s ≠ 0 := by
    rw [← norm_pos_iff, hps_eq, norm_point2D_mul_cos_sin (le_of_lt hr_pos)]
    exact hr_pos
  have hps_ne_pf : p_s ≠ p_f := by
    rintro rfl
    exact Set.disjoint_left.mp hM_disj hp_s_mem hp_f_front.1
  have h_tri : ‖p_f‖ < c0 * τ := by
    rw [hc0τ]
    exact norm_lt_norm_sub_add_norm_of_not_ray hps0 hps_ne_pf fun t ht hpf_eq ↦
      hnot_ray t ht (hpf_eq ▸ hp_f_front)
  have hell : p_s ∈ toaEllipseLocus p_f 0 c0 τ := by
    rw [mem_toaEllipseLocus_iff, sub_zero, hc0τ]
  exact (reflectorMap_unique_on_aoaRayLocus θ h_tri p_s).mp ⟨hell, hray⟩

/-- When an RoL $\mathcal{R}$ is convex and its closure contains the receiver $\mathbf{p}_b = 0$,
disjointness $\mathcal{M}_s \cap \mathrm{closure}\;\mathcal{R} = \emptyset$ automatically ensures
the post-reflector AoA ray avoids `frontier R`, so boundary test points recover every effective
reflector via `reflectorMap` (Lemma 2). -/
theorem boundary_testPoint_recovers_effectiveReflector_of_convex {O M_s : Set Point2D}
    {R : RegionOfLocalization} (hR_conv : Convex ℝ R) (h0_cl : (0 : Point2D) ∈ closure R)
    (hM_disj : Disjoint M_s (closure R)) {c0 : ℝ} (hc0 : 0 < c0)
    {p_s : Point2D} (hps : p_s ∈ effectiveReflectorSet O M_s 0 R)
    {θ : ℝ} (hray : p_s ∈ aoaRayLocus 0 θ) :
    ∃ p_f ∈ frontier R,
      IsFirstOrderReflectionLink O 0 p_f p_s ∧
        let τ := (‖p_s - p_f‖ + ‖p_s‖) / c0
        p_s = reflectorMap c0 τ θ p_f := by
  refine boundary_testPoint_recovers_effectiveReflector hM_disj hc0 hps ?_ hray
  intro t ht hfront
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have h1 : 0 ≤ 1 - t⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)
  have h2 : 0 ≤ t⁻¹ := inv_nonneg.mpr (le_of_lt ht_pos)
  have hmem : (1 - t⁻¹) • (0 : Point2D) + t⁻¹ • (t • p_s) ∈ closure R :=
    hR_conv.closure h0_cl hfront.1 h1 h2 (by ring)
  rw [smul_zero, zero_add, inv_smul_smul₀ (ne_of_gt ht_pos)] at hmem
  exact Set.disjoint_left.mp hM_disj hps.1 hmem

/-! ### Lemma 3: Monotonicity of effective reflector sets -/

/-- For any two localization regions $\mathcal{R}_1$ and $\mathcal{R}_2$, if
$\mathcal{R}_1 \subseteq \mathcal{R}_2$, then their effective reflector sets satisfy
$\mathcal{M}_s^{(\mathcal{R}_1)} \subseteq \mathcal{M}_s^{(\mathcal{R}_2)}$ (Lemma 3). -/
theorem effectiveReflectorSet_mono {O M_s : Set Point2D} {p_b : Point2D}
    {R₁ R₂ : RegionOfLocalization} (hsub : R₁ ⊆ R₂) :
    effectiveReflectorSet O M_s p_b R₁ ⊆ effectiveReflectorSet O M_s p_b R₂ := by
  rintro p_s ⟨hp_s, p_u, hp_u, hlink⟩
  exact ⟨hp_s, p_u, hsub hp_u, hlink⟩

/-- As noted in the proof of Lemma 3 (`main.tex:537-539`), if $\mathcal{R}_1 \subseteq
\mathcal{R}_2$ and the reflector set $\mathcal{M}_s$ is disjoint from $\mathcal{R}_2$, every ray
from $\mathcal{R}_1$ to an effective reflector intersects the boundary `frontier R₂` of the larger
region $\mathcal{R}_2$. -/
theorem effectiveReflectorSet_subset_frontier_of_subset {O M_s : Set Point2D} {p_b : Point2D}
    {R₁ R₂ : RegionOfLocalization} (hsub : R₁ ⊆ R₂) (hM_disj : Disjoint M_s R₂) :
    effectiveReflectorSet O M_s p_b R₁ ⊆ effectiveReflectorSet O M_s p_b (frontier R₂) :=
  (effectiveReflectorSet_mono hsub).trans (effectiveReflectorSet_subset_frontier hM_disj)

/-! ### Lemma 4: Identifying all environmental effective reflectors via $\zeta$-boundary paths -/

/-- The inner $\zeta$-eroded subregion $\mathcal{E}_\zeta = \{\mathbf{p} \in \mathcal{E} \mid
\mathrm{ball}(\mathbf{p}, \zeta) \subseteq \mathcal{E}\}$ of points in the environment
$\mathcal{E}$ at distance at least $\zeta$ from the complement of $\mathcal{E}$. -/
def innerErosionRegion (E : RegionOfLocalization) (ζ : ℝ) : RegionOfLocalization :=
  {p ∈ E | Metric.ball p ζ ⊆ E}

theorem innerErosionRegion_def (E : RegionOfLocalization) (ζ : ℝ) :
    innerErosionRegion E ζ = {p ∈ E | Metric.ball p ζ ⊆ E} := by
  unfold innerErosionRegion; rfl

/-- The boundary contour $\mathcal{C}_\zeta = \mathrm{frontier}(\mathcal{E}_\zeta)$ traced by a
transmitter moving at distance $\zeta$ from the environment boundary (Lemma 4). -/
def innerBoundaryContour (E : RegionOfLocalization) (ζ : ℝ) : Set Point2D :=
  frontier (innerErosionRegion E ζ)

theorem innerBoundaryContour_def (E : RegionOfLocalization) (ζ : ℝ) :
    innerBoundaryContour E ζ = frontier (innerErosionRegion E ζ) := by
  unfold innerBoundaryContour; rfl

/-- Larger boundary clearance $\zeta$ yields a smaller inner subregion:
$\zeta_1 \le \zeta_2 \implies \mathcal{E}_{\zeta_2} \subseteq \mathcal{E}_{\zeta_1}$. -/
theorem innerErosionRegion_anti {E : RegionOfLocalization} {ζ₁ ζ₂ : ℝ} (hζ : ζ₁ ≤ ζ₂) :
    innerErosionRegion E ζ₂ ⊆ innerErosionRegion E ζ₁ := by
  rintro p ⟨hp, hball⟩
  exact ⟨hp, (Metric.ball_subset_ball hζ).trans hball⟩

/-- Every point $\mathbf{p}$ in the interior of the environment $\mathcal{E}$ lies in the inner
$\zeta$-eroded subregion $\mathcal{E}_\zeta$ for some $\zeta > 0$. -/
theorem exists_pos_mem_innerErosionRegion_of_mem_interior {E : RegionOfLocalization}
    {p : Point2D} (hp : p ∈ interior E) :
    ∃ ζ > 0, p ∈ innerErosionRegion E ζ := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
  obtain ⟨ζ, hζ_pos, hball⟩ := hp
  exact ⟨ζ, hζ_pos, interior_subset (mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨ζ, hζ_pos, hball⟩)), hball⟩

/-- Every inner $\zeta$-eroded subregion $\mathcal{E}_\zeta$ with $\zeta > 0$ is contained in the
interior of the environment $\mathcal{E}$. -/
theorem innerErosionRegion_subset_interior {E : RegionOfLocalization} {ζ : ℝ} (hζ : 0 < ζ) :
    innerErosionRegion E ζ ⊆ interior E := by
  rintro p ⟨_, hball⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  exact ⟨ζ, hζ, hball⟩

private theorem closure_innerErosionRegion_subset_interior {E : RegionOfLocalization} {ζ : ℝ}
    (hζ : 0 < ζ) : closure (innerErosionRegion E ζ) ⊆ interior E := by
  rintro q hq
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨ζ / 2, half_pos hζ, ?_⟩
  rw [Metric.mem_closure_iff] at hq
  obtain ⟨w, hw_mem, hw_dist⟩ := hq (ζ / 2) (half_pos hζ)
  intro z hz
  apply hw_mem.2
  rw [Metric.mem_ball] at hz ⊢
  calc
    dist z w ≤ dist z q + dist q w := dist_triangle z q w
    _ < ζ / 2 + ζ / 2 := add_lt_add hz hw_dist
    _ = ζ := add_halves ζ

/-- Moving a transmitter along the $\zeta$-boundary contours $\mathcal{C}_\zeta$ ($\zeta > 0$)
identifies all effective reflector points for the entire interior of the environment $\mathcal{E}$
(Lemma 4, `main.tex:542-547`). -/
theorem effectiveReflectorSet_interior_eq_iUnion_innerBoundaryContour
    {O M_s : Set Point2D} {p_b : Point2D} {E : RegionOfLocalization}
    (hM_disj : Disjoint M_s (interior E)) :
    effectiveReflectorSet O M_s p_b (interior E) =
      ⋃ (ζ : ℝ) (_ : 0 < ζ), effectiveReflectorSet O M_s p_b (innerBoundaryContour E ζ) := by
  ext p_s
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hp_s, p_u, hpu_int, hlink⟩
    obtain ⟨ζ, hζ_pos, hpu_ζ⟩ := exists_pos_mem_innerErosionRegion_of_mem_interior hpu_int
    have hdisj_ζ : Disjoint M_s (innerErosionRegion E ζ) :=
      hM_disj.mono_right (innerErosionRegion_subset_interior hζ_pos)
    have hmem_ζ : p_s ∈ effectiveReflectorSet O M_s p_b (innerErosionRegion E ζ) :=
      ⟨hp_s, p_u, hpu_ζ, hlink⟩
    exact ⟨ζ, hζ_pos, effectiveReflectorSet_subset_frontier hdisj_ζ hmem_ζ⟩
  · rintro ⟨ζ, hζ_pos, hp_s, p_f, hp_f_front, hlink⟩
    exact ⟨hp_s, p_f, closure_innerErosionRegion_subset_interior hζ_pos hp_f_front.1, hlink⟩

/-- Asymptotic $\zeta \to 0^+$ contour union: for every $\zeta_0 > 0$, moving along the inner
boundary contours $\mathcal{C}_\zeta$ with $\zeta \in (0, \zeta_0)$ suffices to identify all
effective reflector points for the interior of the environment $\mathcal{E}$ (Lemma 4,
`main.tex:542-547`). -/
theorem effectiveReflectorSet_interior_eq_iUnion_innerBoundaryContour_Ioo
    {O M_s : Set Point2D} {p_b : Point2D} {E : RegionOfLocalization}
    (hM_disj : Disjoint M_s (interior E)) {ζ₀ : ℝ} (hζ₀ : 0 < ζ₀) :
    effectiveReflectorSet O M_s p_b (interior E) =
      ⋃ ζ ∈ Set.Ioo 0 ζ₀, effectiveReflectorSet O M_s p_b (innerBoundaryContour E ζ) := by
  ext p_s
  simp only [Set.mem_iUnion, Set.mem_Ioo, exists_prop]
  constructor
  · rintro ⟨hp_s, p_u, hpu_int, hlink⟩
    obtain ⟨ζ, hζ_pos, hpu_ζ⟩ := exists_pos_mem_innerErosionRegion_of_mem_interior hpu_int
    set ζ' := min ζ (ζ₀ / 2)
    have hζ'_pos : 0 < ζ' := lt_min hζ_pos (half_pos hζ₀)
    have hζ'_lt : ζ' < ζ₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hζ₀)
    have hpu_ζ' : p_u ∈ innerErosionRegion E ζ' :=
      innerErosionRegion_anti (min_le_left _ _) hpu_ζ
    have hdisj_ζ' : Disjoint M_s (innerErosionRegion E ζ') :=
      hM_disj.mono_right (innerErosionRegion_subset_interior hζ'_pos)
    have hmem_ζ' : p_s ∈ effectiveReflectorSet O M_s p_b (innerErosionRegion E ζ') :=
      ⟨hp_s, p_u, hpu_ζ', hlink⟩
    exact ⟨ζ', ⟨hζ'_pos, hζ'_lt⟩, effectiveReflectorSet_subset_frontier hdisj_ζ' hmem_ζ'⟩
  · rintro ⟨ζ, ⟨hζ_pos, _⟩, hp_s, p_f, hp_f_front, hlink⟩
    exact ⟨hp_s, p_f, closure_innerErosionRegion_subset_interior hζ_pos hp_f_front.1, hlink⟩

/-! ### Lemma 5: $O(2\gamma\sqrt{n})$ bound on boundary test points vs radio-map test points -/

/-- The number of area grid test points $n = \frac{S_A}{\delta^2}$ required to reconstruct the
full two-dimensional radio map of a region $\mathcal{R}$ of area $S_A$ with grid spacing $\delta$
(Lemma 5, `main.tex:563`). -/
noncomputable def radioMapTestPoints (S_A δ : ℝ) : ℝ :=
  S_A / δ ^ 2

theorem radioMapTestPoints_def (S_A δ : ℝ) :
    radioMapTestPoints S_A δ = S_A / δ ^ 2 := by
  unfold radioMapTestPoints; rfl

/-- The number of boundary intersection test points $n' = 2(m + k)$ formed by $m$ vertical and $k$
horizontal grid lines intersecting the boundary of a convex localization region $\mathcal{R}$
(Lemma 5, `main.tex:566`). -/
def boundaryGridTestPoints (m k : ℕ) : ℝ :=
  2 * ((m : ℝ) + (k : ℝ))

theorem boundaryGridTestPoints_def (m k : ℕ) :
    boundaryGridTestPoints m k = 2 * ((m : ℝ) + (k : ℝ)) := by
  unfold boundaryGridTestPoints; rfl

/-- The dimensionless geometric shape factor $\gamma = \frac{l_{\mathcal{R}}}{\sqrt{S_A}}$ relating
the boundary perimeter $l_{\mathcal{R}}$ of a localization region $\mathcal{R}$ to the square root
of its area $S_A$ (Lemma 5, `main.tex:568`). -/
noncomputable def regionShapeGamma (l_R S_A : ℝ) : ℝ :=
  l_R / Real.sqrt S_A

theorem regionShapeGamma_def (l_R S_A : ℝ) :
    regionShapeGamma l_R S_A = l_R / Real.sqrt S_A := by
  unfold regionShapeGamma; rfl

private theorem finrank_point2D : finrank ℝ Point2D = 2 :=
  finrank_euclideanSpace_fin

private theorem ae_eq_interior_of_convex {R : Set Point2D} (hR : Convex ℝ R) :
    R =ᵐ[volume] interior R := by
  have hfr : volume (frontier R) = 0 := Convex.addHaar_frontier volume hR
  have hsub : R \ interior R ⊆ frontier R := fun _ hx ↦ ⟨subset_closure hx.1, hx.2⟩
  refine ae_eq_set.2 ⟨measure_mono_null hsub hfr, ?_⟩
  rw [Set.sdiff_eq_empty.2 interior_subset, measure_empty]

private theorem euclideanHausdorffMeasure_frontier_lt_top_of_convex {R : Set Point2D}
    (hR_conv : Convex ℝ R) (hR_bdd : Bornology.IsBounded R) (hR_int : (interior R).Nonempty) :
    μHE[1] (frontier R) < ⊤ := by
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_ball (0 : Point2D)).mp hR_bdd
  have hdim : finrank ℝ Point2D - 1 = 1 := by rw [finrank_point2D]
  have hle := hR_conv.euclideanHausdorffMeasure_frontier_le_of_subset
    (convex_ball (0 : Point2D) M₀) hR_int Metric.isBounded_ball hM₀
  have htop := (convex_ball (0 : Point2D) M₀).euclideanHausdorffMeasure_frontier_lt_top_of_isOpen
    Metric.isOpen_ball Metric.isBounded_ball
  rw [hdim] at hle htop
  exact lt_of_le_of_lt hle htop

private theorem two_mul_coord_sub_le_frontier_of_lt {R : Set Point2D}
    (hR_conv : Convex ℝ R) (hR_bdd : Bornology.IsBounded R) (hR_int : (interior R).Nonempty)
    (c₁ c₂ : Point2D →L[ℝ] ℝ) (e₂ : Point2D) (hc₁_lip : LipschitzWith 1 c₁)
    (he₂_norm : ‖e₂‖ = 1) (hc₁_e₂ : c₁ e₂ = 0) (hc₂_e₂ : c₂ e₂ = 1)
    {a b : Point2D} (ha : a ∈ closure R) (hb : b ∈ closure R) (hlt : c₁ a < c₁ b) :
    2 * (c₁ b - c₁ a) ≤ (μHE[1] (frontier R)).toReal := by
  have hF_ne_top : μHE[1] (frontier R) ≠ ⊤ :=
    (euclideanHausdorffMeasure_frontier_lt_top_of_convex hR_conv hR_bdd hR_int).ne
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_ball (0 : Point2D)).mp hR_bdd
  obtain ⟨p₀, hp₀⟩ := hR_int
  have h_shrink :
      ∀ s : ℝ, 0 < s → s < 1 → 2 * ((1 - s) * (c₁ b - c₁ a)) ≤ (μHE[1] (frontier R)).toReal := by
    intro s hs0 hs1
    set a_s := (1 - s) • a + s • p₀
    set b_s := (1 - s) • b + s • p₀
    have ha_int : a_s ∈ interior R := by
      have h := hR_conv.combo_interior_closure_mem_interior hp₀ ha (a := s) (b := 1 - s)
        hs0 (by linarith) (by ring)
      simpa [a_s, add_comm] using h
    have hb_int : b_s ∈ interior R := by
      have h := hR_conv.combo_interior_closure_mem_interior hp₀ hb (a := s) (b := 1 - s)
        hs0 (by linarith) (by ring)
      simpa [b_s, add_comm] using h
    have hdiff_s : c₁ b_s - c₁ a_s = (1 - s) * (c₁ b - c₁ a) := by
      simp only [a_s, b_s, map_add, map_smul, smul_eq_mul]
      ring
    have hlt_s : c₁ a_s < c₁ b_s := by
      have hpos : 0 < (1 - s) * (c₁ b - c₁ a) := mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hlt)
      linarith
    have hne_s : c₁ b_s - c₁ a_s ≠ 0 := ne_of_gt (sub_pos.mpr hlt_s)
    set α : ℝ := (c₂ b_s - c₂ a_s) / (c₁ b_s - c₁ a_s)
    set g : Point2D → ℝ := fun p ↦ c₂ p - (c₂ a_s + α * (c₁ p - c₁ a_s))
    have hg_cont : Continuous g :=
      c₂.continuous.sub
        (continuous_const.add (continuous_const.mul (c₁.continuous.sub continuous_const)))
    set F_pos : Set Point2D := frontier R ∩ {p : Point2D | 0 < g p}
    set F_neg : Set Point2D := frontier R ∩ {p : Point2D | g p < 0}
    have hF_disj : Disjoint F_pos F_neg := by
      rw [Set.disjoint_left]
      rintro p ⟨_, hp1⟩ ⟨_, hp2⟩
      change 0 < g p at hp1
      change g p < 0 at hp2
      linarith
    have hF_neg_meas : MeasurableSet F_neg :=
      isClosed_frontier.measurableSet.inter (isOpen_lt hg_cont continuous_const).measurableSet
    have hF_union_sub : F_pos ∪ F_neg ⊆ frontier R :=
      Set.union_subset Set.inter_subset_left Set.inter_subset_left
    have hIcc_pos : Set.Icc (c₁ a_s) (c₁ b_s) ⊆ c₁ '' F_pos := by
      intro x hx
      set t : ℝ := (x - c₁ a_s) / (c₁ b_s - c₁ a_s)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hlt_s.le)
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt_s)).mpr (by linarith [hx.2])
      set m : Point2D := (1 - t) • a_s + t • b_s
      have hm_int : m ∈ interior R := hR_conv.interior ha_int hb_int (by linarith) ht0 (by ring)
      have hc₁_m : c₁ m = x := by
        simp only [m, map_add, map_smul, smul_eq_mul, t]
        field_simp [hne_s]
        ring
      have hc₂_m : c₂ m = c₂ a_s + α * (x - c₁ a_s) := by
        simp only [m, map_add, map_smul, smul_eq_mul, α, t]
        field_simp [hne_s]
        ring
      have hg_m : g m = 0 := by simp [g, hc₁_m, hc₂_m]
      set T : ℝ := ‖m‖ + max M₀ 0 + 1
      have hT_pos : 0 < T := by positivity
      set p_high : Point2D := m + T • e₂
      have hp_high_not_R : p_high ∉ R := by
        intro hpR
        have hball := hM₀ hpR
        rw [Metric.mem_ball, dist_zero_right] at hball
        have hnorm_ge : T ≤ ‖p_high‖ + ‖m‖ := by
          calc
            T = |T| * ‖e₂‖ := by rw [abs_of_pos hT_pos, he₂_norm, mul_one]
            _ = ‖T • e₂‖ := (norm_smul T e₂).symm
            _ = ‖p_high - m‖ := by simp [p_high]
            _ ≤ ‖p_high‖ + ‖m‖ := norm_sub_le p_high m
        have hmax : M₀ ≤ max M₀ 0 := le_max_left M₀ 0
        linarith
      obtain ⟨z, hz_seg, hz_front⟩ :=
        segment_inter_frontier_nonempty (interior_subset hm_int) hp_high_not_R
      rw [segment_eq_image ℝ m p_high] at hz_seg
      obtain ⟨u, hu, hz_eq⟩ := hz_seg
      have hu0 : u ≠ 0 := by
        rintro rfl
        dsimp only at hz_eq
        simp only [sub_zero, one_smul, zero_smul, add_zero] at hz_eq
        rw [← hz_eq] at hz_front
        exact hz_front.2 hm_int
      have hu_pos : 0 < u := lt_of_le_of_ne hu.1 hu0.symm
      have hz_formula : z = m + (u * T) • e₂ := by
        dsimp only at hz_eq
        rw [← hz_eq]
        simp only [p_high, smul_add, smul_smul]
        module
      have hc₁_z : c₁ z = x := by
        simp [hz_formula, hc₁_m, hc₁_e₂]
      have hg_z : 0 < g z := by
        have hc₂_z : c₂ z = c₂ m + u * T := by
          simp [hz_formula, hc₂_e₂]
        have hg_eq : g z = g m + u * T := by
          simp only [g, hc₁_z, hc₁_m, hc₂_z]
          ring
        rw [hg_eq, hg_m, zero_add]
        exact mul_pos hu_pos hT_pos
      exact ⟨z, ⟨hz_front, hg_z⟩, hc₁_z⟩
    have hIcc_neg : Set.Icc (c₁ a_s) (c₁ b_s) ⊆ c₁ '' F_neg := by
      intro x hx
      set t : ℝ := (x - c₁ a_s) / (c₁ b_s - c₁ a_s)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hlt_s.le)
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt_s)).mpr (by linarith [hx.2])
      set m : Point2D := (1 - t) • a_s + t • b_s
      have hm_int : m ∈ interior R := hR_conv.interior ha_int hb_int (by linarith) ht0 (by ring)
      have hc₁_m : c₁ m = x := by
        simp only [m, map_add, map_smul, smul_eq_mul, t]
        field_simp [hne_s]
        ring
      have hc₂_m : c₂ m = c₂ a_s + α * (x - c₁ a_s) := by
        simp only [m, map_add, map_smul, smul_eq_mul, α, t]
        field_simp [hne_s]
        ring
      have hg_m : g m = 0 := by simp [g, hc₁_m, hc₂_m]
      set T : ℝ := ‖m‖ + max M₀ 0 + 1
      have hT_pos : 0 < T := by positivity
      set p_low : Point2D := m - T • e₂
      have hp_low_not_R : p_low ∉ R := by
        intro hpR
        have hball := hM₀ hpR
        rw [Metric.mem_ball, dist_zero_right] at hball
        have hnorm_ge : T ≤ ‖m‖ + ‖p_low‖ := by
          calc
            T = |T| * ‖e₂‖ := by rw [abs_of_pos hT_pos, he₂_norm, mul_one]
            _ = ‖T • e₂‖ := (norm_smul T e₂).symm
            _ = ‖m - p_low‖ := by simp [p_low]
            _ ≤ ‖m‖ + ‖p_low‖ := norm_sub_le m p_low
        have hmax : M₀ ≤ max M₀ 0 := le_max_left M₀ 0
        linarith
      obtain ⟨w, hw_seg, hw_front⟩ :=
        segment_inter_frontier_nonempty (interior_subset hm_int) hp_low_not_R
      rw [segment_eq_image ℝ m p_low] at hw_seg
      obtain ⟨u, hu, hw_eq⟩ := hw_seg
      have hu0 : u ≠ 0 := by
        rintro rfl
        dsimp only at hw_eq
        simp only [sub_zero, one_smul, zero_smul, add_zero] at hw_eq
        rw [← hw_eq] at hw_front
        exact hw_front.2 hm_int
      have hu_pos : 0 < u := lt_of_le_of_ne hu.1 hu0.symm
      have hw_formula : w = m - (u * T) • e₂ := by
        dsimp only at hw_eq
        rw [← hw_eq]
        simp only [p_low, smul_sub, smul_smul]
        module
      have hc₁_w : c₁ w = x := by
        simp [hw_formula, hc₁_m, hc₁_e₂]
      have hg_w : g w < 0 := by
        have hc₂_w : c₂ w = c₂ m - u * T := by
          simp [hw_formula, hc₂_e₂]
        have hg_eq : g w = g m - u * T := by
          simp only [g, hc₁_w, hc₁_m, hc₂_w]
          ring
        rw [hg_eq, hg_m, zero_sub]
        exact neg_neg_of_pos (mul_pos hu_pos hT_pos)
      exact ⟨w, ⟨hw_front, hg_w⟩, hc₁_w⟩
    have h_len_eq : ENNReal.ofReal (c₁ b_s - c₁ a_s) = μHE[1] (Set.Icc (c₁ a_s) (c₁ b_s)) := by
      have heq_vol : (μHE[1] : Measure ℝ) = volume := by
        simpa [finrank_self] using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
      rw [heq_vol, Real.volume_Icc]
    have h_pos_bound : ENNReal.ofReal (c₁ b_s - c₁ a_s) ≤ μHE[1] F_pos := by
      calc
        ENNReal.ofReal (c₁ b_s - c₁ a_s) = μHE[1] (Set.Icc (c₁ a_s) (c₁ b_s)) := h_len_eq
        _ ≤ μHE[1] (c₁ '' F_pos) := measure_mono hIcc_pos
        _ ≤ ((1 : NNReal) : ENNReal) ^ 1 * μHE[1] F_pos :=
          (hc₁_lip.lipschitzOnWith (s := F_pos)).euclideanHausdorffMeasure_image_le 1
        _ = μHE[1] F_pos := by simp
    have h_neg_bound : ENNReal.ofReal (c₁ b_s - c₁ a_s) ≤ μHE[1] F_neg := by
      calc
        ENNReal.ofReal (c₁ b_s - c₁ a_s) = μHE[1] (Set.Icc (c₁ a_s) (c₁ b_s)) := h_len_eq
        _ ≤ μHE[1] (c₁ '' F_neg) := measure_mono hIcc_neg
        _ ≤ ((1 : NNReal) : ENNReal) ^ 1 * μHE[1] F_neg :=
          (hc₁_lip.lipschitzOnWith (s := F_neg)).euclideanHausdorffMeasure_image_le 1
        _ = μHE[1] F_neg := by simp
    have h_total_ennreal :
        ENNReal.ofReal (2 * ((1 - s) * (c₁ b - c₁ a))) ≤ μHE[1] (frontier R) := by
      calc
        ENNReal.ofReal (2 * ((1 - s) * (c₁ b - c₁ a))) =
            ENNReal.ofReal (2 * (c₁ b_s - c₁ a_s)) := by rw [hdiff_s]
        _ = ENNReal.ofReal 2 * ENNReal.ofReal (c₁ b_s - c₁ a_s) :=
          ENNReal.ofReal_mul (by norm_num)
        _ = (2 : ENNReal) * ENNReal.ofReal (c₁ b_s - c₁ a_s) := by simp
        _ = ENNReal.ofReal (c₁ b_s - c₁ a_s) + ENNReal.ofReal (c₁ b_s - c₁ a_s) := two_mul _
        _ ≤ μHE[1] F_pos + μHE[1] F_neg := add_le_add h_pos_bound h_neg_bound
        _ = μHE[1] (F_pos ∪ F_neg) := (measure_union hF_disj hF_neg_meas).symm
        _ ≤ μHE[1] (frontier R) := measure_mono hF_union_sub
    exact (ENNReal.ofReal_le_iff_le_toReal hF_ne_top).mp h_total_ennreal
  by_contra hnot
  push Not at hnot
  set D : ℝ := 2 * (c₁ b - c₁ a)
  set P : ℝ := (μHE[1] (frontier R)).toReal
  have hD : 0 < D := mul_pos two_pos (sub_pos.mpr hlt)
  set s : ℝ := min (1 / 2) ((D - P) / (2 * D))
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos (sub_pos.mpr hnot) (mul_pos two_pos hD))
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hs_le : s ≤ (D - P) / (2 * D) := min_le_right _ _
  have hs_mul : s * D ≤ (D - P) / 2 := by
    calc
      s * D ≤ ((D - P) / (2 * D)) * D := mul_le_mul_of_nonneg_right hs_le hD.le
      _ = (D - P) / 2 := by field_simp [hD.ne']
  have h1s : (1 - s) * D = 2 * ((1 - s) * (c₁ b - c₁ a)) := by simp [D]; ring
  have hcontr := h_shrink s hs0 hs1
  linarith

private theorem two_mul_coord_sub_le_frontier {R : Set Point2D}
    (hR_conv : Convex ℝ R) (hR_bdd : Bornology.IsBounded R) (hR_int : (interior R).Nonempty)
    (c₁ c₂ : Point2D →L[ℝ] ℝ) (e₂ : Point2D) (hc₁_lip : LipschitzWith 1 c₁)
    (he₂_norm : ‖e₂‖ = 1) (hc₁_e₂ : c₁ e₂ = 0) (hc₂_e₂ : c₂ e₂ = 1)
    {a b : Point2D} (ha : a ∈ closure R) (hb : b ∈ closure R) :
    2 * |c₁ b - c₁ a| ≤ (μHE[1] (frontier R)).toReal := by
  rcases lt_trichotomy (c₁ a) (c₁ b) with hlt | heq | hgt
  · rw [abs_of_pos (sub_pos.mpr hlt)]
    exact two_mul_coord_sub_le_frontier_of_lt hR_conv hR_bdd hR_int c₁ c₂ e₂ hc₁_lip he₂_norm
      hc₁_e₂ hc₂_e₂ ha hb hlt
  · rw [heq, sub_self, abs_zero, mul_zero]
    exact ENNReal.toReal_nonneg
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)]
    exact two_mul_coord_sub_le_frontier_of_lt hR_conv hR_bdd hR_int c₁ c₂ e₂ hc₁_lip he₂_norm
      hc₁_e₂ hc₂_e₂ hb ha hgt

private theorem lipschitzWith_proj0 :
    LipschitzWith 1 (EuclideanSpace.proj (0 : Fin 2) : Point2D →L[ℝ] ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have hp0 : (EuclideanSpace.proj (0 : Fin 2) : Point2D →L[ℝ] ℝ) p = pointX p := by
    rw [pointX_def]; rfl
  have hq0 : (EuclideanSpace.proj (0 : Fin 2) : Point2D →L[ℝ] ℝ) q = pointX q := by
    rw [pointX_def]; rfl
  rw [hp0, hq0]
  have hsq : (pointX p - pointX q) ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [norm_sq_eq_pointX_sq_add_pointY_sq, pointX_sub]
    linarith [sq_nonneg (pointY (p - q))]
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (by rwa [sq_abs])

private theorem lipschitzWith_proj1 :
    LipschitzWith 1 (EuclideanSpace.proj (1 : Fin 2) : Point2D →L[ℝ] ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have hp1 : (EuclideanSpace.proj (1 : Fin 2) : Point2D →L[ℝ] ℝ) p = pointY p := by
    rw [pointY_def]; rfl
  have hq1 : (EuclideanSpace.proj (1 : Fin 2) : Point2D →L[ℝ] ℝ) q = pointY q := by
    rw [pointY_def]; rfl
  rw [hp1, hq1]
  have hsq : (pointY p - pointY q) ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [norm_sq_eq_pointX_sq_add_pointY_sq, pointY_sub]
    linarith [sq_nonneg (pointX (p - q))]
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (by rwa [sq_abs])

/-- For any bounded convex RoL $\mathcal{R} \subseteq \mathbb{R}^2$ with nonempty interior and any
two points $\mathbf{a}, \mathbf{b} \in \mathrm{closure}\;\mathcal{R}$, the boundary perimeter
$\mathrm{perimeter}(\mathcal{R}) = \mu_{\mathrm{HE}}^1(\partial\mathcal{R})$ is at least twice
their horizontal separation $2 |x_b - x_a|$. -/
theorem two_mul_abs_pointX_sub_le_euclideanHausdorffMeasure_frontier {R : RegionOfLocalization}
    (hR_conv : Convex ℝ R) (hR_bdd : Bornology.IsBounded R) (hR_int : (interior R).Nonempty)
    {a b : Point2D} (ha : a ∈ closure R) (hb : b ∈ closure R) :
    2 * |pointX b - pointX a| ≤ (μHE[1] (frontier R)).toReal := by
  have he₂_norm : ‖point2D 0 1‖ = 1 := by
    rw [norm_point2D]
    norm_num
  exact two_mul_coord_sub_le_frontier hR_conv hR_bdd hR_int
    (EuclideanSpace.proj (0 : Fin 2)) (EuclideanSpace.proj (1 : Fin 2)) (point2D 0 1)
    lipschitzWith_proj0 he₂_norm (by simp [EuclideanSpace.proj]) (by simp [EuclideanSpace.proj])
    ha hb

/-- For any bounded convex RoL $\mathcal{R} \subseteq \mathbb{R}^2$ with nonempty interior and any
two points $\mathbf{a}, \mathbf{b} \in \mathrm{closure}\;\mathcal{R}$, the boundary perimeter
$\mathrm{perimeter}(\mathcal{R}) = \mu_{\mathrm{HE}}^1(\partial\mathcal{R})$ is at least twice
their vertical separation $2 |y_b - y_a|$. -/
theorem two_mul_abs_pointY_sub_le_euclideanHausdorffMeasure_frontier {R : RegionOfLocalization}
    (hR_conv : Convex ℝ R) (hR_bdd : Bornology.IsBounded R) (hR_int : (interior R).Nonempty)
    {a b : Point2D} (ha : a ∈ closure R) (hb : b ∈ closure R) :
    2 * |pointY b - pointY a| ≤ (μHE[1] (frontier R)).toReal := by
  have he₂_norm : ‖point2D 1 0‖ = 1 := by
    rw [norm_point2D]
    norm_num
  exact two_mul_coord_sub_le_frontier hR_conv hR_bdd hR_int
    (EuclideanSpace.proj (1 : Fin 2)) (EuclideanSpace.proj (0 : Fin 2)) (point2D 1 0)
    lipschitzWith_proj1 he₂_norm (by simp [EuclideanSpace.proj]) (by simp [EuclideanSpace.proj])
    ha hb

/-- For any bounded convex RoL $\mathcal{R} \subseteq \mathbb{R}^2$ with nonempty interior whose
horizontal and vertical spans in $\mathrm{closure}\;\mathcal{R}$ accommodate $m$ horizontal steps of
size $\delta$ and $k$ vertical steps of size $\delta$ ($k\delta \times m\delta$ in Figure
`matrix-c.pdf`), the true boundary perimeter satisfies $2 \delta \max(m, k) \le
\mathrm{perimeter}(\mathcal{R})$ (Lemma 5, `main.tex:550-567`). -/
theorem two_mul_delta_max_le_perimeter_of_span {R : RegionOfLocalization}
    (hR_conv : Convex ℝ R) (hR_bdd : Bornology.IsBounded R) (hR_int : (interior R).Nonempty)
    {m k : ℕ} {δ : ℝ}
    (hspan_x : ∃ a ∈ closure R, ∃ b ∈ closure R, (m : ℝ) * δ ≤ |pointX b - pointX a|)
    (hspan_y : ∃ c ∈ closure R, ∃ d ∈ closure R, (k : ℝ) * δ ≤ |pointY d - pointY c|) :
    2 * δ * max (m : ℝ) (k : ℝ) ≤ (TauCeti.perimeter volume ⊤ R).toReal := by
  have hperim_eq : TauCeti.perimeter volume ⊤ R = μHE[1] (frontier R) := by
    have h := hR_conv.perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior hR_int
    rwa [finrank_point2D] at h
  rw [hperim_eq]
  rcases hspan_x with ⟨a, ha, b, hb, hxa⟩
  rcases hspan_y with ⟨c, hc, d, hd, hyc⟩
  have hx :=
    two_mul_abs_pointX_sub_le_euclideanHausdorffMeasure_frontier hR_conv hR_bdd hR_int ha hb
  have hy :=
    two_mul_abs_pointY_sub_le_euclideanHausdorffMeasure_frontier hR_conv hR_bdd hR_int hc hd
  rcases le_total (m : ℝ) (k : ℝ) with hmk | hkm
  · rw [max_eq_right hmk]
    linarith
  · rw [max_eq_left hkm]
    linarith

/-- If $m$ evenly $\delta$-spaced vertical grid lines $x = x_0 + i \delta$ ($0 \le i < m$) and $k$
evenly $\delta$-spaced horizontal grid lines $y = y_0 + j \delta$ ($0 \le j < k$) intersect
$\mathrm{closure}\;\mathcal{R}$ for a bounded convex RoL $\mathcal{R}$ with nonempty interior, the
$(m - 1)$ horizontal and $(k - 1)$ vertical intervals yield
$2 \delta \max(m - 1, k - 1) \le \mathrm{perimeter}(\mathcal{R})$ (Lemma 5, `main.tex:563-567`). -/
theorem two_mul_pred_mul_delta_max_le_perimeter {R : RegionOfLocalization}
    (hR_conv : Convex ℝ R) (hR_bdd : Bornology.IsBounded R) (hR_int : (interior R).Nonempty)
    {m k : ℕ} {x₀ y₀ δ : ℝ} (hδ : 0 < δ)
    (hx_lines : ∀ i : Fin m, ∃ p ∈ closure R, pointX p = x₀ + (i : ℝ) * δ)
    (hy_lines : ∀ j : Fin k, ∃ q ∈ closure R, pointY q = y₀ + (j : ℝ) * δ) :
    2 * δ * max ((m - 1 : ℕ) : ℝ) ((k - 1 : ℕ) : ℝ) ≤ (TauCeti.perimeter volume ⊤ R).toReal := by
  refine two_mul_delta_max_le_perimeter_of_span hR_conv hR_bdd hR_int ?_ ?_
  · rcases m with _ | m'
    · obtain ⟨p₀, hp₀⟩ := hR_int
      exact ⟨p₀, interior_subset_closure hp₀, p₀, interior_subset_closure hp₀, by simp⟩
    · obtain ⟨a, ha, hax⟩ := hx_lines ⟨0, Nat.succ_pos m'⟩
      obtain ⟨b, hb, hbx⟩ := hx_lines ⟨m', Nat.lt_succ_self m'⟩
      refine ⟨a, ha, b, hb, ?_⟩
      simp only [Nat.add_one_sub_one, Nat.cast_zero, zero_mul, add_zero] at hax ⊢
      rw [hax, hbx, abs_of_nonneg]
      · linarith
      · have h0 : 0 ≤ (m' : ℝ) * δ := mul_nonneg (Nat.cast_nonneg m') hδ.le
        linarith
  · rcases k with _ | k'
    · obtain ⟨p₀, hp₀⟩ := hR_int
      exact ⟨p₀, interior_subset_closure hp₀, p₀, interior_subset_closure hp₀, by simp⟩
    · obtain ⟨c, hc, hcy⟩ := hy_lines ⟨0, Nat.succ_pos k'⟩
      obtain ⟨d, hd, hdy⟩ := hy_lines ⟨k', Nat.lt_succ_self k'⟩
      refine ⟨c, hc, d, hd, ?_⟩
      simp only [Nat.add_one_sub_one, Nat.cast_zero, zero_mul, add_zero] at hcy ⊢
      rw [hcy, hdy, abs_of_nonneg]
      · linarith
      · have h0 : 0 ≤ (k' : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k') hδ.le
        linarith

/-- By TauCeti's sharp 2D Euclidean isoperimetric inequality, every bounded convex RoL
$\mathcal{R} \subseteq \mathbb{R}^2$ with nonempty interior has positive finite area
$S_A = \mathrm{Vol}(\mathcal{R}) > 0$ and shape factor
$\gamma = \frac{\mathrm{perimeter}(\mathcal{R})}{\sqrt{\mathrm{Vol}(\mathcal{R})}} \ge 2\sqrt{\pi}$
(Lemma 5, `main.tex:558, 568`). -/
theorem two_sqrt_pi_le_regionShapeGamma_of_convex {R : RegionOfLocalization}
    (hR_conv : Convex ℝ R) (hR_bdd : Bornology.IsBounded R) (hR_int : (interior R).Nonempty) :
    0 < volume.real R ∧
      2 * Real.sqrt Real.pi ≤
        regionShapeGamma (TauCeti.perimeter volume ⊤ R).toReal (volume.real R) := by
  have hae : R =ᵐ[volume] interior R := ae_eq_interior_of_convex hR_conv
  have h_nm : NullMeasurableSet R volume :=
    isOpen_interior.measurableSet.nullMeasurableSet.congr hae.symm
  have hvol_eq : volume R = volume (interior R) := measure_congr hae
  have hvol_pos : volume R ≠ 0 := by
    rw [hvol_eq]
    exact (isOpen_interior.measure_pos volume hR_int).ne'
  have hvol_lt_top : volume R ≠ ⊤ := hR_bdd.measure_lt_top.ne
  have hS_pos : 0 < volume.real R := ENNReal.toReal_pos hvol_pos hvol_lt_top
  have hperim_eq : TauCeti.perimeter volume ⊤ R = μHE[1] (frontier R) := by
    have h := hR_conv.perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior hR_int
    rwa [finrank_point2D] at h
  have hperim_ne_top : TauCeti.perimeter volume ⊤ R ≠ ⊤ := by
    rw [hperim_eq]
    exact (euclideanHausdorffMeasure_frontier_lt_top_of_convex hR_conv hR_bdd hR_int).ne
  have hiso := h_nm.mul_volume_real_rpow_mul_le_perimeter_toReal hvol_lt_top hvol_pos hperim_ne_top
  have hball : volume.real (Metric.ball (0 : Point2D) 1) = Real.pi := by
    rw [TauCeti.volume_real_unitBall, finrank_point2D]
    simp only [Nat.cast_ofNat]
    have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
      rw [show (2 : ℝ) / 2 + 1 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        mul_one]
    rw [hgam, div_one, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  rw [finrank_point2D, hball, Nat.cast_ofNat] at hiso
  have hrpow1 : Real.pi ^ (2 : ℝ)⁻¹ = Real.sqrt Real.pi := by
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hrpow2 : (volume.real R) ^ (1 - (2 : ℝ)⁻¹) = Real.sqrt (volume.real R) := by
    rw [show (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  rw [hrpow1, hrpow2] at hiso
  refine ⟨hS_pos, ?_⟩
  rw [regionShapeGamma_def, le_div_iff₀ (Real.sqrt_pos.mpr hS_pos)]
  exact hiso

/-- Given a bounded convex RoL $\mathcal{R} \subseteq \mathbb{R}^2$ with nonempty interior whose
spans across $\mathrm{closure}\;\mathcal{R}$ cover $m$ horizontal and $k$ vertical steps of
spacing $\delta > 0$, the boundary test-point count $n' = 2(m + k)$ is bounded above by
$\frac{2 \mathrm{perimeter}(\mathcal{R})}{\delta}$ (Lemma 5, `main.tex:566-568`). -/
theorem boundaryGridTestPoints_le_perimeter_div_delta {R : RegionOfLocalization}
    (hR_conv : Convex ℝ R) (hR_bdd : Bornology.IsBounded R) (hR_int : (interior R).Nonempty)
    (m k : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hspan_x : ∃ a ∈ closure R, ∃ b ∈ closure R, (m : ℝ) * δ ≤ |pointX b - pointX a|)
    (hspan_y : ∃ c ∈ closure R, ∃ d ∈ closure R, (k : ℝ) * δ ≤ |pointY d - pointY c|) :
    boundaryGridTestPoints m k ≤ 2 * (TauCeti.perimeter volume ⊤ R).toReal / δ := by
  have hperim :=
    two_mul_delta_max_le_perimeter_of_span hR_conv hR_bdd hR_int hspan_x hspan_y
  rw [boundaryGridTestPoints_def, le_div_iff₀ hδ]
  have hmk : (m : ℝ) + (k : ℝ) ≤ 2 * max (m : ℝ) (k : ℝ) := by
    have hm : (m : ℝ) ≤ max (m : ℝ) (k : ℝ) := le_max_left _ _
    have hk : (k : ℝ) ≤ max (m : ℝ) (k : ℝ) := le_max_right _ _
    linarith
  calc
    2 * ((m : ℝ) + (k : ℝ)) * δ ≤ 2 * (2 * max (m : ℝ) (k : ℝ)) * δ := by nlinarith
    _ = 2 * (2 * δ * max (m : ℝ) (k : ℝ)) := by ring
    _ ≤ 2 * (TauCeti.perimeter volume ⊤ R).toReal := by linarith

/-- Algebraic identity $\frac{2 l_{\mathcal{R}}}{\delta} = 2 \gamma \sqrt{n}$ connecting the
perimeter bound $\frac{2 l_{\mathcal{R}}}{\delta}$ to the shape factor
$\gamma = \frac{l_{\mathcal{R}}}{\sqrt{S_A}}$ and the radio-map test-point count
$n = \frac{S_A}{\delta^2}$ (Lemma 5, `main.tex:568`). -/
theorem two_mul_perimeter_div_delta_eq_two_mul_gamma_mul_sqrt {S_A δ : ℝ} (hS : 0 < S_A)
    (hδ : 0 < δ) (l_R : ℝ) :
    2 * l_R / δ =
      2 * regionShapeGamma l_R S_A * Real.sqrt (radioMapTestPoints S_A δ) := by
  rw [regionShapeGamma_def, radioMapTestPoints_def, Real.sqrt_div (le_of_lt hS),
    Real.sqrt_sq (le_of_lt hδ)]
  have hsqrt : Real.sqrt S_A ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hδ_ne : δ ≠ 0 := ne_of_gt hδ
  field_simp [hsqrt, hδ_ne]

/-- For any bounded convex localization region $\mathcal{R} \subseteq \mathbb{R}^2$ with nonempty
interior whose spans cover $k\delta \times m\delta$, with area $S_A = \mathrm{Vol}(\mathcal{R}) > 0$
and perimeter $l_{\mathcal{R}} = \mathrm{perimeter}(\mathcal{R})$, the boundary test-point count
$n' = 2(m + k)$ satisfies $n' \le 2\gamma\sqrt{n}$ and $2\sqrt{\pi} \le \gamma$, where
$n = \frac{S_A}{\delta^2}$ and $\gamma = \frac{l_{\mathcal{R}}}{\sqrt{S_A}}$ (Lemma 5,
`main.tex:556-569`). -/
theorem boundaryGridTestPoints_le_two_mul_gamma_mul_sqrt {R : RegionOfLocalization}
    (hR_conv : Convex ℝ R) (hR_bdd : Bornology.IsBounded R) (hR_int : (interior R).Nonempty)
    (m k : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hspan_x : ∃ a ∈ closure R, ∃ b ∈ closure R, (m : ℝ) * δ ≤ |pointX b - pointX a|)
    (hspan_y : ∃ c ∈ closure R, ∃ d ∈ closure R, (k : ℝ) * δ ≤ |pointY d - pointY c|) :
    let S_A := volume.real R
    let l_R := (TauCeti.perimeter volume ⊤ R).toReal
    let γ := regionShapeGamma l_R S_A
    2 * Real.sqrt Real.pi ≤ γ ∧
      boundaryGridTestPoints m k ≤ 2 * γ * Real.sqrt (radioMapTestPoints S_A δ) ∧
      4 * Real.sqrt Real.pi * Real.sqrt (radioMapTestPoints S_A δ) ≤
        2 * γ * Real.sqrt (radioMapTestPoints S_A δ) := by
  dsimp only
  obtain ⟨hS_pos, hiso⟩ := two_sqrt_pi_le_regionShapeGamma_of_convex hR_conv hR_bdd hR_int
  have hperim :=
    boundaryGridTestPoints_le_perimeter_div_delta hR_conv hR_bdd hR_int m k hδ hspan_x hspan_y
  rw [two_mul_perimeter_div_delta_eq_two_mul_gamma_mul_sqrt hS_pos hδ] at hperim
  refine ⟨hiso, hperim, ?_⟩
  have hsqrt_nonneg : 0 ≤ Real.sqrt (radioMapTestPoints (volume.real R) δ) := Real.sqrt_nonneg _
  nlinarith

/-- Grid-line version of Lemma 5: for any $m$ $\delta$-spaced vertical grid lines and $k$
$\delta$-spaced horizontal grid lines intersecting $\mathrm{closure}\;\mathcal{R}$ of a bounded
convex RoL $\mathcal{R}$ with nonempty interior, $n' = 2(m + k) \le 2\gamma\sqrt{n} + 4$ and
$2((m - 1) + (k - 1)) \le 2\gamma\sqrt{n}$ (`main.tex:556-569`). -/
theorem gridLines_boundaryGridTestPoints_le {R : RegionOfLocalization}
    (hR_conv : Convex ℝ R) (hR_bdd : Bornology.IsBounded R) (hR_int : (interior R).Nonempty)
    (m k : ℕ) {x₀ y₀ δ : ℝ} (hδ : 0 < δ)
    (hx_lines : ∀ i : Fin m, ∃ p ∈ closure R, pointX p = x₀ + (i : ℝ) * δ)
    (hy_lines : ∀ j : Fin k, ∃ q ∈ closure R, pointY q = y₀ + (j : ℝ) * δ) :
    let S_A := volume.real R
    let l_R := (TauCeti.perimeter volume ⊤ R).toReal
    let γ := regionShapeGamma l_R S_A
    boundaryGridTestPoints (m - 1) (k - 1) ≤ 2 * γ * Real.sqrt (radioMapTestPoints S_A δ) ∧
      boundaryGridTestPoints m k ≤ 2 * γ * Real.sqrt (radioMapTestPoints S_A δ) + 4 := by
  dsimp only
  obtain ⟨hS_pos, _⟩ := two_sqrt_pi_le_regionShapeGamma_of_convex hR_conv hR_bdd hR_int
  have hpred :=
    two_mul_pred_mul_delta_max_le_perimeter hR_conv hR_bdd hR_int hδ hx_lines hy_lines
  have hbound :
      boundaryGridTestPoints (m - 1) (k - 1) ≤
        2 * (TauCeti.perimeter volume ⊤ R).toReal / δ := by
    rw [boundaryGridTestPoints_def, le_div_iff₀ hδ]
    have hmk :
        ((m - 1 : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) ≤
          2 * max ((m - 1 : ℕ) : ℝ) ((k - 1 : ℕ) : ℝ) := by
      have hm : ((m - 1 : ℕ) : ℝ) ≤ max ((m - 1 : ℕ) : ℝ) ((k - 1 : ℕ) : ℝ) := le_max_left _ _
      have hk : ((k - 1 : ℕ) : ℝ) ≤ max ((m - 1 : ℕ) : ℝ) ((k - 1 : ℕ) : ℝ) := le_max_right _ _
      linarith
    calc
      2 * (((m - 1 : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ)) * δ ≤
          2 * (2 * max ((m - 1 : ℕ) : ℝ) ((k - 1 : ℕ) : ℝ)) * δ := by nlinarith
      _ = 2 * (2 * δ * max ((m - 1 : ℕ) : ℝ) ((k - 1 : ℕ) : ℝ)) := by ring
      _ ≤ 2 * (TauCeti.perimeter volume ⊤ R).toReal := by linarith
  rw [two_mul_perimeter_div_delta_eq_two_mul_gamma_mul_sqrt hS_pos hδ] at hbound
  refine ⟨hbound, ?_⟩
  have hm_le : (m : ℝ) ≤ ((m - 1 : ℕ) : ℝ) + 1 := by
    rcases m with _ | m'
    · simp
    · simp
  have hk_le : (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) + 1 := by
    rcases k with _ | k'
    · simp
    · simp
  rw [boundaryGridTestPoints_def] at hbound ⊢
  linarith

/-- For a circular localization region of radius $R > 0$, perimeter $l_{\mathcal{R}} = 2 \pi R$, and
area $S_A = \pi R^2$, the geometric shape factor equals $\gamma = 2 \sqrt{\pi}$ (`main.tex:568`). -/
theorem regionShapeGamma_circle {R : ℝ} (hR : 0 < R) :
    regionShapeGamma (2 * Real.pi * R) (Real.pi * R ^ 2) = 2 * Real.sqrt Real.pi := by
  rw [regionShapeGamma_def, Real.sqrt_mul (le_of_lt Real.pi_pos), Real.sqrt_sq (le_of_lt hR)]
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hpi_sqrt : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hpi_eq : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
    (Real.mul_self_sqrt (le_of_lt Real.pi_pos)).symm
  calc
    2 * Real.pi * R / (Real.sqrt Real.pi * R) =
        2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * R / (Real.sqrt Real.pi * R) := by
      rw [← hpi_eq]
    _ = 2 * Real.sqrt Real.pi * (Real.sqrt Real.pi * R) / (Real.sqrt Real.pi * R) := by ring
    _ = 2 * Real.sqrt Real.pi := mul_div_cancel_right₀ _ (mul_ne_zero hpi_sqrt hR_ne)

/-- For a square localization region of side length $a > 0$, perimeter $l_{\mathcal{R}} = 4a$, and
area $S_A = a^2$, the geometric shape factor equals $\gamma = 4$ (`main.tex:568`). -/
theorem regionShapeGamma_square {a : ℝ} (ha : 0 < a) :
    regionShapeGamma (4 * a) (a ^ 2) = 4 := by
  rw [regionShapeGamma_def, Real.sqrt_sq (le_of_lt ha), mul_div_cancel_right₀ 4 (ne_of_gt ha)]

/-! ### Asymptotic $\zeta \to 0^+$ contour recovery (Lemma 4) and joint non-vacuity witness -/

/-- Asymptotic $\zeta \to 0^+$ formulation of **Lemma 4** (`main.tex:542-547`): every effective
reflector $\mathbf{p}_s \in \mathcal{M}_s^{(\mathrm{interior}\;\mathcal{E})}$ is recovered on the
inner boundary contour $\mathcal{C}_\zeta$ for all sufficiently small $\zeta > 0$ (in the filter
$\zeta \to 0^+$, `nhdsWithin 0 (Set.Ioi 0)`). -/
theorem eventually_mem_effectiveReflectorSet_innerBoundaryContour
    {O M_s : Set Point2D} {p_b : Point2D} {E : RegionOfLocalization}
    (hM_disj : Disjoint M_s (interior E)) {p_s : Point2D}
    (hps : p_s ∈ effectiveReflectorSet O M_s p_b (interior E)) :
    ∀ᶠ ζ in nhdsWithin 0 (Set.Ioi 0),
      p_s ∈ effectiveReflectorSet O M_s p_b (innerBoundaryContour E ζ) := by
  rcases hps with ⟨hp_s, p_u, hpu_int, hlink⟩
  obtain ⟨ζ₁, hζ₁_pos, hpu_ζ₁⟩ := exists_pos_mem_innerErosionRegion_of_mem_interior hpu_int
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT hζ₁_pos) ?_
  intro ζ hζ
  have hpu_ζ : p_u ∈ innerErosionRegion E ζ :=
    innerErosionRegion_anti hζ.2.le hpu_ζ₁
  have hdisj_ζ : Disjoint M_s (innerErosionRegion E ζ) :=
    hM_disj.mono_right (innerErosionRegion_subset_interior hζ.1)
  exact effectiveReflectorSet_subset_frontier hdisj_ζ ⟨hp_s, p_u, hpu_ζ, hlink⟩

/-- Uniform threshold $\zeta_0 > 0$ for any finite set of effective reflectors in
$\mathrm{interior}\;\mathcal{E}$: moving along $\mathcal{C}_\zeta$ recovers all reflectors in $F$
simultaneously for every $\zeta \in (0, \zeta_0)$ (Lemma 4, `main.tex:542-547`). -/
theorem exists_threshold_subset_effectiveReflectorSet_innerBoundaryContour
    {O M_s : Set Point2D} {p_b : Point2D} {E : RegionOfLocalization}
    (hM_disj : Disjoint M_s (interior E)) (F : Finset Point2D)
    (hF : (F : Set Point2D) ⊆ effectiveReflectorSet O M_s p_b (interior E)) :
    ∃ ζ₀ > 0, ∀ ζ ∈ Set.Ioo 0 ζ₀,
      (F : Set Point2D) ⊆ effectiveReflectorSet O M_s p_b (innerBoundaryContour E ζ) := by
  have h_ev :
      ∀ᶠ ζ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ p_s ∈ F, p_s ∈ effectiveReflectorSet O M_s p_b (innerBoundaryContour E ζ) :=
    (Finset.eventually_all F).mpr fun p_s hp_s ↦
      eventually_mem_effectiveReflectorSet_innerBoundaryContour hM_disj (hF hp_s)
  obtain ⟨ζ₀, hζ₀_pos, h_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h_ev
  refine ⟨ζ₀, hζ₀_pos, fun ζ hζ p_s hp_s ↦ h_sub hζ p_s hp_s⟩

/-- Joint non-vacuity witness for Section III (`main.tex:495-570`): concrete bounded convex
concentric balls $\mathcal{R}_1 = B(0, 1) \subseteq \mathcal{R}_2 = B(0, 2)$ and environment
$\mathcal{E} = B(0, 3)$ with reflector $\mathbf{p}_s = (3, 0)$ outside $\mathrm{interior}\;
\mathcal{E}$ satisfy Definitions 1–4 and Lemmas 2–5 simultaneously. -/
theorem placementStrategy_nonvacuous :
    let R₁ : RegionOfLocalization := Metric.ball (0 : Point2D) 1
    let R₂ : RegionOfLocalization := Metric.ball (0 : Point2D) 2
    let E : RegionOfLocalization := Metric.ball (0 : Point2D) 3
    let O : Set Point2D := ∅
    let p_s : Point2D := point2D 3 0
    let M_s : Set Point2D := {p_s}
    let p_b : Point2D := 0
    Convex ℝ R₁ ∧ Bornology.IsBounded R₁ ∧ (interior R₁).Nonempty ∧
      (0 : Point2D) ∈ closure R₁ ∧
      Convex ℝ R₂ ∧ Disjoint M_s (closure R₂) ∧ R₁ ⊆ R₂ ∧
      Disjoint M_s (interior E) ∧
      p_s ∈ effectiveReflectorSet O M_s p_b R₁ ∧
      p_s ∈ effectiveReflectorSet O M_s p_b R₂ ∧
      p_s ∈ effectiveReflectorSet O M_s p_b (interior E) ∧
      IsTestPoint R₁ (point2D 1 0) ∧
      (∃ p_f ∈ frontier R₁,
        IsFirstOrderReflectionLink O 0 p_f p_s ∧
          let τ := (‖p_s - p_f‖ + ‖p_s‖) / (1 : ℝ)
          p_s = reflectorMap 1 τ 0 p_f) ∧
      (∀ᶠ ζ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        p_s ∈ effectiveReflectorSet O M_s p_b (innerBoundaryContour E ζ)) ∧
      (let S_A := volume.real R₁
      let l_R := (TauCeti.perimeter volume ⊤ R₁).toReal
      let γ := regionShapeGamma l_R S_A
      2 * Real.sqrt Real.pi ≤ γ ∧
        boundaryGridTestPoints 2 2 ≤ 2 * γ * Real.sqrt (radioMapTestPoints S_A (1 / 2))) := by
  dsimp only
  set R₁ : RegionOfLocalization := Metric.ball (0 : Point2D) 1
  set R₂ : RegionOfLocalization := Metric.ball (0 : Point2D) 2
  set E : RegionOfLocalization := Metric.ball (0 : Point2D) 3
  set O : Set Point2D := ∅
  set p_s : Point2D := point2D 3 0
  set M_s : Set Point2D := {p_s}
  have hR₁_conv : Convex ℝ R₁ := convex_ball 0 1
  have hR₁_bdd : Bornology.IsBounded R₁ := Metric.isBounded_ball
  have h0_R₁ : (0 : Point2D) ∈ R₁ := Metric.mem_ball_self zero_lt_one
  have hR₁_int : (interior R₁).Nonempty :=
    ⟨0, (Metric.isOpen_ball (x := (0 : Point2D)) (ε := 1)).interior_eq.symm ▸ h0_R₁⟩
  have h0_cl : (0 : Point2D) ∈ closure R₁ := subset_closure h0_R₁
  have hR₂_conv : Convex ℝ R₂ := convex_ball 0 2
  have hps_norm : ‖p_s‖ = 3 := by
    rw [norm_point2D, show (3 : ℝ) ^ 2 + 0 ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hM_disj_R₂ : Disjoint M_s (closure R₂) := by
    rw [Set.disjoint_singleton_left]
    intro hmem
    have hle := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hmem)
    rw [dist_zero_right, hps_norm] at hle
    norm_num at hle
  have hsub : R₁ ⊆ R₂ := Metric.ball_subset_ball (by norm_num)
  have hM_disj_E : Disjoint M_s (interior E) := by
    rw [Set.disjoint_singleton_left, Metric.isOpen_ball.interior_eq]
    intro hmem
    have hlt := Metric.mem_ball.mp hmem
    rw [dist_zero_right, hps_norm] at hlt
    norm_num at hlt
  have hlink0 : IsFirstOrderReflectionLink O 0 0 p_s := by
    rw [isFirstOrderReflectionLink_def]
    exact ⟨Set.disjoint_empty _, Set.disjoint_empty _⟩
  have hps_R₁ : p_s ∈ effectiveReflectorSet O M_s 0 R₁ :=
    ⟨Set.mem_singleton p_s, 0, h0_R₁, hlink0⟩
  have hps_R₂ : p_s ∈ effectiveReflectorSet O M_s 0 R₂ :=
    effectiveReflectorSet_mono hsub hps_R₁
  have h0_int_E : (0 : Point2D) ∈ interior E := by
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self (by norm_num)
  have hps_E : p_s ∈ effectiveReflectorSet O M_s 0 (interior E) :=
    ⟨Set.mem_singleton p_s, 0, h0_int_E, hlink0⟩
  have hp_t : IsTestPoint R₁ (point2D 1 0) := by
    refine isTestPoint_of_mem_frontier ?_
    rw [frontier_ball (0 : Point2D) one_ne_zero, Metric.mem_sphere, dist_zero_right, norm_point2D]
    norm_num
  have hray : p_s ∈ aoaRayLocus 0 0 := by
    rw [mem_aoaRayLocus_iff]
    refine ⟨3, by norm_num, ?_⟩
    simp [p_s]
  have hrec :=
    boundary_testPoint_recovers_effectiveReflector_of_convex hR₁_conv h0_cl
      (hM_disj_R₂.mono_right (closure_mono hsub)) one_pos hps_R₁ hray
  have hev := eventually_mem_effectiveReflectorSet_innerBoundaryContour hM_disj_E hps_E
  have hspan_x : ∃ a ∈ closure R₁, ∃ b ∈ closure R₁, (2 : ℝ) * (1 / 2) ≤ |pointX b - pointX a| := by
    refine ⟨point2D (-1 / 2) 0, ?_, point2D (1 / 2) 0, ?_, ?_⟩
    · refine subset_closure ?_
      rw [Metric.mem_ball, dist_zero_right, norm_point2D,
        show (-1 / 2 : ℝ) ^ 2 + 0 ^ 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    · refine subset_closure ?_
      rw [Metric.mem_ball, dist_zero_right, norm_point2D,
        show (1 / 2 : ℝ) ^ 2 + 0 ^ 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    · norm_num [pointX_point2D]
  have hspan_y : ∃ c ∈ closure R₁, ∃ d ∈ closure R₁, (2 : ℝ) * (1 / 2) ≤ |pointY d - pointY c| := by
    refine ⟨point2D 0 (-1 / 2), ?_, point2D 0 (1 / 2), ?_, ?_⟩
    · refine subset_closure ?_
      rw [Metric.mem_ball, dist_zero_right, norm_point2D,
        show (0 : ℝ) ^ 2 + (-1 / 2 : ℝ) ^ 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    · refine subset_closure ?_
      rw [Metric.mem_ball, dist_zero_right, norm_point2D,
        show (0 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    · norm_num [pointY_point2D]
  have hlemma5 :=
    boundaryGridTestPoints_le_two_mul_gamma_mul_sqrt hR₁_conv hR₁_bdd hR₁_int 2 2
      (by norm_num : (0 : ℝ) < 1 / 2) hspan_x hspan_y
  exact ⟨hR₁_conv, hR₁_bdd, hR₁_int, h0_cl, hR₂_conv, hM_disj_R₂, hsub, hM_disj_E,
    hps_R₁, hps_R₂, hps_E, hp_t, hrec, hev, hlemma5.1, hlemma5.2.1⟩

end Papers.arxiv_2406_00563
