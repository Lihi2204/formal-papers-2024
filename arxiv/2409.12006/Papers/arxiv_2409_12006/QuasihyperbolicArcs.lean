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

public import PaperLib.Analysis.Holder.MetricLipschitz.WeightedDistance
public import PaperLib.Topology.MetricSpace.GromovBoundary.Compactification
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.ConstantSpeed
import TauCeti.Topology.MetricSpace.Arclength.Basic
import TauCeti.Topology.Order.Interval

/-!
# Quasihyperbolic Gromov Hyperbolic Spaces, Short Arcs, and Length Maps

This module formalizes Sections 1 and 2 of Hongjun Liu, Ling Xia, and Shasha Yan,
*Quasihyperbolic metric and Gromov hyperbolic spaces I* (`arXiv:2409.12006`), on arbitrary
rectifiably connected open proper subsets $s \subsetneq M$ of a general metric space $M$:

- **Quasihyperbolic curve length, distance, and carrier (`IsRectifiablyConnected`,
  `quasihyperbolicCurveLength`, `quasihyperbolicEDist`, `quasihyperbolicDist`,
  `QuasihyperbolicPoint`)**: for an open proper subset $s \subsetneq M$ of a metric space $M$,
  the quasihyperbolic length $l_{k_s}(\gamma) = \int_0^{l(\gamma)} \delta_s(\gamma_s(t))^{-1}\,dt$
  of a rectifiable curve $\gamma : [a, b] \to s$ via its unit-speed `naturalParameterization`, the
  quasihyperbolic metric $k_s(x, y) = \inf_\gamma l_{k_s}(\gamma)$ on rectifiably connected $s$,
  and the `MetricSpace (QuasihyperbolicPoint s)` instance on which `Metric.gromovProduct`,
  `Metric.IsGromovHyperbolicWith`, `Metric.IsGromovHyperbolic`, `Metric.GromovBoundary`, and
  `Metric.GromovCompactification` apply directly.
- **Gromov sequences and boundary equivalence (`gromovSeqEquiv_iff_tendsto_diag`,
  `isGromovSeq_changeBasepoint_iff`, `gromovSeqEquiv_changeBasepoint_iff`)**: equivalence between
  single-index convergence $(x_i \mid y_i)_\omega \to \infty$ and double-index convergence
  `Metric.GromovSeqEquiv`, and basepoint independence.
- **Rectifiable topological arcs (`QuasihyperbolicArc`), $h$-short arcs
  (`IsQuasihyperbolicShortArc`), and length maps (`IsLengthMap`)**: arbitrary continuous,
  injective, rectifiable curves $\alpha : x \curvearrowright y$ in $s$, closed subarcs
  $\alpha|_{[u, v]}$, quasihyperbolic arc-length coordinates `coord` and inverse `pointAt`,
  homeomorphism `intervalHomeomorph`, subarc length additivity, forward and orientation-reversing
  length maps, and endpoint uniqueness.
- **Short-arc Gromov product estimate and subarc inheritance**:
  $k_s(x, z) - h / 2 \le (z \mid y)_x \le k_s(x, z)$ for every point $z$ on an arbitrary
  rectifiable quasihyperbolic $h$-short arc $\gamma : x \curvearrowright y$, and preservation of
  $h$-shortness on every subarc $\gamma|_{[y_1, y_2]}$.

## Main declarations

- `Papers.arxiv_2409_12006.IsRectifiablyConnected`,
  `Papers.arxiv_2409_12006.quasihyperbolicCurveLength`,
  `Papers.arxiv_2409_12006.quasihyperbolicEDist`,
  `Papers.arxiv_2409_12006.quasihyperbolicDist`,
  `Papers.arxiv_2409_12006.QuasihyperbolicPoint`: rectifiably connected open proper domains and the
  quasihyperbolic `MetricSpace` carrier on general metric spaces.
- `Papers.arxiv_2409_12006.gromovSeqEquiv_iff_tendsto_diag`: equivalence of single-index and
  double-index Gromov sequence equivalence in Gromov hyperbolic spaces.
- `Papers.arxiv_2409_12006.QuasihyperbolicArc`,
  `Papers.arxiv_2409_12006.QuasihyperbolicArc.carrier`,
  `Papers.arxiv_2409_12006.QuasihyperbolicArc.coord`,
  `Papers.arxiv_2409_12006.QuasihyperbolicArc.pointAt`,
  `Papers.arxiv_2409_12006.QuasihyperbolicArc.subarc`,
  `Papers.arxiv_2409_12006.QuasihyperbolicArc.subarcLength`: arbitrary rectifiable topological arcs
  in $(s, k_s)$ and their quasihyperbolic arc-length parametrizations.
- `Papers.arxiv_2409_12006.IsQuasihyperbolicShortArc`, `Papers.arxiv_2409_12006.IsLengthMap`,
  `Papers.arxiv_2409_12006.QuasihyperbolicArc.forwardLengthMap`,
  `Papers.arxiv_2409_12006.QuasihyperbolicArc.reverseLengthMap`: $h$-short arcs and length maps.
- `Papers.arxiv_2409_12006.IsQuasihyperbolicShortArc.dist_sub_half_le_gromovProduct`,
  `Papers.arxiv_2409_12006.QuasihyperbolicArc.gromovProduct_le_dist`,
  `Papers.arxiv_2409_12006.IsQuasihyperbolicShortArc.subarc`: Theorems 2.4 and 2.5.

## Source correspondence

Read against `main.tex` (`arXiv:2409.12006`):

- Section 1, Definition 1.1 & Definition 1.2(1)–(3) (lines 185–225):
  `QuasihyperbolicPoint`, `Metric.gromovProduct`, `Metric.IsGromovHyperbolicWith`,
  `Metric.IsGromovHyperbolic`, `Metric.IsGromovSeq`, `Metric.GromovSeqEquiv`,
  `Metric.GromovBoundary`, `Metric.GromovCompactification`, `gromovSeqEquiv_iff_tendsto_diag`
  (Definition 1.2(4)–(5) are unused; `PaperLib` uses `sup liminf` in `boundaryGromovProduct`).
- Section 1, Remark 1.3 (lines 241–245):
  `isGromovSeq_changeBasepoint_iff`, `gromovSeqEquiv_changeBasepoint_iff`,
  `Metric.equivalence_gromovSeqEquiv`.
- Section 2.1–2.2, Definitions 2.1 & 2.3 (lines 299–399):
  `IsRectifiablyConnected`, `quasihyperbolicCurveLength`, `quasihyperbolicEDist`,
  `quasihyperbolicDist`, `QuasihyperbolicArc`, `IsQuasihyperbolicShortArc`, `IsLengthMap`,
  `QuasihyperbolicArc.forwardLengthMap`, `QuasihyperbolicArc.reverseLengthMap`.
- Section 2.2, Theorem 2.4 (lines 401–441):
  `IsQuasihyperbolicShortArc.dist_sub_half_le_gromovProduct`,
  `QuasihyperbolicArc.gromovProduct_le_dist`.
- Section 2.2, Theorem 2.5 (lines 443–469):
  `IsQuasihyperbolicShortArc.subarc`.

## Formalization Notes

- The ambient space is a general `MetricSpace M` with a rectifiably connected open proper subset
  `s : Set M` (`IsOpen s`, `IsRectifiablyConnected s`, `sᶜ.Nonempty`). We use the standard metric
  geometry boundary distance `Metric.boundaryDist s x = infDist x sᶜ`, which coincides with
  `dist x (frontier s)` in normed and length spaces while remaining strictly positive on open proper
  subsets even in disconnected ambient metric spaces.
- `QuasihyperbolicArc` requires only continuity, injectivity, and bounded variation (`InjOn`,
  `ContinuousOn`, `BoundedVariationOn`) rather than piecewise-$C^1$ regularity, so Theorems 2.4 and
  2.5 hold for arbitrary rectifiable topological arcs.
-/

public section

namespace Papers.arxiv_2409_12006

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal

/-! ### Quasihyperbolic metric on rectifiably connected open subsets of general metric spaces -/

section QuasihyperbolicMetricGeneral

variable {M : Type*} [MetricSpace M]

/-- A subset $s \subseteq M$ of a metric space $M$ is **rectifiably connected** if any two points
$x, y \in s$ are joined by a continuous rectifiable curve $\gamma : [0, 1] \to s$
(Section 2.1, lines 346–347). -/
def IsRectifiablyConnected (s : Set M) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∃ γ : ℝ → M,
    ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧ MapsTo γ (Icc 0 1) s ∧
      BoundedVariationOn γ (Icc 0 1)

/-- Characterization of `IsRectifiablyConnected`. -/
theorem isRectifiablyConnected_iff (s : Set M) :
    IsRectifiablyConnected s ↔
      ∀ x ∈ s, ∀ y ∈ s, ∃ γ : ℝ → M,
        ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧ MapsTo γ (Icc 0 1) s ∧
          BoundedVariationOn γ (Icc 0 1) := by rfl

/-- The quasihyperbolic length $l_{k_s}(\gamma) = \int_0^{l(\gamma)} \delta_s(\gamma_s(t))^{-1}\,dt$
of a rectifiable curve $\gamma : [a, b] \to M$ ($a \le b$) in $s$, defined via Mathlib's unit-speed
`naturalParameterization` and totalized to $0$ when $b < a$ or $\gamma$ is not of bounded variation
on $[a, b]$ (Section 2.1, lines 323–336). -/
noncomputable def quasihyperbolicCurveLength (s : Set M) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  @ite _ (a ≤ b ∧ BoundedVariationOn γ (Icc a b)) (Classical.propDecidable _)
    (∫ t in (0 : ℝ)..(eVariationOn γ (Icc a b)).toReal,
      (Metric.boundaryDist s (naturalParameterization γ (Icc a b) a t))⁻¹)
    0

/-- Unfolding of `quasihyperbolicCurveLength` when $a \le b$ and $\gamma$ has bounded variation on
$[a, b]$. -/
theorem quasihyperbolicCurveLength_eq_integral {s : Set M} {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hbv : BoundedVariationOn γ (Icc a b)) :
    quasihyperbolicCurveLength s γ a b =
      ∫ t in (0 : ℝ)..(eVariationOn γ (Icc a b)).toReal,
        (Metric.boundaryDist s (naturalParameterization γ (Icc a b) a t))⁻¹ := by
  simp [quasihyperbolicCurveLength, hab, hbv]

/-- `quasihyperbolicCurveLength` is always nonnegative. -/
theorem quasihyperbolicCurveLength_nonneg (s : Set M) (γ : ℝ → M) (a b : ℝ) :
    0 ≤ quasihyperbolicCurveLength s γ a b := by
  dsimp [quasihyperbolicCurveLength]
  split_ifs with h
  · exact intervalIntegral.integral_nonneg ENNReal.toReal_nonneg fun t _ ↦
      inv_nonneg.mpr (Metric.boundaryDist_nonneg s _)
  · exact le_rfl

/-- A degenerate interval $[a, a]$ has zero quasihyperbolic curve length. -/
@[simp]
theorem quasihyperbolicCurveLength_self (s : Set M) (γ : ℝ → M) (a : ℝ) :
    quasihyperbolicCurveLength s γ a a = 0 := by
  dsimp [quasihyperbolicCurveLength]
  split_ifs with h
  · simp [Icc_self]
  · rfl

/-- Subinterval integral formula for `quasihyperbolicCurveLength`: for a continuous rectifiable
curve $\gamma$ on $[0, T]$, the quasihyperbolic length on $[a, b] \subseteq [0, T]$ equals the
integral of $\delta_s(\gamma_0(u))^{-1}$ over $[V_{[0, a]}(\gamma), V_{[0, b]}(\gamma)]$ along the
unit-speed `naturalParameterization` $\gamma_0$ on $[0, T]$. -/
theorem quasihyperbolicCurveLength_subinterval (s : Set M) {γ : ℝ → M} {T a b : ℝ}
    (hcont : ContinuousOn γ (Icc 0 T)) (hbv : BoundedVariationOn γ (Icc 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    quasihyperbolicCurveLength s γ a b =
      ∫ u in (variationOnFromTo γ (Icc 0 T) 0 a)..(variationOnFromTo γ (Icc 0 T) 0 b),
        (Metric.boundaryDist s (naturalParameterization γ (Icc 0 T) 0 u))⁻¹ := by
  have hT : 0 ≤ T := ha.trans (hab.trans hb)
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have hbv_ab : BoundedVariationOn γ (Icc a b) := hbv.mono hsub
  rw [quasihyperbolicCurveLength_eq_integral hab hbv_ab]
  let v : ℝ → ℝ := variationOnFromTo γ (Icc 0 T) 0
  let γ₀ : ℝ → M := naturalParameterization γ (Icc 0 T) 0
  have ha_mem : a ∈ Icc 0 T := ⟨ha, hab.trans hb⟩
  have hb_mem : b ∈ Icc 0 T := ⟨ha.trans hab, hb⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  have hlen_ab : (eVariationOn γ (Icc a b)).toReal = v b - v a := by
    have hv_diff : v b - v a = variationOnFromTo γ (Icc 0 T) a b :=
      variationOnFromTo.sub_right hbv.locallyBoundedVariationOn h0_mem hb_mem ha_mem
    rw [hv_diff, variationOnFromTo.eq_of_le _ _ hab]
    congr 2
    ext t
    exact ⟨fun ht ↦ ⟨hsub ht, ht⟩, fun ⟨_, ht⟩ ↦ ht⟩
  have hnp_eq : EqOn (fun r ↦ γ₀ (v a + r)) (naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) := by
    refine hbv_ab.eqOn_naturalParameterization (hcont.mono hsub) hab fun t ht ↦ ?_
    have ht_mem : t ∈ Icc 0 T := hsub ht
    have hv_t : variationOnFromTo γ (Icc a b) a t = v t - v a := by
      have hv_diff : v t - v a = variationOnFromTo γ (Icc 0 T) a t :=
        variationOnFromTo.sub_right hbv.locallyBoundedVariationOn h0_mem ht_mem ha_mem
      rw [hv_diff, variationOnFromTo.eq_of_le _ _ ht.1, variationOnFromTo.eq_of_le _ _ ht.1]
      congr 2
      ext x
      exact ⟨fun ⟨_, hx⟩ ↦ ⟨⟨ha.trans hx.1, hx.2.trans (ht.2.trans hb)⟩, hx⟩,
        fun ⟨_, hx⟩ ↦ ⟨⟨hx.1, hx.2.trans ht.2⟩, hx⟩⟩
    dsimp [Function.comp_def, γ₀]
    rw [hv_t, add_sub_cancel]
    exact hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo h0_mem ht_mem
  have hcongr : EqOn
      (fun t ↦ (Metric.boundaryDist s (naturalParameterization γ (Icc a b) a t))⁻¹)
      (fun t ↦ (Metric.boundaryDist s (γ₀ (v a + t)))⁻¹)
      (uIcc 0 (eVariationOn γ (Icc a b)).toReal) := by
    rw [uIcc_of_le ENNReal.toReal_nonneg]
    intro t ht
    have ht' := hnp_eq ht
    dsimp only at ht' ⊢
    rw [ht']
  rw [intervalIntegral.integral_congr hcongr, hlen_ab,
    intervalIntegral.integral_comp_add_left
      (fun u ↦ (Metric.boundaryDist s (γ₀ u))⁻¹) (v a),
    add_zero, add_sub_cancel]

/-- Additivity of `quasihyperbolicCurveLength` across an intermediate point $b \in [a, c]$. -/
theorem quasihyperbolicCurveLength_add (s : Set M) (hs : IsOpen s) (hne : sᶜ.Nonempty)
    {γ : ℝ → M} {T a b c : ℝ} (hcont : ContinuousOn γ (Icc 0 T))
    (hbv : BoundedVariationOn γ (Icc 0 T)) (hmaps : MapsTo γ (Icc 0 T) s)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ T) :
    quasihyperbolicCurveLength s γ a b + quasihyperbolicCurveLength s γ b c =
      quasihyperbolicCurveLength s γ a c := by
  have hT : 0 ≤ T := ha.trans (hab.trans (hbc.trans hc))
  let γ₀ : ℝ → M := naturalParameterization γ (Icc 0 T) 0
  let v : ℝ → ℝ := variationOnFromTo γ (Icc 0 T) 0
  let L : ℝ := (eVariationOn γ (Icc 0 T)).toReal
  have hcont_γ₀ : ContinuousOn γ₀ (Icc 0 L) :=
    (hbv.hasUnitSpeedOn_naturalParameterization hcont hT).lipschitzOnWith.continuousOn
  have hmaps_γ₀ : MapsTo γ₀ (Icc 0 L) s := by
    rw [mapsTo_iff_image_subset, hbv.image_naturalParameterization_Icc hcont hT]
    exact hmaps.image_subset
  have hcont_f : ContinuousOn (fun u ↦ (Metric.boundaryDist s (γ₀ u))⁻¹) (Icc 0 L) := by
    refine ContinuousOn.inv₀ ((Metric.continuous_boundaryDist s).comp_continuousOn hcont_γ₀) ?_
    intro u hu
    exact (Metric.boundaryDist_pos_of_isOpen hs hne (hmaps_γ₀ hu)).ne'
  have hv_mem : ∀ {t : ℝ}, t ∈ Icc 0 T → v t ∈ Icc 0 L := fun {t} ht ↦ by
    have h0_mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
    have hmon := variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn h0_mem
    have hv0 : v 0 = 0 := variationOnFromTo.self γ (Icc 0 T) 0
    have hvT : v T = L := by
      simpa [inter_self] using variationOnFromTo.eq_of_le γ (Icc 0 T) hT
    exact ⟨hv0 ▸ hmon h0_mem ht ht.1, hvT ▸ hmon ht (right_mem_Icc.mpr hT) ht.2⟩
  have hint : ∀ {p q : ℝ}, p ∈ Icc 0 T → q ∈ Icc 0 T →
      IntervalIntegrable (fun u ↦ (Metric.boundaryDist s (γ₀ u))⁻¹) volume (v p) (v q) := by
    intro p q hp hq
    exact (hcont_f.mono (uIcc_subset_Icc (hv_mem hp) (hv_mem hq))).intervalIntegrable
  rw [quasihyperbolicCurveLength_subinterval s hcont hbv ha hab (hbc.trans hc),
    quasihyperbolicCurveLength_subinterval s hcont hbv (ha.trans hab) hbc hc,
    quasihyperbolicCurveLength_subinterval s hcont hbv ha (hab.trans hbc) hc]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hint ⟨ha, (hab.trans hbc).trans hc⟩ ⟨ha.trans hab, hbc.trans hc⟩)
    (hint ⟨ha.trans hab, hbc.trans hc⟩ ⟨ha.trans (hab.trans hbc), hc⟩)

/-- Forward translation reparametrization $\tau \mapsto \gamma(a + \tau)$ preserves
`quasihyperbolicCurveLength`. -/
theorem quasihyperbolicCurveLength_comp_add_left (s : Set M) {γ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) (hbv : BoundedVariationOn γ (Icc a b)) :
    quasihyperbolicCurveLength s (fun τ ↦ γ (a + τ)) 0 (b - a) =
      quasihyperbolicCurveLength s γ a b := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  let φ : ℝ → ℝ := fun τ ↦ a + τ
  have hφ_cont : ContinuousOn φ (Icc 0 (b - a)) := (continuous_const.add continuous_id).continuousOn
  have hφ_mono : MonotoneOn φ (Icc 0 (b - a)) := fun _ _ _ _ h ↦ add_le_add_right h a
  have hφ_img : φ '' Icc 0 (b - a) = Icc a b := by
    ext t; simp only [mem_image, mem_Icc, φ]
    exact ⟨fun ⟨_, hτ, ht⟩ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
      fun ht ↦ ⟨t - a, ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩, by ring⟩⟩
  have hev : eVariationOn (γ ∘ φ) (Icc 0 (b - a)) = eVariationOn γ (Icc a b) := by
    rw [eVariationOn.comp_eq_of_monotoneOn γ φ hφ_mono, hφ_img]
  have hbv_comp : BoundedVariationOn (γ ∘ φ) (Icc 0 (b - a)) := by
    rw [BoundedVariationOn, hev]; exact hbv
  change quasihyperbolicCurveLength s (γ ∘ φ) 0 (b - a) = quasihyperbolicCurveLength s γ a b
  rw [quasihyperbolicCurveLength_eq_integral hba hbv_comp,
    quasihyperbolicCurveLength_eq_integral hab hbv]
  have hnp : EqOn (naturalParameterization (γ ∘ φ) (Icc 0 (b - a)) 0)
      (naturalParameterization γ (Icc a b) a) (Icc 0 (eVariationOn γ (Icc a b)).toReal) :=
    hbv.eqOn_naturalParameterization_comp_of_monotoneOn hcont hba hφ_cont hφ_mono
      (by simp [φ]) (by simp [φ])
  rw [hev]
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [hnp (uIcc_of_le ENNReal.toReal_nonneg ▸ ht)]

/-- Orientation reversal $\tau \mapsto \gamma(b - \tau)$ preserves `quasihyperbolicCurveLength`. -/
theorem quasihyperbolicCurveLength_comp_sub_left (s : Set M) {γ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) (hbv : BoundedVariationOn γ (Icc a b)) :
    quasihyperbolicCurveLength s (fun τ ↦ γ (b - τ)) 0 (b - a) =
      quasihyperbolicCurveLength s γ a b := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  let φ : ℝ → ℝ := fun τ ↦ b - τ
  have hφ_cont : ContinuousOn φ (Icc 0 (b - a)) := (continuous_const.sub continuous_id).continuousOn
  have hφ_anti : AntitoneOn φ (Icc 0 (b - a)) := fun _ _ _ _ h ↦ sub_le_sub_left h b
  have hφ_img : φ '' Icc 0 (b - a) = Icc a b := by
    ext t; simp only [mem_image, mem_Icc, φ]
    exact ⟨fun ⟨_, hτ, ht⟩ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩,
      fun ht ↦ ⟨b - t, ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 b⟩, by ring⟩⟩
  have hev : eVariationOn (γ ∘ φ) (Icc 0 (b - a)) = eVariationOn γ (Icc a b) := by
    rw [eVariationOn.comp_eq_of_antitoneOn γ φ hφ_anti, hφ_img]
  have hbv_comp : BoundedVariationOn (γ ∘ φ) (Icc 0 (b - a)) := by
    rw [BoundedVariationOn, hev]; exact hbv
  change quasihyperbolicCurveLength s (γ ∘ φ) 0 (b - a) = quasihyperbolicCurveLength s γ a b
  rw [quasihyperbolicCurveLength_eq_integral hba hbv_comp,
    quasihyperbolicCurveLength_eq_integral hab hbv]
  let L : ℝ := (eVariationOn γ (Icc a b)).toReal
  have hnp : EqOn (naturalParameterization (γ ∘ φ) (Icc 0 (b - a)) 0)
      (fun u ↦ naturalParameterization γ (Icc a b) a (L - u)) (Icc 0 L) :=
    hbv.eqOn_naturalParameterization_comp_of_antitoneOn hcont hba hφ_cont hφ_anti
      (by simp [φ]) (by simp [φ])
  rw [hev]
  have hcongr : EqOn
      (fun u ↦ (Metric.boundaryDist s (naturalParameterization (γ ∘ φ) (Icc 0 (b - a)) 0 u))⁻¹)
      (fun u ↦ (Metric.boundaryDist s (naturalParameterization γ (Icc a b) a (L - u)))⁻¹)
      (uIcc 0 L) := fun u hu ↦ by
    dsimp only; rw [hnp (uIcc_of_le ENNReal.toReal_nonneg ▸ hu)]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_comp_sub_left
      (fun u ↦ (Metric.boundaryDist s (naturalParameterization γ (Icc a b) a u))⁻¹) L,
    sub_zero, sub_self]

/-- Linear rescaling $\tau \mapsto \gamma(T \cdot \tau)$ onto $[0, 1]$ preserves
`quasihyperbolicCurveLength` for $T > 0$. -/
theorem quasihyperbolicCurveLength_comp_mul (s : Set M) {γ : ℝ → M} {T : ℝ}
    (hT : 0 < T) (hcont : ContinuousOn γ (Icc 0 T)) (hbv : BoundedVariationOn γ (Icc 0 T)) :
    quasihyperbolicCurveLength s (fun τ ↦ γ (T * τ)) 0 1 =
      quasihyperbolicCurveLength s γ 0 T := by
  let φ : ℝ → ℝ := fun τ ↦ T * τ
  have hφ_cont : ContinuousOn φ (Icc 0 1) := (continuous_const.mul continuous_id).continuousOn
  have hφ_mono : MonotoneOn φ (Icc 0 1) := fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h hT.le
  have hφ_img : φ '' Icc 0 1 = Icc 0 T := by
    ext t; simp only [mem_image, mem_Icc, φ]
    exact ⟨fun ⟨_, hτ, ht⟩ ↦ ⟨ht ▸ mul_nonneg hT.le hτ.1, ht ▸ mul_le_of_le_one_right hT.le hτ.2⟩,
      fun ht ↦ ⟨t / T, ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩, mul_div_cancel₀ t hT.ne'⟩⟩
  have hev : eVariationOn (γ ∘ φ) (Icc 0 1) = eVariationOn γ (Icc 0 T) := by
    rw [eVariationOn.comp_eq_of_monotoneOn γ φ hφ_mono, hφ_img]
  have hbv_comp : BoundedVariationOn (γ ∘ φ) (Icc 0 1) := by
    rw [BoundedVariationOn, hev]; exact hbv
  change quasihyperbolicCurveLength s (γ ∘ φ) 0 1 = quasihyperbolicCurveLength s γ 0 T
  rw [quasihyperbolicCurveLength_eq_integral zero_le_one hbv_comp,
    quasihyperbolicCurveLength_eq_integral hT.le hbv]
  have hnp : EqOn (naturalParameterization (γ ∘ φ) (Icc 0 1) 0)
      (naturalParameterization γ (Icc 0 T) 0) (Icc 0 (eVariationOn γ (Icc 0 T)).toReal) :=
    hbv.eqOn_naturalParameterization_comp_of_monotoneOn hcont zero_le_one hφ_cont hφ_mono
      (by simp [φ]) (by simp [φ])
  rw [hev]
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [hnp (uIcc_of_le ENNReal.toReal_nonneg ▸ ht)]

/-- Extended quasihyperbolic distance $k_s^\infty(x, y) \in [0, \infty]$ between $x, y \in M$
relative to $s \subseteq M$, defined as the infimum of `quasihyperbolicCurveLength s γ 0 1` over
all continuous rectifiable curves $\gamma : [0, 1] \to s$ joining $x$ to $y$ (Section 2.1,
lines 337–344). -/
noncomputable def quasihyperbolicEDist (s : Set M) (x y : M) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → M) (_ : γ 0 = x) (_ : γ 1 = y) (_ : ContinuousOn γ (Icc 0 1))
    (_ : BoundedVariationOn γ (Icc 0 1)) (_ : MapsTo γ (Icc 0 1) s),
    ENNReal.ofReal (quasihyperbolicCurveLength s γ 0 1)

/-- Real-valued quasihyperbolic distance $k_s(x, y) \in \mathbb{R}$ between $x, y \in M$ relative to
$s \subseteq M$. -/
noncomputable def quasihyperbolicDist (s : Set M) (x y : M) : ℝ :=
  (quasihyperbolicEDist s x y).toReal

/-- Definitional unfolding of `quasihyperbolicEDist`. -/
theorem quasihyperbolicEDist_def (s : Set M) (x y : M) :
    quasihyperbolicEDist s x y =
      ⨅ (γ : ℝ → M) (_ : γ 0 = x) (_ : γ 1 = y) (_ : ContinuousOn γ (Icc 0 1))
        (_ : BoundedVariationOn γ (Icc 0 1)) (_ : MapsTo γ (Icc 0 1) s),
        ENNReal.ofReal (quasihyperbolicCurveLength s γ 0 1) := by rfl

/-- Definitional unfolding of `quasihyperbolicDist`. -/
theorem quasihyperbolicDist_def (s : Set M) (x y : M) :
    quasihyperbolicDist s x y = (quasihyperbolicEDist s x y).toReal := by rfl

/-- Any continuous rectifiable curve $\gamma : [0, 1] \to s$ joining $x$ to $y$ bounds
`quasihyperbolicEDist s x y` from above. -/
theorem quasihyperbolicEDist_le_quasihyperbolicCurveLength {s : Set M} {x y : M} {γ : ℝ → M}
    (h0 : γ 0 = x) (h1 : γ 1 = y) (hcont : ContinuousOn γ (Icc 0 1))
    (hbv : BoundedVariationOn γ (Icc 0 1)) (hmaps : MapsTo γ (Icc 0 1) s) :
    quasihyperbolicEDist s x y ≤ ENNReal.ofReal (quasihyperbolicCurveLength s γ 0 1) :=
  iInf₂_le_of_le γ h0 <| iInf₂_le_of_le h1 hcont <| iInf₂_le hbv hmaps

/-- Any continuous rectifiable curve $\gamma : [0, 1] \to s$ joining $x$ to $y$ bounds
`quasihyperbolicDist s x y` from above. -/
theorem quasihyperbolicDist_le_quasihyperbolicCurveLength {s : Set M} {x y : M} {γ : ℝ → M}
    (h0 : γ 0 = x) (h1 : γ 1 = y) (hcont : ContinuousOn γ (Icc 0 1))
    (hbv : BoundedVariationOn γ (Icc 0 1)) (hmaps : MapsTo γ (Icc 0 1) s) :
    quasihyperbolicDist s x y ≤ quasihyperbolicCurveLength s γ 0 1 :=
  ENNReal.toReal_le_of_le_ofReal (quasihyperbolicCurveLength_nonneg s γ 0 1)
    (quasihyperbolicEDist_le_quasihyperbolicCurveLength h0 h1 hcont hbv hmaps)

/-- Existence of a rectifiable curve realizing `quasihyperbolicDist` within `h > 0`. -/
theorem exists_curve_quasihyperbolicCurveLength_lt {s : Set M}
    (hconn : IsRectifiablyConnected s) {x y : M} (hx : x ∈ s) (hy : y ∈ s)
    {h : ℝ} (hh : 0 < h) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ ContinuousOn γ (Icc 0 1) ∧
      BoundedVariationOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) s ∧
      quasihyperbolicCurveLength s γ 0 1 < quasihyperbolicDist s x y + h := by
  have hedist_lt : quasihyperbolicEDist s x y < ⊤ := by
    obtain ⟨γ, hcont, h0, h1, hmaps, hbv⟩ := hconn x hx y hy
    exact (quasihyperbolicEDist_le_quasihyperbolicCurveLength h0 h1 hcont hbv hmaps).trans_lt
      ENNReal.ofReal_lt_top
  have hlt : quasihyperbolicEDist s x y < ENNReal.ofReal (quasihyperbolicDist s x y + h) := by
    rw [quasihyperbolicDist, ENNReal.ofReal_add ENNReal.toReal_nonneg hh.le,
      ENNReal.ofReal_toReal hedist_lt.ne]
    exact ENNReal.lt_add_right hedist_lt.ne (ENNReal.ofReal_pos.mpr hh).ne'
  rw [quasihyperbolicEDist] at hlt
  obtain ⟨γ, h0, h1, hcont, hbv, hmaps, hlen⟩ := by simpa only [iInf_lt_iff] using hlt
  exact ⟨γ, h0, h1, hcont, hbv, hmaps,
    (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hh)).mp hlen⟩

/-- Package a continuous rectifiable curve $\gamma : [0, 1] \to M$ inside $s$ as a curve
$\mathbb{R} \to s$. -/
private noncomputable def toSubtypeCurve {s : Set M} (x : s) (γ : ℝ → M)
    (hmaps : MapsTo γ (Icc 0 1) s) : ℝ → s :=
  fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then ⟨γ t, hmaps ht⟩ else x

omit [MetricSpace M] in
private lemma toSubtypeCurve_eqOn {s : Set M} (x : s) (γ : ℝ → M)
    (hmaps : MapsTo γ (Icc 0 1) s) :
    EqOn (fun t ↦ (toSubtypeCurve x γ hmaps t).1) γ (Icc 0 1) :=
  fun t ht ↦ by simp [toSubtypeCurve, ht]

private lemma isRectifiableCurveJoining_toSubtypeCurve {s : Set M} {x y : s} {γ : ℝ → M}
    (hcont : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = x.1) (h1 : γ 1 = y.1)
    (hmaps : MapsTo γ (Icc 0 1) s) (hbv : BoundedVariationOn γ (Icc 0 1)) :
    PaperLib.Metric.IsRectifiableCurveJoining (toSubtypeCurve x γ hmaps) x y := by
  rw [PaperLib.Metric.isRectifiableCurveJoining_subtype_iff,
    PaperLib.Metric.isRectifiableCurveJoining_iff]
  have heq := toSubtypeCurve_eqOn x γ hmaps
  refine ⟨⟨hcont.congr heq, (heq (left_mem_Icc.mpr zero_le_one)).trans h0,
    (heq (right_mem_Icc.mpr zero_le_one)).trans h1⟩, ?_⟩
  rw [BoundedVariationOn, eVariationOn.congr heq]
  exact hbv

/-- Helper connecting `quasihyperbolicCurveLength` on $[0, 1]$ with
`PaperLib.Metric.curveWeightIntegral` on the subtype `s`. -/
private lemma quasihyperbolicCurveLength_eq_curveWeightIntegral {s : Set M} {γ : ℝ → s}
    (hcont : ContinuousOn (fun t ↦ (γ t).1) (Icc 0 1))
    (hbv : BoundedVariationOn (fun t ↦ (γ t).1) (Icc 0 1)) :
    quasihyperbolicCurveLength s (fun t ↦ (γ t).1) 0 1 =
      PaperLib.Metric.curveWeightIntegral (fun z : s ↦ (Metric.boundaryDist s z.1)⁻¹) γ := by
  have hev : eVariationOn (fun t ↦ (γ t).1) (Icc 0 1) = eVariationOn γ (Icc 0 1) := by
    change eVariationOn (Subtype.val ∘ γ) (Icc 0 1) = eVariationOn γ (Icc 0 1)
    rw [← TauCeti.eVariationOn_subtypeVal_comp]
  have hbv' : BoundedVariationOn γ (Icc 0 1) := by rw [BoundedVariationOn, ← hev]; exact hbv
  rw [quasihyperbolicCurveLength_eq_integral zero_le_one hbv,
    PaperLib.Metric.curveWeightIntegral_def, hev]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le ENNReal.toReal_nonneg] at hu
  have hcont' : ContinuousOn γ (Icc 0 1) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hcont
  obtain ⟨t, ht, hvt⟩ := (hbv'.image_variationOnFromTo_Icc hcont' zero_le_one).symm.subset hu
  have h1 : naturalParameterization (fun r ↦ (γ r).1) (Icc 0 1) 0 u = (γ t).1 := by
    have hvt' : variationOnFromTo (fun r ↦ (γ r).1) (Icc 0 1) 0 t = u := by
      have hvar : variationOnFromTo (fun r ↦ (γ r).1) (Icc 0 1) 0 t =
          variationOnFromTo γ (Icc 0 1) 0 t := by
        simp only [variationOnFromTo]
        change (if 0 ≤ t then (eVariationOn (Subtype.val ∘ γ) (Icc 0 1 ∩ Icc 0 t)).toReal
          else -(eVariationOn (Subtype.val ∘ γ) (Icc 0 1 ∩ Icc t 0)).toReal) = _
        rw [← TauCeti.eVariationOn_subtypeVal_comp, ← TauCeti.eVariationOn_subtypeVal_comp]
      rw [hvar, hvt]
    rw [← hvt']
    exact hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
      (left_mem_Icc.mpr zero_le_one) ht
  have h2 : naturalParameterization γ (Icc 0 1) 0 u = γ t := by
    rw [← hvt]
    exact hbv'.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
      (left_mem_Icc.mpr zero_le_one) ht
  rw [h1, h2]

/-- On a rectifiably connected open proper subset $s \subsetneq M$, `quasihyperbolicEDist` is finite
for all $x, y \in s$. -/
theorem quasihyperbolicEDist_lt_top {s : Set M} (hconn : IsRectifiablyConnected s)
    {x y : M} (hx : x ∈ s) (hy : y ∈ s) :
    quasihyperbolicEDist s x y < ⊤ := by
  obtain ⟨γ, hcont, h0, h1, hmaps, hbv⟩ := hconn x hx y hy
  exact (quasihyperbolicEDist_le_quasihyperbolicCurveLength h0 h1 hcont hbv hmaps).trans_lt
    ENNReal.ofReal_lt_top

/-- On a rectifiably connected open proper subset $s \subsetneq M$, `quasihyperbolicDist` coincides
with `PaperLib.Metric.weightedDist` for the boundary-distance reciprocal weight. -/
theorem quasihyperbolicDist_eq_weightedDist {s : Set M} (hconn : IsRectifiablyConnected s)
    {x y : s} :
    quasihyperbolicDist s x.1 y.1 =
      PaperLib.Metric.weightedDist (fun z : s ↦ (Metric.boundaryDist s z.1)⁻¹) x y := by
  let w : s → ℝ := fun z ↦ (Metric.boundaryDist s z.1)⁻¹
  have hw_nn : ∀ z : s, 0 ≤ w z := fun z ↦ inv_nonneg.mpr (Metric.boundaryDist_nonneg s z.1)
  have hne_curve : ∃ γ : ℝ → s, PaperLib.Metric.IsRectifiableCurveJoining γ x y := by
    obtain ⟨γ, hcont, h0, h1, hmaps, hbv⟩ := hconn x.1 x.2 y.1 y.2
    exact ⟨toSubtypeCurve x γ hmaps,
      isRectifiableCurveJoining_toSubtypeCurve hcont h0 h1 hmaps hbv⟩
  refine le_antisymm ?_ ?_
  · refine PaperLib.Metric.le_weightedDist hne_curve fun γ hγ ↦ ?_
    have hcont' : ContinuousOn (fun t ↦ (γ t).1) (Icc 0 1) :=
      continuous_subtype_val.comp_continuousOn hγ.continuousOn
    have hbv' : BoundedVariationOn (fun t ↦ (γ t).1) (Icc 0 1) := by
      rw [BoundedVariationOn]; change eVariationOn (Subtype.val ∘ γ) (Icc 0 1) ≠ ⊤
      rw [← TauCeti.eVariationOn_subtypeVal_comp]; exact hγ.boundedVariationOn
    have hle := quasihyperbolicDist_le_quasihyperbolicCurveLength (s := s)
      (congrArg Subtype.val hγ.source) (congrArg Subtype.val hγ.target)
      hcont' hbv' (fun t _ ↦ (γ t).2)
    rwa [quasihyperbolicCurveLength_eq_curveWeightIntegral hcont' hbv'] at hle
  · have hfin : quasihyperbolicEDist s x.1 y.1 ≠ ⊤ :=
      (quasihyperbolicEDist_lt_top hconn x.2 y.2).ne
    rw [quasihyperbolicDist, ← ENNReal.ofReal_le_iff_le_toReal hfin, quasihyperbolicEDist]
    refine le_iInf fun γ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ le_iInf fun hcont ↦
      le_iInf fun hbv ↦ le_iInf fun hmaps ↦ ?_
    let γ' : ℝ → s := toSubtypeCurve x γ hmaps
    have hγ' : PaperLib.Metric.IsRectifiableCurveJoining γ' x y :=
      isRectifiableCurveJoining_toSubtypeCurve hcont h0 h1 hmaps hbv
    have heq := toSubtypeCurve_eqOn x γ hmaps
    have heq_len : quasihyperbolicCurveLength s γ 0 1 =
        PaperLib.Metric.curveWeightIntegral w γ' := by
      have hcongr_len : quasihyperbolicCurveLength s γ 0 1 =
          quasihyperbolicCurveLength s (fun t ↦ (γ' t).1) 0 1 := by
        have hbv' : BoundedVariationOn (fun t ↦ (γ' t).1) (Icc 0 1) := by
          rw [BoundedVariationOn, eVariationOn.congr heq]; exact hbv
        rw [quasihyperbolicCurveLength_eq_integral zero_le_one hbv,
          quasihyperbolicCurveLength_eq_integral zero_le_one hbv', eVariationOn.congr heq]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le ENNReal.toReal_nonneg] at hu
        obtain ⟨t, ht, hvt⟩ := (hbv.image_variationOnFromTo_Icc hcont zero_le_one).symm.subset hu
        have hv' : variationOnFromTo (fun r ↦ (γ' r).1) (Icc 0 1) 0 t =
            variationOnFromTo γ (Icc 0 1) 0 t := by
          simp only [variationOnFromTo]
          rw [eVariationOn.congr (heq.mono inter_subset_left),
            eVariationOn.congr (heq.mono inter_subset_left)]
        have h1 : naturalParameterization (fun r ↦ (γ' r).1) (Icc 0 1) 0 u = (γ' t).1 := by
          rw [← hvt, ← hv']
          exact hbv'.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
            (left_mem_Icc.mpr zero_le_one) ht
        have h2 : naturalParameterization γ (Icc 0 1) 0 u = γ t := by
          rw [← hvt]
          exact hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
            (left_mem_Icc.mpr zero_le_one) ht
        have ht' : (γ' t).1 = γ t := heq ht
        rw [h1, h2, ht']
      rw [hcongr_len]
      exact quasihyperbolicCurveLength_eq_curveWeightIntegral (hcont.congr heq)
        (by rw [BoundedVariationOn, eVariationOn.congr heq]; exact hbv)
    rw [heq_len]
    exact ENNReal.ofReal_le_ofReal (PaperLib.Metric.weightedDist_le_curveWeightIntegral hw_nn hγ')

/-- Exit-time positivity bound: distinct points $x \neq y$ in an open proper subset $s \subsetneq M$
have strictly positive quasihyperbolic distance. -/
theorem quasihyperbolicDist_pos_of_ne {s : Set M} (hs : IsOpen s) (hconn : IsRectifiablyConnected s)
    (hne : sᶜ.Nonempty) {x y : M} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    0 < quasihyperbolicDist s x y := by
  let r : ℝ := Metric.boundaryDist s x
  have hr : 0 < r := Metric.boundaryDist_pos_of_isOpen hs hne hx
  let R : ℝ := min (r / 2) (dist x y / 2)
  have hR : 0 < R := lt_min (half_pos hr) (half_pos (dist_pos.mpr hxy))
  have hc_pos : 0 < R * (3 * r / 2)⁻¹ := mul_pos hR (inv_pos.mpr (by positivity))
  suffices hle : R * (3 * r / 2)⁻¹ ≤ quasihyperbolicDist s x y from hc_pos.trans_le hle
  rw [quasihyperbolicDist_eq_weightedDist hconn (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)]
  obtain ⟨γ₀, hcont', h0', h1', hmaps', hbv'⟩ := hconn x hx y hy
  have hne_curve : ∃ γ : ℝ → s, PaperLib.Metric.IsRectifiableCurveJoining γ ⟨x, hx⟩ ⟨y, hy⟩ :=
    ⟨toSubtypeCurve ⟨x, hx⟩ γ₀ hmaps',
      isRectifiableCurveJoining_toSubtypeCurve hcont' h0' h1' hmaps' hbv'⟩
  refine PaperLib.Metric.le_weightedDist hne_curve fun γ hγ ↦ ?_
  have hcont_m : ContinuousOn (fun t ↦ (γ t).1) (Icc 0 1) :=
    continuous_subtype_val.comp_continuousOn hγ.continuousOn
  have hbv_m : BoundedVariationOn (fun t ↦ (γ t).1) (Icc 0 1) := by
    rw [BoundedVariationOn]; change eVariationOn (Subtype.val ∘ γ) (Icc 0 1) ≠ ⊤
    rw [← TauCeti.eVariationOn_subtypeVal_comp]; exact hγ.boundedVariationOn
  rw [← quasihyperbolicCurveLength_eq_curveWeightIntegral hcont_m hbv_m,
    quasihyperbolicCurveLength_eq_integral zero_le_one hbv_m]
  let η : ℝ → M := naturalParameterization (fun t ↦ (γ t).1) (Icc 0 1) 0
  let L : ℝ := (eVariationOn (fun t ↦ (γ t).1) (Icc 0 1)).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hη_lip : LipschitzOnWith 1 η (Icc 0 L) :=
    (hbv_m.hasUnitSpeedOn_naturalParameterization hcont_m zero_le_one).lipschitzOnWith
  have hη_cont : ContinuousOn η (Icc 0 L) := hη_lip.continuousOn
  have hη0 : η 0 = x := by
    simpa [hγ.source] using
      hbv_m.locallyBoundedVariationOn.naturalParameterization_zero (left_mem_Icc.mpr zero_le_one)
  have hηL : η L = y := by
    simpa [hγ.target] using hbv_m.naturalParameterization_toReal_eVariationOn zero_le_one
  have hy_not : η L ∉ Metric.ball x R := by
    rw [hηL, Metric.mem_ball, dist_comm, not_lt]
    exact (min_le_right _ _).trans (half_le_self dist_nonneg)
  obtain ⟨T, hT_mem, _, hT_not, hT_clos, hT_ball⟩ :=
    Metric.isOpen_ball.exists_first_exit hη_cont (hη0 ▸ Metric.mem_ball_self hR)
      ⟨L, right_mem_Icc.mpr hL, hy_not⟩
  have hR_le_T : R ≤ T := by
    have hR_dist : R ≤ dist x (η T) := by rwa [Metric.mem_ball, dist_comm, not_lt] at hT_not
    have hη_dist : dist x (η T) ≤ T := by
      rw [← hη0]
      have h1 := hη_lip.dist_le_mul 0 (left_mem_Icc.mpr hL) T hT_mem
      simpa [Real.dist_eq, abs_of_nonneg hT_mem.1] using h1
    exact hR_dist.trans hη_dist
  have hη_maps : MapsTo η (Icc 0 L) s := by
    rw [mapsTo_iff_image_subset, hbv_m.image_naturalParameterization_Icc hcont_m zero_le_one]
    rintro _ ⟨t, _, rfl⟩; exact (γ t).2
  have hη_bd_pos : ∀ u ∈ Icc 0 L, 0 < Metric.boundaryDist s (η u) := fun u hu ↦
    Metric.boundaryDist_pos_of_isOpen hs hne (hη_maps hu)
  have hcont_inv : ContinuousOn (fun u ↦ (Metric.boundaryDist s (η u))⁻¹) (Icc 0 L) :=
    ((Metric.continuous_boundaryDist s).comp_continuousOn hη_cont).inv₀ fun u hu ↦
      (hη_bd_pos u hu).ne'
  have hint_0T : IntervalIntegrable (fun u ↦ (Metric.boundaryDist s (η u))⁻¹) volume 0 T :=
    ((uIcc_of_le hT_mem.1).symm ▸ hcont_inv.mono (Icc_subset_Icc_right hT_mem.2)).intervalIntegrable
  have hint_TL : IntervalIntegrable (fun u ↦ (Metric.boundaryDist s (η u))⁻¹) volume T L :=
    ((uIcc_of_le hT_mem.2).symm ▸ hcont_inv.mono (Icc_subset_Icc_left hT_mem.1)).intervalIntegrable
  have hlow : ∀ u ∈ Icc 0 T, (3 * r / 2)⁻¹ ≤ (Metric.boundaryDist s (η u))⁻¹ := by
    intro u hu
    have hdist_u : dist (η u) x ≤ R := by
      rcases hu.2.eq_or_lt with huT | huT
      · simpa [Metric.mem_closedBall, huT] using Metric.closure_ball_subset_closedBall hT_clos
      · exact (Metric.mem_ball.mp (hT_ball u ⟨hu.1, huT⟩)).le
    have hbd_le : Metric.boundaryDist s (η u) ≤ 3 * r / 2 := by
      have h1 := (le_abs_self _).trans (Metric.abs_boundaryDist_sub_le s (η u) x)
      have h2 : R ≤ r / 2 := min_le_left _ _
      linarith
    exact inv_anti₀ (hη_bd_pos u ⟨hu.1, hu.2.trans hT_mem.2⟩) hbd_le
  have hconst_le : ∫ _ in (0 : ℝ)..T, (3 * r / 2)⁻¹ ≤
      ∫ u in (0 : ℝ)..T, (Metric.boundaryDist s (η u))⁻¹ :=
    intervalIntegral.integral_mono_on hT_mem.1 intervalIntegrable_const hint_0T hlow
  have h0T_le_0L : ∫ u in (0 : ℝ)..T, (Metric.boundaryDist s (η u))⁻¹ ≤
      ∫ u in (0 : ℝ)..L, (Metric.boundaryDist s (η u))⁻¹ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0T hint_TL]
    exact le_add_of_nonneg_right <| intervalIntegral.integral_nonneg hT_mem.2 fun u _ ↦
      inv_nonneg.mpr (Metric.boundaryDist_nonneg s _)
  have hconst_val : ∫ _ in (0 : ℝ)..T, (3 * r / 2)⁻¹ = T * (3 * r / 2)⁻¹ := by
    simp [smul_eq_mul]; ring
  exact (mul_le_mul_of_nonneg_right hR_le_T (inv_nonneg.mpr (by positivity))).trans
    (hconst_val ▸ hconst_le.trans h0T_le_0L)

end QuasihyperbolicMetricGeneral

/-! ### Quasihyperbolic domain carrier and Gromov boundary remarks -/

section QuasihyperbolicDomain

/-- A point of a domain $s \subseteq M$ viewed as a carrier for the intrinsic quasihyperbolic
metric $k_s$. -/
@[ext]
structure QuasihyperbolicPoint {M : Type*} (s : Set M) where
  /-- The underlying point in the ambient metric space $M$. -/
  val : M
  /-- Membership of the point in the domain $s$. -/
  property : val ∈ s

/-- Canonical equivalence between `QuasihyperbolicPoint s` and the subtype `s`. -/
def QuasihyperbolicPoint.equivSubtype {M : Type*} (s : Set M) :
    QuasihyperbolicPoint s ≃ s where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The intrinsic quasihyperbolic metric space structure on `QuasihyperbolicPoint s` for any
rectifiably connected open proper subset $s \subsetneq M$ of a metric space $M$. -/
@[instance_reducible]
noncomputable def quasihyperbolicPointMetricSpace {M : Type*} [MetricSpace M]
    {s : Set M} (hs : IsOpen s) (hconn : IsRectifiablyConnected s)
    (hne : sᶜ.Nonempty) : MetricSpace (QuasihyperbolicPoint s) where
  dist x y := quasihyperbolicDist s x.val y.val
  dist_self x := by
    let x' : s := ⟨x.val, x.property⟩
    rw [quasihyperbolicDist_eq_weightedDist hconn (x := x') (y := x')]
    exact PaperLib.Metric.weightedDist_self (X := s)
      (fun z ↦ inv_nonneg.mpr (Metric.boundaryDist_nonneg s z.1)) x'
  dist_comm x y := by
    let x' : s := ⟨x.val, x.property⟩
    let y' : s := ⟨y.val, y.property⟩
    rw [quasihyperbolicDist_eq_weightedDist hconn (x := x') (y := y'),
      quasihyperbolicDist_eq_weightedDist hconn (x := y') (y := x')]
    exact PaperLib.Metric.weightedDist_comm (X := s) _ x' y'
  dist_triangle x y z := by
    let x' : s := ⟨x.val, x.property⟩
    let y' : s := ⟨y.val, y.property⟩
    let z' : s := ⟨z.val, z.property⟩
    rw [quasihyperbolicDist_eq_weightedDist hconn (x := x') (y := z'),
      quasihyperbolicDist_eq_weightedDist hconn (x := x') (y := y'),
      quasihyperbolicDist_eq_weightedDist hconn (x := y') (y := z')]
    have hw : PaperLib.Metric.IsWeight (fun w : s ↦ (Metric.boundaryDist s w.1)⁻¹) :=
      (PaperLib.Metric.isWeight_boundaryDist_subtype hs hne).inv
    have hrect : ∀ p q : s, ∃ γ : ℝ → s, PaperLib.Metric.IsRectifiableCurveJoining γ p q := by
      intro p q
      obtain ⟨γ, hcont, h0, h1, hmaps, hbv⟩ := hconn p.1 p.2 q.1 q.2
      exact ⟨toSubtypeCurve p γ hmaps,
        isRectifiableCurveJoining_toSubtypeCurve hcont h0 h1 hmaps hbv⟩
    exact PaperLib.Metric.weightedDist_triangle (X := s) hw.continuous hw.nonneg
      (hrect x' y') (hrect y' z')
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne_xy
    have hval : x.val ≠ y.val := fun heq ↦ hne_xy (QuasihyperbolicPoint.ext heq)
    exact (quasihyperbolicDist_pos_of_ne hs hconn hne x.property y.property hval).ne' h

/-- Scoped quasihyperbolic `MetricSpace` instance on `QuasihyperbolicPoint s` when the open,
rectifiably connected, proper domain hypotheses `hs`, `hconn`, and `hne` are in context. -/
noncomputable scoped instance instMetricSpaceQuasihyperbolicPoint {M : Type*} [MetricSpace M]
    {s : Set M} [hs : Fact (IsOpen s)] [hconn : Fact (IsRectifiablyConnected s)]
    [hne : Fact sᶜ.Nonempty] : MetricSpace (QuasihyperbolicPoint s) :=
  quasihyperbolicPointMetricSpace hs.out hconn.out hne.out

/-- Evaluation of the distance in `instMetricSpaceQuasihyperbolicPoint` as `quasihyperbolicDist`. -/
@[simp]
theorem dist_quasihyperbolicPoint_eq {M : Type*} [MetricSpace M]
    {s : Set M} [hs : Fact (IsOpen s)] [hconn : Fact (IsRectifiablyConnected s)]
    [hne : Fact sᶜ.Nonempty] (x y : QuasihyperbolicPoint s) :
    dist x y = quasihyperbolicDist s x.val y.val := by rfl

/-- `QuasihyperbolicPoint s` is Hausdorff under the quasihyperbolic metric. -/
theorem t2Space_quasihyperbolicPoint {M : Type*} [MetricSpace M]
    {s : Set M} [hs : Fact (IsOpen s)] [hconn : Fact (IsRectifiablyConnected s)]
    [hne : Fact sᶜ.Nonempty] :
    T2Space (QuasihyperbolicPoint s) :=
  inferInstance

end QuasihyperbolicDomain

section GromovBoundaryRemarks

variable {X : Type*} [PseudoMetricSpace X]

/-- Single-index vs double-index equivalence of Gromov sequences in a Gromov hyperbolic
pseudometric space (Section 1, Definition 1.2(2)). -/
theorem gromovSeqEquiv_iff_tendsto_diag [Metric.IsGromovHyperbolic X] {o : X} {u v : ℕ → X}
    (hu : Metric.IsGromovSeq o u) (hv : Metric.IsGromovSeq o v) :
    Metric.GromovSeqEquiv o u v ↔
      Tendsto (fun i : ℕ ↦ Metric.gromovProduct o (u i) (v i)) atTop atTop := by
  refine ⟨fun heq ↦ tendsto_atTop_atTop.mpr fun M ↦ ?_, fun hdiag M ↦ ?_⟩
  · obtain ⟨N, hN⟩ := heq M
    exact ⟨N, fun i hi ↦ hN i hi i hi⟩
  · obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
    obtain ⟨N₁, hN₁⟩ := hu (M + 2 * δ)
    obtain ⟨N₂, hN₂⟩ := hv (M + 2 * δ)
    obtain ⟨N₃, hN₃⟩ := tendsto_atTop_atTop.mp hdiag (M + 2 * δ)
    let N := max N₁ (max N₂ N₃)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm₁ : N₁ ≤ m := (le_max_left _ _).trans hm
    have hN₁' : N₁ ≤ N := le_max_left _ _
    have hn₂ : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hN₂' : N₂ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
    have hN₃' : N₃ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
    have h1 := hN₁ m hm₁ N hN₁'
    have h2 := hN₃ N hN₃'
    have h3 := hN₂ N hN₂' n hn₂
    have g1 := hδ.le_gromovProduct o (u m) (u N) (v N)
    have g2 := hδ.le_gromovProduct o (u m) (v N) (v n)
    have hm_vN : M + δ ≤ Metric.gromovProduct o (u m) (v N) := by linarith [le_min h1 h2]
    have hvN_vn : M + δ ≤ Metric.gromovProduct o (v N) (v n) := by linarith [hδ.nonneg]
    linarith [le_min hm_vN hvN_vn]

private lemma gromovSeqEquiv_imp_changeBasepoint (o o' : X) (u v : ℕ → X)
    (h : Metric.GromovSeqEquiv o u v) : Metric.GromovSeqEquiv o' u v := by
  intro M
  obtain ⟨N, hN⟩ := h (M + dist o o')
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h1 := hN m hm n hn
  rw [Metric.gromovProduct_eq] at h1
  rw [Metric.gromovProduct_eq]
  linarith [dist_triangle o o' (u m), dist_triangle o o' (v n)]

/-- Basepoint independence of `Metric.GromovSeqEquiv` (Section 1, Remark 1.3). -/
theorem gromovSeqEquiv_changeBasepoint_iff (o o' : X) (u v : ℕ → X) :
    Metric.GromovSeqEquiv o u v ↔ Metric.GromovSeqEquiv o' u v :=
  ⟨gromovSeqEquiv_imp_changeBasepoint o o' u v, gromovSeqEquiv_imp_changeBasepoint o' o u v⟩

/-- Basepoint independence of `Metric.IsGromovSeq` (Section 1, Remark 1.3). -/
theorem isGromovSeq_changeBasepoint_iff (o o' : X) (u : ℕ → X) :
    Metric.IsGromovSeq o u ↔ Metric.IsGromovSeq o' u :=
  gromovSeqEquiv_changeBasepoint_iff o o' u u

end GromovBoundaryRemarks

/-! ### Quasihyperbolic arcs, subarcs, $h$-shortness, and length maps -/

section QuasihyperbolicArcs

variable {M : Type*} [MetricSpace M]

/-- An arbitrary rectifiable topological arc $\alpha : x \curvearrowright y$ in an open proper
subset $s \subsetneq M$ of a metric space $M$, represented by a continuous injective rectifiable
curve on $[0, \mathrm{domEnd}]$ (Section 2.1–2.2). -/
structure QuasihyperbolicArc (s : Set M) (x y : QuasihyperbolicPoint s) where
  /-- Upper endpoint `domEnd ≥ 0` of the parameter interval `[0, domEnd]`. -/
  domEnd : ℝ
  /-- Nonnegativity of `domEnd`. -/
  domEnd_nonneg : 0 ≤ domEnd
  /-- Continuous injective parametrization $\gamma : \mathbb{R} \to M$ on $[0, \mathrm{domEnd}]$. -/
  param : ℝ → M
  /-- Continuity on $[0, \mathrm{domEnd}]$. -/
  continuousOn : ContinuousOn param (Icc 0 domEnd)
  /-- Rectifiability (bounded total variation) on $[0, \mathrm{domEnd}]$. -/
  boundedVariationOn : BoundedVariationOn param (Icc 0 domEnd)
  /-- Containment of the arc inside the domain $s$. -/
  mapsTo : MapsTo param (Icc 0 domEnd) s
  /-- Initial endpoint condition $\gamma(0) = x$. -/
  param_zero : param 0 = x.val
  /-- Terminal endpoint condition $\gamma(\mathrm{domEnd}) = y$. -/
  param_end : param domEnd = y.val
  /-- Injectivity on $[0, \mathrm{domEnd}]$, making the image homeomorphic to
  $[0, \mathrm{domEnd}]$. -/
  injOn : InjOn param (Icc 0 domEnd)

namespace QuasihyperbolicArc

variable {s : Set M} {x y : QuasihyperbolicPoint s}

/-- Total quasihyperbolic length $l_{k_s}(\alpha) \ge 0$ of the arc. -/
noncomputable def length (α : QuasihyperbolicArc s x y) : ℝ :=
  quasihyperbolicCurveLength s α.param 0 α.domEnd

/-- Definitional unfolding of `QuasihyperbolicArc.length`. -/
theorem length_eq (α : QuasihyperbolicArc s x y) :
    α.length = quasihyperbolicCurveLength s α.param 0 α.domEnd := by rfl

/-- Nonnegativity of the quasihyperbolic length. -/
theorem length_nonneg (α : QuasihyperbolicArc s x y) : 0 ≤ α.length :=
  quasihyperbolicCurveLength_nonneg s α.param 0 α.domEnd

/-- The underlying geometric point set of a quasihyperbolic arc $\alpha : x \curvearrowright y$
in `QuasihyperbolicPoint s`. -/
def carrier (α : QuasihyperbolicArc s x y) : Set (QuasihyperbolicPoint s) :=
  {p | p.val ∈ α.param '' Icc 0 α.domEnd}

/-- Membership characterization for `QuasihyperbolicArc.carrier`. -/
@[simp]
theorem mem_carrier_iff {α : QuasihyperbolicArc s x y} {p : QuasihyperbolicPoint s} :
    p ∈ α.carrier ↔ ∃ t ∈ Icc 0 α.domEnd, α.param t = p.val :=
  Iff.rfl

/-- The initial endpoint $x$ belongs to `α.carrier`. -/
theorem start_mem_carrier (α : QuasihyperbolicArc s x y) : x ∈ α.carrier :=
  ⟨0, left_mem_Icc.mpr α.domEnd_nonneg, α.param_zero⟩

/-- The terminal endpoint $y$ belongs to `α.carrier`. -/
theorem end_mem_carrier (α : QuasihyperbolicArc s x y) : y ∈ α.carrier :=
  ⟨α.domEnd, right_mem_Icc.mpr α.domEnd_nonneg, α.param_end⟩

/-- The unique domain parameter $t \in [0, \alpha.\mathrm{domEnd}]$ of a point
$u \in \alpha.\mathrm{carrier}$. -/
noncomputable def domCoord (α : QuasihyperbolicArc s x y) (u : α.carrier) : ℝ :=
  Classical.choose u.2

/-- Specification of `QuasihyperbolicArc.domCoord`. -/
theorem domCoord_spec (α : QuasihyperbolicArc s x y) (u : α.carrier) :
    α.domCoord u ∈ Icc 0 α.domEnd ∧ α.param (α.domCoord u) = u.1.val :=
  Classical.choose_spec u.2

theorem domCoord_nonneg (α : QuasihyperbolicArc s x y) (u : α.carrier) : 0 ≤ α.domCoord u :=
  (α.domCoord_spec u).1.1

theorem domCoord_le_domEnd (α : QuasihyperbolicArc s x y) (u : α.carrier) :
    α.domCoord u ≤ α.domEnd :=
  (α.domCoord_spec u).1.2

@[simp]
theorem param_domCoord (α : QuasihyperbolicArc s x y) (u : α.carrier) :
    α.param (α.domCoord u) = u.1.val :=
  (α.domCoord_spec u).2

theorem domCoord_eq_of_param_eq (α : QuasihyperbolicArc s x y) {u : α.carrier} {t : ℝ}
    (ht : t ∈ Icc 0 α.domEnd) (hparam : α.param t = u.1.val) :
    α.domCoord u = t :=
  α.injOn (α.domCoord_spec u).1 ht ((α.param_domCoord u).trans hparam.symm)

@[simp]
theorem domCoord_start (α : QuasihyperbolicArc s x y) :
    α.domCoord ⟨x, α.start_mem_carrier⟩ = 0 :=
  α.domCoord_eq_of_param_eq (left_mem_Icc.mpr α.domEnd_nonneg) α.param_zero

@[simp]
theorem domCoord_end (α : QuasihyperbolicArc s x y) :
    α.domCoord ⟨y, α.end_mem_carrier⟩ = α.domEnd :=
  α.domCoord_eq_of_param_eq (right_mem_Icc.mpr α.domEnd_nonneg) α.param_end

/-- The quasihyperbolic arc-length coordinate $l_{k_s}(\alpha|_{[x, u]})$ in
$[0, \alpha.\mathrm{length}]$ of a point $u \in \alpha.\mathrm{carrier}$. -/
noncomputable def coord (α : QuasihyperbolicArc s x y) (u : α.carrier) : ℝ :=
  quasihyperbolicCurveLength s α.param 0 (α.domCoord u)

/-- Definitional unfolding of `QuasihyperbolicArc.coord`. -/
theorem coord_eq (α : QuasihyperbolicArc s x y) (u : α.carrier) :
    α.coord u = quasihyperbolicCurveLength s α.param 0 (α.domCoord u) := by rfl

/-- Characterization of the quasihyperbolic arc-length coordinate from a domain parameter
$t \in [0, \alpha.\mathrm{domEnd}]$ with $\alpha.\mathrm{param}(t) = u$. -/
theorem coord_eq_of_param_eq (α : QuasihyperbolicArc s x y) {u : α.carrier} {t : ℝ}
    (ht : t ∈ Icc 0 α.domEnd) (hparam : α.param t = u.1.val) :
    α.coord u = quasihyperbolicCurveLength s α.param 0 t := by
  rw [coord_eq, α.domCoord_eq_of_param_eq ht hparam]

/-- When $\alpha.\mathrm{param}$ is parametrized by quasihyperbolic arc length from $0$, evaluating
`α.param` at `α.coord u` recovers `u.1.val`. -/
theorem param_coord (α : QuasihyperbolicArc s x y)
    (hlen : ∀ t ∈ Icc 0 α.domEnd, quasihyperbolicCurveLength s α.param 0 t = t)
    (u : α.carrier) :
    α.param (α.coord u) = u.1.val := by
  rw [coord_eq, hlen (α.domCoord u) (α.domCoord_spec u).1, α.param_domCoord]

private lemma qhLen_strictMonoOn [hs : Fact (IsOpen s)] [hne : Fact sᶜ.Nonempty]
    (α : QuasihyperbolicArc s x y) :
    StrictMonoOn (fun t ↦ quasihyperbolicCurveLength s α.param 0 t) (Icc 0 α.domEnd) ∧
      ContinuousOn (fun t ↦ quasihyperbolicCurveLength s α.param 0 t) (Icc 0 α.domEnd) := by
  let γ₀ : ℝ → M := naturalParameterization α.param (Icc 0 α.domEnd) 0
  let v : ℝ → ℝ := variationOnFromTo α.param (Icc 0 α.domEnd) 0
  let L₀ : ℝ := (eVariationOn α.param (Icc 0 α.domEnd)).toReal
  have hL₀ : 0 ≤ L₀ := ENNReal.toReal_nonneg
  have hcont_γ₀ : ContinuousOn γ₀ (Icc 0 L₀) :=
    (α.boundedVariationOn.hasUnitSpeedOn_naturalParameterization α.continuousOn
      α.domEnd_nonneg).lipschitzOnWith.continuousOn
  have hmaps_γ₀ : MapsTo γ₀ (Icc 0 L₀) s := by
    rw [mapsTo_iff_image_subset,
      α.boundedVariationOn.image_naturalParameterization_Icc α.continuousOn α.domEnd_nonneg]
    exact α.mapsTo.image_subset
  let f : ℝ → ℝ := fun u ↦ (Metric.boundaryDist s (γ₀ u))⁻¹
  have hf_cont : ContinuousOn f (Icc 0 L₀) :=
    ((Metric.continuous_boundaryDist s).comp_continuousOn hcont_γ₀).inv₀ fun u hu ↦
      (Metric.boundaryDist_pos_of_isOpen hs.out hne.out (hmaps_γ₀ hu)).ne'
  have hf_pos : ∀ u ∈ Icc 0 L₀, 0 < f u := fun u hu ↦
    inv_pos.mpr (Metric.boundaryDist_pos_of_isOpen hs.out hne.out (hmaps_γ₀ hu))
  have hv_cont : ContinuousOn v (Icc 0 α.domEnd) := fun t ht ↦
    (α.boundedVariationOn.locallyBoundedVariationOn.continuousWithinAt_variationOnFromTo_iff
      (left_mem_Icc.mpr α.domEnd_nonneg) ht).mpr (α.continuousOn t ht)
  have hv_strict : StrictMonoOn v (Icc 0 α.domEnd) :=
    α.boundedVariationOn.locallyBoundedVariationOn.strictMonoOn_variationOnFromTo
      (left_mem_Icc.mpr α.domEnd_nonneg) α.injOn
  have hv_mem : ∀ t ∈ Icc 0 α.domEnd, v t ∈ Icc 0 L₀ := fun t ht ↦ by
    have h0_mem : (0 : ℝ) ∈ Icc 0 α.domEnd := left_mem_Icc.mpr α.domEnd_nonneg
    have hmon := variationOnFromTo.monotoneOn α.boundedVariationOn.locallyBoundedVariationOn h0_mem
    have hv0 : v 0 = 0 := variationOnFromTo.self α.param (Icc 0 α.domEnd) 0
    have hvT : v α.domEnd = L₀ := by
      simpa [inter_self] using variationOnFromTo.eq_of_le α.param (Icc 0 α.domEnd) α.domEnd_nonneg
    exact ⟨hv0 ▸ hmon h0_mem ht ht.1, hvT ▸ hmon ht (right_mem_Icc.mpr α.domEnd_nonneg) ht.2⟩
  have hF_eq : EqOn (fun t ↦ quasihyperbolicCurveLength s α.param 0 t)
      (fun t ↦ ∫ u in (0 : ℝ)..(v t), f u) (Icc 0 α.domEnd) := fun t ht ↦ by
    dsimp only
    rw [quasihyperbolicCurveLength_subinterval s α.continuousOn α.boundedVariationOn
      le_rfl ht.1 ht.2]
    have hv0 : v 0 = 0 := variationOnFromTo.self α.param (Icc 0 α.domEnd) 0
    change ∫ u in v 0..v t, f u = ∫ u in (0 : ℝ)..v t, f u
    rw [hv0]
  have hint_0L : IntervalIntegrable f volume 0 L₀ := (uIcc_of_le hL₀ ▸ hf_cont).intervalIntegrable
  have hF_strict : StrictMonoOn (fun u ↦ ∫ r in (0 : ℝ)..u, f r) (Icc 0 L₀) := by
    intro u₁ hu₁ u₂ hu₂ hu12
    have h1 : IntervalIntegrable f volume 0 u₁ :=
      ((uIcc_of_le hu₁.1).symm ▸ hf_cont.mono (Icc_subset_Icc_right hu₁.2)).intervalIntegrable
    have h2 : IntervalIntegrable f volume u₁ u₂ :=
      ((uIcc_of_le hu12.le).symm ▸ hf_cont.mono (Icc_subset_Icc hu₁.1 hu₂.2)).intervalIntegrable
    dsimp only
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, lt_add_iff_pos_right]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on h2
      (fun r hr ↦ hf_pos r ⟨hu₁.1.trans hr.1.le, hr.2.le.trans hu₂.2⟩) hu12
  have hF_cont : ContinuousOn (fun u ↦ ∫ r in (0 : ℝ)..u, f r) (Icc 0 L₀) := by
    have hglob : ContinuousOn (fun u ↦ ∫ r in (0 : ℝ)..u, f r) (uIcc 0 L₀) :=
      intervalIntegral.continuousOn_primitive_interval' hint_0L left_mem_uIcc
    rwa [uIcc_of_le hL₀] at hglob
  refine ⟨fun t₁ ht₁ t₂ ht₂ ht12 ↦ ?_, (hF_cont.comp hv_cont hv_mem).congr hF_eq⟩
  rw [hF_eq ht₁, hF_eq ht₂]
  exact hF_strict (hv_mem t₁ ht₁) (hv_mem t₂ ht₂) (hv_strict ht₁ ht₂ ht12)

private noncomputable def qhInv [hs : Fact (IsOpen s)] [hne : Fact sᶜ.Nonempty]
    (α : QuasihyperbolicArc s x y) : ℝ → ℝ :=
  Classical.choose <| TauCeti.exists_continuous_projIcc_inverse α.domEnd_nonneg
    (α.qhLen_strictMonoOn).2 (α.qhLen_strictMonoOn).1
    (quasihyperbolicCurveLength_self s α.param 0) rfl

private theorem qhInv_spec [hs : Fact (IsOpen s)] [hne : Fact sᶜ.Nonempty]
    (α : QuasihyperbolicArc s x y) :
    Continuous α.qhInv ∧ (∀ r, α.qhInv r ∈ Icc 0 α.domEnd) ∧
      (∀ r, quasihyperbolicCurveLength s α.param 0 (α.qhInv r) = max 0 (min α.length r)) ∧
      ∀ t ∈ Icc 0 α.domEnd, α.qhInv (quasihyperbolicCurveLength s α.param 0 t) = t :=
  Classical.choose_spec <| TauCeti.exists_continuous_projIcc_inverse α.domEnd_nonneg
    (α.qhLen_strictMonoOn).2 (α.qhLen_strictMonoOn).1
    (quasihyperbolicCurveLength_self s α.param 0) rfl

/-- The point of `α.carrier` at quasihyperbolic arc-length coordinate
$r \in [0, \alpha.\mathrm{length}]$. -/
noncomputable def pointAt [hs : Fact (IsOpen s)] [hne : Fact sᶜ.Nonempty]
    (α : QuasihyperbolicArc s x y) (r : ℝ) (_hr : r ∈ Icc 0 α.length) : α.carrier :=
  ⟨⟨α.param (α.qhInv r), α.mapsTo (α.qhInv_spec.2.1 r)⟩, ⟨α.qhInv r, α.qhInv_spec.2.1 r, rfl⟩⟩

@[simp] theorem coord_pointAt [hs : Fact (IsOpen s)] [hne : Fact sᶜ.Nonempty]
    (α : QuasihyperbolicArc s x y) (r : ℝ) (hr : r ∈ Icc 0 α.length) :
    α.coord (α.pointAt r hr) = r := by
  dsimp [coord, pointAt]
  have hdom : α.domCoord ⟨⟨α.param (α.qhInv r), α.mapsTo (α.qhInv_spec.2.1 r)⟩,
      ⟨α.qhInv r, α.qhInv_spec.2.1 r, rfl⟩⟩ = α.qhInv r :=
    α.domCoord_eq_of_param_eq (α.qhInv_spec.2.1 r) rfl
  rw [hdom, α.qhInv_spec.2.2.1 r, min_eq_right hr.2, max_eq_right hr.1]

theorem coord_nonneg (α : QuasihyperbolicArc s x y) (u : α.carrier) : 0 ≤ α.coord u :=
  quasihyperbolicCurveLength_nonneg s α.param 0 (α.domCoord u)

theorem coord_le_length [hs : Fact (IsOpen s)] [hne : Fact sᶜ.Nonempty]
    (α : QuasihyperbolicArc s x y) (u : α.carrier) : α.coord u ≤ α.length := by
  dsimp [coord, length]
  rcases (α.domCoord_le_domEnd u).eq_or_lt with heq | hlt
  · rw [heq]
  · exact ((α.qhLen_strictMonoOn).1 (α.domCoord_spec u).1
      (right_mem_Icc.mpr α.domEnd_nonneg) hlt).le

theorem coord_spec [hs : Fact (IsOpen s)] [hne : Fact sᶜ.Nonempty]
    (α : QuasihyperbolicArc s x y) (u : α.carrier) : α.coord u ∈ Icc 0 α.length :=
  ⟨α.coord_nonneg u, α.coord_le_length u⟩

@[simp] theorem pointAt_coord [hs : Fact (IsOpen s)] [hne : Fact sᶜ.Nonempty]
    (α : QuasihyperbolicArc s x y) (u : α.carrier) :
    α.pointAt (α.coord u) (α.coord_spec u) = u := by
  refine Subtype.ext (QuasihyperbolicPoint.ext ?_)
  dsimp [pointAt, coord]
  rw [α.qhInv_spec.2.2.2 (α.domCoord u) (α.domCoord_spec u).1, α.param_domCoord]

@[simp] theorem coord_start (α : QuasihyperbolicArc s x y) :
    α.coord ⟨x, α.start_mem_carrier⟩ = 0 := by
  dsimp [coord]; rw [α.domCoord_start, quasihyperbolicCurveLength_self]

@[simp] theorem coord_end (α : QuasihyperbolicArc s x y) :
    α.coord ⟨y, α.end_mem_carrier⟩ = α.length := by dsimp [coord, length]; rw [α.domCoord_end]

@[simp] theorem pointAt_zero [hs : Fact (IsOpen s)] [hne : Fact sᶜ.Nonempty]
    (α : QuasihyperbolicArc s x y) : (α.pointAt 0 (left_mem_Icc.mpr α.length_nonneg)).1 = x := by
  have h := α.pointAt_coord ⟨x, α.start_mem_carrier⟩
  simp only [α.coord_start] at h; exact congrArg Subtype.val h

@[simp] theorem pointAt_length [hs : Fact (IsOpen s)] [hne : Fact sᶜ.Nonempty]
    (α : QuasihyperbolicArc s x y) :
    (α.pointAt α.length (right_mem_Icc.mpr α.length_nonneg)).1 = y := by
  have h := α.pointAt_coord ⟨y, α.end_mem_carrier⟩
  simp only [α.coord_end] at h; exact congrArg Subtype.val h

/-- Value in $M$ of `α.pointAt r hr` when $r$ is the quasihyperbolic arc-length coordinate of
domain parameter $t \in [0, \alpha.\mathrm{domEnd}]$. -/
theorem pointAt_val [hs : Fact (IsOpen s)] [hne : Fact sᶜ.Nonempty]
    (α : QuasihyperbolicArc s x y) {r t : ℝ} (hr : r ∈ Icc 0 α.length)
    (ht : t ∈ Icc 0 α.domEnd) (hcoord : quasihyperbolicCurveLength s α.param 0 t = r) :
    (α.pointAt r hr).1.val = α.param t := by
  have hu : (⟨α.param t, α.mapsTo ht⟩ : QuasihyperbolicPoint s) ∈ α.carrier := ⟨t, ht, rfl⟩
  let u : α.carrier := ⟨⟨α.param t, α.mapsTo ht⟩, hu⟩
  have hcu : α.coord u = r := (α.coord_eq_of_param_eq ht rfl).trans hcoord
  have hpt : α.pointAt r hr = α.pointAt (α.coord u) (α.coord_spec u) := by
    simp only [pointAt, hcu]
  rw [hpt, α.pointAt_coord u]

/-- Injectivity of `QuasihyperbolicArc.coord`. -/
theorem coord_injective [hs : Fact (IsOpen s)] [hne : Fact sᶜ.Nonempty]
    (α : QuasihyperbolicArc s x y) : Function.Injective α.coord := by
  intro u v huv
  rw [← α.pointAt_coord u, ← α.pointAt_coord v]
  exact Subtype.ext (QuasihyperbolicPoint.ext (by simp [pointAt, huv]))

/-- Order equivalence between `domCoord` and `coord` along $\alpha$. -/
theorem domCoord_le_iff_coord_le [hs : Fact (IsOpen s)] [hne : Fact sᶜ.Nonempty]
    (α : QuasihyperbolicArc s x y) {u v : α.carrier} :
    α.domCoord u ≤ α.domCoord v ↔ α.coord u ≤ α.coord v :=
  ⟨fun h ↦ (α.qhLen_strictMonoOn).1.monotoneOn (α.domCoord_spec u).1 (α.domCoord_spec v).1 h,
   fun h ↦ by
    by_contra hlt; push Not at hlt
    exact (not_le_of_gt ((α.qhLen_strictMonoOn).1 (α.domCoord_spec v).1
      (α.domCoord_spec u).1 hlt)) h⟩

/-- Quasihyperbolic length $l_{k_s}(\alpha|_{[u, v]})$ of the closed subarc of $\alpha$ between
two points $u, v \in \alpha.\mathrm{carrier}$. -/
noncomputable def subarcLength (α : QuasihyperbolicArc s x y) (u v : α.carrier) : ℝ :=
  |α.coord v - α.coord u|

/-- Definitional unfolding of `QuasihyperbolicArc.subarcLength`. -/
theorem subarcLength_def (α : QuasihyperbolicArc s x y) (u v : α.carrier) :
    α.subarcLength u v = |α.coord v - α.coord u| := by rfl

@[simp] theorem subarcLength_self (α : QuasihyperbolicArc s x y) (u : α.carrier) :
    α.subarcLength u u = 0 := by simp [subarcLength_def]

theorem subarcLength_nonneg (α : QuasihyperbolicArc s x y) (u v : α.carrier) :
    0 ≤ α.subarcLength u v := abs_nonneg _

theorem subarcLength_comm (α : QuasihyperbolicArc s x y) (u v : α.carrier) :
    α.subarcLength u v = α.subarcLength v u := abs_sub_comm _ _

theorem subarcLength_start_end (α : QuasihyperbolicArc s x y) :
    α.subarcLength ⟨x, α.start_mem_carrier⟩ ⟨y, α.end_mem_carrier⟩ = α.length := by
  simp [subarcLength_def, abs_of_nonneg α.length_nonneg]

@[simp] theorem subarcLength_start_left (α : QuasihyperbolicArc s x y) (u : α.carrier) :
    α.subarcLength ⟨x, α.start_mem_carrier⟩ u = α.coord u := by
  simp [subarcLength_def, abs_of_nonneg (α.coord_nonneg u)]

@[simp] theorem subarcLength_end_right [hs : Fact (IsOpen s)] [hne : Fact sᶜ.Nonempty]
    (α : QuasihyperbolicArc s x y) (u : α.carrier) :
    α.subarcLength u ⟨y, α.end_mem_carrier⟩ = α.length - α.coord u := by
  simp [subarcLength_def, abs_of_nonneg (sub_nonneg.mpr (α.coord_le_length u))]

/-- Difference formula for subarc lengths measured from a common base point $u$:
when $v, w$ lie on the same side of $u$ along $\alpha$,
$l_{k_s}(\alpha|_{[v, w]}) = |l_{k_s}(\alpha|_{[u, v]}) - l_{k_s}(\alpha|_{[u, w]})|$. -/
theorem subarcLength_eq_abs_sub_of_le (α : QuasihyperbolicArc s x y) {u v w : α.carrier}
    (hv : α.coord u ≤ α.coord v) (hw : α.coord u ≤ α.coord w) :
    α.subarcLength v w = |α.subarcLength u v - α.subarcLength u w| := by
  rw [subarcLength_def, subarcLength_def, subarcLength_def,
    abs_of_nonneg (sub_nonneg.mpr hv), abs_of_nonneg (sub_nonneg.mpr hw), abs_sub_comm]
  congr 1; ring

/-- Additivity of subarc length along an intermediate point $w$ between $u$ and $v$. -/
theorem subarcLength_add_of_between (α : QuasihyperbolicArc s x y) {u w v : α.carrier}
    (hw : α.coord w ∈ uIcc (α.coord u) (α.coord v)) :
    α.subarcLength u w + α.subarcLength w v = α.subarcLength u v := by
  rw [subarcLength_def, subarcLength_def, subarcLength_def]
  rcases le_total (α.coord u) (α.coord v) with huv | hvu
  · rw [uIcc_of_le huv] at hw
    rw [abs_of_nonneg (sub_nonneg.mpr hw.1), abs_of_nonneg (sub_nonneg.mpr hw.2),
      abs_of_nonneg (sub_nonneg.mpr huv)]; ring
  · rw [uIcc_of_ge hvu] at hw
    rw [abs_sub_comm (α.coord w), abs_of_nonneg (sub_nonneg.mpr hw.2),
      abs_sub_comm (α.coord v), abs_of_nonneg (sub_nonneg.mpr hw.1),
      abs_sub_comm (α.coord v), abs_of_nonneg (sub_nonneg.mpr hvu)]; ring

private lemma subarc_mem_left (α : QuasihyperbolicArc s x y) {u v : α.carrier}
    (huv : α.domCoord u ≤ α.domCoord v) {τ : ℝ} (hτ : τ ∈ Icc 0 |α.domCoord v - α.domCoord u|) :
    α.domCoord u + τ ∈ Icc 0 α.domEnd :=
  ⟨by linarith [α.domCoord_nonneg u, hτ.1],
   by linarith [α.domCoord_le_domEnd v, abs_of_nonneg (sub_nonneg.mpr huv) ▸ hτ.2]⟩

private lemma subarc_mem_right (α : QuasihyperbolicArc s x y) {u v : α.carrier}
    (huv : ¬ α.domCoord u ≤ α.domCoord v) {τ : ℝ} (hτ : τ ∈ Icc 0 |α.domCoord v - α.domCoord u|) :
    α.domCoord u - τ ∈ Icc 0 α.domEnd := by
  have hlen : α.domCoord u - α.domCoord v = |α.domCoord v - α.domCoord u| := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (not_le.mp huv).le)]
  exact ⟨by linarith [α.domCoord_nonneg v, hτ.2], by linarith [α.domCoord_le_domEnd u, hτ.1]⟩

/-- The closed subarc $\alpha|_{[u, v]} : u \curvearrowright v$ between two points
$u, v \in \alpha.\mathrm{carrier}$. -/
noncomputable def subarc (α : QuasihyperbolicArc s x y) (u v : α.carrier) :
    QuasihyperbolicArc s u.1 v.1 where
  domEnd := |α.domCoord v - α.domCoord u|
  domEnd_nonneg := abs_nonneg _
  param := fun τ ↦
    if α.domCoord u ≤ α.domCoord v then α.param (α.domCoord u + τ)
    else α.param (α.domCoord u - τ)
  continuousOn := by
    by_cases huv : α.domCoord u ≤ α.domCoord v
    · refine (α.continuousOn.comp (continuous_const.add continuous_id).continuousOn
        fun τ hτ ↦ α.subarc_mem_left huv hτ).congr fun τ _ ↦ by simp [huv]
    · refine (α.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
        fun τ hτ ↦ α.subarc_mem_right huv hτ).congr fun τ _ ↦ by simp [huv]
  boundedVariationOn := by
    rw [BoundedVariationOn]
    by_cases huv : α.domCoord u ≤ α.domCoord v
    · have hcongr : EqOn (fun τ ↦ if α.domCoord u ≤ α.domCoord v then α.param (α.domCoord u + τ)
          else α.param (α.domCoord u - τ)) (α.param ∘ fun τ ↦ α.domCoord u + τ)
          (Icc 0 |α.domCoord v - α.domCoord u|) := fun τ _ ↦ by simp [huv]
      rw [eVariationOn.congr hcongr, eVariationOn.comp_eq_of_monotoneOn α.param _
        fun _ _ _ _ h ↦ add_le_add_right h _]
      exact ne_top_of_le_ne_top α.boundedVariationOn
        (eVariationOn.mono _ fun _ ⟨τ, hτ, ht⟩ ↦ ht ▸ α.subarc_mem_left huv hτ)
    · have hcongr : EqOn (fun τ ↦ if α.domCoord u ≤ α.domCoord v then α.param (α.domCoord u + τ)
          else α.param (α.domCoord u - τ)) (α.param ∘ fun τ ↦ α.domCoord u - τ)
          (Icc 0 |α.domCoord v - α.domCoord u|) := fun τ _ ↦ by simp [huv]
      rw [eVariationOn.congr hcongr, eVariationOn.comp_eq_of_antitoneOn α.param _
        fun _ _ _ _ h ↦ sub_le_sub_left h _]
      exact ne_top_of_le_ne_top α.boundedVariationOn
        (eVariationOn.mono _ fun _ ⟨τ, hτ, ht⟩ ↦ ht ▸ α.subarc_mem_right huv hτ)
  mapsTo := fun τ hτ ↦ by
    by_cases huv : α.domCoord u ≤ α.domCoord v
    · simpa [huv] using α.mapsTo (α.subarc_mem_left huv hτ)
    · simpa [huv] using α.mapsTo (α.subarc_mem_right huv hτ)
  param_zero := by split_ifs <;> simp
  param_end := by
    by_cases huv : α.domCoord u ≤ α.domCoord v
    · simp [huv, abs_of_nonneg (sub_nonneg.mpr huv)]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (not_le.mp huv).le)]; simp [huv]
  injOn := fun τ₁ hτ₁ τ₂ hτ₂ heq ↦ by
    by_cases huv : α.domCoord u ≤ α.domCoord v
    · simp only [huv, ↓reduceIte] at heq
      linarith [α.injOn (α.subarc_mem_left huv hτ₁) (α.subarc_mem_left huv hτ₂) heq]
    · simp only [huv, ↓reduceIte] at heq
      linarith [α.injOn (α.subarc_mem_right huv hτ₁) (α.subarc_mem_right huv hτ₂) heq]

@[simp]
theorem domEnd_subarc (α : QuasihyperbolicArc s x y) (u v : α.carrier) :
    (α.subarc u v).domEnd = |α.domCoord v - α.domCoord u| := by rfl

theorem param_subarc (α : QuasihyperbolicArc s x y) (u v : α.carrier) (τ : ℝ) :
    (α.subarc u v).param τ =
      if α.domCoord u ≤ α.domCoord v then α.param (α.domCoord u + τ)
      else α.param (α.domCoord u - τ) := by rfl

@[simp]
theorem length_subarc [hs : Fact (IsOpen s)] [hne : Fact sᶜ.Nonempty]
    (α : QuasihyperbolicArc s x y) (u v : α.carrier) :
    (α.subarc u v).length = α.subarcLength u v := by
  dsimp [length, subarc, subarcLength, coord]
  by_cases huv : α.domCoord u ≤ α.domCoord v
  · have hlen : |α.domCoord v - α.domCoord u| = α.domCoord v - α.domCoord u :=
      abs_of_nonneg (sub_nonneg.mpr huv)
    have hcongr : (fun τ ↦ if α.domCoord u ≤ α.domCoord v then α.param (α.domCoord u + τ)
        else α.param (α.domCoord u - τ)) = fun τ ↦ α.param (α.domCoord u + τ) :=
      funext fun τ ↦ ite_eq_left huv
    rw [hlen, hcongr, quasihyperbolicCurveLength_comp_add_left s huv
      (α.continuousOn.mono (Icc_subset_Icc (α.domCoord_nonneg u) (α.domCoord_le_domEnd v)))
      (α.boundedVariationOn.mono (Icc_subset_Icc (α.domCoord_nonneg u) (α.domCoord_le_domEnd v)))]
    have hadd := quasihyperbolicCurveLength_add s hs.out hne.out α.continuousOn α.boundedVariationOn
      α.mapsTo le_rfl (α.domCoord_nonneg u) huv (α.domCoord_le_domEnd v)
    have hle : quasihyperbolicCurveLength s α.param 0 (α.domCoord u) ≤
        quasihyperbolicCurveLength s α.param 0 (α.domCoord v) := by
      linarith [quasihyperbolicCurveLength_nonneg s α.param (α.domCoord u) (α.domCoord v)]
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
  · push Not at huv
    have hlen : |α.domCoord v - α.domCoord u| = α.domCoord u - α.domCoord v := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv.le)]
    have hcongr : (fun τ ↦ if α.domCoord u ≤ α.domCoord v then α.param (α.domCoord u + τ)
        else α.param (α.domCoord u - τ)) = fun τ ↦ α.param (α.domCoord u - τ) :=
      funext fun τ ↦ ite_eq_right (not_le.mpr huv)
    rw [hlen, hcongr, quasihyperbolicCurveLength_comp_sub_left s huv.le
      (α.continuousOn.mono (Icc_subset_Icc (α.domCoord_nonneg v) (α.domCoord_le_domEnd u)))
      (α.boundedVariationOn.mono (Icc_subset_Icc (α.domCoord_nonneg v) (α.domCoord_le_domEnd u)))]
    have hadd := quasihyperbolicCurveLength_add s hs.out hne.out α.continuousOn α.boundedVariationOn
      α.mapsTo le_rfl (α.domCoord_nonneg v) huv.le (α.domCoord_le_domEnd u)
    have hle : quasihyperbolicCurveLength s α.param 0 (α.domCoord v) ≤
        quasihyperbolicCurveLength s α.param 0 (α.domCoord u) := by
      linarith [quasihyperbolicCurveLength_nonneg s α.param (α.domCoord v) (α.domCoord u)]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; linarith

/-- The quasihyperbolic distance between the endpoints of any arc $\alpha : x \curvearrowright y$
is bounded above by $\alpha.\mathrm{length}$. -/
theorem dist_endpoints_le_length [hs : Fact (IsOpen s)] [hconn : Fact (IsRectifiablyConnected s)]
    [hne : Fact sᶜ.Nonempty] (α : QuasihyperbolicArc s x y) :
    dist x y ≤ α.length := by
  rw [dist_quasihyperbolicPoint_eq]
  rcases α.domEnd_nonneg.eq_or_lt with h0 | hpos
  · have hxy : x.val = y.val := by rw [← α.param_zero, ← α.param_end, ← h0]
    rw [hxy, ← dist_quasihyperbolicPoint_eq y y, dist_self]; exact α.length_nonneg
  · let γ : ℝ → M := fun τ ↦ α.param (α.domEnd * τ)
    have hφ_maps : MapsTo (fun τ : ℝ ↦ α.domEnd * τ) (Icc 0 1) (Icc 0 α.domEnd) := fun τ hτ ↦
      ⟨mul_nonneg hpos.le hτ.1, mul_le_of_le_one_right hpos.le hτ.2⟩
    have hγ_cont : ContinuousOn γ (Icc 0 1) :=
      α.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hφ_maps
    have hγ_bv : BoundedVariationOn γ (Icc 0 1) := by
      rw [BoundedVariationOn]
      have hmono : MonotoneOn (fun τ : ℝ ↦ α.domEnd * τ) (Icc 0 1) :=
        fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h hpos.le
      change eVariationOn (α.param ∘ fun τ : ℝ ↦ α.domEnd * τ) (Icc 0 1) ≠ ∞
      rw [eVariationOn.comp_eq_of_monotoneOn α.param _ hmono]
      exact ne_top_of_le_ne_top α.boundedVariationOn
        (eVariationOn.mono _ fun _ ⟨τ, hτ, ht⟩ ↦ ht ▸ hφ_maps hτ)
    have hγ_maps : MapsTo γ (Icc 0 1) s := fun τ hτ ↦ α.mapsTo (hφ_maps hτ)
    have hlen : quasihyperbolicCurveLength s γ 0 1 = α.length :=
      quasihyperbolicCurveLength_comp_mul s hpos α.continuousOn α.boundedVariationOn
    exact (quasihyperbolicDist_le_quasihyperbolicCurveLength
      (by simp [γ, α.param_zero]) (by simp [γ, α.param_end]) hγ_cont hγ_bv hγ_maps).trans_eq hlen

/-- The quasihyperbolic distance between any two points $u, v \in \alpha.\mathrm{carrier}$ is
bounded above by the subarc length $l_{k_s}(\alpha|_{[u, v]})$. -/
theorem dist_le_subarcLength [hs : Fact (IsOpen s)] [hconn : Fact (IsRectifiablyConnected s)]
    [hne : Fact sᶜ.Nonempty] (α : QuasihyperbolicArc s x y) (u v : α.carrier) :
    dist u.1 v.1 ≤ α.subarcLength u v := by
  rw [← α.length_subarc u v]; exact (α.subarc u v).dist_endpoints_le_length

/-- Canonical homeomorphism $[0, \alpha.\mathrm{length}] \simeq_t \alpha.\mathrm{carrier}$
witnessing that $\alpha.\mathrm{carrier}$ is a topological arc in
`(QuasihyperbolicPoint s, k_s)`. -/
noncomputable def intervalHomeomorph [hs : Fact (IsOpen s)]
    [hconn : Fact (IsRectifiablyConnected s)] [hne : Fact sᶜ.Nonempty]
    (α : QuasihyperbolicArc s x y) :
    Icc 0 α.length ≃ₜ α.carrier :=
  have hlip : LipschitzWith 1 (fun t : Icc 0 α.length ↦ α.pointAt t.1 t.2) := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    simp only [NNReal.coe_one, one_mul, Subtype.dist_eq]
    refine (α.dist_le_subarcLength (α.pointAt t₁.1 t₁.2) (α.pointAt t₂.1 t₂.2)).trans_eq ?_
    simp [subarcLength_def, Real.dist_eq, abs_sub_comm]
  have hbij : Function.Bijective fun t : Icc 0 α.length ↦ α.pointAt t.1 t.2 :=
    ⟨fun t₁ t₂ h ↦ Subtype.ext <| by simpa using congrArg α.coord h,
     fun u ↦ ⟨⟨α.coord u, α.coord_spec u⟩, α.pointAt_coord u⟩⟩
  hlip.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)

attribute [nolint defsWithUnderscore] domEnd param length carrier domCoord coord pointAt
  subarcLength subarc intervalHomeomorph

end QuasihyperbolicArc

end QuasihyperbolicArcs

/-! ### Quasihyperbolic $h$-short arcs and length maps (Definitions 2.1 & 2.3) -/

section ShortArcsAndLengthMaps

variable {M : Type*} [MetricSpace M] {s : Set M}

/-- An arc $\gamma : x \curvearrowright y$ is a **quasihyperbolic $h$-short arc** ($h \ge 0$) if
$l_{k_s}(\gamma) \le k_s(x, y) + h$ (Section 2.2, Definition 2.1). -/
def IsQuasihyperbolicShortArc [hs : Fact (IsOpen s)] [hconn : Fact (IsRectifiablyConnected s)]
    [hne : Fact sᶜ.Nonempty] {x y : QuasihyperbolicPoint s}
    (γ : QuasihyperbolicArc s x y) (h : ℝ) : Prop :=
  0 ≤ h ∧ γ.length ≤ dist x y + h

/-- Definitional unfolding of `IsQuasihyperbolicShortArc`. -/
theorem isQuasihyperbolicShortArc_def [hs : Fact (IsOpen s)]
    [hconn : Fact (IsRectifiablyConnected s)] [hne : Fact sᶜ.Nonempty]
    {x y : QuasihyperbolicPoint s} (γ : QuasihyperbolicArc s x y) (h : ℝ) :
    IsQuasihyperbolicShortArc γ h = (0 ≤ h ∧ γ.length ≤ dist x y + h) := by rfl

/-- Characterization of `IsQuasihyperbolicShortArc`. -/
@[simp]
theorem isQuasihyperbolicShortArc_iff [hs : Fact (IsOpen s)]
    [hconn : Fact (IsRectifiablyConnected s)] [hne : Fact sᶜ.Nonempty]
    {x y : QuasihyperbolicPoint s} {γ : QuasihyperbolicArc s x y} {h : ℝ} :
    IsQuasihyperbolicShortArc γ h ↔ 0 ≤ h ∧ γ.length ≤ dist x y + h := by rfl

theorem IsQuasihyperbolicShortArc.nonneg [hs : Fact (IsOpen s)]
    [hconn : Fact (IsRectifiablyConnected s)] [hne : Fact sᶜ.Nonempty]
    {x y : QuasihyperbolicPoint s} {γ : QuasihyperbolicArc s x y} {h : ℝ}
    (hγ : IsQuasihyperbolicShortArc γ h) : 0 ≤ h := hγ.1

theorem IsQuasihyperbolicShortArc.length_le [hs : Fact (IsOpen s)]
    [hconn : Fact (IsRectifiablyConnected s)] [hne : Fact sᶜ.Nonempty]
    {x y : QuasihyperbolicPoint s} {γ : QuasihyperbolicArc s x y} {h : ℝ}
    (hγ : IsQuasihyperbolicShortArc γ h) : γ.length ≤ dist x y + h := hγ.2

/-- A map $f : \alpha \to \beta$ between rectifiable arcs is a **length map** if
$l_{k_s}(\beta|_{[f(u), f(v)]}) = l_{k_s}(\alpha|_{[u, v]})$ for all $u, v \in \alpha$
(Section 2.2, Definition 2.3). -/
def IsLengthMap {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (f : α.carrier → β.carrier) : Prop :=
  ∀ u v : α.carrier, β.subarcLength (f u) (f v) = α.subarcLength u v

/-- Definitional unfolding of `IsLengthMap`. -/
theorem isLengthMap_def {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (f : α.carrier → β.carrier) :
    IsLengthMap α β f = ∀ u v : α.carrier, β.subarcLength (f u) (f v) = α.subarcLength u v := by rfl

/-- The identity map on an arc is a length map. -/
theorem IsLengthMap.id {x y : QuasihyperbolicPoint s} (α : QuasihyperbolicArc s x y) :
    IsLengthMap α α id := fun _ _ ↦ rfl

/-- Composition of length maps is a length map. -/
theorem IsLengthMap.comp {x₁ y₁ x₂ y₂ x₃ y₃ : QuasihyperbolicPoint s}
    {α : QuasihyperbolicArc s x₁ y₁} {β : QuasihyperbolicArc s x₂ y₂}
    {γ : QuasihyperbolicArc s x₃ y₃} {f : α.carrier → β.carrier} {g : β.carrier → γ.carrier}
    (hf : IsLengthMap α β f) (hg : IsLengthMap β γ g) :
    IsLengthMap α γ (g ∘ f) := fun u v ↦ (hg (f u) (f v)).trans (hf u v)

/-- Canonical orientation-preserving length map $f : \alpha \to \beta$ fixing initial endpoints
when $\alpha.\mathrm{length} \le \beta.\mathrm{length}$. -/
noncomputable def QuasihyperbolicArc.forwardLengthMap [hs : Fact (IsOpen s)]
    [hne : Fact sᶜ.Nonempty] {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length ≤ β.length) (u : α.carrier) : β.carrier :=
  β.pointAt (α.coord u) ⟨α.coord_nonneg u, (α.coord_le_length u).trans hlen⟩

@[simp] theorem QuasihyperbolicArc.coord_forwardLengthMap [hs : Fact (IsOpen s)]
    [hne : Fact sᶜ.Nonempty] {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length ≤ β.length) (u : α.carrier) :
    β.coord (α.forwardLengthMap β hlen u) = α.coord u := β.coord_pointAt _ _

@[simp] theorem QuasihyperbolicArc.forwardLengthMap_start [hs : Fact (IsOpen s)]
    [hne : Fact sᶜ.Nonempty] {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length ≤ β.length) :
    (α.forwardLengthMap β hlen ⟨x₁, α.start_mem_carrier⟩).1 = x₂ :=
  QuasihyperbolicPoint.ext (by simp [QuasihyperbolicArc.forwardLengthMap])

@[simp] theorem QuasihyperbolicArc.forwardLengthMap_end_of_eq [hs : Fact (IsOpen s)]
    [hne : Fact sᶜ.Nonempty] {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length = β.length) :
    (α.forwardLengthMap β hlen.le ⟨y₁, α.end_mem_carrier⟩).1 = y₂ :=
  QuasihyperbolicPoint.ext (by simp [QuasihyperbolicArc.forwardLengthMap, hlen])

theorem QuasihyperbolicArc.isLengthMap_forwardLengthMap [hs : Fact (IsOpen s)]
    [hne : Fact sᶜ.Nonempty] {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length ≤ β.length) :
    IsLengthMap α β (α.forwardLengthMap β hlen) :=
  fun _ _ ↦ by simp [QuasihyperbolicArc.subarcLength_def]

/-- Canonical orientation-reversing length map $\psi : \alpha \to \beta$ between arcs of equal
length $\alpha.\mathrm{length} = \beta.\mathrm{length}$, sending $x_1 \mapsto y_2$ and
$y_1 \mapsto x_2$. -/
noncomputable def QuasihyperbolicArc.reverseLengthMap [hs : Fact (IsOpen s)]
    [hne : Fact sᶜ.Nonempty] {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length = β.length) (u : α.carrier) : β.carrier :=
  β.pointAt (β.length - α.coord u)
    ⟨sub_nonneg.mpr (hlen ▸ α.coord_le_length u), sub_le_self _ (α.coord_nonneg u)⟩

@[simp] theorem QuasihyperbolicArc.coord_reverseLengthMap [hs : Fact (IsOpen s)]
    [hne : Fact sᶜ.Nonempty] {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length = β.length) (u : α.carrier) :
    β.coord (α.reverseLengthMap β hlen u) = β.length - α.coord u := β.coord_pointAt _ _

@[simp] theorem QuasihyperbolicArc.reverseLengthMap_start [hs : Fact (IsOpen s)]
    [hne : Fact sᶜ.Nonempty] {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length = β.length) :
    (α.reverseLengthMap β hlen ⟨x₁, α.start_mem_carrier⟩).1 = y₂ :=
  QuasihyperbolicPoint.ext (by simp [QuasihyperbolicArc.reverseLengthMap])

@[simp] theorem QuasihyperbolicArc.reverseLengthMap_end [hs : Fact (IsOpen s)]
    [hne : Fact sᶜ.Nonempty] {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length = β.length) :
    (α.reverseLengthMap β hlen ⟨y₁, α.end_mem_carrier⟩).1 = x₂ :=
  QuasihyperbolicPoint.ext (by simp [QuasihyperbolicArc.reverseLengthMap, hlen])

theorem QuasihyperbolicArc.isLengthMap_reverseLengthMap [hs : Fact (IsOpen s)]
    [hne : Fact sᶜ.Nonempty] {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length = β.length) :
    IsLengthMap α β (α.reverseLengthMap β hlen) := fun _ _ ↦ by
  simp only [QuasihyperbolicArc.subarcLength_def, QuasihyperbolicArc.coord_reverseLengthMap]
  rw [abs_sub_comm]; congr 1; ring

/-- Any length map $f : \alpha \to \beta$ sending the initial endpoint $x_1$ of $\alpha$ to the
initial endpoint $x_2$ of $\beta$ preserves arc-length coordinates (`β.coord (f u) = α.coord u`). -/
theorem IsLengthMap.coord_eq_of_map_start {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    {α : QuasihyperbolicArc s x₁ y₁} {β : QuasihyperbolicArc s x₂ y₂}
    {f : α.carrier → β.carrier} (hf : IsLengthMap α β f)
    (hf0 : (f ⟨x₁, α.start_mem_carrier⟩).1 = x₂) (u : α.carrier) :
    β.coord (f u) = α.coord u := by
  have h0 : f ⟨x₁, α.start_mem_carrier⟩ = ⟨x₂, β.start_mem_carrier⟩ := Subtype.ext hf0
  have hlen := hf ⟨x₁, α.start_mem_carrier⟩ u
  rwa [h0, β.subarcLength_start_left, α.subarcLength_start_left] at hlen

/-- Any length map $f : \alpha \to \beta$ sending the terminal endpoint $y_1$ of $\alpha$ to the
terminal endpoint $y_2$ of $\beta$ preserves complementary arc-length coordinates
`β.length - β.coord (f u) = α.length - α.coord u`. -/
theorem IsLengthMap.length_sub_coord_eq_of_map_end [hs : Fact (IsOpen s)] [hne : Fact sᶜ.Nonempty]
    {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    {α : QuasihyperbolicArc s x₁ y₁} {β : QuasihyperbolicArc s x₂ y₂}
    {f : α.carrier → β.carrier} (hf : IsLengthMap α β f)
    (hf1 : (f ⟨y₁, α.end_mem_carrier⟩).1 = y₂) (u : α.carrier) :
    β.length - β.coord (f u) = α.length - α.coord u := by
  have h1 : f ⟨y₁, α.end_mem_carrier⟩ = ⟨y₂, β.end_mem_carrier⟩ := Subtype.ext hf1
  have hlen := hf u ⟨y₁, α.end_mem_carrier⟩
  rwa [h1, β.subarcLength_end_right, α.subarcLength_end_right] at hlen

end ShortArcsAndLengthMaps

/-! ### Theorems 2.4 and 2.5 -/

section ShortArcProperties

variable {M : Type*} [MetricSpace M] {s : Set M}
variable [hs : Fact (IsOpen s)] [hconn : Fact (IsRectifiablyConnected s)] [hne : Fact sᶜ.Nonempty]

/-- **Theorem 2.4 (lower bound)**: for every point $z$ on a quasihyperbolic
$h$-short arc $\gamma : x \curvearrowright y$,
$k_s(x, z) - h / 2 \le (z \mid y)_x$. -/
theorem IsQuasihyperbolicShortArc.dist_sub_half_le_gromovProduct
    {x y : QuasihyperbolicPoint s} {γ : QuasihyperbolicArc s x y} {h : ℝ}
    (hγ : IsQuasihyperbolicShortArc γ h) (z : γ.carrier) :
    dist x z.1 - h / 2 ≤ Metric.gromovProduct x z.1 y := by
  have h1 := γ.dist_le_subarcLength ⟨x, γ.start_mem_carrier⟩ z
  have h2 := γ.dist_le_subarcLength z ⟨y, γ.end_mem_carrier⟩
  have hadd : γ.subarcLength ⟨x, γ.start_mem_carrier⟩ z +
      γ.subarcLength z ⟨y, γ.end_mem_carrier⟩ = γ.length := by
    rw [γ.subarcLength_start_left, γ.subarcLength_end_right]; ring
  rw [Metric.gromovProduct_eq]; linarith [hγ.length_le]

/-- **Theorem 2.4 (upper bound)**: for every point $z$ on an arc
$\gamma : x \curvearrowright y$, $(z \mid y)_x \le k_s(x, z)$. -/
theorem QuasihyperbolicArc.gromovProduct_le_dist
    {x y : QuasihyperbolicPoint s} (γ : QuasihyperbolicArc s x y) (z : γ.carrier) :
    Metric.gromovProduct x z.1 y ≤ dist x z.1 := Metric.gromovProduct_le_dist_left x z.1 y

/-- **Theorem 2.5**: every closed subarc $\gamma|_{[y_1, y_2]}$ of a
quasihyperbolic $h$-short arc $\gamma : p \curvearrowright q$ is a quasihyperbolic $h$-short
arc. -/
theorem IsQuasihyperbolicShortArc.subarc
    {p q : QuasihyperbolicPoint s} {γ : QuasihyperbolicArc s p q} {h : ℝ}
    (hγ : IsQuasihyperbolicShortArc γ h) (y₁ y₂ : γ.carrier) :
    IsQuasihyperbolicShortArc (γ.subarc y₁ y₂) h := by
  refine ⟨hγ.nonneg, ?_⟩; rw [QuasihyperbolicArc.length_subarc]
  wlog h12 : γ.coord y₁ ≤ γ.coord y₂ generalizing y₁ y₂
  · rw [γ.subarcLength_comm, dist_comm]; exact this y₂ y₁ (le_of_not_ge h12)
  have hsplit : γ.subarcLength ⟨p, γ.start_mem_carrier⟩ y₁ +
      γ.subarcLength y₁ y₂ + γ.subarcLength y₂ ⟨q, γ.end_mem_carrier⟩ = γ.length := by
    rw [γ.subarcLength_start_left, γ.subarcLength_end_right, QuasihyperbolicArc.subarcLength_def,
      abs_of_nonneg (sub_nonneg.mpr h12)]; ring
  have hd1 := γ.dist_le_subarcLength ⟨p, γ.start_mem_carrier⟩ y₁
  have hd2 := γ.dist_le_subarcLength y₂ ⟨q, γ.end_mem_carrier⟩
  linarith [hγ.length_le, dist_triangle p y₁.1 q, dist_triangle y₁.1 y₂.1 q]

end ShortArcProperties
attribute [nolint defsWithUnderscore] IsRectifiablyConnected quasihyperbolicCurveLength
  quasihyperbolicEDist quasihyperbolicDist QuasihyperbolicPoint.val
  QuasihyperbolicPoint.equivSubtype quasihyperbolicPointMetricSpace
  instMetricSpaceQuasihyperbolicPoint IsQuasihyperbolicShortArc IsLengthMap
  QuasihyperbolicArc.forwardLengthMap QuasihyperbolicArc.reverseLengthMap
end Papers.arxiv_2409_12006
