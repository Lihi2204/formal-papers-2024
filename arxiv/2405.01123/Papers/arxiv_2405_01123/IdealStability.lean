module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "On some global implicit
   function theorems for set-valued inclusions with applications to parametric vector
   optimization", arXiv:2405.01123, https://arxiv.org/abs/2405.01123v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2405_01123.VectorOptimization
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Semicontinuity.Michael
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Global Continuous Dependence of Ideal Efficient Solutions and Ideal Values

This module completes Section 4 of Amos Uderzo, *"On some global implicit function theorems for
set-valued inclusions with applications to parametric vector optimization"* (`arXiv:2405.01123v1`),
in Lean 4 under standard Lean axioms. For `(VOP_p)` ordered by a constant proper nontrivial pointed
closed convex cone `C`, it proves qualitative stability of `ieSol (fun _ ↦ C) f R p` and continuity
of `idealValue (fun _ ↦ C) f R` over general topological parameter spaces `P`, together with the
shifted absolute-value family and a non-degenerate moving-constraint realization.

## Main declarations

- `Papers.arxiv_2405_01123.continuous_vietoris_iff_upper_and_lowerHemicontinuous`,
  `Papers.arxiv_2405_01123.continuous_infDist_of_upper_and_lowerHemicontinuous`,
  `Papers.arxiv_2405_01123.isHausdorffConeUpperSemicontinuousAt_vopMap`,
  `Papers.arxiv_2405_01123.lowerHemicontinuous_ieSol`.
- `Papers.arxiv_2405_01123.continuous_comp_idealSelection`,
  `Papers.arxiv_2405_01123.continuous_idealValue`,
  `Papers.arxiv_2405_01123.exists_continuous_selection_ieSol`,
  `Papers.arxiv_2405_01123.exists_continuous_selection_ieSol_of_r1Space`.
- `Papers.arxiv_2405_01123.absShiftObj`, `Papers.arxiv_2405_01123.ieSol_absShiftObj`,
  `Papers.arxiv_2405_01123.vopDecreaseConst_absShiftObj`,
  `Papers.arxiv_2405_01123.exists_moving_constraint_vop_witness`.

## Source correspondence

- Continuity of `\mathcal{R}` and distances (`Zasl65b.tex` lines 1846–1908):
  `continuous_vietoris_iff_upper_and_lowerHemicontinuous`,
  `lowerSemicontinuousAt_infDist_of_upperHemicontinuousAt`,
  `continuous_infDist_of_upper_and_lowerHemicontinuous`.
- Theorem 4.4 (`\label{thm:glocontief}`, lines 1823–1928) and Remark 7 (lines 1930–1939):
  `isHausdorffConeUpperSemicontinuousAt_image`, `isHausdorffConeUpperSemicontinuous_image`,
  `isHausdorffConeUpperSemicontinuousAt_vopMap`, `isHausdorffConeUpperSemicontinuous_vopMap`,
  `isClosed_ieSol`, `convex_ieSol`, `lowerHemicontinuous_ieSol`,
  `exists_continuous_selection_ieSol`, `exists_continuous_selection_ieSol_of_r1Space`.
- Corollary 4.5 (`\label{in:valcon1}`–`\label{in:valcon2}`, lines 1946–1989):
  `continuous_comp_idealSelection`, `continuous_idealValue_of_lowerHemicontinuous`,
  `continuous_idealValue`.
- Example 4.6 (`\label{in:defCdecr}`, lines 1994–2056) and moving-constraint witness: `absShiftObj`,
  `ieSol_absShiftObj`, `idealValue_absShiftObj`, `image_absShiftObj_univ`,
  `exactConeDecreaseBound_absShiftObj_of_ne`, `exactConeDecreaseBound_absShiftObj_self`,
  `vopDecreaseConst_absShiftObj`, `exists_continuous_selection_absShiftObj`,
  `exists_moving_constraint_vop_witness`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2405_01123

open Bornology Filter Function Metric Set
open scoped ENNReal NNReal Pointwise Topology Uniformity

/-! ### 1. Vietoris Continuity and Wijsman Distance Continuity of Constraint Multifunctions -/

/-- Continuity of `R : P → Set X` into `TopologicalSpace.vietoris X` is equivalent to joint upper
and lower hemicontinuity (`UpperHemicontinuous R ∧ LowerHemicontinuous R`). -/
theorem continuous_vietoris_iff_upper_and_lowerHemicontinuous {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] {R : P → Set X} :
    @Continuous P (Set X) _ (TopologicalSpace.vietoris X) R ↔
      UpperHemicontinuous R ∧ LowerHemicontinuous R := by
  let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  rw [TopologicalSpace.vietoris.continuous_iff, upperHemicontinuous_iff_isOpen_preimage_Iic,
    lowerHemicontinuous_iff_isClosed_preimage_Iic]; rfl

/-- If `R : P → Set X` is upper hemicontinuous at `p₀` and eventually nonempty around `p₀`, then
`p ↦ Metric.infDist z (R p)` is lower semicontinuous at `p₀` for every `z : X`. -/
theorem lowerSemicontinuousAt_infDist_of_upperHemicontinuousAt {P X : Type*} [TopologicalSpace P]
    [PseudoMetricSpace X] {R : P → Set X} {p₀ : P} (hR_uhc : UpperHemicontinuousAt R p₀)
    (hR_ne : ∀ᶠ p in 𝓝 p₀, (R p).Nonempty) (z : X) :
    LowerSemicontinuousAt (fun p ↦ Metric.infDist z (R p)) p₀ := by
  rw [lowerSemicontinuousAt_iff]; intro a ha
  let ε : ℝ := (Metric.infDist z (R p₀) - a) / 2; have hε_pos : 0 < ε := half_pos (sub_pos.mpr ha)
  have haε_lt : a + ε < Metric.infDist z (R p₀) := by dsimp [ε]; linarith
  let U : Set X := {w : X | a + ε < dist z w}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_const.dist continuous_id)
  have hR₀_sub : R p₀ ⊆ U := fun w hw ↦ lt_of_lt_of_le haε_lt (Metric.infDist_le_dist_of_mem hw)
  filter_upwards [upperHemicontinuousAt_iff_forall_isOpen.mp hR_uhc U hU_open hR₀_sub, hR_ne]
    with p hp_sub hp_ne
  linarith [(Metric.le_infDist hp_ne).mpr fun w hw ↦ (hp_sub hw).le]

/-- If `R : P → Set X` is both upper and lower hemicontinuous on `P` with nonempty values, then
`p ↦ Metric.infDist z (R p)` is continuous on `P` for every `z : X`. -/
theorem continuous_infDist_of_upper_and_lowerHemicontinuous {P X : Type*} [TopologicalSpace P]
    [PseudoMetricSpace X] {R : P → Set X} (hR_uhc : UpperHemicontinuous R)
    (hR_lhc : LowerHemicontinuous R) (hR_ne : ∀ p : P, (R p).Nonempty) (z : X) :
    Continuous (fun p ↦ Metric.infDist z (R p)) :=
  continuous_iff_continuousAt.mpr fun p₀ ↦ continuousAt_iff_lower_upperSemicontinuousAt.mpr
    ⟨lowerSemicontinuousAt_infDist_of_upperHemicontinuousAt (hR_uhc p₀)
      (Filter.Eventually.of_forall hR_ne) z,
      upperSemicontinuousAt_infDist_of_lowerHemicontinuousAt (hR_lhc p₀) (hR_ne p₀) z⟩

/-! ### 2. Hausdorff Cone-Upper Semicontinuity of `vopMap` and Lower Hemicontinuity of `ieSol` -/

/-- Pointwise Hausdorff `C`-upper semicontinuity of `p ↦ f p '' R p` at `p₀` from continuity of
`f p₀`, uniform convergence `TendstoUniformly f (f p₀) (𝓝 p₀)`, and upper hemicontinuity of `R`. -/
theorem isHausdorffConeUpperSemicontinuousAt_image {P X Y : Type*} [TopologicalSpace P]
    [PseudoMetricSpace X] [NormedAddCommGroup Y] {C : Set Y} (h0 : (0 : Y) ∈ C) {f : P → X → Y}
    {R : P → Set X} {p₀ : P} (hf₀ : Continuous (f p₀)) (hf_unif : TendstoUniformly f (f p₀) (𝓝 p₀))
    (hR_uhc : UpperHemicontinuousAt R p₀) :
    IsHausdorffConeUpperSemicontinuousAt C (fun p ↦ f p '' R p) p₀ := by
  rw [isHausdorffConeUpperSemicontinuousAt_iff]; intro ε hε; have hε2 : 0 < ε / 2 := half_pos hε
  choose δ hδ_pos hδ_ball using fun z : X ↦ Metric.continuousAt_iff.mp hf₀.continuousAt (ε / 2) hε2
  let U : Set X := ⋃ z ∈ R p₀, Metric.ball z (δ z)
  have hU_open : IsOpen U := isOpen_biUnion fun z _ ↦ Metric.isOpen_ball
  have hR₀_sub : R p₀ ⊆ U := fun z hz ↦ mem_biUnion hz (Metric.mem_ball_self (hδ_pos z))
  filter_upwards [upperHemicontinuousAt_iff_forall_isOpen.mp hR_uhc U hU_open hR₀_sub,
    Metric.tendstoUniformly_iff.mp hf_unif (ε / 2) hε2] with p hp_sub hp_unif
  rintro _ ⟨x₁, hx₁R, rfl⟩; obtain ⟨z, hzR₀, hx₁_ball⟩ := mem_iUnion₂.mp (hp_sub hx₁R)
  refine Metric.mem_cthickening_of_dist_le (f p x₁) (f p₀ z) ε (f p₀ '' R p₀ + C)
    ⟨f p₀ z, ⟨z, hzR₀, rfl⟩, 0, h0, add_zero (f p₀ z)⟩ ?_
  have hd1 : dist (f p x₁) (f p₀ x₁) < ε / 2 := by rw [dist_comm]; exact hp_unif x₁
  linarith [hδ_ball z hx₁_ball, dist_triangle (f p x₁) (f p₀ x₁) (f p₀ z)]

/-- Global Hausdorff `C`-upper semicontinuity of `p ↦ f p '' R p` on `P`. -/
theorem isHausdorffConeUpperSemicontinuous_image {P X Y : Type*} [TopologicalSpace P]
    [PseudoMetricSpace X] [NormedAddCommGroup Y] {C : Set Y} (h0 : (0 : Y) ∈ C) {f : P → X → Y}
    {R : P → Set X} (hf_cont : ∀ p : P, Continuous (f p))
    (hf_unif : ∀ p₀ : P, TendstoUniformly f (f p₀) (𝓝 p₀)) (hR_uhc : UpperHemicontinuous R) :
    IsHausdorffConeUpperSemicontinuous C (fun p ↦ f p '' R p) :=
  fun p₀ ↦ isHausdorffConeUpperSemicontinuousAt_image h0 (hf_cont p₀) (hf_unif p₀) (hR_uhc p₀)

private theorem isHausdorffConeUpperSemicontinuousAt_sub_singleton {P Y : Type*}
    [TopologicalSpace P] [NormedAddCommGroup Y] {C : Set Y} {G : P → Set Y} {g : P → Y} {p₀ : P}
    (hG : IsHausdorffConeUpperSemicontinuousAt C G p₀) (hg : ContinuousAt g p₀) :
    IsHausdorffConeUpperSemicontinuousAt C (fun p ↦ G p - {g p}) p₀ := by
  rw [isHausdorffConeUpperSemicontinuousAt_iff]; intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have h2ε3 : 0 < 2 * ε / 3 := by positivity
  filter_upwards [isHausdorffConeUpperSemicontinuousAt_iff.mp hG (ε / 3) hε3,
    Metric.tendsto_nhds.mp hg.tendsto (ε / 3) hε3] with p hpG hpg
  rintro _ ⟨y, hyG, _, rfl, rfl⟩
  have hy_lt : Metric.infEDist y (G p₀ + C) < ENNReal.ofReal (2 * ε / 3) :=
    lt_of_le_of_lt (Metric.mem_cthickening_iff.mp (hpG hyG))
      ((ENNReal.ofReal_lt_ofReal_iff h2ε3).mpr (by linarith))
  obtain ⟨_, ⟨y₀, hy₀, c, hc, rfl⟩, hyd⟩ := Metric.infEDist_lt_iff.mp hy_lt
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff h2ε3] at hyd
  refine Metric.mem_cthickening_of_dist_le (y - g p) (y₀ - g p₀ + c) ε _
    ⟨y₀ - g p₀, ⟨y₀, hy₀, g p₀, rfl, rfl⟩, c, hc, rfl⟩ ?_
  rw [dist_eq_norm] at hyd hpg ⊢
  rw [show (y - g p) - (y₀ - g p₀ + c) = (y - (y₀ + c)) - (g p - g p₀) by abel]
  linarith [norm_sub_le (y - (y₀ + c)) (g p - g p₀)]

/-- Pointwise Hausdorff `C`-upper semicontinuity of `p ↦ vopMap f R p x` at `p₀`. -/
theorem isHausdorffConeUpperSemicontinuousAt_vopMap {P X Y : Type*}
    [TopologicalSpace P] [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {C : Set Y} (h0 : (0 : Y) ∈ C) {f : P → X → Y} {R : P → Set X} {p₀ : P}
    (hf₀ : Continuous (f p₀)) (hf_unif : TendstoUniformly f (f p₀) (𝓝 p₀))
    (hR_uhc : UpperHemicontinuousAt R p₀) (x : X) :
    IsHausdorffConeUpperSemicontinuousAt C (fun p ↦ vopMap f R p x) p₀ := by
  simpa only [vopMap_def] using isHausdorffConeUpperSemicontinuousAt_sub_singleton
    (isHausdorffConeUpperSemicontinuousAt_image h0 hf₀ hf_unif hR_uhc) (hf_unif.tendsto_at x)

/-- Global Hausdorff `C`-upper semicontinuity of `p ↦ vopMap f R p x` on `P`. -/
theorem isHausdorffConeUpperSemicontinuous_vopMap {P X Y : Type*}
    [TopologicalSpace P] [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {C : Set Y} (h0 : (0 : Y) ∈ C) {f : P → X → Y} {R : P → Set X}
    (hf_cont : ∀ p : P, Continuous (f p)) (hf_unif : ∀ p₀ : P, TendstoUniformly f (f p₀) (𝓝 p₀))
    (hR_uhc : UpperHemicontinuous R) (x : X) :
    IsHausdorffConeUpperSemicontinuous C (fun p ↦ vopMap f R p x) :=
  fun p₀ ↦ isHausdorffConeUpperSemicontinuousAt_vopMap h0 (hf_cont p₀) (hf_unif p₀) (hR_uhc p₀) x

/-- Closedness of `ieSol C f R p` when `C p` and `R p` are closed and `f p` is continuous. -/
theorem isClosed_ieSol {P X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] [AddGroup Y]
    [IsTopologicalAddGroup Y] {C : P → Set Y} {f : P → X → Y} {R : P → Set X} {p : P}
    (hC : IsClosed (C p)) (hf : Continuous (f p)) (hR : IsClosed (R p)) :
    IsClosed (ieSol C f R p) := by
  rw [← csviSol_vopMap_apply]
  exact isClosed_csviSol hC (lowerHemicontinuous_vopMap_of_continuous hf) hR

/-- Convexity of `ieSol C f R p` when `C p` is a proper nontrivial cone, `f p` is `(C p)`-convex,
and `R p` is convex. -/
theorem convex_ieSol {P X Y : Type*} [AddCommMonoid X] [Module ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {C : P → Set Y} {f : P → X → Y} {R : P → Set X} {p : P}
    (hC : IsProperNontrivialCone (C p)) (hf : IsConeConvex (C p) (f p)) (hR : Convex ℝ (R p)) :
    Convex ℝ (ieSol C f R p) := by
  rw [← csviSol_vopMap_apply]; exact convex_csviSol hC (isConeConcave_vopMap_of_isConeConvex hf) hR

private theorem vop_exists_finite_rate_le {c : ℝ≥0∞} {ℓ : ℝ}
    (hc_gt : 1 < c) (hlip_lt : ENNReal.ofReal ℓ < c - 1) :
    ∃ β : ℝ, ℓ < β - 1 ∧ ENNReal.ofReal β ≤ c := by
  by_cases hc_top : c = ⊤
  · exact ⟨ℓ + 2, by linarith, hc_top ▸ le_top⟩
  · have hc_pos : 0 < c.toReal := ENNReal.toReal_pos (zero_lt_one.trans hc_gt).ne' hc_top
    have h1_lt_β : 1 < c.toReal := (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp <| by
      rwa [ENNReal.ofReal_one, ENNReal.ofReal_toReal hc_top]
    have hc_sub : c - 1 = ENNReal.ofReal (c.toReal - 1) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hc_top, ← ENNReal.ofReal_one]
      rw [← ENNReal.ofReal_sub c.toReal zero_le_one]
    rw [hc_sub] at hlip_lt
    exact ⟨c.toReal, (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr h1_lt_β)).mp hlip_lt,
      (ENNReal.ofReal_toReal hc_top).le⟩

private theorem exists_mem_ieSol_ball_of_bounds {P : Type*} {n m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin m))}
    {f : P → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {R : P → Set (EuclideanSpace ℝ (Fin n))} {β ℓ_f : ℝ}
    (hC : IsProperNontrivialCone C) (hR : ∀ p : P, (R p).Nonempty ∧ IsClosed (R p))
    (himg : ∀ p : P, IsClosed (f p '' R p) ∧ IsBounded ((f p '' R p) \ C))
    (hℓ_nn : 0 ≤ ℓ_f) (hℓ_lt : ℓ_f < β - 1)
    (hrate_le : ENNReal.ofReal β ≤ vopDecreaseConst (fun _ ↦ C) f R)
    (hf_cont : ∀ p : P, Continuous (f p))
    (hf_lip : ∀ p : P, ∀ x₁ ∈ (R p)ᶜ, ∀ x₂ ∈ (R p)ᶜ, dist (f p x₁) (f p x₂) ≤ ℓ_f * dist x₁ x₂)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ} (hr₀_pos : 0 < r₀) {p : P}
    (hex_le : Metric.hausdorffESemidist (vopMap f R p x₀) C ≤
      ENNReal.ofReal (((β - ℓ_f - 1) / 4) * r₀ / 4))
    (hd_le : Metric.infDist x₀ (R p) ≤
      (((β - ℓ_f - 1) / 4) * r₀ / 4) / ((β + 3 * ℓ_f - 1) / 4)) :
    ∃ x ∈ ieSol (fun _ ↦ C) f R p, dist x x₀ < r₀ := by
  let α : ℝ := ((β - ℓ_f + 1) / 2 + (β - ℓ_f)) / 2
  set γ : ℝ := (β + 3 * ℓ_f - 1) / 4; set κ : ℝ := (β - ℓ_f - 1) / 4
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hquarter_nn : 0 ≤ κ * r₀ / 4 := by positivity
  have hγd_le : (β - α) * Metric.infDist x₀ (R p) ≤ κ * r₀ / 4 := by
    rw [show β - α = γ by dsimp [α, γ]; ring]
    have hmul := mul_le_mul_of_nonneg_left hd_le hγ_pos.le
    rwa [mul_div_cancel₀ _ hγ_pos.ne'] at hmul
  have hnum_le : Metric.hausdorffESemidist (f p '' R p - {f p x₀}) C +
      ENNReal.ofReal ((β - α) * Metric.infDist x₀ (R p)) ≤ ENNReal.ofReal (κ * (r₀ / 2)) := by
    rw [← vopMap_def]; refine (add_le_add hex_le (ENNReal.ofReal_le_ofReal hγd_le)).trans ?_
    rw [← ENNReal.ofReal_add hquarter_nn hquarter_nn]; exact le_of_eq (by ring_nf)
  have hα_lb : (β - ℓ_f + 1) / 2 < α := by dsimp [α]; linarith
  have hα_ub : α < β - ℓ_f := by dsimp [α]; linarith
  have herr := (global_ideal_solvability_of_le (fun _ ↦ hC) hR himg hℓ_nn hℓ_lt hrate_le
    hf_cont hf_lip hα_lb hα_ub x₀ p).2
  have hinf_lt : Metric.infEDist x₀ (ieSol (fun _ ↦ C) f R p) < ENNReal.ofReal r₀ := by
    refine herr.trans_lt (lt_of_le_of_lt ?_
      ((ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr (half_lt_self hr₀_pos)))
    rw [show β - α - ℓ_f = κ by dsimp [α, κ]; ring,
      ← mul_div_cancel_left₀ (r₀ / 2) hκ_pos.ne', ENNReal.ofReal_div_of_pos hκ_pos]
    exact ENNReal.div_le_div_right hnum_le (ENNReal.ofReal κ)
  obtain ⟨x, hx_sol, hx_edist⟩ := Metric.infEDist_lt_iff.mp hinf_lt
  rw [edist_dist, dist_comm] at hx_edist
  exact ⟨x, hx_sol, (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mp hx_edist⟩

/-- Lower hemicontinuity of `ieSol (fun _ ↦ C) f R` on any topological parameter space `P`. -/
theorem lowerHemicontinuous_ieSol {P : Type*} [TopologicalSpace P] {n m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin m))}
    {f : P → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {R : P → Set (EuclideanSpace ℝ (Fin n))} {ℓ_f : ℝ}
    (hC : IsProperNontrivialCone C) (hR : ∀ p : P, (R p).Nonempty ∧ IsClosed (R p))
    (himg : ∀ p : P, IsClosed (f p '' R p) ∧ IsBounded ((f p '' R p) \ C))
    (hdec_gt : 1 < vopDecreaseConst (fun _ ↦ C) f R) (hf_cont : ∀ p : P, Continuous (f p))
    (hℓ_nn : 0 ≤ ℓ_f) (hℓ_lt : ENNReal.ofReal ℓ_f < vopDecreaseConst (fun _ ↦ C) f R - 1)
    (hf_lip : ∀ p : P, ∀ x₁ ∈ (R p)ᶜ, ∀ x₂ ∈ (R p)ᶜ, dist (f p x₁) (f p x₂) ≤ ℓ_f * dist x₁ x₂)
    (hf_unif : ∀ p₀ : P, TendstoUniformly f (f p₀) (𝓝 p₀))
    (hR_uhc : UpperHemicontinuous R) (hR_lhc : LowerHemicontinuous R) :
    LowerHemicontinuous (ieSol (fun _ ↦ C) f R) := by
  obtain ⟨β, hβ_gt, hβ_le⟩ := vop_exists_finite_rate_le hdec_gt hℓ_lt
  set γ : ℝ := (β + 3 * ℓ_f - 1) / 4; set κ : ℝ := (β - ℓ_f - 1) / 4
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  intro p₀; change LowerHemicontinuousAt (ieSol (fun _ ↦ C) f R) p₀
  rw [lowerHemicontinuousAt_iff]; intro A hA ⟨x₀, hx₀_sol, hx₀_A⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hA x₀ hx₀_A
  rw [mem_ieSol_iff] at hx₀_sol
  have husc_ex := upperSemicontinuousAt_hausdorffESemidist hC
    (isHausdorffConeUpperSemicontinuousAt_vopMap hC.zero_mem (hf_cont p₀) (hf_unif p₀)
      (hR_uhc p₀) x₀)
  have husc_d := upperSemicontinuousAt_infDist_of_lowerHemicontinuousAt (hR_lhc p₀) (hR p₀).1 x₀
  have hq_pos : 0 < κ * r₀ / 4 := by positivity
  have hex_lt : Metric.hausdorffESemidist (vopMap f R p₀ x₀) C < ENNReal.ofReal (κ * r₀ / 4) := by
    rw [hC.isClosed.hausdorffESemidist_eq_zero_iff.mpr hx₀_sol.2]
    exact ENNReal.ofReal_pos.mpr hq_pos
  have hd_lt : Metric.infDist x₀ (R p₀) < (κ * r₀ / 4) / γ := by
    rw [Metric.infDist_zero_of_mem hx₀_sol.1]; exact div_pos hq_pos hγ_pos
  filter_upwards [upperSemicontinuousAt_iff.mp husc_ex _ hex_lt,
    upperSemicontinuousAt_iff.mp husc_d _ hd_lt] with p hp_ex hp_d
  obtain ⟨x, hx_sol, hx_dist⟩ := exists_mem_ieSol_ball_of_bounds hC hR himg hℓ_nn hβ_gt hβ_le
    hf_cont hf_lip hr₀_pos hp_ex.le hp_d.le
  exact ⟨x, hx_sol, hr₀_sub (Metric.mem_ball.mpr hx_dist)⟩

/-! ### 3. Continuity of Ideal Value and Global Continuous Dependence of Ideal Solutions -/

/-- Continuity of `p ↦ f p (s p)` along any continuous ideal efficient selection `s : P → X`,
identifying `idealValue (fun _ ↦ C) f R p = f p (s p)` when `C` is pointed. -/
theorem continuous_comp_idealSelection {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [NormedAddCommGroup Y] {C : Set Y} (hC_pt : IsPointedCone C) {f : P → X → Y} {R : P → Set X}
    {s : P → X} (hf_cont : ∀ p : P, Continuous (f p))
    (hf_unif : ∀ p₀ : P, TendstoUniformly f (f p₀) (𝓝 p₀)) (hs_cont : Continuous s)
    (hs_mem : ∀ p : P, s p ∈ ieSol (fun _ ↦ C) f R p) :
    (∀ p : P, idealValue (fun _ ↦ C) f R p = f p (s p)) ∧ Continuous (fun p ↦ f p (s p)) := by
  refine ⟨fun p ↦ idealValue_eq_of_mem_ieSol (C := fun _ ↦ C) hC_pt (hs_mem p), ?_⟩
  rw [continuous_iff_continuousAt]; intro p₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (hf_unif p₀) (ε / 2) hε2,
    Metric.tendsto_nhds.mp (((hf_cont p₀).comp hs_cont).continuousAt (x := p₀)).tendsto
      (ε / 2) hε2] with p hp_unif hp_comp
  dsimp only [Function.comp_apply] at hp_comp
  have hd1 : dist (f p (s p)) (f p₀ (s p)) < ε / 2 := by rw [dist_comm]; exact hp_unif (s p)
  linarith [dist_triangle (f p (s p)) (f p₀ (s p)) (f p₀ (s p₀))]

/-- Continuity of `idealValue (fun _ ↦ C) f R` from pointedness of `C`, nonemptiness and lower
hemicontinuity of `ieSol (fun _ ↦ C) f R`, continuity of `f p`, and uniform continuity in `p`. -/
theorem continuous_idealValue_of_lowerHemicontinuous {P X Y : Type*} [TopologicalSpace P]
    [PseudoMetricSpace X] [NormedAddCommGroup Y] {C : Set Y} (hC_pt : IsPointedCone C)
    {f : P → X → Y} {R : P → Set X} (hne : ∀ p : P, (ieSol (fun _ ↦ C) f R p).Nonempty)
    (hlhc : LowerHemicontinuous (ieSol (fun _ ↦ C) f R)) (hf_cont : ∀ p : P, Continuous (f p))
    (hf_unif : ∀ p₀ : P, TendstoUniformly f (f p₀) (𝓝 p₀)) :
    Continuous (idealValue (fun _ ↦ C) f R) := by
  rw [continuous_iff_continuousAt]; intro p₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε; obtain ⟨x₀, hx₀⟩ := hne p₀
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp (hf_cont p₀).continuousAt (ε / 2) hε2
  filter_upwards [lowerHemicontinuousAt_iff.mp (hlhc p₀) (Metric.ball x₀ δ) Metric.isOpen_ball
    ⟨x₀, hx₀, Metric.mem_ball_self hδ_pos⟩,
    Metric.tendstoUniformly_iff.mp (hf_unif p₀) (ε / 2) hε2] with p ⟨x_p, hx_p, hx_p_ball⟩ hp_unif
  rw [idealValue_eq_of_mem_ieSol (C := fun _ ↦ C) hC_pt hx_p,
    idealValue_eq_of_mem_ieSol (C := fun _ ↦ C) hC_pt hx₀]
  have hd1 : dist (f p x_p) (f p₀ x_p) < ε / 2 := by rw [dist_comm]; exact hp_unif x_p
  linarith [hδ_ball hx_p_ball, dist_triangle (f p x_p) (f p₀ x_p) (f p₀ x₀)]

/-- **Continuity of the ideal value mapping** for `(VOP_p)` on any topological space `P`. -/
theorem continuous_idealValue {P : Type*} [TopologicalSpace P] {n m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin m))}
    {f : P → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {R : P → Set (EuclideanSpace ℝ (Fin n))} {ℓ_f : ℝ}
    (hC : IsProperNontrivialCone C) (hC_pt : IsPointedCone C)
    (hR : ∀ p : P, (R p).Nonempty ∧ IsClosed (R p))
    (himg : ∀ p : P, IsClosed (f p '' R p) ∧ IsBounded ((f p '' R p) \ C))
    (hdec_gt : 1 < vopDecreaseConst (fun _ ↦ C) f R) (hf_cont : ∀ p : P, Continuous (f p))
    (hℓ_nn : 0 ≤ ℓ_f) (hℓ_lt : ENNReal.ofReal ℓ_f < vopDecreaseConst (fun _ ↦ C) f R - 1)
    (hf_lip : ∀ p : P, ∀ x₁ ∈ (R p)ᶜ, ∀ x₂ ∈ (R p)ᶜ, dist (f p x₁) (f p x₂) ≤ ℓ_f * dist x₁ x₂)
    (hf_unif : ∀ p₀ : P, TendstoUniformly f (f p₀) (𝓝 p₀))
    (hR_uhc : UpperHemicontinuous R) (hR_lhc : LowerHemicontinuous R) :
    Continuous (idealValue (fun _ ↦ C) f R) :=
  continuous_idealValue_of_lowerHemicontinuous hC_pt
    (nonempty_ieSol (fun _ ↦ hC) hR himg hdec_gt hf_cont hℓ_nn hℓ_lt hf_lip)
    (lowerHemicontinuous_ieSol hC hR himg hdec_gt hf_cont hℓ_nn hℓ_lt hf_lip hf_unif hR_uhc hR_lhc)
    hf_cont hf_unif

private theorem pseudoMetrizableSpace_uniformFun (X Y : Type*) [PseudoMetricSpace Y] :
    TopologicalSpace.PseudoMetrizableSpace (UniformFun X Y) := by
  obtain ⟨_, hb⟩ := (𝓤 Y).exists_antitone_basis
  have : (𝓤 (UniformFun X Y)).IsCountablyGenerated :=
    (UniformFun.hasBasis_uniformity_of_basis X Y hb.toHasBasis).isCountablyGenerated
  exact UniformSpace.pseudoMetrizableSpace

private theorem exists_selection_on_pseudoMetrizable {Q X : Type*} [TopologicalSpace Q]
    [TopologicalSpace.PseudoMetrizableSpace Q] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {S : Q → Set X} (hlhc : LowerHemicontinuous S)
    (hne : ∀ q : Q, (S q).Nonempty) (hconv : ∀ q : Q, Convex ℝ (S q))
    (hcl : ∀ q : Q, IsClosed (S q)) : ∃ s : Q → X, Continuous s ∧ ∀ q : Q, s q ∈ S q := by
  have : ParacompactSpace Q := by
    let _ : PseudoMetricSpace Q := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Q
    infer_instance
  have : NormalSpace Q := inferInstance
  exact hlhc.exists_continuous_selection hne hconv hcl

/-- **Global continuous dependence of ideal efficient solutions** for `(VOP_p)` ordered by a proper
nontrivial pointed closed convex cone `C` over any topological parameter space `P`. -/
theorem exists_continuous_selection_ieSol {P : Type*} [TopologicalSpace P] {n m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin m))}
    {f : P → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {R : P → Set (EuclideanSpace ℝ (Fin n))} {ℓ_f : ℝ}
    (hC : IsProperNontrivialCone C) (hC_pt : IsPointedCone C)
    (hR : ∀ p : P, (R p).Nonempty ∧ IsClosed (R p))
    (himg : ∀ p : P, IsClosed (f p '' R p) ∧ IsBounded ((f p '' R p) \ C))
    (hdec_gt : 1 < vopDecreaseConst (fun _ ↦ C) f R) (hf_cont : ∀ p : P, Continuous (f p))
    (hℓ_nn : 0 ≤ ℓ_f) (hℓ_lt : ENNReal.ofReal ℓ_f < vopDecreaseConst (fun _ ↦ C) f R - 1)
    (hf_lip : ∀ p : P, ∀ x₁ ∈ (R p)ᶜ, ∀ x₂ ∈ (R p)ᶜ, dist (f p x₁) (f p x₂) ≤ ℓ_f * dist x₁ x₂)
    (hf_conv : ∀ p : P, IsConeConvex C (f p))
    (hf_unif : ∀ p₀ : P, TendstoUniformly f (f p₀) (𝓝 p₀))
    (hR_uhc : UpperHemicontinuous R) (hR_lhc : LowerHemicontinuous R)
    (hR_conv : ∀ p : P, Convex ℝ (R p)) :
    (∀ p : P, (ieSol (fun _ ↦ C) f R p).Nonempty) ∧ ∃ s : P → EuclideanSpace ℝ (Fin n),
      Continuous s ∧ ∀ p : P, s p ∈ ieSol (fun _ ↦ C) f R p := by
  let X := EuclideanSpace ℝ (Fin n); let Y := EuclideanSpace ℝ (Fin m)
  have hne := nonempty_ieSol (fun _ ↦ hC) hR himg hdec_gt hf_cont hℓ_nn hℓ_lt hf_lip
  refine ⟨hne, ?_⟩
  have hval_cont :=
    continuous_idealValue hC hC_pt hR himg hdec_gt hf_cont hℓ_nn hℓ_lt hf_lip hf_unif hR_uhc hR_lhc
  let seq : ℕ → X := TopologicalSpace.denseSeq X
  have hseq : DenseRange seq := TopologicalSpace.denseRange_denseSeq X
  have : TopologicalSpace.PseudoMetrizableSpace (UniformFun X Y) :=
    pseudoMetrizableSpace_uniformFun X Y
  let Ψ : P → Y × UniformFun X Y × (ℕ → ℝ) := fun p ↦
    (idealValue (fun _ ↦ C) f R p, UniformFun.ofFun (f p), fun k ↦ Metric.infDist (seq k) (R p))
  have hΨ_cont : Continuous Ψ := by
    refine hval_cont.prodMk (Continuous.prodMk ?_ (continuous_pi fun k ↦
      continuous_infDist_of_upper_and_lowerHemicontinuous hR_uhc hR_lhc (fun p ↦ (hR p).1) (seq k)))
    rw [continuous_iff_continuousAt]; intro p₀
    rw [ContinuousAt, UniformFun.tendsto_iff_tendstoUniformly]; exact hf_unif p₀
  have hΨ_eq : ∀ p₁ p₂ : P, Ψ p₁ = Ψ p₂ →
      ieSol (fun _ ↦ C) f R p₁ = ieSol (fun _ ↦ C) f R p₂ := fun p₁ p₂ hΨ₁₂ ↦ by
    have hf_eq : f p₁ = f p₂ := UniformFun.ofFun.injective (congrArg (fun m ↦ m.2.1) hΨ₁₂)
    have hd_all : ∀ x : X, Metric.infDist x (R p₁) = Metric.infDist x (R p₂) :=
      congrFun (hseq.equalizer (Metric.continuous_infDist_pt (R p₁))
        (Metric.continuous_infDist_pt (R p₂)) (funext fun k ↦ congrArg (fun m ↦ m.2.2 k) hΨ₁₂))
    have hR_eq : R p₁ = R p₂ := Set.ext fun x ↦ by
      rw [← (hR p₁).2.closure_eq, ← (hR p₂).2.closure_eq,
        Metric.mem_closure_iff_infDist_zero (hR p₁).1,
        Metric.mem_closure_iff_infDist_zero (hR p₂).1, hd_all x]
    simp only [ieSol_def, hf_eq, hR_eq]
  let Q := Set.range Ψ; let S_Q : Q → Set X := fun q ↦ ieSol (fun _ ↦ C) f R q.2.choose
  have hS_Q_factor : ∀ p : P, S_Q (Set.rangeFactorization Ψ p) = ieSol (fun _ ↦ C) f R p :=
    fun p ↦ hΨ_eq _ p (Set.rangeFactorization Ψ p).2.choose_spec
  obtain ⟨β, hβ_gt, hβ_le⟩ := vop_exists_finite_rate_le hdec_gt hℓ_lt
  set γ : ℝ := (β + 3 * ℓ_f - 1) / 4; set κ : ℝ := (β - ℓ_f - 1) / 4
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hS_Q_lhc : LowerHemicontinuous S_Q := by
    intro q₀; change LowerHemicontinuousAt S_Q q₀
    rw [lowerHemicontinuousAt_iff]; intro A hA ⟨x₀, hx₀_sol, hx₀_A⟩
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hA x₀ hx₀_A
    have hquarter_pos : 0 < κ * r₀ / 4 := by positivity
    let δ : ℝ := (κ * r₀ / 4) / γ; have hδ_pos : 0 < δ := div_pos hquarter_pos hγ_pos
    obtain ⟨k, hk_dist⟩ := Metric.denseRange_iff.mp hseq x₀ (δ / 3) (by positivity)
    let φ_Q : Q → ℝ := fun q ↦ dist q.1.1 (UniformFun.toFun q.1.2.1 x₀)
    let ψ_Q : Q → ℝ := fun q ↦ q.1.2.2 k
    have hφ_eval : ∀ p : P, ∀ q : Q, Ψ p = q.1 →
        φ_Q q = dist (idealValue (fun _ ↦ C) f R p) (f p x₀) := fun _ ⟨_, _⟩ h ↦ by cases h; rfl
    have hψ_eval : ∀ p : P, ∀ q : Q, Ψ p = q.1 → ψ_Q q = Metric.infDist (seq k) (R p) :=
      fun _ ⟨_, _⟩ h ↦ by cases h; rfl
    have hφ_cont : Continuous φ_Q := (continuous_fst.comp continuous_subtype_val).dist
      ((UniformFun.uniformContinuous_eval Y x₀).continuous.comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
    have hψ_cont : Continuous ψ_Q :=
      (continuous_apply k).comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    have hφ_q₀ : φ_Q q₀ < κ * r₀ / 4 := by
      rw [hφ_eval q₀.2.choose q₀ q₀.2.choose_spec,
        idealValue_eq_of_mem_ieSol (C := fun _ ↦ C) hC_pt hx₀_sol, dist_self]; exact hquarter_pos
    have hψ_q₀ : ψ_Q q₀ < 2 * δ / 3 := by
      rw [hψ_eval q₀.2.choose q₀ q₀.2.choose_spec]
      have hinf_le : Metric.infDist (seq k) (R q₀.2.choose) ≤ dist x₀ (seq k) := by
        rw [dist_comm]; exact Metric.infDist_le_dist_of_mem (mem_ieSol_iff.mp hx₀_sol).1
      linarith
    filter_upwards [hφ_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hφ_q₀),
      hψ_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hψ_q₀)] with q hq₁ hq₂
    let p : P := q.2.choose
    have hq₁_lt : dist (idealValue (fun _ ↦ C) f R p) (f p x₀) < κ * r₀ / 4 :=
      hφ_eval p q q.2.choose_spec ▸ hq₁
    have hq₂_lt : Metric.infDist (seq k) (R p) < 2 * δ / 3 := hψ_eval p q q.2.choose_spec ▸ hq₂
    have hex_le : Metric.hausdorffESemidist (vopMap f R p x₀) C ≤ ENNReal.ofReal (κ * r₀ / 4) :=
      (excess_vopMap_le_edist_idealValue (C := fun _ ↦ C) hC_pt (hne p) x₀).trans
        (edist_dist (idealValue (fun _ ↦ C) f R p) (f p x₀) ▸ ENNReal.ofReal_le_ofReal hq₁_lt.le)
    have hd_le : Metric.infDist x₀ (R p) ≤ δ := by
      linarith [Metric.infDist_le_infDist_add_dist (x := x₀) (y := seq k) (s := R p)]
    obtain ⟨x, hx_sol, hx_dist⟩ := exists_mem_ieSol_ball_of_bounds hC hR himg hℓ_nn hβ_gt hβ_le
      hf_cont hf_lip hr₀_pos hex_le hd_le
    exact ⟨x, hx_sol, hr₀_sub (Metric.mem_ball.mpr hx_dist)⟩
  obtain ⟨s_Q, hs_Q_cont, hs_Q_mem⟩ := exists_selection_on_pseudoMetrizable hS_Q_lhc
    (fun q ↦ hne q.2.choose)
    (fun q ↦ convex_ieSol (C := fun _ ↦ C) hC (hf_conv q.2.choose) (hR_conv q.2.choose))
    (fun q ↦ isClosed_ieSol (C := fun _ ↦ C) hC.isClosed (hf_cont q.2.choose) (hR q.2.choose).2)
  exact ⟨fun p ↦ s_Q (Set.rangeFactorization Ψ p), hs_Q_cont.comp hΨ_cont.rangeFactorization,
    fun p ↦ hS_Q_factor p ▸ hs_Q_mem (Set.rangeFactorization Ψ p)⟩

/-- Variant of `exists_continuous_selection_ieSol` on a paracompact `R₁` space `P` that drops
pointedness of `C` (`IsPointedCone C`) via Michael's selection theorem on `P`. -/
theorem exists_continuous_selection_ieSol_of_r1Space {P : Type*} [TopologicalSpace P]
    [ParacompactSpace P] [R1Space P] {n m : ℕ} {C : Set (EuclideanSpace ℝ (Fin m))}
    {f : P → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {R : P → Set (EuclideanSpace ℝ (Fin n))} {ℓ_f : ℝ}
    (hC : IsProperNontrivialCone C) (hR : ∀ p : P, (R p).Nonempty ∧ IsClosed (R p))
    (himg : ∀ p : P, IsClosed (f p '' R p) ∧ IsBounded ((f p '' R p) \ C))
    (hdec_gt : 1 < vopDecreaseConst (fun _ ↦ C) f R) (hf_cont : ∀ p : P, Continuous (f p))
    (hℓ_nn : 0 ≤ ℓ_f) (hℓ_lt : ENNReal.ofReal ℓ_f < vopDecreaseConst (fun _ ↦ C) f R - 1)
    (hf_lip : ∀ p : P, ∀ x₁ ∈ (R p)ᶜ, ∀ x₂ ∈ (R p)ᶜ, dist (f p x₁) (f p x₂) ≤ ℓ_f * dist x₁ x₂)
    (hf_conv : ∀ p : P, IsConeConvex C (f p))
    (hf_unif : ∀ p₀ : P, TendstoUniformly f (f p₀) (𝓝 p₀))
    (hR_uhc : UpperHemicontinuous R) (hR_lhc : LowerHemicontinuous R)
    (hR_conv : ∀ p : P, Convex ℝ (R p)) :
    (∀ p : P, (ieSol (fun _ ↦ C) f R p).Nonempty) ∧ ∃ s : P → EuclideanSpace ℝ (Fin n),
      Continuous s ∧ ∀ p : P, s p ∈ ieSol (fun _ ↦ C) f R p := by
  have hne := nonempty_ieSol (fun _ ↦ hC) hR himg hdec_gt hf_cont hℓ_nn hℓ_lt hf_lip
  have hlhc := lowerHemicontinuous_ieSol hC hR himg hdec_gt hf_cont hℓ_nn hℓ_lt hf_lip hf_unif
    hR_uhc hR_lhc
  exact ⟨hne, hlhc.exists_continuous_selection hne
    (fun p ↦ convex_ieSol (C := fun _ ↦ C) hC (hf_conv p) (hR_conv p))
    (fun p ↦ isClosed_ieSol (C := fun _ ↦ C) hC.isClosed (hf_cont p) (hR p).2)⟩

/-! ### 4. Shifted Absolute-Value Vector Optimization Family and Moving-Constraint Witness -/

private theorem euc1_dist_eq (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - y)), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_one, PiLp.sub_apply, Real.sqrt_sq_eq_abs]
private theorem euc2_norm_sq (y : EuclideanSpace ℝ (Fin 2)) : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
private theorem diag2_dist_le_two_mul (a b : ℝ) :
    dist (WithLp.toLp 2 ![a, a] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![b, b]) ≤
      2 * |a - b| := by
  refine (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
  simp only [dist_eq_norm, euc2_norm_sq, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_abs (a - b), sq_nonneg |a - b|]

private theorem diag2_cthickening_subset {X : Type*} {g : X → EuclideanSpace ℝ (Fin 2)}
    {s : X → ℝ} (hg : ∀ z, g z = WithLp.toLp 2 ![s z, s z]) {x u : X} {c r : ℝ}
    (hc : 0 ≤ c) (hr : 0 < r) (hsu : s u = s x - c * r) :
    Metric.cthickening ((c + 1) * r) ({g u} : Set _) ⊆
      Metric.cthickening r (({g x} : Set _) - nonnegOrthant 2) := by
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hgu : g u = g x - (c * r) • e := by rw [hg u, hg x, hsu]; ext i; fin_cases i <;> simp [e]
  intro y hy; rw [Metric.cthickening_singleton _ (by positivity), Metric.mem_closedBall,
    dist_eq_norm, hgu] at hy
  have hz_ball : g x - y ∈ Metric.closedBall ((c * r) • e) (c * r + r) := by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show (g x - y) - (c * r) • e = -(y - (g x - (c * r) • e)) by abel, norm_neg,
      show c * r + r = (c + 1) * r by ring]; exact hy
  have hz_thick := Metric.mem_cthickening_iff.mp
    (closedBall_ones_subset_cthickening_nonnegOrthant 2 (mul_nonneg hc hr.le) hr.le hz_ball)
  rw [Metric.mem_cthickening_iff]; refine le_trans (Metric.le_infEDist.mpr fun q hq ↦ ?_) hz_thick
  have hmem : g x - q ∈ ({g x} : Set _) - nonnegOrthant 2 := ⟨g x, rfl, q, hq, rfl⟩
  refine (Metric.infEDist_le_edist_of_mem hmem).trans_eq ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← norm_neg (y - _)]; congr 2; abel

private theorem diag2_rate_le_of_isConeDecreasingWithAt {X : Type*} [PseudoMetricSpace X]
    {g : X → EuclideanSpace ℝ (Fin 2)} {s : X → ℝ} (hg : ∀ z i, g z i = s z) {x : X} {α δ L : ℝ}
    (hbound : ∀ u ∈ Metric.closedBall x δ, s x - L * δ ≤ s u)
    (hdec : IsConeDecreasingWithAt (nonnegOrthant 2) g x α δ) : α ≤ L + 1 := by
  rw [isConeDecreasingWithAt_iff_sub] at hdec; rcases hdec with ⟨hα1, hδ, hstep⟩
  obtain ⟨u, hu_ball, hu_inc⟩ := hstep δ hδ le_rfl; have hsu := hbound u hu_ball
  let y : EuclideanSpace ℝ (Fin 2) := g u + WithLp.toLp 2 ![α * δ, 0]
  have hαδ_pos : 0 < α * δ := mul_pos (zero_lt_one.trans hα1) hδ
  have hy_mem : y ∈ Metric.cthickening (α * δ) ({g u} : Set _) := by
    rw [Metric.cthickening_singleton _ hαδ_pos.le, Metric.mem_closedBall, dist_eq_norm,
      show y - g u = WithLp.toLp 2 ![α * δ, 0] from add_sub_cancel_left _ _,
      ← Real.sqrt_sq (norm_nonneg _), euc2_norm_sq]; simp [Real.sqrt_sq hαδ_pos.le]
  have hy_rhs := Metric.mem_cthickening_iff.mp (hu_inc hy_mem)
  by_contra! hgt; have hpos : 0 < (α - L) * δ := mul_pos (by linarith) hδ
  have hinf_ge : ENNReal.ofReal ((α - L) * δ) ≤
      Metric.infEDist y (({g x} : Set _) - nonnegOrthant 2) := by
    rw [Metric.le_infEDist]; rintro _ ⟨_, rfl, q, hq, rfl⟩
    rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ((sq_le_sq₀ hpos.le dist_nonneg).mp ?_)
    have hq0 : 0 ≤ q 0 := hq 0
    have hd0 : (α - L) * δ ≤ (y - (g x - q)) 0 := by
      simp only [y, PiLp.sub_apply, PiLp.add_apply, hg, Matrix.cons_val_zero]; linarith
    rw [dist_eq_norm, euc2_norm_sq]
    linarith [(sq_le_sq₀ hpos.le (hpos.le.trans hd0)).mpr hd0, sq_nonneg ((y - (g x - q)) 1)]
  have hle_real := (ENNReal.ofReal_le_ofReal_iff hδ.le).mp (hinf_ge.trans hy_rhs)
  have : α - L ≤ 1 := le_of_mul_le_mul_right (by simpa using hle_real) hδ; linarith

/-- Parameterized planar vector objective `f(p, x) = (|x₀ - φ(p)|, |x₀ - φ(p)|)`. -/
def absShiftObj (φ : ℝ → ℝ) (p : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![|x 0 - φ p|, |x 0 - φ p|]

/-- Definitional equation for `absShiftObj`. -/
theorem absShiftObj_def (φ : ℝ → ℝ) (p : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    absShiftObj φ p x = WithLp.toLp 2 ![|x 0 - φ p|, |x 0 - φ p|] := by rfl

/-- Coordinate formula for `absShiftObj`: both components equal `|x 0 - φ p|`. -/
@[simp, grind =]
theorem absShiftObj_apply_coord (φ : ℝ → ℝ) (p : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    absShiftObj φ p x i = |x 0 - φ p| := by fin_cases i <;> rfl

/-- At `x = WithLp.toLp 2 ![φ p]`, `absShiftObj φ p` vanishes. -/
@[simp] theorem absShiftObj_self (φ : ℝ → ℝ) (p : ℝ) :
    absShiftObj φ p (WithLp.toLp 2 ![φ p]) = 0 := by ext i; simp

/-- Ideal efficient solution set of the unconstrained problem with objective `absShiftObj φ`. -/
theorem ieSol_absShiftObj (φ : ℝ → ℝ) (p : ℝ) :
    ieSol (fun _ : ℝ ↦ nonnegOrthant 2) (absShiftObj φ) (fun _ ↦ univ) p =
      {WithLp.toLp 2 ![φ p]} := by
  ext x; rw [mem_ieSol_iff_forall_coneLe, mem_singleton_iff]
  refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h0 := hall (WithLp.toLp 2 ![φ p]) (mem_univ _)
    rw [coneLe_iff, absShiftObj_self, zero_sub, mem_nonnegOrthant_iff] at h0
    have h00 := h0 0; simp only [PiLp.neg_apply, absShiftObj_apply_coord] at h00
    have hx0 : x 0 = φ p := sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))
    ext i; fin_cases i; simpa using hx0
  · subst h; refine ⟨mem_univ _, fun z _ ↦ ?_⟩
    rw [coneLe_iff, absShiftObj_self, sub_zero, mem_nonnegOrthant_iff]
    intro i; simp only [absShiftObj_apply_coord]; exact abs_nonneg _

/-- Ideal value of the unconstrained problem with objective `absShiftObj φ` vanishes everywhere. -/
@[simp] theorem idealValue_absShiftObj (φ : ℝ → ℝ) (p : ℝ) :
    idealValue (fun _ : ℝ ↦ nonnegOrthant 2) (absShiftObj φ) (fun _ ↦ univ) p = 0 := by
  have hmem : WithLp.toLp 2 ![φ p] ∈
      ieSol (fun _ : ℝ ↦ nonnegOrthant 2) (absShiftObj φ) (fun _ ↦ univ) p := by
    rw [ieSol_absShiftObj]; exact mem_singleton _
  rw [idealValue_eq_of_mem_ieSol (C := fun _ : ℝ ↦ nonnegOrthant 2)
    (isPointedCone_nonnegOrthant 2) hmem, absShiftObj_self]

/-- Full image of `absShiftObj φ p` is the closed nonnegative diagonal ray. -/
theorem image_absShiftObj_univ (φ : ℝ → ℝ) (p : ℝ) :
    absShiftObj φ p '' univ = {y : EuclideanSpace ℝ (Fin 2) | y 0 = y 1 ∧ 0 ≤ y 0} := by
  ext y; simp only [mem_image, mem_univ, true_and, Set.mem_ofPred]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ ⟨by simp, abs_nonneg _⟩, fun ⟨heq, hy0⟩ ↦
    ⟨WithLp.toLp 2 ![φ p + y 0], by ext i; fin_cases i <;> simp [abs_of_nonneg hy0, ← heq]⟩⟩

/-- The feasible image `absShiftObj φ p '' univ` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_image_absShiftObj_univ (φ : ℝ → ℝ) (p : ℝ) :
    IsClosed (absShiftObj φ p '' univ) := by
  rw [image_absShiftObj_univ]
  change IsClosed ({y : EuclideanSpace ℝ (Fin 2) | y 0 = y 1} ∩ {y | 0 ≤ y 0})
  exact (isClosed_eq (PiLp.continuous_apply 2 _ 0) (PiLp.continuous_apply 2 _ 1)).inter
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))

/-- `(absShiftObj φ p '' univ) \ nonnegOrthant 2` is empty (hence metrically bounded). -/
theorem diff_nonnegOrthant_image_absShiftObj (φ : ℝ → ℝ) (p : ℝ) :
    (absShiftObj φ p '' univ) \ nonnegOrthant 2 = ∅ := by
  ext y; simp only [image_absShiftObj_univ, Set.mem_sdiff, Set.mem_ofPred, mem_nonnegOrthant_iff,
    mem_empty_iff_false, iff_false, not_and, not_forall, not_le]
  rintro ⟨heq, hy0⟩; push Not; intro i; fin_cases i <;> [exact hy0; exact heq ▸ hy0]

/-- Continuity of `absShiftObj φ p` on `EuclideanSpace ℝ (Fin 1)` for every `p : ℝ`. -/
theorem continuous_absShiftObj (φ : ℝ → ℝ) (p : ℝ) : Continuous (absShiftObj φ p) := by
  rw [show absShiftObj φ p = fun x : EuclideanSpace ℝ (Fin 1) ↦
    |x 0 - φ p| • WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) by ext x i; simp]
  exact (((PiLp.continuous_apply 2 _ 0).sub continuous_const).abs).smul continuous_const

/-- `absShiftObj φ p` is `nonnegOrthant 2`-convex on `EuclideanSpace ℝ (Fin 1)`. -/
theorem isConeConvex_absShiftObj (φ : ℝ → ℝ) (p : ℝ) :
    IsConeConvex (nonnegOrthant 2) (absShiftObj φ p) := by
  rw [isConeConvex_nonnegOrthant_iff]
  refine fun _ ↦ ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [absShiftObj_apply_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show a * x₁ 0 + b * x₂ 0 - φ p = a * (x₁ 0 - φ p) + b * (x₂ 0 - φ p) by
    calc a * x₁ 0 + b * x₂ 0 - φ p = a * x₁ 0 + b * x₂ 0 - (a + b) * φ p := by rw [hab, one_mul]
      _ = a * (x₁ 0 - φ p) + b * (x₂ 0 - φ p) := by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

/-- Uniform convergence of `absShiftObj φ` as `p → p₀` when `φ : ℝ → ℝ` is continuous. -/
theorem tendstoUniformly_absShiftObj {φ : ℝ → ℝ} (hφ : Continuous φ) (p₀ : ℝ) :
    TendstoUniformly (absShiftObj φ) (absShiftObj φ p₀) (𝓝 p₀) := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hφ.continuousAt.tendsto (ε / 2) (half_pos hε)] with p hp x
  have hcoord : |(|x 0 - φ p₀| - |x 0 - φ p|)| ≤ |φ p - φ p₀| :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by ring_nf)
  have hd_le := diag2_dist_le_two_mul |x 0 - φ p₀| |x 0 - φ p|
  rw [← absShiftObj_def φ p₀ x, ← absShiftObj_def φ p x] at hd_le; rw [Real.dist_eq] at hp; linarith

/-- Exact decrease bound `2` of `absShiftObj φ p` at every `x ≠ WithLp.toLp 2 ![φ p]`. -/
theorem exactConeDecreaseBound_absShiftObj_of_ne (φ : ℝ → ℝ) (p : ℝ)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ WithLp.toLp 2 ![φ p]) :
    exactConeDecreaseBound (nonnegOrthant 2) (absShiftObj φ p) x = 2 := by
  have hx0_ne : x 0 ≠ φ p := fun heq ↦ hx (by ext i; fin_cases i; simpa using heq)
  refine le_antisymm ?_ ?_
  · rw [exactConeDecreaseBound_def, exactConeIncreaseBound_def]
    refine sup_le (by norm_num) (iSup₂_le fun α ⟨δ, hαδ⟩ ↦ ?_)
    rw [← isConeDecreasingWithAt_iff] at hαδ
    have hα_le : α ≤ (1 : ℝ) + 1 :=
      diag2_rate_le_of_isConeDecreasingWithAt (absShiftObj_apply_coord φ p) (fun u hu ↦ by
        rw [mem_closedBall, euc1_dist_eq] at hu; have htri := abs_add_le (x 0 - u 0) (u 0 - φ p)
        rw [show (x 0 - u 0) + (u 0 - φ p) = x 0 - φ p by ring, abs_sub_comm (x 0) (u 0)] at htri
        linarith) hαδ
    exact (ENNReal.ofReal_le_ofReal (by linarith : α ≤ 2)).trans_eq (by norm_num)
  · let δ : ℝ := |x 0 - φ p| / 2
    have hδ_pos : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hx0_ne))
    have hwit : IsConeDecreasingWithAt (nonnegOrthant 2) (absShiftObj φ p) x 2 δ := by
      rw [isConeDecreasingWithAt_iff_sub]; refine ⟨by norm_num, hδ_pos, fun r hr0 hrδ ↦ ?_⟩
      let u : EuclideanSpace ℝ (Fin 1) :=
        if φ p < x 0 then WithLp.toLp 2 ![x 0 - r] else WithLp.toLp 2 ![x 0 + r]
      have hu_ball : u ∈ Metric.closedBall x r := by
        rw [mem_closedBall, euc1_dist_eq]; dsimp only [u]; split_ifs <;> simp [abs_of_pos hr0]
      have hsu : |u 0 - φ p| = |x 0 - φ p| - 1 * r := by
        rcases lt_or_gt_of_ne hx0_ne with hlt | hgt
        · have hx_abs : |x 0 - φ p| = φ p - x 0 := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
          have hr_le : r ≤ (φ p - x 0) / 2 := by dsimp [δ] at hrδ; linarith
          simp only [u, not_lt.mpr hlt.le, ↓reduceIte, Matrix.cons_val_zero, hx_abs,
            abs_of_neg (by linarith : x 0 + r - φ p < 0)]; ring
        · have hx_abs : |x 0 - φ p| = x 0 - φ p := abs_of_pos (sub_pos.mpr hgt)
          have hr_le : r ≤ (x 0 - φ p) / 2 := by dsimp [δ] at hrδ; linarith
          simp only [u, hgt, ↓reduceIte, Matrix.cons_val_zero, hx_abs,
            abs_of_pos (by linarith : 0 < x 0 - r - φ p)]; ring
      have hinc := diag2_cthickening_subset (absShiftObj_def φ p) zero_le_one hr0 hsu
      exact ⟨u, hu_ball, (show (1 + 1 : ℝ) * r = 2 * r by ring) ▸ hinc⟩
    exact (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2).trans_le
      (le_exactConeDecreaseBound_of_isConeDecreasingWithAt hwit)

/-- Exact `nonnegOrthant 2`-decrease bound `1` at the minimizer `WithLp.toLp 2 ![φ p]`. -/
@[simp] theorem exactConeDecreaseBound_absShiftObj_self (φ : ℝ → ℝ) (p : ℝ) :
    exactConeDecreaseBound (nonnegOrthant 2) (absShiftObj φ p) (WithLp.toLp 2 ![φ p]) = 1 :=
  exactConeDecreaseBound_eq_one_of_not_exists fun ⟨α, _, hαδ⟩ ↦ by
    have hα_le : α ≤ (0 : ℝ) + 1 :=
      diag2_rate_le_of_isConeDecreasingWithAt (absShiftObj_apply_coord φ p) (fun _ _ ↦ by simp) hαδ
    linarith [(isConeDecreasingWithAt_iff_sub.mp hαδ).1]

/-- Uniform decrease constant of the unconstrained family `absShiftObj φ` equals `2`. -/
@[simp] theorem vopDecreaseConst_absShiftObj (φ : ℝ → ℝ) :
    vopDecreaseConst (fun _ : ℝ ↦ nonnegOrthant 2) (absShiftObj φ) (fun _ ↦ univ) = 2 := by
  refine le_antisymm ?_ ?_
  · let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![φ 0 + 1]
    have hx₁_ne : x₁ ≠ WithLp.toLp 2 ![φ 0] := fun heq ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
      simp only [x₁, Matrix.cons_val_zero] at h0; linarith
    have hnot : ¬ vopMap (absShiftObj φ) (fun _ : ℝ ↦ univ) 0 x₁ ⊆ nonnegOrthant 2 := fun hsub ↦
      hx₁_ne (mem_singleton_iff.mp (by
        rw [← ieSol_absShiftObj]; exact mem_ieSol_iff.mpr ⟨mem_univ _, hsub⟩))
    exact (vopDecreaseConst_le_of_mem (C := fun _ : ℝ ↦ nonnegOrthant 2) hnot
      (mem_univ x₁)).trans_eq (exactConeDecreaseBound_absShiftObj_of_ne φ 0 hx₁_ne)
  · rw [vopDecreaseConst_def]
    refine le_iInf fun p ↦ le_iInf fun x ↦ le_iInf fun hnot ↦ le_iInf fun _ ↦ ?_
    have hx_ne : x ≠ WithLp.toLp 2 ![φ p] := fun heq ↦ hnot <|
      (mem_ieSol_iff.mp (by rw [ieSol_absShiftObj]; exact mem_singleton_iff.mpr heq)).2
    rw [exactConeDecreaseBound_absShiftObj_of_ne φ p hx_ne]

/-- Continuous selection and continuous ideal value for `absShiftObj φ` when `Continuous φ`. -/
theorem exists_continuous_selection_absShiftObj {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (∀ p : ℝ,
      (ieSol (fun _ : ℝ ↦ nonnegOrthant 2) (absShiftObj φ) (fun _ ↦ univ) p).Nonempty) ∧
      (∃ s : ℝ → EuclideanSpace ℝ (Fin 1), Continuous s ∧
        ∀ p : ℝ, s p ∈ ieSol (fun _ : ℝ ↦ nonnegOrthant 2) (absShiftObj φ) (fun _ ↦ univ) p) ∧
      Continuous (idealValue (fun _ : ℝ ↦ nonnegOrthant 2) (absShiftObj φ) (fun _ ↦ univ)) := by
  let R₀ : ℝ → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ univ
  have hC := isProperNontrivialCone_nonnegOrthant 2; have hC_pt := isPointedCone_nonnegOrthant 2
  have hR : ∀ p : ℝ, (R₀ p).Nonempty ∧ IsClosed (R₀ p) := fun _ ↦ ⟨univ_nonempty, isClosed_univ⟩
  have himg : ∀ p : ℝ, IsClosed (absShiftObj φ p '' R₀ p) ∧
      IsBounded ((absShiftObj φ p '' R₀ p) \ nonnegOrthant 2) := fun p ↦
    ⟨isClosed_image_absShiftObj_univ φ p, by
      dsimp only [R₀]; rw [diff_nonnegOrthant_image_absShiftObj]; exact isBounded_empty⟩
  have hdec_gt : 1 < vopDecreaseConst (fun _ : ℝ ↦ nonnegOrthant 2) (absShiftObj φ) R₀ := by
    dsimp only [R₀]; rw [vopDecreaseConst_absShiftObj]; norm_num
  have hℓ_lt : ENNReal.ofReal (1 / 2 : ℝ) <
      vopDecreaseConst (fun _ : ℝ ↦ nonnegOrthant 2) (absShiftObj φ) R₀ - 1 := by
    dsimp only [R₀]; rw [vopDecreaseConst_absShiftObj,
      ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top (by norm_num : (2 : ℝ≥0∞) = 1 + 1),
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have hf_lip : ∀ p : ℝ, ∀ x₁ ∈ (R₀ p)ᶜ, ∀ x₂ ∈ (R₀ p)ᶜ,
      dist (absShiftObj φ p x₁) (absShiftObj φ p x₂) ≤ (1 / 2 : ℝ) * dist x₁ x₂ :=
    fun _ _ hx₁ ↦ False.elim (hx₁ (mem_univ _))
  have hR_uhc : UpperHemicontinuous R₀ := upperHemicontinuous_iff_forall_isOpen.mpr
    fun _ _ _ hsub ↦ Filter.Eventually.of_forall fun _ ↦ hsub
  have hR_lhc : LowerHemicontinuous R₀ := fun _ ↦ lowerHemicontinuousAt_iff.mpr
    fun _ _ hne_inter ↦ Filter.Eventually.of_forall fun _ ↦ hne_inter
  obtain ⟨hne, hsel⟩ := exists_continuous_selection_ieSol hC hC_pt hR himg hdec_gt
    (continuous_absShiftObj φ) (by norm_num) hℓ_lt hf_lip (isConeConvex_absShiftObj φ)
    (tendstoUniformly_absShiftObj hφ) hR_uhc hR_lhc (fun _ ↦ convex_univ)
  exact ⟨hne, hsel, continuous_idealValue hC hC_pt hR himg hdec_gt (continuous_absShiftObj φ)
    (by norm_num) hℓ_lt hf_lip (tendstoUniformly_absShiftObj hφ) hR_uhc hR_lhc⟩

/-- **Non-degenerate moving-constraint witness** for `exists_continuous_selection_ieSol` and
`continuous_idealValue` with both `R p` and `(R p)ᶜ` nonempty for all `p : ℝ` and `ℓ_f = 1 > 0`. -/
theorem exists_moving_constraint_vop_witness :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := nonnegOrthant 2
    let R : ℝ → Set (EuclideanSpace ℝ (Fin 1)) := fun p ↦ {x | x 0 ≤ p}
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun p x ↦
      WithLp.toLp 2 ![max (4 * (p - x 0)) ((x 0 - p) / 2), max (4 * (p - x 0)) ((x 0 - p) / 2)]
    let ℓ_f : ℝ := 1
    (∀ p : ℝ, (R p).Nonempty ∧ (R p)ᶜ.Nonempty) ∧ IsProperNontrivialCone C ∧ IsPointedCone C ∧
      (∀ p : ℝ, (R p).Nonempty ∧ IsClosed (R p)) ∧
      (∀ p : ℝ, IsClosed (f p '' R p) ∧ IsBounded ((f p '' R p) \ C)) ∧
      (5 : ℝ≥0∞) ≤ vopDecreaseConst (fun _ ↦ C) f R ∧ (∀ p : ℝ, Continuous (f p)) ∧ 0 < ℓ_f ∧
      ENNReal.ofReal ℓ_f < vopDecreaseConst (fun _ ↦ C) f R - 1 ∧
      (∀ p : ℝ, ∀ x₁ ∈ (R p)ᶜ, ∀ x₂ ∈ (R p)ᶜ, dist (f p x₁) (f p x₂) ≤ ℓ_f * dist x₁ x₂) ∧
      (∀ p : ℝ, IsConeConvex C (f p)) ∧ (∀ p₀ : ℝ, TendstoUniformly f (f p₀) (𝓝 p₀)) ∧
      UpperHemicontinuous R ∧ LowerHemicontinuous R ∧ (∀ p : ℝ, Convex ℝ (R p)) ∧
      (∀ p : ℝ, ieSol (fun _ ↦ C) f R p = {WithLp.toLp 2 ![p]}) ∧
      (∃ s : ℝ → EuclideanSpace ℝ (Fin 1), Continuous s ∧ ∀ p : ℝ, s p ∈ ieSol (fun _ ↦ C) f R p) ∧
      Continuous (idealValue (fun _ ↦ C) f R) := by
  dsimp only; let C : Set (EuclideanSpace ℝ (Fin 2)) := nonnegOrthant 2
  let R : ℝ → Set (EuclideanSpace ℝ (Fin 1)) := fun p ↦ {x | x 0 ≤ p}
  let s : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun p x ↦ max (4 * (p - x 0)) ((x 0 - p) / 2)
  let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun p x ↦ WithLp.toLp 2 ![s p x, s p x]
  have hf_coord : ∀ p x (i : Fin 2), f p x i = s p x := fun _ _ i ↦ by fin_cases i <;> rfl
  have hs_on_R : ∀ p : ℝ, ∀ x ∈ R p, s p x = 4 * (p - x 0) := fun p x hx ↦
    max_eq_left (by have : x 0 ≤ p := hx; linarith)
  have hs_on_compl : ∀ p : ℝ, ∀ x ∈ (R p)ᶜ, s p x = (x 0 - p) / 2 := fun p x hx ↦
    max_eq_right (by have : p < x 0 := not_le.mp hx; linarith)
  have himg_eq : ∀ p : ℝ, f p '' R p = absShiftObj id p '' univ := fun p ↦ by
    rw [image_absShiftObj_univ]; ext y; simp only [mem_image, Set.mem_ofPred]
    refine ⟨?_, fun ⟨heq, hy0⟩ ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩; have : x 0 ≤ p := hx; exact ⟨rfl, by simp [f, hs_on_R p x hx]; linarith⟩
    · let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![p - y 0 / 4]
      have hx_mem : x ∈ R p := by change x 0 ≤ p; simp only [x, Matrix.cons_val_zero]; linarith
      exact ⟨x, hx_mem, by ext i; fin_cases i <;> simp [f, hs_on_R p x hx_mem, x, ← heq] <;> ring⟩
  have hsol_eq : ∀ p : ℝ, ieSol (fun _ : ℝ ↦ C) f R p = {WithLp.toLp 2 ![p]} := fun p ↦ by
    ext x; rw [mem_ieSol_iff_forall_coneLe, mem_singleton_iff]
    let p₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![p]
    have hp_mem : p₁ ∈ R p := by change p₁ 0 ≤ p; simp [p₁]
    have hfp : f p p₁ = 0 := by ext i; fin_cases i <;> simp [f, hs_on_R p _ hp_mem, p₁]
    refine ⟨fun ⟨hxR, hall⟩ ↦ ?_, fun h ↦ ?_⟩
    · have h0 := hall p₁ hp_mem; rw [coneLe_iff, hfp, zero_sub, mem_nonnegOrthant_iff] at h0
      have h00 := h0 0; simp only [PiLp.neg_apply, hf_coord, hs_on_R p x hxR] at h00
      have hx0 : x 0 = p := by have : x 0 ≤ p := hxR; linarith
      ext i; fin_cases i; simpa using hx0
    · subst h; refine ⟨hp_mem, fun z hz ↦ ?_⟩; rw [coneLe_iff, hfp, sub_zero, mem_nonnegOrthant_iff]
      intro i; simp only [hf_coord, hs_on_R p z hz]; have : z 0 ≤ p := hz; linarith
  have hdec_ge : (5 : ℝ≥0∞) ≤ vopDecreaseConst (fun _ : ℝ ↦ C) f R := by
    rw [vopDecreaseConst_def]
    refine le_iInf fun p ↦ le_iInf fun x ↦ le_iInf fun hnot ↦ le_iInf fun hxR ↦ ?_
    have hx_lt_p : x 0 < p := lt_of_le_of_ne hxR fun heq ↦ hnot <| by
      have hmem : x ∈ ieSol (fun _ : ℝ ↦ C) f R p := by
        rw [hsol_eq p, mem_singleton_iff]; ext i; fin_cases i; simpa using heq
      exact (mem_ieSol_iff.mp hmem).2
    have hwit : IsConeDecreasingWithAt C (f p) x 5 (p - x 0) := by
      rw [isConeDecreasingWithAt_iff_sub]
      refine ⟨by norm_num, sub_pos.mpr hx_lt_p, fun r hr0 hrδ ↦ ?_⟩
      let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x 0 + r]
      have hu_ball : u ∈ Metric.closedBall x r := by
        rw [Metric.mem_closedBall, euc1_dist_eq]; simp [u, abs_of_pos hr0]
      have hu_R : u ∈ R p := by change u 0 ≤ p; simp only [u, Matrix.cons_val_zero]; linarith
      have hsu : s p u = s p x - 4 * r := by
        rw [hs_on_R p u hu_R, hs_on_R p x hxR]; simp only [u, Matrix.cons_val_zero]; ring
      have hinc := diag2_cthickening_subset (g := f p) (s := s p) (fun _ ↦ rfl)
        (by norm_num : (0 : ℝ) ≤ 4) hr0 hsu
      exact ⟨u, hu_ball, (show (4 + 1 : ℝ) * r = 5 * r by ring) ▸ hinc⟩
    exact (by norm_num : (5 : ℝ≥0∞) = ENNReal.ofReal 5).trans_le
      (le_exactConeDecreaseBound_of_isConeDecreasingWithAt hwit)
  have hC := isProperNontrivialCone_nonnegOrthant 2; have hC_pt := isPointedCone_nonnegOrthant 2
  have hR : ∀ p : ℝ, (R p).Nonempty ∧ IsClosed (R p) := fun p ↦
    ⟨⟨WithLp.toLp 2 ![p], by change (WithLp.toLp 2 ![p] : EuclideanSpace ℝ (Fin 1)) 0 ≤ p; simp⟩,
      isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const⟩
  have himg : ∀ p : ℝ, IsClosed (f p '' R p) ∧ IsBounded ((f p '' R p) \ C) := fun p ↦ by
    rw [himg_eq p]; refine ⟨isClosed_image_absShiftObj_univ id p, ?_⟩
    dsimp only [C]; rw [diff_nonnegOrthant_image_absShiftObj]; exact isBounded_empty
  have hdec_gt : 1 < vopDecreaseConst (fun _ : ℝ ↦ C) f R := lt_of_lt_of_le (by norm_num) hdec_ge
  have hf_cont : ∀ p : ℝ, Continuous (f p) := fun p ↦ by
    rw [show f p = fun x : EuclideanSpace ℝ (Fin 1) ↦
      s p x • WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) by ext x i; fin_cases i <;> simp [f]]
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := PiLp.continuous_apply 2 _ 0
    exact (((continuous_const.mul (continuous_const.sub hc0)).max
      ((hc0.sub continuous_const).div_const 2)).smul continuous_const)
  have hℓ_lt : ENNReal.ofReal 1 < vopDecreaseConst (fun _ : ℝ ↦ C) f R - 1 := by
    rw [ENNReal.ofReal_one]
    have h5_sub : (5 : ℝ≥0∞) - 1 = 4 := ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top (by norm_num)
    exact lt_of_lt_of_le (by norm_num) (h5_sub ▸ tsub_le_tsub_right hdec_ge 1)
  have hf_lip : ∀ p : ℝ, ∀ x₁ ∈ (R p)ᶜ, ∀ x₂ ∈ (R p)ᶜ,
      dist (f p x₁) (f p x₂) ≤ 1 * dist x₁ x₂ := fun p x₁ hx₁ x₂ hx₂ ↦ by
    rw [one_mul, euc1_dist_eq]; refine (diag2_dist_le_two_mul (s p x₁) (s p x₂)).trans ?_
    rw [hs_on_compl p x₁ hx₁, hs_on_compl p x₂ hx₂,
      show (x₁ 0 - p) / 2 - (x₂ 0 - p) / 2 = (x₁ 0 - x₂ 0) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hf_conv : ∀ p : ℝ, IsConeConvex C (f p) := fun p ↦ by
    rw [isConeConvex_nonnegOrthant_iff]
    refine fun _ ↦ ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    simp only [hf_coord, s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, max_le_iff]
    have hp : a * p + b * p = p := by rw [← add_mul, hab, one_mul]
    let m₁ := max (4 * (p - x₁ 0)) ((x₁ 0 - p) / 2); let m₂ := max (4 * (p - x₂ 0)) ((x₂ 0 - p) / 2)
    exact ⟨by linarith [mul_le_mul_of_nonneg_left (le_max_left _ _ : _ ≤ m₁) ha,
        mul_le_mul_of_nonneg_left (le_max_left _ _ : _ ≤ m₂) hb],
      by linarith [mul_le_mul_of_nonneg_left (le_max_right _ _ : _ ≤ m₁) ha,
        mul_le_mul_of_nonneg_left (le_max_right _ _ : _ ≤ m₂) hb]⟩
  have hf_unif : ∀ p₀ : ℝ, TendstoUniformly f (f p₀) (𝓝 p₀) := fun p₀ ↦ by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    filter_upwards [Metric.ball_mem_nhds p₀ (by positivity : 0 < ε / 8)] with p hp x
    rw [Metric.mem_ball, Real.dist_eq] at hp
    have hdiff : |s p₀ x - s p x| ≤ 4 * |p - p₀| := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · rw [show 4 * (p₀ - x 0) - 4 * (p - x 0) = -(4 * (p - p₀)) by ring,
          abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      · rw [show (x 0 - p₀) / 2 - (x 0 - p) / 2 = (p - p₀) / 2 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg (p - p₀)]
    linarith [diag2_dist_le_two_mul (s p₀ x) (s p x)]
  have hR_uhc : UpperHemicontinuous R := upperHemicontinuous_iff_forall_isOpen.mpr
    fun p₀ U hU hsub ↦ by
      let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![p₀]
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := isOpen_iff.mp hU x₀ (hsub (by change x₀ 0 ≤ p₀; simp [x₀]))
      filter_upwards [Metric.ball_mem_nhds p₀ hδ_pos] with p hp x hx
      rw [Metric.mem_ball, Real.dist_eq] at hp
      rcases le_or_gt (x 0) p₀ with hle | hgt
      · exact hsub hle
      · refine hδ_ball ?_; rw [Metric.mem_ball, euc1_dist_eq]
        simp only [x₀, Matrix.cons_val_zero, abs_of_pos (sub_pos.mpr hgt)]
        have : x 0 ≤ p := hx; linarith [(abs_lt.mp hp).2]
  have hR_lhc : LowerHemicontinuous R := fun p₀ ↦ lowerHemicontinuousAt_iff.mpr
    fun U hU ⟨x₀, hx₀_R, hx₀_U⟩ ↦ by
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := isOpen_iff.mp hU x₀ hx₀_U
      filter_upwards [Metric.ball_mem_nhds p₀ hδ_pos] with p hp
      rw [Metric.mem_ball, Real.dist_eq] at hp
      let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![min (x₀ 0) p]
      refine ⟨z, by change z 0 ≤ p; simp [z], hδ_ball ?_⟩
      rw [Metric.mem_ball, euc1_dist_eq]; simp only [z, Matrix.cons_val_zero]
      rcases le_total (x₀ 0) p with hle | hge
      · rw [min_eq_left hle, sub_self, abs_zero]; exact hδ_pos
      · rw [min_eq_right hge, abs_of_nonpos (sub_nonpos.mpr hge)]
        have : x₀ 0 ≤ p₀ := hx₀_R; linarith [(abs_lt.mp hp).1]
  have hR_conv : ∀ p : ℝ, Convex ℝ (R p) := fun p x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
    change a * x₁ 0 + b * x₂ 0 ≤ p; have hp : a * p + b * p = p := by rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left (show x₁ 0 ≤ p from hx₁) ha,
      mul_le_mul_of_nonneg_left (show x₂ 0 ≤ p from hx₂) hb]
  have hboth_ne : ∀ p : ℝ, (R p).Nonempty ∧ (R p)ᶜ.Nonempty := fun p ↦ ⟨(hR p).1,
    ⟨WithLp.toLp 2 ![p + 1],
      by change ¬ (WithLp.toLp 2 ![p + 1] : EuclideanSpace ℝ (Fin 1)) 0 ≤ p; simp⟩⟩
  have hsel := (exists_continuous_selection_ieSol hC hC_pt hR himg hdec_gt hf_cont
    zero_le_one hℓ_lt hf_lip hf_conv hf_unif hR_uhc hR_lhc hR_conv).2
  have hval := continuous_idealValue hC hC_pt hR himg hdec_gt hf_cont zero_le_one hℓ_lt
    hf_lip hf_unif hR_uhc hR_lhc
  exact ⟨hboth_ne, hC, hC_pt, hR, himg, hdec_ge, hf_cont, zero_lt_one, hℓ_lt, hf_lip,
    hf_conv, hf_unif, hR_uhc, hR_lhc, hR_conv, hsol_eq, hsel, hval⟩

end Papers.arxiv_2405_01123
