module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nis Meinert, "Walking Your Frog Fast in 4
   LoC", arXiv:2404.05708, https://arxiv.org/abs/2404.05708. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2404_05708.Coupling

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Fold
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Continuous Fréchet Distance and the Eiter–Mannila Bound (Section 2)

Formalization of the continuous Fréchet distance `δ_F` (`main.tex:175-180`), its comparison with
the Hausdorff distance (`main.tex:183`), its pseudometric properties (`main.tex:187`), polygonal
curve interpolation, and the Eiter–Mannila (1994) approximation bounds
`δ_F(p, q) ≤ δ_dF(p, q) ≤ δ_F(p, q) + max {ε_p, ε_q}` (`main.tex:202-205`) for Nis Meinert,
*Walking Your Frog Fast in 4 LoC* (`arXiv:2404.05708`).

## Main definitions

* `Papers.arxiv_2404_05708.Reparametrization`: continuous, non-decreasing surjection
  `[0, 1] → [0, 1]`.
* `Papers.arxiv_2404_05708.reparamCost`: supremum leash length under a pair of
  reparametrizations.
* `Papers.arxiv_2404_05708.continuousFrechetDist`: continuous Fréchet distance `δ_F(p, q)`.
* `Papers.arxiv_2404_05708.polygonalCurve`: piecewise-linear polygonal curve interpolating a
  finite vertex sequence in a real normed space.
* `Papers.arxiv_2404_05708.maxEdgeLength`: maximum distance `ε_p` between consecutive vertices.

## Main results

* `hausdorffDist_le_continuousFrechetDist`: `δ_H(range p, range q) ≤ δ_F(p, q)` (`main.tex:183`).
* `continuousFrechetDist_nonneg`, `continuousFrechetDist_self`, `continuousFrechetDist_symm`,
  `continuousFrechetDist_triangle`: pseudometric laws for `δ_F` (`main.tex:187`).
* `continuousFrechetDist_le_discreteFrechetDist` and
  `discreteFrechetDist_le_continuousFrechetDist_add_max`: Eiter–Mannila approximation inequality
  (`main.tex:202-205`).
-/

public section

namespace Papers.arxiv_2404_05708

private theorem zero_le_I (t : unitInterval) : (0 : unitInterval) ≤ t := t.2.1

private theorem le_one_I (t : unitInterval) : t ≤ (1 : unitInterval) := t.2.2

/-- A continuous, non-decreasing surjection `[0, 1] → [0, 1]` (`main.tex:176`). -/
@[ext]
structure Reparametrization where
  /-- The underlying continuous map on `[0, 1]`. -/
  toFun : C(unitInterval, unitInterval)
  /-- Non-decreasing (no backtracking). -/
  monotone : Monotone toFun
  /-- Surjective onto `[0, 1]`. -/
  surjective : Function.Surjective toFun

namespace Reparametrization

/-- The identity reparametrization. -/
def id : Reparametrization where
  toFun := ContinuousMap.id unitInterval
  monotone := monotone_id
  surjective := Function.surjective_id

/-- Composition of reparametrizations. -/
def comp (α β : Reparametrization) : Reparametrization where
  toFun := α.toFun.comp β.toFun
  monotone := α.monotone.comp β.monotone
  surjective := α.surjective.comp β.surjective

/-- Every reparametrization fixes `0`. -/
@[simp]
theorem map_zero (α : Reparametrization) : α.toFun 0 = 0 := by
  rcases α.surjective 0 with ⟨t, ht⟩
  apply le_antisymm
  · calc α.toFun 0 ≤ α.toFun t := α.monotone (zero_le_I t)
      _ = 0 := ht
  · exact zero_le_I _

/-- Every reparametrization fixes `1`. -/
@[simp]
theorem map_one (α : Reparametrization) : α.toFun 1 = 1 := by
  rcases α.surjective 1 with ⟨t, ht⟩
  apply le_antisymm
  · exact le_one_I _
  · calc 1 = α.toFun t := ht.symm
      _ ≤ α.toFun 1 := α.monotone (le_one_I t)

/-- A continuous monotone map `[0, 1] → [0, 1]` fixing `0` and `1` is surjective, hence a
`Reparametrization`. -/
def ofEndpoints (f : C(unitInterval, unitInterval)) (hmono : Monotone f)
    (h0 : f 0 = 0) (h1 : f 1 = 1) : Reparametrization where
  toFun := f
  monotone := hmono
  surjective := by
    intro y
    have hcont : ContinuousOn (fun x : ℝ ↦ (f (Set.projIcc 0 1 zero_le_one x) : ℝ))
        (Set.Icc 0 1) := by
      have hc : Continuous (fun x : ℝ ↦ (f (Set.projIcc 0 1 zero_le_one x) : ℝ)) :=
        continuous_subtype_val.comp (f.continuous.comp continuous_projIcc)
      exact hc.continuousOn
    have hmem : (y : ℝ) ∈ Set.Icc
        (f (Set.projIcc 0 1 zero_le_one 0) : ℝ) (f (Set.projIcc 0 1 zero_le_one 1) : ℝ) := by
      have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by
        apply Subtype.ext; simp
      have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := by
        apply Subtype.ext; simp
      rw [hp0, hp1, h0, h1]
      exact y.2
    rcases intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont hmem with ⟨x, hx, hfx⟩
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    have hpx : Set.projIcc (0 : ℝ) 1 zero_le_one x = ⟨x, hx⟩ :=
      Set.projIcc_of_mem zero_le_one hx
    rw [← hpx]
    exact hfx

private def perturbFn (α : Reparametrization) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (t : unitInterval) : unitInterval :=
  ⟨(1 - ε) * (α.toFun t : ℝ) + ε * (t : ℝ), by
    constructor
    · nlinarith [unitInterval.nonneg (α.toFun t), unitInterval.nonneg t]
    · nlinarith [unitInterval.le_one (α.toFun t), unitInterval.le_one t]⟩

private theorem continuous_perturbFn (α : Reparametrization) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Continuous (perturbFn α hε0 hε1) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_const.mul (continuous_subtype_val.comp α.toFun.continuous)).add
    (continuous_const.mul continuous_subtype_val)

private theorem strictMono_perturbFn (α : Reparametrization) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    StrictMono (perturbFn α hε0 hε1) := by
  intro s t hst
  change (1 - ε) * (α.toFun s : ℝ) + ε * (s : ℝ) < (1 - ε) * (α.toFun t : ℝ) + ε * (t : ℝ)
  have hmono : (α.toFun s : ℝ) ≤ (α.toFun t : ℝ) := α.monotone (le_of_lt hst)
  have hlt : (s : ℝ) < (t : ℝ) := hst
  nlinarith

/-- Strict-monotone perturbation `(1 - ε) * α(t) + ε * t` for `0 < ε < 1`, realized as a
homeomorphism of `[0, 1]`. -/
noncomputable def perturbHomeo (α : Reparametrization) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    unitInterval ≃ₜ unitInterval := by
  have hg_cont := continuous_perturbFn α hε0 hε1
  have hg_strict := strictMono_perturbFn α hε0 hε1
  have hg0 : perturbFn α hε0 hε1 0 = 0 := by apply Subtype.ext; simp [perturbFn, α.map_zero]
  have hg1 : perturbFn α hε0 hε1 1 = 1 := by apply Subtype.ext; simp [perturbFn, α.map_one]
  let r := ofEndpoints ⟨perturbFn α hε0 hε1, hg_cont⟩ hg_strict.monotone hg0 hg1
  have hbij : Function.Bijective (perturbFn α hε0 hε1) := ⟨hg_strict.injective, r.surjective⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij) hg_cont

/-- Pointwise evaluation of `perturbHomeo`. -/
theorem perturbHomeo_apply (α : Reparametrization) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (t : unitInterval) :
    (α.perturbHomeo hε0 hε1 t : ℝ) = (1 - ε) * (α.toFun t : ℝ) + ε * (t : ℝ) := by
  rfl

/-- Uniform approximation bound for `perturbHomeo`. -/
theorem perturbHomeo_dist_le (α : Reparametrization) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (t : unitInterval) :
    dist (α.perturbHomeo hε0 hε1 t) (α.toFun t) ≤ ε := by
  rw [Subtype.dist_eq, Real.dist_eq, perturbHomeo_apply]
  have hdiff : (1 - ε) * (α.toFun t : ℝ) + ε * (t : ℝ) - (α.toFun t : ℝ) =
      ε * ((t : ℝ) - (α.toFun t : ℝ)) := by ring
  rw [hdiff, abs_mul, abs_of_pos hε0]
  have habs : |(t : ℝ) - (α.toFun t : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [unitInterval.nonneg t, unitInterval.le_one t,
      unitInterval.nonneg (α.toFun t), unitInterval.le_one (α.toFun t)]
  nlinarith

/-- The inverse of `perturbHomeo` is a `Reparametrization`. -/
noncomputable def perturbHomeoSymm (α : Reparametrization) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Reparametrization where
  toFun := ⟨(α.perturbHomeo hε0 hε1).symm, (α.perturbHomeo hε0 hε1).symm.continuous⟩
  monotone := by
    intro x y hxy
    by_contra hlt
    push Not at hlt
    have h1 : (α.perturbHomeo hε0 hε1) ((α.perturbHomeo hε0 hε1).symm y) <
        (α.perturbHomeo hε0 hε1) ((α.perturbHomeo hε0 hε1).symm x) :=
      strictMono_perturbFn α hε0 hε1 hlt
    simp only [Homeomorph.apply_symm_apply] at h1
    exact not_lt_of_ge hxy h1
  surjective := (α.perturbHomeo hε0 hε1).symm.surjective

/-- The forward map `perturbHomeo` is a `Reparametrization`. -/
noncomputable def perturbHomeoReparam (α : Reparametrization) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Reparametrization where
  toFun := ⟨α.perturbHomeo hε0 hε1, (α.perturbHomeo hε0 hε1).continuous⟩
  monotone := (strictMono_perturbFn α hε0 hε1).monotone
  surjective := (α.perturbHomeo hε0 hε1).surjective

end Reparametrization

/-- Maximum leash length between curves `p, q` under reparametrizations `α, β`. -/
noncomputable def reparamCost {X : Type*} [PseudoMetricSpace X]
    (p q : C(unitInterval, X)) (α β : Reparametrization) : ℝ :=
  ⨆ t : unitInterval, dist (p (α.toFun t)) (q (β.toFun t))

private theorem continuous_reparamDist {X : Type*} [PseudoMetricSpace X]
    (p q : C(unitInterval, X)) (α β : Reparametrization) :
    Continuous (fun t : unitInterval ↦ dist (p (α.toFun t)) (q (β.toFun t))) :=
  (p.continuous.comp α.toFun.continuous).dist (q.continuous.comp β.toFun.continuous)

/-- The pointwise distances under `(α, β)` are bounded above. -/
theorem bddAbove_reparamDist {X : Type*} [PseudoMetricSpace X]
    (p q : C(unitInterval, X)) (α β : Reparametrization) :
    BddAbove (Set.range fun t : unitInterval ↦ dist (p (α.toFun t)) (q (β.toFun t))) :=
  (isCompact_range (continuous_reparamDist p q α β)).bddAbove

/-- Pointwise distance is bounded by `reparamCost`. -/
theorem dist_le_reparamCost {X : Type*} [PseudoMetricSpace X]
    (p q : C(unitInterval, X)) (α β : Reparametrization) (t : unitInterval) :
    dist (p (α.toFun t)) (q (β.toFun t)) ≤ reparamCost p q α β :=
  le_ciSup (bddAbove_reparamDist p q α β) t

/-- Characterization of upper bounds on `reparamCost`. -/
theorem reparamCost_le_iff {X : Type*} [PseudoMetricSpace X]
    (p q : C(unitInterval, X)) (α β : Reparametrization) (r : ℝ) :
    reparamCost p q α β ≤ r ↔ ∀ t : unitInterval, dist (p (α.toFun t)) (q (β.toFun t)) ≤ r :=
  ciSup_le_iff (bddAbove_reparamDist p q α β)

/-- `reparamCost` is nonnegative. -/
theorem reparamCost_nonneg {X : Type*} [PseudoMetricSpace X]
    (p q : C(unitInterval, X)) (α β : Reparametrization) :
    0 ≤ reparamCost p q α β :=
  le_trans dist_nonneg (dist_le_reparamCost p q α β 0)

/-- The continuous Fréchet distance `δ_F(p, q)` between continuous curves in a pseudometric space
(`main.tex:175-180`). -/
noncomputable def continuousFrechetDist {X : Type*} [PseudoMetricSpace X]
    (p q : C(unitInterval, X)) : ℝ :=
  sInf { r : ℝ | ∃ α β : Reparametrization, reparamCost p q α β = r }

private theorem bddBelow_reparamCostSet {X : Type*} [PseudoMetricSpace X]
    (p q : C(unitInterval, X)) :
    BddBelow { r : ℝ | ∃ α β : Reparametrization, reparamCost p q α β = r } :=
  ⟨0, fun _ ⟨α, β, hr⟩ ↦ hr ▸ reparamCost_nonneg p q α β⟩

private theorem nonempty_reparamCostSet {X : Type*} [PseudoMetricSpace X]
    (p q : C(unitInterval, X)) :
    { r : ℝ | ∃ α β : Reparametrization, reparamCost p q α β = r }.Nonempty :=
  ⟨reparamCost p q .id .id, .id, .id, rfl⟩

/-- `continuousFrechetDist p q` is at most the cost of any pair of reparametrizations. -/
theorem continuousFrechetDist_le_reparamCost {X : Type*} [PseudoMetricSpace X]
    (p q : C(unitInterval, X)) (α β : Reparametrization) :
    continuousFrechetDist p q ≤ reparamCost p q α β :=
  csInf_le (bddBelow_reparamCostSet p q) ⟨α, β, rfl⟩

/-- Lower bound criterion for `continuousFrechetDist`. -/
theorem le_continuousFrechetDist {X : Type*} [PseudoMetricSpace X]
    (p q : C(unitInterval, X)) {r : ℝ}
    (hr : ∀ α β : Reparametrization, r ≤ reparamCost p q α β) :
    r ≤ continuousFrechetDist p q :=
  le_csInf (nonempty_reparamCostSet p q) fun _ ⟨α, β, h⟩ ↦ h ▸ hr α β

/-- Nonnegativity of the continuous Fréchet distance. -/
theorem continuousFrechetDist_nonneg {X : Type*} [PseudoMetricSpace X]
    (p q : C(unitInterval, X)) :
    0 ≤ continuousFrechetDist p q :=
  le_continuousFrechetDist p q fun α β ↦ reparamCost_nonneg p q α β

/-- Self-distance vanishes for the continuous Fréchet distance. -/
theorem continuousFrechetDist_self {X : Type*} [PseudoMetricSpace X]
    (p : C(unitInterval, X)) :
    continuousFrechetDist p p = 0 := by
  apply le_antisymm
  · refine le_trans (continuousFrechetDist_le_reparamCost p p .id .id) ?_
    rw [reparamCost_le_iff]
    intro t
    simp [Reparametrization.id]
  · exact continuousFrechetDist_nonneg p p

/-- Symmetry of the continuous Fréchet distance (`main.tex:187`). -/
theorem continuousFrechetDist_symm {X : Type*} [PseudoMetricSpace X]
    (p q : C(unitInterval, X)) :
    continuousFrechetDist p q = continuousFrechetDist q p := by
  have hcost : ∀ α β : Reparametrization, reparamCost p q α β = reparamCost q p β α := by
    intro α β
    unfold reparamCost
    congr 1
    ext t
    exact dist_comm _ _
  apply le_antisymm
  · exact le_continuousFrechetDist q p fun β α ↦
      (hcost α β) ▸ continuousFrechetDist_le_reparamCost p q α β
  · exact le_continuousFrechetDist p q fun α β ↦
      (hcost α β).symm ▸ continuousFrechetDist_le_reparamCost q p β α

/-- Triangle inequality for the continuous Fréchet distance (`main.tex:187`). -/
theorem continuousFrechetDist_triangle {X : Type*} [PseudoMetricSpace X]
    (p q r : C(unitInterval, X)) :
    continuousFrechetDist p r ≤ continuousFrechetDist p q + continuousFrechetDist q r := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hδ4 : 0 < δ / 4 := by linarith
  have huc : UniformContinuous q := CompactSpace.uniformContinuous_of_continuous q.continuous
  rw [Metric.uniformContinuous_iff] at huc
  rcases huc (δ / 4) hδ4 with ⟨η, hη, hq_uc⟩
  let ε : ℝ := min (1 / 2) (η / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεη : ε < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hlt1 : continuousFrechetDist p q < continuousFrechetDist p q + δ / 4 := by linarith
  have hlt2 : continuousFrechetDist q r < continuousFrechetDist q r + δ / 4 := by linarith
  rcases exists_lt_of_csInf_lt (nonempty_reparamCostSet p q) hlt1 with
    ⟨c1, ⟨α1, β1, rfl⟩, hc1⟩
  rcases exists_lt_of_csInf_lt (nonempty_reparamCostSet q r) hlt2 with
    ⟨c2, ⟨α2, β2, rfl⟩, hc2⟩
  let β1_inv := β1.perturbHomeoSymm hε0 hε1
  let α2_p := α2.perturbHomeoReparam hε0 hε1
  let α := α1.comp (β1_inv.comp α2_p)
  refine le_trans (continuousFrechetDist_le_reparamCost p r α β2) ?_
  rw [reparamCost_le_iff]
  intro t
  let s : unitInterval := (β1.perturbHomeo hε0 hε1).symm (α2.perturbHomeo hε0 hε1 t)
  have hs_eq : β1.perturbHomeo hε0 hε1 s = α2.perturbHomeo hε0 hε1 t :=
    Homeomorph.apply_symm_apply _ _
  have hαt : α.toFun t = α1.toFun s := rfl
  have h1 : dist (p (α.toFun t)) (q (β1.toFun s)) ≤ reparamCost p q α1 β1 := by
    rw [hαt]
    exact dist_le_reparamCost p q α1 β1 s
  have h2 : dist (q (β1.toFun s)) (q (β1.perturbHomeo hε0 hε1 s)) < δ / 4 :=
    hq_uc (by
      rw [dist_comm]
      exact lt_of_le_of_lt (β1.perturbHomeo_dist_le hε0 hε1 s) hεη)
  have h3 : dist (q (α2.perturbHomeo hε0 hε1 t)) (q (α2.toFun t)) < δ / 4 :=
    hq_uc (lt_of_le_of_lt (α2.perturbHomeo_dist_le hε0 hε1 t) hεη)
  have h4 : dist (q (α2.toFun t)) (r (β2.toFun t)) ≤ reparamCost q r α2 β2 :=
    dist_le_reparamCost q r α2 β2 t
  have htri1 := dist_triangle (p (α.toFun t)) (q (β1.toFun s)) (r (β2.toFun t))
  have htri2 := dist_triangle (q (β1.toFun s)) (q (β1.perturbHomeo hε0 hε1 s)) (r (β2.toFun t))
  have htri3 := dist_triangle (q (α2.perturbHomeo hε0 hε1 t)) (q (α2.toFun t)) (r (β2.toFun t))
  rw [hs_eq] at htri2 h2
  linarith

/-- The continuous Fréchet distance dominates the Hausdorff distance between curve images
(`main.tex:183`). -/
theorem hausdorffDist_le_continuousFrechetDist {X : Type*} [PseudoMetricSpace X]
    (p q : C(unitInterval, X)) :
    Metric.hausdorffDist (Set.range p) (Set.range q) ≤ continuousFrechetDist p q := by
  refine le_continuousFrechetDist p q fun α β ↦ ?_
  refine Metric.hausdorffDist_le_of_mem_dist (reparamCost_nonneg p q α β) ?_ ?_
  · rintro _ ⟨u, rfl⟩
    rcases α.surjective u with ⟨t, ht⟩
    exact ⟨q (β.toFun t), ⟨β.toFun t, rfl⟩,
      by rw [← ht]; exact dist_le_reparamCost p q α β t⟩
  · rintro _ ⟨v, rfl⟩
    rcases β.surjective v with ⟨t, ht⟩
    exact ⟨p (α.toFun t), ⟨α.toFun t, rfl⟩,
      by rw [← ht, dist_comm]; exact dist_le_reparamCost p q α β t⟩

/-- Clamped piecewise-linear ramp `max 0 (min 1 (m * t - k))` on `[0, 1]`. -/
private def segRamp (m : ℕ) (k : Fin m) (t : ℝ) : ℝ :=
  max 0 (min 1 ((m : ℝ) * t - (k.val : ℝ)))

private theorem continuous_segRamp (m : ℕ) (k : Fin m) :
    Continuous (fun t : unitInterval ↦ segRamp m k (t : ℝ)) := by
  unfold segRamp
  fun_prop

private theorem monotone_segRamp (m : ℕ) (k : Fin m) :
    Monotone (fun t : unitInterval ↦ segRamp m k (t : ℝ)) := by
  intro s t hst
  unfold segRamp
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hst' : (s : ℝ) ≤ (t : ℝ) := hst
  have hle : (m : ℝ) * (s : ℝ) - (k.val : ℝ) ≤ (m : ℝ) * (t : ℝ) - (k.val : ℝ) := by nlinarith
  exact max_le_max_left 0 (min_le_min_left 1 hle)

private theorem segRamp_zero (m : ℕ) (k : Fin m) : segRamp m k 0 = 0 := by
  unfold segRamp
  have hk : (0 : ℝ) ≤ k.val := Nat.cast_nonneg k.val
  rw [mul_zero, zero_sub, min_eq_right (by linarith), max_eq_left (by linarith)]

private theorem segRamp_one (m : ℕ) (k : Fin m) : segRamp m k 1 = 1 := by
  unfold segRamp
  have hk : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
  rw [mul_one, min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem segRamp_of_lt {m : ℕ} {k : Fin m} {i : ℕ} {s : ℝ}
    (hs0 : 0 ≤ s) (hki : k.val < i) :
    segRamp m k (((i : ℝ) + s) / (m : ℝ)) = 1 := by
  unfold segRamp
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  rw [mul_div_cancel₀ _ hm]
  have hki' : (k.val : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hki
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem segRamp_of_eq {m : ℕ} {k : Fin m} {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    segRamp m k (((k.val : ℝ) + s) / (m : ℝ)) = s := by
  unfold segRamp
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  rw [mul_div_cancel₀ _ hm, add_sub_cancel_left, min_eq_right hs1, max_eq_right hs0]

private theorem segRamp_of_gt {m : ℕ} {k : Fin m} {i : ℕ} {s : ℝ}
    (hs1 : s ≤ 1) (hik : i < k.val) :
    segRamp m k (((i : ℝ) + s) / (m : ℝ)) = 0 := by
  unfold segRamp
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  rw [mul_div_cancel₀ _ hm]
  have hik' : (i : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hik
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private theorem sum_sub_fin {E : Type*} [AddCommGroup E] :
    ∀ {m : ℕ} (p : Fin (m + 1) → E) (i : Fin (m + 1)),
      p 0 + ∑ k : Fin m, (if k.val < i.val then (p k.succ - p k.castSucc) else 0) = p i
  | 0, p, i => by
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp
  | m + 1, p, i => by
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.sum_univ_castSucc]
      have hlt : ∀ k : Fin m, k.castSucc.val < (Fin.last (m + 1)).val := fun k ↦ by
        simp only [Fin.val_castSucc, Fin.val_last]
        omega
      have hlast : (Fin.last m).val < (Fin.last (m + 1)).val := by simp
      simp only [hlt, hlast, ↓reduceIte]
      have ih := sum_sub_fin (fun j : Fin (m + 1) ↦ p j.castSucc) (Fin.last m)
      have hlt' : ∀ k : Fin m, k.val < (Fin.last m).val := fun k ↦ k.isLt
      simp only [hlt', Fin.castSucc_zero, ↓reduceIte] at ih
      have hsum : ∑ k : Fin m, (p k.castSucc.succ - p k.castSucc.castSucc) =
          ∑ k : Fin m, (p k.succ.castSucc - p k.castSucc.castSucc) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Fin.succ_castSucc]
      rw [← add_assoc, hsum, ih, add_sub_cancel]
      rfl
    · intro j
      rw [Fin.sum_univ_castSucc]
      have hnot : ¬ (Fin.last m).val < j.castSucc.val := by
        simp only [Fin.val_last, Fin.val_castSucc]
        exact not_lt_of_ge (Nat.lt_succ_iff.mp j.isLt)
      simp only [hnot, ↓reduceIte, add_zero]
      have ih := sum_sub_fin (fun l : Fin (m + 1) ↦ p l.castSucc) j
      simp only [Fin.castSucc_zero] at ih
      have hsum : ∑ k : Fin m,
          (if k.castSucc.val < j.castSucc.val then
            p k.castSucc.succ - p k.castSucc.castSucc else 0) =
          ∑ k : Fin m,
            (if k.val < j.val then p k.succ.castSucc - p k.castSucc.castSucc else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Fin.val_castSucc]
        rw [Fin.succ_castSucc]
      rw [hsum]
      exact ih

/-- Piecewise-linear polygonal curve interpolating vertices `p : Fin (m + 1) → E` in a real
normed space (`main.tex:198-205`). -/
noncomputable def polygonalCurve {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (p : Fin (m + 1) → E) : C(unitInterval, E) where
  toFun t := p 0 + ∑ k : Fin m, segRamp m k (t : ℝ) • (p k.succ - p k.castSucc)
  continuous_toFun := by
    refine continuous_const.add ?_
    induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons k s hk ih =>
      simp_rw [Finset.sum_cons]
      exact ((continuous_segRamp m k).smul continuous_const).add ih

/-- Evaluation of `polygonalCurve p` on the `i`-th segment `[i / m, (i + 1) / m]`. -/
theorem polygonalCurve_segment {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (p : Fin (m + 1) → E) (i : Fin m) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : ((i.val : ℝ) + s) / (m : ℝ) ∈ unitInterval) :
    polygonalCurve p ⟨((i.val : ℝ) + s) / (m : ℝ), ht⟩ =
      (1 - s) • p i.castSucc + s • p i.succ := by
  have hterm : ∀ k : Fin m,
      segRamp m k (((i.val : ℝ) + s) / (m : ℝ)) • (p k.succ - p k.castSucc) =
        (if k.val < i.val then p k.succ - p k.castSucc else 0) +
          (if k = i then s • (p i.succ - p i.castSucc) else 0) := by
    intro k
    rcases lt_trichotomy k.val i.val with hlt | heq | hgt
    · have hne : k ≠ i := fun h ↦ (ne_of_lt hlt) (congrArg Fin.val h)
      rw [segRamp_of_lt hs0 hlt, one_smul]
      simp only [hlt, hne, ↓reduceIte, add_zero]
    · have hki : k = i := Fin.ext heq
      subst hki
      rw [segRamp_of_eq hs0 hs1]
      simp only [lt_irrefl, ↓reduceIte, zero_add]
    · have hne : k ≠ i := fun h ↦ (ne_of_gt hgt) (congrArg Fin.val h)
      have hnot : ¬ k.val < i.val := not_lt_of_gt hgt
      rw [segRamp_of_gt hs1 hgt, zero_smul]
      simp only [hnot, hne, ↓reduceIte, add_zero]
  change p 0 + ∑ k : Fin m, segRamp m k (((i.val : ℝ) + s) / (m : ℝ)) • (p k.succ - p k.castSucc) =
    (1 - s) • p i.castSucc + s • p i.succ
  simp_rw [hterm, Finset.sum_add_distrib]
  have htel := sum_sub_fin p i.castSucc
  simp only [Fin.val_castSucc] at htel
  rw [← add_assoc, htel, Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte, smul_sub, sub_smul, one_smul]
  abel

/-- Evaluation of `polygonalCurve p` at vertex breakpoint `i / m`. -/
theorem polygonalCurve_vertex {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (p : Fin (m + 1) → E) (i : Fin (m + 1))
    (ht : (i.val : ℝ) / (m : ℝ) ∈ unitInterval) :
    polygonalCurve p ⟨(i.val : ℝ) / (m : ℝ), ht⟩ = p i := by
  have hterm : ∀ k : Fin m,
      segRamp m k ((i.val : ℝ) / (m : ℝ)) • (p k.succ - p k.castSucc) =
        if k.val < i.val then p k.succ - p k.castSucc else 0 := by
    intro k
    have h0 : (i.val : ℝ) / (m : ℝ) = ((i.val : ℝ) + 0) / (m : ℝ) := by simp
    rw [h0]
    rcases lt_or_ge k.val i.val with hlt | hge
    · rw [segRamp_of_lt le_rfl hlt, one_smul]
      simp only [hlt, ↓reduceIte]
    · rcases eq_or_lt_of_le hge with heq | hgt
      · have hki : k.val = i.val := heq.symm
        rw [← hki, segRamp_of_eq le_rfl zero_le_one, zero_smul]
        simp only [lt_irrefl, ↓reduceIte]
      · have hnot : ¬ k.val < i.val := not_lt_of_gt hgt
        rw [segRamp_of_gt zero_le_one hgt, zero_smul]
        simp only [hnot, ↓reduceIte]
  change p 0 + ∑ k : Fin m, segRamp m k ((i.val : ℝ) / (m : ℝ)) • (p k.succ - p k.castSucc) = p i
  simp_rw [hterm]
  exact sum_sub_fin p i

/-- Maximum distance `ε_p` between consecutive vertices of a polygonal curve (`main.tex:205`). -/
noncomputable def maxEdgeLength {S : Type*} [PseudoMetricSpace S] {m : ℕ}
    (p : Fin (m + 1) → S) : ℝ :=
  Finset.univ.fold max 0 fun k : Fin m ↦ dist (p k.castSucc) (p k.succ)

/-- `maxEdgeLength` is nonnegative. -/
theorem maxEdgeLength_nonneg {S : Type*} [PseudoMetricSpace S] {m : ℕ}
    (p : Fin (m + 1) → S) : 0 ≤ maxEdgeLength p := by
  unfold maxEdgeLength
  rw [Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Every consecutive edge length is at most `maxEdgeLength p`. -/
theorem dist_succ_le_maxEdgeLength {S : Type*} [PseudoMetricSpace S] {m : ℕ}
    (p : Fin (m + 1) → S) (k : Fin m) :
    dist (p k.castSucc) (p k.succ) ≤ maxEdgeLength p := by
  unfold maxEdgeLength
  rw [Finset.le_fold_max]
  exact Or.inr ⟨k, Finset.mem_univ k, le_rfl⟩

private theorem dist_polygonalCurve_of_mem_segment {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (hm : 0 < m) (p : Fin (m + 1) → E)
    (i : Fin m) (t : unitInterval)
    (hlo : (i.val : ℝ) / (m : ℝ) ≤ (t : ℝ))
    (hhi : (t : ℝ) ≤ ((i.val : ℝ) + 1) / (m : ℝ)) :
    dist (polygonalCurve p t) (p i.castSucc) ≤ maxEdgeLength p := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let s : ℝ := (m : ℝ) * (t : ℝ) - (i.val : ℝ)
  have hs0 : 0 ≤ s := by
    have := (div_le_iff₀ hmpos).mp hlo
    linarith
  have hs1 : s ≤ 1 := by
    have := (le_div_iff₀ hmpos).mp hhi
    linarith
  have ht_eq : t = ⟨((i.val : ℝ) + s) / (m : ℝ), by
      have h : ((i.val : ℝ) + s) / (m : ℝ) = (t : ℝ) := by
        dsimp only [s]; field_simp [hmpos.ne']; ring
      rw [h]; exact t.2⟩ := by
    apply Subtype.ext
    dsimp only [s]
    field_simp [hmpos.ne']
    ring
  rw [ht_eq, polygonalCurve_segment p i hs0 hs1, dist_eq_norm]
  have hsub : (1 - s) • p i.castSucc + s • p i.succ - p i.castSucc =
      s • (p i.succ - p i.castSucc) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hsub, norm_smul, Real.norm_of_nonneg hs0, ← dist_eq_norm, dist_comm]
  calc s * dist (p i.castSucc) (p i.succ)
      ≤ 1 * dist (p i.castSucc) (p i.succ) :=
        mul_le_mul_of_nonneg_right hs1 dist_nonneg
    _ = dist (p i.castSucc) (p i.succ) := one_mul _
    _ ≤ maxEdgeLength p := dist_succ_le_maxEdgeLength p i

/-- Piecewise-linear reparametrization defined by a monotone sequence of `K + 1` points in
`[0, 1]` starting at `0` and ending at `1`. -/
private noncomputable def plReparam {K : ℕ} (a : Fin (K + 1) → ℝ)
    (hmono : Monotone a) (h0 : a 0 = 0) (h1 : a (Fin.last K) = 1) : Reparametrization := by
  let raw : unitInterval → ℝ := fun t ↦
    a 0 + ∑ k : Fin K, segRamp K k (t : ℝ) * (a k.succ - a k.castSucc)
  have hraw_mono : Monotone raw := by
    intro s t hst
    change a 0 + ∑ k : Fin K, segRamp K k (s : ℝ) * (a k.succ - a k.castSucc) ≤
      a 0 + ∑ k : Fin K, segRamp K k (t : ℝ) * (a k.succ - a k.castSucc)
    gcongr with k _
    · exact sub_nonneg.mpr (hmono (Fin.castSucc_le_succ k))
    · exact monotone_segRamp K k hst
  have hraw0 : raw 0 = 0 := by
    simp only [raw, h0, zero_add]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [segRamp_zero]
  have hraw1 : raw 1 = 1 := by
    simp only [raw]
    have hsum : ∑ k : Fin K, segRamp K k (1 : unitInterval) * (a k.succ - a k.castSucc) =
        ∑ k : Fin K, (if k.val < (Fin.last K).val then a k.succ - a k.castSucc else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hlt : k.val < (Fin.last K).val := k.isLt
      simp only [hlt, ↓reduceIte]
      rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, segRamp_one, one_mul]
    rw [hsum, sum_sub_fin a (Fin.last K), h1]
  let f : C(unitInterval, unitInterval) :=
    { toFun := fun t ↦ ⟨raw t,
        ⟨hraw0 ▸ hraw_mono (zero_le_I t), hraw1 ▸ hraw_mono (le_one_I t)⟩⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_const.add ?_
        induction (Finset.univ : Finset (Fin K)) using Finset.cons_induction with
        | empty => simpa using continuous_const
        | cons k s hk ih =>
          simp_rw [Finset.sum_cons]
          exact ((continuous_segRamp K k).mul continuous_const).add ih }
  exact Reparametrization.ofEndpoints f (fun s t h ↦ hraw_mono h)
    (Subtype.ext hraw0) (Subtype.ext hraw1)

private theorem plReparam_segment {K : ℕ} (a : Fin (K + 1) → ℝ)
    (hmono : Monotone a) (h0 : a 0 = 0) (h1 : a (Fin.last K) = 1)
    (k : Fin K) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : ((k.val : ℝ) + s) / (K : ℝ) ∈ unitInterval) :
    ((plReparam a hmono h0 h1).toFun ⟨((k.val : ℝ) + s) / (K : ℝ), ht⟩ : ℝ) =
      (1 - s) * a k.castSucc + s * a k.succ := by
  have h := polygonalCurve_segment (E := ℝ) a k hs0 hs1 ht
  simpa [plReparam, polygonalCurve, Reparametrization.ofEndpoints, smul_eq_mul] using h

/-- Lower Eiter–Mannila (1994) bound (`main.tex:203`): the continuous Fréchet distance between
polygonal curves is at most their discrete Fréchet distance. -/
theorem continuousFrechetDist_le_discreteFrechetDist {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    (p : Fin (m + 1) → E) (q : Fin (n + 1) → E) :
    continuousFrechetDist (polygonalCurve p) (polygonalCurve q) ≤
      discreteFrechetDist (distMatrix p q) := by
  rcases exists_coupling_cost_eq (distMatrix p q) with ⟨c, hc⟩
  rw [← hc]
  have hlen : 0 < c.steps.length := List.length_pos_of_ne_nil c.steps_ne_nil
  obtain ⟨K, hK⟩ : ∃ K : ℕ, c.steps.length = K + 1 := ⟨c.steps.length - 1, by omega⟩
  let stepFn : Fin (K + 1) → Fin (m + 1) × Fin (n + 1) :=
    fun k ↦ c.steps[k.val]'(by omega)
  have hstep_zero : stepFn 0 = (0, 0) := by
    have h0 := c.head_eq
    cases hcs : c.steps with
    | nil => exact (c.steps_ne_nil hcs).elim
    | cons x xs =>
      rw [hcs] at h0
      have hx : x = (0, 0) := Option.some.inj h0
      simp [stepFn, hcs, hx]
  have hstep_last : stepFn (Fin.last K) = (Fin.last m, Fin.last n) := by
    have hlast := c.last_eq
    rw [List.getLast?_eq_getElem?] at hlast
    have hlt : K < c.steps.length := by omega
    have hget : c.steps[c.steps.length - 1]? = some (c.steps[K]'hlt) := by
      simp [hK]
    rw [hget] at hlast
    exact Option.some.inj hlast
  have hstep_valid : ∀ k : Fin K, ValidStep (stepFn k.castSucc) (stepFn k.succ) := by
    intro k
    have hc_iff := List.isChain_iff_getElem.mp c.chain
    exact hc_iff k.val (by omega)
  have hstep_mem : ∀ k : Fin (K + 1), stepFn k ∈ c.steps := fun k ↦ List.getElem_mem _
  by_cases hK0 : K = 0
  · subst hK0
    have hm0 : m = 0 := by
      have := congrArg (fun x ↦ x.1.val) (hstep_zero.symm.trans hstep_last)
      simpa using this.symm
    have hn0 : n = 0 := by
      have := congrArg (fun x ↦ x.2.val) (hstep_zero.symm.trans hstep_last)
      simpa using this.symm
    subst hm0; subst hn0
    refine le_trans (continuousFrechetDist_le_reparamCost _ _ .id .id) ?_
    rw [reparamCost_le_iff]
    intro t
    have hp : polygonalCurve p t = p 0 := by simp [polygonalCurve]
    have hq : polygonalCurve q t = q 0 := by simp [polygonalCurve]
    rw [show (Reparametrization.id.toFun t) = t from rfl, hp, hq]
    simpa only [distMatrix_apply] using c.entry_le_cost (distMatrix p q) c.zero_mem
  · have hKpos : 0 < K := Nat.pos_of_ne_zero hK0
    let aVal : Fin (K + 1) → ℝ := fun k ↦
      if m = 0 then (k.val : ℝ) / (K : ℝ) else ((stepFn k).1.val : ℝ) / (m : ℝ)
    let bVal : Fin (K + 1) → ℝ := fun k ↦
      if n = 0 then (k.val : ℝ) / (K : ℝ) else ((stepFn k).2.val : ℝ) / (n : ℝ)
    have ha_step : ∀ k : Fin K, aVal k.castSucc ≤ aVal k.succ := by
      intro k
      simp only [aVal]
      split_ifs with hm0
      · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k.val) (Nat.cast_nonneg K)
      · have hle : (stepFn k.castSucc).1.val ≤ (stepFn k.succ).1.val := by
          rcases (hstep_valid k).fst_eq_or_succ with h | h <;> omega
        exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg m)
    have hb_step : ∀ k : Fin K, bVal k.castSucc ≤ bVal k.succ := by
      intro k
      simp only [bVal]
      split_ifs with hn0
      · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k.val) (Nat.cast_nonneg K)
      · have hle : (stepFn k.castSucc).2.val ≤ (stepFn k.succ).2.val := by
          rcases (hstep_valid k).snd_eq_or_succ with h | h <;> omega
        exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg n)
    have ha_mono : Monotone aVal := Fin.monotone_iff_le_succ.mpr ha_step
    have hb_mono : Monotone bVal := Fin.monotone_iff_le_succ.mpr hb_step
    have ha0 : aVal 0 = 0 := by simp [aVal, hstep_zero]
    have ha1 : aVal (Fin.last K) = 1 := by
      simp only [aVal, hstep_last, Fin.val_last]
      split_ifs with hm0
      · exact div_self (Nat.cast_ne_zero.mpr hK0)
      · exact div_self (Nat.cast_ne_zero.mpr hm0)
    have hb0 : bVal 0 = 0 := by simp [bVal, hstep_zero]
    have hb1 : bVal (Fin.last K) = 1 := by
      simp only [bVal, hstep_last, Fin.val_last]
      split_ifs with hn0
      · exact div_self (Nat.cast_ne_zero.mpr hK0)
      · exact div_self (Nat.cast_ne_zero.mpr hn0)
    let α := plReparam aVal ha_mono ha0 ha1
    let β := plReparam bVal hb_mono hb0 hb1
    refine le_trans (continuousFrechetDist_le_reparamCost _ _ α β) ?_
    rw [reparamCost_le_iff]
    intro t
    have hKposR : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
    let kNat : ℕ := min (Nat.floor ((K : ℝ) * (t : ℝ))) (K - 1)
    have hk_lt : kNat < K :=
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hKpos Nat.one_pos)
    let k : Fin K := ⟨kNat, hk_lt⟩
    let s : ℝ := (K : ℝ) * (t : ℝ) - (k.val : ℝ)
    have hs0 : 0 ≤ s := by
      have h1 : (k.val : ℝ) ≤ (Nat.floor ((K : ℝ) * (t : ℝ)) : ℝ) := by
        exact_mod_cast Nat.min_le_left _ _
      have h2 : (Nat.floor ((K : ℝ) * (t : ℝ)) : ℝ) ≤ (K : ℝ) * (t : ℝ) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (unitInterval.nonneg t))
      linarith
    have hs1 : s ≤ 1 := by
      by_cases hfl : Nat.floor ((K : ℝ) * (t : ℝ)) ≤ K - 1
      · have hk_eq : k.val = Nat.floor ((K : ℝ) * (t : ℝ)) := Nat.min_eq_left hfl
        have hlt := Nat.lt_floor_add_one ((K : ℝ) * (t : ℝ))
        have : (k.val : ℝ) = (Nat.floor ((K : ℝ) * (t : ℝ)) : ℝ) := by exact_mod_cast hk_eq
        linarith
      · have hk_eq : k.val = K - 1 := Nat.min_eq_right (by omega)
        have h1 : (k.val : ℝ) + 1 = (K : ℝ) := by exact_mod_cast (by omega : k.val + 1 = K)
        have h2 : (K : ℝ) * (t : ℝ) ≤ (K : ℝ) := by
          nlinarith [unitInterval.le_one t]
        linarith
    have ht_eq : t = ⟨((k.val : ℝ) + s) / (K : ℝ), by
        have h : ((k.val : ℝ) + s) / (K : ℝ) = (t : ℝ) := by
          dsimp only [s]; field_simp [hKposR.ne']; ring
        rw [h]; exact t.2⟩ := by
      apply Subtype.ext
      dsimp only [s]
      field_simp [hKposR.ne']
      ring
    have hα_val : (α.toFun t : ℝ) = (1 - s) * aVal k.castSucc + s * aVal k.succ := by
      rw [ht_eq]
      exact plReparam_segment aVal ha_mono ha0 ha1 k hs0 hs1 _
    have hβ_val : (β.toFun t : ℝ) = (1 - s) * bVal k.castSucc + s * bVal k.succ := by
      rw [ht_eq]
      exact plReparam_segment bVal hb_mono hb0 hb1 k hs0 hs1 _
    have hp_lin : polygonalCurve p (α.toFun t) =
        (1 - s) • p (stepFn k.castSucc).1 + s • p (stepFn k.succ).1 := by
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (stepFn k.castSucc).1 = 0 := Fin.eq_zero _
        have h2 : (stepFn k.succ).1 = 0 := Fin.eq_zero _
        simp only [polygonalCurve, ContinuousMap.coe_mk, Finset.univ_eq_empty, Finset.sum_empty,
          add_zero, h1, h2]
        rw [← add_smul, sub_add_cancel, one_smul]
      · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
        rcases (hstep_valid k).fst_eq_or_succ with heq | hinc
        · have hfin : (stepFn k.succ).1 = (stepFn k.castSucc).1 := Fin.ext heq
          have ha_eq : (α.toFun t : ℝ) = ((stepFn k.castSucc).1.val : ℝ) / (m : ℝ) := by
            rw [hα_val]; simp only [aVal, hm0, ↓reduceIte, hfin]; ring
          have hsub : α.toFun t = ⟨((stepFn k.castSucc).1.val : ℝ) / (m : ℝ), by
              rw [← ha_eq]; exact (α.toFun t).2⟩ := Subtype.ext ha_eq
          rw [hsub, polygonalCurve_vertex p (stepFn k.castSucc).1, hfin, ← add_smul,
            sub_add_cancel, one_smul]
        · have hlt : (stepFn k.castSucc).1.val < m := by
            have := (stepFn k.succ).1.isLt; omega
          let i₀ : Fin m := ⟨(stepFn k.castSucc).1.val, hlt⟩
          have hi0 : (stepFn k.castSucc).1 = i₀.castSucc := Fin.ext rfl
          have hi1 : (stepFn k.succ).1 = i₀.succ := Fin.ext hinc
          have ha_eq : (α.toFun t : ℝ) = ((i₀.val : ℝ) + s) / (m : ℝ) := by
            rw [hα_val]
            simp only [aVal, hm0, ↓reduceIte, hi0, hi1, Fin.val_castSucc, Fin.val_succ,
              Nat.cast_add, Nat.cast_one]
            field_simp [hmR]; ring
          have hsub : α.toFun t = ⟨((i₀.val : ℝ) + s) / (m : ℝ), by
              rw [← ha_eq]; exact (α.toFun t).2⟩ := Subtype.ext ha_eq
          rw [hsub, hi0, hi1]
          exact polygonalCurve_segment p i₀ hs0 hs1 _
    have hq_lin : polygonalCurve q (β.toFun t) =
        (1 - s) • q (stepFn k.castSucc).2 + s • q (stepFn k.succ).2 := by
      by_cases hn0 : n = 0
      · subst hn0
        have h1 : (stepFn k.castSucc).2 = 0 := Fin.eq_zero _
        have h2 : (stepFn k.succ).2 = 0 := Fin.eq_zero _
        simp only [polygonalCurve, ContinuousMap.coe_mk, Finset.univ_eq_empty, Finset.sum_empty,
          add_zero, h1, h2]
        rw [← add_smul, sub_add_cancel, one_smul]
      · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        rcases (hstep_valid k).snd_eq_or_succ with heq | hinc
        · have hfin : (stepFn k.succ).2 = (stepFn k.castSucc).2 := Fin.ext heq
          have hb_eq : (β.toFun t : ℝ) = ((stepFn k.castSucc).2.val : ℝ) / (n : ℝ) := by
            rw [hβ_val]; simp only [bVal, hn0, ↓reduceIte, hfin]; ring
          have hsub : β.toFun t = ⟨((stepFn k.castSucc).2.val : ℝ) / (n : ℝ), by
              rw [← hb_eq]; exact (β.toFun t).2⟩ := Subtype.ext hb_eq
          rw [hsub, polygonalCurve_vertex q (stepFn k.castSucc).2, hfin, ← add_smul,
            sub_add_cancel, one_smul]
        · have hlt : (stepFn k.castSucc).2.val < n := by
            have := (stepFn k.succ).2.isLt; omega
          let j₀ : Fin n := ⟨(stepFn k.castSucc).2.val, hlt⟩
          have hj0 : (stepFn k.castSucc).2 = j₀.castSucc := Fin.ext rfl
          have hj1 : (stepFn k.succ).2 = j₀.succ := Fin.ext hinc
          have hb_eq : (β.toFun t : ℝ) = ((j₀.val : ℝ) + s) / (n : ℝ) := by
            rw [hβ_val]
            simp only [bVal, hn0, ↓reduceIte, hj0, hj1, Fin.val_castSucc, Fin.val_succ,
              Nat.cast_add, Nat.cast_one]
            field_simp [hnR]; ring
          have hsub : β.toFun t = ⟨((j₀.val : ℝ) + s) / (n : ℝ), by
              rw [← hb_eq]; exact (β.toFun t).2⟩ := Subtype.ext hb_eq
          rw [hsub, hj0, hj1]
          exact polygonalCurve_segment q j₀ hs0 hs1 _
    rw [hp_lin, hq_lin, dist_eq_norm]
    have hdiff : ((1 - s) • p (stepFn k.castSucc).1 + s • p (stepFn k.succ).1) -
        ((1 - s) • q (stepFn k.castSucc).2 + s • q (stepFn k.succ).2) =
        (1 - s) • (p (stepFn k.castSucc).1 - q (stepFn k.castSucc).2) +
          s • (p (stepFn k.succ).1 - q (stepFn k.succ).2) := by
      rw [smul_sub, smul_sub]
      abel
    rw [hdiff]
    have hc1 : dist (p (stepFn k.castSucc).1) (q (stepFn k.castSucc).2) ≤
        c.cost (distMatrix p q) := by
      simpa only [distMatrix_apply] using c.entry_le_cost (distMatrix p q) (hstep_mem k.castSucc)
    have hc2 : dist (p (stepFn k.succ).1) (q (stepFn k.succ).2) ≤
        c.cost (distMatrix p q) := by
      simpa only [distMatrix_apply] using c.entry_le_cost (distMatrix p q) (hstep_mem k.succ)
    calc ‖(1 - s) • (p (stepFn k.castSucc).1 - q (stepFn k.castSucc).2) +
            s • (p (stepFn k.succ).1 - q (stepFn k.succ).2)‖
        ≤ ‖(1 - s) • (p (stepFn k.castSucc).1 - q (stepFn k.castSucc).2)‖ +
            ‖s • (p (stepFn k.succ).1 - q (stepFn k.succ).2)‖ := norm_add_le _ _
      _ = (1 - s) * dist (p (stepFn k.castSucc).1) (q (stepFn k.castSucc).2) +
            s * dist (p (stepFn k.succ).1) (q (stepFn k.succ).2) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0,
            dist_eq_norm, dist_eq_norm]
      _ ≤ (1 - s) * c.cost (distMatrix p q) + s * c.cost (distMatrix p q) := by
          nlinarith
      _ = c.cost (distMatrix p q) := by ring

/-- First hitting time `min { t ∈ [0, 1] | α(t) ≥ u }` for a reparametrization `α`. -/
private noncomputable def hitTime (α : Reparametrization) (u : unitInterval) : unitInterval :=
  ⟨sInf { x : ℝ | ∃ t : unitInterval, (t : ℝ) = x ∧ u ≤ α.toFun t }, by
    have h1 : u ≤ α.toFun 1 := by rw [α.map_one]; exact le_one_I u
    have hne : { x : ℝ | ∃ t : unitInterval, (t : ℝ) = x ∧ u ≤ α.toFun t }.Nonempty :=
      ⟨1, 1, rfl, h1⟩
    have hbdd : BddBelow { x : ℝ | ∃ t : unitInterval, (t : ℝ) = x ∧ u ≤ α.toFun t } :=
      ⟨0, fun _ ⟨t, ht, _⟩ ↦ ht ▸ unitInterval.nonneg t⟩
    exact ⟨le_csInf hne fun _ ⟨t, ht, _⟩ ↦ ht ▸ unitInterval.nonneg t,
      csInf_le hbdd ⟨1, rfl, h1⟩⟩⟩

private theorem hitTime_spec (α : Reparametrization) (u : unitInterval) :
    α.toFun (hitTime α u) = u ∧ ∀ t : unitInterval, u ≤ α.toFun t → hitTime α u ≤ t := by
  let S : Set ℝ := { x : ℝ | ∃ t : unitInterval, (t : ℝ) = x ∧ u ≤ α.toFun t }
  have h1_mem : u ≤ α.toFun 1 := by rw [α.map_one]; exact le_one_I u
  have hne : S.Nonempty := ⟨1, 1, rfl, h1_mem⟩
  have hbdd : BddBelow S := ⟨0, fun _ ⟨t, ht, _⟩ ↦ ht ▸ unitInterval.nonneg t⟩
  have hclosed : IsClosed S := by
    let T : Set unitInterval := { t : unitInterval | u ≤ α.toFun t }
    have hT : IsClosed T := isClosed_le continuous_const α.toFun.continuous
    have hS : S = Subtype.val '' T := by
      ext x; simp [S, T]
    rw [hS]
    exact (hT.isCompact.image continuous_subtype_val).isClosed
  have hmem : (hitTime α u : ℝ) ∈ S := hclosed.csInf_mem hne hbdd
  rcases hmem with ⟨t₀, ht₀, hu_le⟩
  have ht_eq : hitTime α u = t₀ := Subtype.ext ht₀.symm
  have hle : ∀ t : unitInterval, u ≤ α.toFun t → hitTime α u ≤ t := fun t ht ↦
    csInf_le hbdd ⟨t, rfl, ht⟩
  refine ⟨?_, hle⟩
  apply le_antisymm
  · rcases α.surjective u with ⟨t, ht⟩
    have hle_t : hitTime α u ≤ t := hle t (le_of_eq ht.symm)
    calc α.toFun (hitTime α u) ≤ α.toFun t := α.monotone hle_t
      _ = u := ht
  · rwa [ht_eq]

private theorem hitTime_mono (α : Reparametrization) : Monotone (hitTime α) := by
  intro u v huv
  have hv := (hitTime_spec α v).1
  exact (hitTime_spec α u).2 (hitTime α v) (le_trans huv (le_of_eq hv.symm))

private theorem hitTime_zero (α : Reparametrization) : hitTime α 0 = 0 := by
  apply le_antisymm
  · exact (hitTime_spec α 0).2 0 (zero_le_I _)
  · exact zero_le_I _

private theorem apply_le_of_le_hitTime (α : Reparametrization) (u t : unitInterval)
    (ht : t ≤ hitTime α u) : α.toFun t ≤ u := by
  calc α.toFun t ≤ α.toFun (hitTime α u) := α.monotone ht
    _ = u := (hitTime_spec α u).1

/-- Greedy monotone merge of two non-decreasing breakpoint-hitting schedules into a valid
coupling satisfying the interleaving invariant `I(i, j)`. -/
private noncomputable def buildCoupling {m n : ℕ}
    (t : Fin (m + 1) → unitInterval) (s : Fin (n + 1) → unitInterval) :
    (i : Fin (m + 1)) → (j : Fin (n + 1)) → List (Fin (m + 1) × Fin (n + 1)) :=
  fun i j ↦
    if hi : i.val < m then
      if hj : j.val < n then
        if t ⟨i.val + 1, by omega⟩ ≤ s ⟨j.val + 1, by omega⟩ then
          (i, j) :: buildCoupling t s ⟨i.val + 1, by omega⟩ j
        else
          (i, j) :: buildCoupling t s i ⟨j.val + 1, by omega⟩
      else
        (i, j) :: buildCoupling t s ⟨i.val + 1, by omega⟩ j
    else
      if hj : j.val < n then
        (i, j) :: buildCoupling t s i ⟨j.val + 1, by omega⟩
      else
        [(i, j)]
termination_by i j => (m - i.val) + (n - j.val)

private theorem buildCoupling_spec {m n : ℕ}
    (t : Fin (m + 1) → unitInterval) (s : Fin (n + 1) → unitInterval)
    (ht_mono : Monotone t) (hs_mono : Monotone s) :
    ∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
      (∀ hi : i.val < m, s j ≤ t ⟨i.val + 1, by omega⟩) →
      (∀ hj : j.val < n, t i ≤ s ⟨j.val + 1, by omega⟩) →
      (buildCoupling t s i j).head? = some (i, j) ∧
      (buildCoupling t s i j).getLast? = some (Fin.last m, Fin.last n) ∧
      (buildCoupling t s i j).IsChain ValidStep ∧
      ∀ p ∈ buildCoupling t s i j,
        (∀ hi : p.1.val < m, s p.2 ≤ t ⟨p.1.val + 1, by omega⟩) ∧
        (∀ hj : p.2.val < n, t p.1 ≤ s ⟨p.2.val + 1, by omega⟩) := by
  intro i j
  induction hN : (m - i.val) + (n - j.val) using Nat.strong_induction_on generalizing i j with
  | ind N ih =>
    intro hI1 hI2
    by_cases hi : i.val < m
    · by_cases hj : j.val < n
      · by_cases hcmp : t ⟨i.val + 1, by omega⟩ ≤ s ⟨j.val + 1, by omega⟩
        · let i' : Fin (m + 1) := ⟨i.val + 1, by omega⟩
          have hI1' : ∀ hi' : i'.val < m, s j ≤ t ⟨i'.val + 1, by omega⟩ := fun hi' ↦
            le_trans (hI1 hi) (ht_mono (Fin.mk_le_mk.mpr (Nat.le_succ _)))
          have hI2' : ∀ hj' : j.val < n, t i' ≤ s ⟨j.val + 1, by omega⟩ := fun _ ↦ hcmp
          have hrec := ih ((m - i'.val) + (n - j.val)) (by dsimp [i']; omega) i' j rfl hI1' hI2'
          rcases hrec with ⟨hh, hl, hc, hm⟩
          have heq : buildCoupling t s i j = (i, j) :: buildCoupling t s i' j := by
            conv_lhs => unfold buildCoupling
            simp only [hi, hj, hcmp, ↓reduceDIte, ↓reduceIte, i']
          have hne : buildCoupling t s i' j ≠ [] := by
            intro h; rw [h] at hh; simp at hh
          rw [heq]
          refine ⟨rfl, by rw [List.getLast?_cons_of_ne_nil hne]; exact hl, ?_, ?_⟩
          · cases hbc : buildCoupling t s i' j with
            | nil => exact (hne hbc).elim
            | cons z zs =>
              rw [hbc] at hh hc
              have hz : z = (i', j) := Option.some.inj hh
              subst hz
              exact List.isChain_cons_cons.mpr ⟨validStep_row rfl rfl, hc⟩
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp'
            · exact ⟨hI1, hI2⟩
            · exact hm p hp'
        · let j' : Fin (n + 1) := ⟨j.val + 1, by omega⟩
          have hI1' : ∀ hi' : i.val < m, s j' ≤ t ⟨i.val + 1, by omega⟩ := fun _ ↦
            le_of_lt (lt_of_not_ge hcmp)
          have hI2' : ∀ hj' : j'.val < n, t i ≤ s ⟨j'.val + 1, by omega⟩ := fun hj' ↦
            le_trans (hI2 hj) (hs_mono (Fin.mk_le_mk.mpr (Nat.le_succ _)))
          have hrec := ih ((m - i.val) + (n - j'.val)) (by dsimp [j']; omega) i j' rfl hI1' hI2'
          rcases hrec with ⟨hh, hl, hc, hm⟩
          have heq : buildCoupling t s i j = (i, j) :: buildCoupling t s i j' := by
            conv_lhs => unfold buildCoupling
            simp only [hi, hj, hcmp, ↓reduceDIte, ↓reduceIte, j']
          have hne : buildCoupling t s i j' ≠ [] := by
            intro h; rw [h] at hh; simp at hh
          rw [heq]
          refine ⟨rfl, by rw [List.getLast?_cons_of_ne_nil hne]; exact hl, ?_, ?_⟩
          · cases hbc : buildCoupling t s i j' with
            | nil => exact (hne hbc).elim
            | cons z zs =>
              rw [hbc] at hh hc
              have hz : z = (i, j') := Option.some.inj hh
              subst hz
              exact List.isChain_cons_cons.mpr ⟨validStep_col rfl rfl, hc⟩
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp'
            · exact ⟨hI1, hI2⟩
            · exact hm p hp'
      · let i' : Fin (m + 1) := ⟨i.val + 1, by omega⟩
        have hI1' : ∀ hi' : i'.val < m, s j ≤ t ⟨i'.val + 1, by omega⟩ := fun hi' ↦
          le_trans (hI1 hi) (ht_mono (Fin.mk_le_mk.mpr (Nat.le_succ _)))
        have hI2' : ∀ hj' : j.val < n, t i' ≤ s ⟨j.val + 1, by omega⟩ := fun hj' ↦ (hj hj').elim
        have hrec := ih ((m - i'.val) + (n - j.val)) (by dsimp [i']; omega) i' j rfl hI1' hI2'
        rcases hrec with ⟨hh, hl, hc, hm⟩
        have heq : buildCoupling t s i j = (i, j) :: buildCoupling t s i' j := by
          conv_lhs => unfold buildCoupling
          simp only [hi, hj, ↓reduceDIte, i']
        have hne : buildCoupling t s i' j ≠ [] := by
          intro h; rw [h] at hh; simp at hh
        rw [heq]
        refine ⟨rfl, by rw [List.getLast?_cons_of_ne_nil hne]; exact hl, ?_, ?_⟩
        · cases hbc : buildCoupling t s i' j with
          | nil => exact (hne hbc).elim
          | cons z zs =>
            rw [hbc] at hh hc
            have hz : z = (i', j) := Option.some.inj hh
            subst hz
            exact List.isChain_cons_cons.mpr ⟨validStep_row rfl rfl, hc⟩
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact ⟨hI1, hI2⟩
          · exact hm p hp'
    · by_cases hj : j.val < n
      · let j' : Fin (n + 1) := ⟨j.val + 1, by omega⟩
        have hI1' : ∀ hi' : i.val < m, s j' ≤ t ⟨i.val + 1, by omega⟩ := fun hi' ↦ (hi hi').elim
        have hI2' : ∀ hj' : j'.val < n, t i ≤ s ⟨j'.val + 1, by omega⟩ := fun hj' ↦
          le_trans (hI2 hj) (hs_mono (Fin.mk_le_mk.mpr (Nat.le_succ _)))
        have hrec := ih ((m - i.val) + (n - j'.val)) (by dsimp [j']; omega) i j' rfl hI1' hI2'
        rcases hrec with ⟨hh, hl, hc, hm⟩
        have heq : buildCoupling t s i j = (i, j) :: buildCoupling t s i j' := by
          conv_lhs => unfold buildCoupling
          simp only [hi, hj, ↓reduceDIte, j']
        have hne : buildCoupling t s i j' ≠ [] := by
          intro h; rw [h] at hh; simp at hh
        rw [heq]
        refine ⟨rfl, by rw [List.getLast?_cons_of_ne_nil hne]; exact hl, ?_, ?_⟩
        · cases hbc : buildCoupling t s i j' with
          | nil => exact (hne hbc).elim
          | cons z zs =>
            rw [hbc] at hh hc
            have hz : z = (i, j') := Option.some.inj hh
            subst hz
            exact List.isChain_cons_cons.mpr ⟨validStep_col rfl rfl, hc⟩
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact ⟨hI1, hI2⟩
          · exact hm p hp'
      · have him : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
        have hjn : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
        have heq : buildCoupling t s i j = [(i, j)] := by
          conv_lhs => unfold buildCoupling
          simp only [hi, hj, ↓reduceDIte]
        rw [heq]
        refine ⟨rfl, by simp [him, hjn], List.isChain_singleton _, ?_⟩
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨hI1, hI2⟩

/-- Upper Eiter–Mannila (1994) bound (`main.tex:203-205`): the discrete Fréchet distance between
polygonal curves exceeds the continuous Fréchet distance by at most `max {ε_p, ε_q}`. -/
theorem discreteFrechetDist_le_continuousFrechetDist_add_max {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    (p : Fin (m + 1) → E) (q : Fin (n + 1) → E) :
    discreteFrechetDist (distMatrix p q) ≤
      continuousFrechetDist (polygonalCurve p) (polygonalCurve q) +
        max (maxEdgeLength p) (maxEdgeLength q) := by
  have hbound : ∀ α β : Reparametrization,
      discreteFrechetDist (distMatrix p q) - max (maxEdgeLength p) (maxEdgeLength q) ≤
        reparamCost (polygonalCurve p) (polygonalCurve q) α β := by
    intro α β
    rw [sub_le_iff_le_add]
    let uPt : Fin (m + 1) → unitInterval := fun i ↦
      if hm : m = 0 then 0
      else ⟨(i.val : ℝ) / (m : ℝ), by
        have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        exact ⟨div_nonneg (Nat.cast_nonneg _) hm0.le,
          (div_le_one hm0).mpr (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt)⟩⟩
    let vPt : Fin (n + 1) → unitInterval := fun j ↦
      if hn : n = 0 then 0
      else ⟨(j.val : ℝ) / (n : ℝ), by
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        exact ⟨div_nonneg (Nat.cast_nonneg _) hn0.le,
          (div_le_one hn0).mpr (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt)⟩⟩
    have hu_mono : Monotone uPt := by
      intro i₁ i₂ h
      simp only [uPt]
      split_ifs with hm
      · exact le_rfl
      · exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg m)
    have hv_mono : Monotone vPt := by
      intro j₁ j₂ h
      simp only [vPt]
      split_ifs with hn
      · exact le_rfl
      · exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg n)
    let t : Fin (m + 1) → unitInterval := fun i ↦ hitTime α (uPt i)
    let s : Fin (n + 1) → unitInterval := fun j ↦ hitTime β (vPt j)
    have ht_mono : Monotone t := (hitTime_mono α).comp hu_mono
    have hs_mono : Monotone s := (hitTime_mono β).comp hv_mono
    have ht0 : t 0 = 0 := by
      dsimp only [t, uPt]
      split_ifs with hm
      · exact hitTime_zero α
      · convert hitTime_zero α using 2
        apply Subtype.ext; simp
    have hs0 : s 0 = 0 := by
      dsimp only [s, vPt]
      split_ifs with hn
      · exact hitTime_zero β
      · convert hitTime_zero β using 2
        apply Subtype.ext; simp
    have hspec := buildCoupling_spec t s ht_mono hs_mono 0 0
      (fun _ ↦ hs0 ▸ zero_le_I _)
      (fun _ ↦ ht0 ▸ zero_le_I _)
    rcases hspec with ⟨hh, hl, hc, hinv⟩
    let c : Coupling m n := ⟨buildCoupling t s 0 0, hh, hl, hc⟩
    refine le_trans (discreteFrechetDist_le_cost (distMatrix p q) c) ?_
    rw [Coupling.cost_le_iff]
    rintro ⟨i, j⟩ hmem
    rcases hinv (i, j) hmem with ⟨hI1, hI2⟩
    have hp_hit : polygonalCurve p (α.toFun (t i)) = p i := by
      rw [(hitTime_spec α (uPt i)).1]
      by_cases hm : m = 0
      · subst hm
        have hi0 : i = 0 := Fin.eq_zero i
        subst hi0
        simp [polygonalCurve]
      · simp only [uPt, hm, ↓reduceDIte]
        exact polygonalCurve_vertex p i _
    have hq_hit : polygonalCurve q (β.toFun (s j)) = q j := by
      rw [(hitTime_spec β (vPt j)).1]
      by_cases hn : n = 0
      · subst hn
        have hj0 : j = 0 := Fin.eq_zero j
        subst hj0
        simp [polygonalCurve]
      · simp only [vPt, hn, ↓reduceDIte]
        exact polygonalCurve_vertex q j _
    simp only [distMatrix_apply]
    rcases le_total (s j) (t i) with hst | hts
    · have hdist_r : dist (p i) (polygonalCurve q (β.toFun (t i))) ≤
          reparamCost (polygonalCurve p) (polygonalCurve q) α β := by
        rw [← hp_hit]
        exact dist_le_reparamCost (polygonalCurve p) (polygonalCurve q) α β (t i)
      have hdist_q : dist (polygonalCurve q (β.toFun (t i))) (q j) ≤ maxEdgeLength q := by
        by_cases hj : j.val < n
        · have hnpos : 0 < n := Nat.zero_lt_of_lt hj
          have hn0 : n ≠ 0 := hnpos.ne'
          let j₀ : Fin n := ⟨j.val, hj⟩
          have hj_eq : j = j₀.castSucc := Fin.ext rfl
          have hlo : (j₀.val : ℝ) / (n : ℝ) ≤ (β.toFun (t i) : ℝ) := by
            have h1 : (vPt j : ℝ) ≤ (β.toFun (t i) : ℝ) := by
              have hle : vPt j ≤ β.toFun (t i) := by
                rw [← (hitTime_spec β (vPt j)).1]
                exact β.monotone hst
              exact hle
            simpa only [vPt, hn0, ↓reduceDIte] using h1
          have hhi : (β.toFun (t i) : ℝ) ≤ ((j₀.val : ℝ) + 1) / (n : ℝ) := by
            have h1 : (β.toFun (t i) : ℝ) ≤ (vPt ⟨j.val + 1, by omega⟩ : ℝ) :=
              apply_le_of_le_hitTime β _ (t i) (hI2 hj)
            simpa only [vPt, hn0, ↓reduceDIte, Nat.cast_add, Nat.cast_one] using h1
          rw [hj_eq]
          exact dist_polygonalCurve_of_mem_segment hnpos q j₀ (β.toFun (t i)) hlo hhi
        · have hjn : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
          have hq_end : polygonalCurve q (β.toFun (t i)) = q j := by
            by_cases hn0 : n = 0
            · subst hn0
              have hj0 : j = 0 := Fin.eq_zero j
              subst hj0
              simp [polygonalCurve]
            · have hv1 : vPt j = 1 := by
                apply Subtype.ext
                simp only [vPt, hn0, ↓reduceDIte, hjn, Fin.val_last]
                exact div_self (Nat.cast_ne_zero.mpr hn0)
              have hβ1 : β.toFun (t i) = 1 := by
                apply le_antisymm (le_one_I _)
                rw [← hv1, ← (hitTime_spec β (vPt j)).1]
                exact β.monotone hst
              rw [hβ1, ← hv1]
              simp only [vPt, hn0, ↓reduceDIte]
              exact polygonalCurve_vertex q j _
          rw [hq_end, dist_self]
          exact maxEdgeLength_nonneg q
      have htri := dist_triangle (p i) (polygonalCurve q (β.toFun (t i))) (q j)
      have hmax := le_max_right (maxEdgeLength p) (maxEdgeLength q)
      linarith
    · have hdist_r : dist (polygonalCurve p (α.toFun (s j))) (q j) ≤
          reparamCost (polygonalCurve p) (polygonalCurve q) α β := by
        rw [← hq_hit]
        exact dist_le_reparamCost (polygonalCurve p) (polygonalCurve q) α β (s j)
      have hdist_p : dist (p i) (polygonalCurve p (α.toFun (s j))) ≤ maxEdgeLength p := by
        rw [dist_comm]
        by_cases hi : i.val < m
        · have hmpos : 0 < m := Nat.zero_lt_of_lt hi
          have hm0 : m ≠ 0 := hmpos.ne'
          let i₀ : Fin m := ⟨i.val, hi⟩
          have hi_eq : i = i₀.castSucc := Fin.ext rfl
          have hlo : (i₀.val : ℝ) / (m : ℝ) ≤ (α.toFun (s j) : ℝ) := by
            have h1 : (uPt i : ℝ) ≤ (α.toFun (s j) : ℝ) := by
              have hle : uPt i ≤ α.toFun (s j) := by
                rw [← (hitTime_spec α (uPt i)).1]
                exact α.monotone hts
              exact hle
            simpa only [uPt, hm0, ↓reduceDIte] using h1
          have hhi : (α.toFun (s j) : ℝ) ≤ ((i₀.val : ℝ) + 1) / (m : ℝ) := by
            have h1 : (α.toFun (s j) : ℝ) ≤ (uPt ⟨i.val + 1, by omega⟩ : ℝ) :=
              apply_le_of_le_hitTime α _ (s j) (hI1 hi)
            simpa only [uPt, hm0, ↓reduceDIte, Nat.cast_add, Nat.cast_one] using h1
          rw [hi_eq]
          exact dist_polygonalCurve_of_mem_segment hmpos p i₀ (α.toFun (s j)) hlo hhi
        · have him : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
          have hp_end : polygonalCurve p (α.toFun (s j)) = p i := by
            by_cases hm0 : m = 0
            · subst hm0
              have hi0 : i = 0 := Fin.eq_zero i
              subst hi0
              simp [polygonalCurve]
            · have hu1 : uPt i = 1 := by
                apply Subtype.ext
                simp only [uPt, hm0, ↓reduceDIte, him, Fin.val_last]
                exact div_self (Nat.cast_ne_zero.mpr hm0)
              have hα1 : α.toFun (s j) = 1 := by
                apply le_antisymm (le_one_I _)
                rw [← hu1, ← (hitTime_spec α (uPt i)).1]
                exact α.monotone hts
              rw [hα1, ← hu1]
              simp only [uPt, hm0, ↓reduceDIte]
              exact polygonalCurve_vertex p i _
          rw [hp_end, dist_self]
          exact maxEdgeLength_nonneg p
      have htri := dist_triangle (p i) (polygonalCurve p (α.toFun (s j))) (q j)
      have hmax := le_max_left (maxEdgeLength p) (maxEdgeLength q)
      linarith
  have h := le_continuousFrechetDist (polygonalCurve p) (polygonalCurve q) hbound
  linarith

end Papers.arxiv_2404_05708
