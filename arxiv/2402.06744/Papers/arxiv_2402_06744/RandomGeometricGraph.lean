module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cecilia De Vita, Julián Fernández Bonder,
   Pablo Groisman, "The energy landscape of the Kuramoto model in random geometric graphs in a
   circle", arXiv:2402.06744, https://arxiv.org/abs/2402.06744, DOI:
   https://doi.org/10.1137/24m1642111. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import PaperLib.Topology.Circle.Geodesic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Group.AddCircle
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.AddCircle

/-!
# Circle Random Geometric Graphs, Counterclockwise Sorting, and Scaling Regimes

This module formalizes the circle random geometric graph model, metric-angle bridges between
`AddCircle (2 * Real.pi)` and `Circle`, counterclockwise vertex sorting, scaling-regime
asymptotics, Borel–Cantelli summability, and power-law scaling witnesses for De Vita,
Fernández Bonder, and Groisman, *The energy landscape of the Kuramoto model in random geometric
graphs in a circle* (`arXiv:2402.06744`), under standard Lean axioms.

## Main declarations

- `openGeometricGraph`, `openGeometricGraph_def`, `openGeometricGraph_adj`,
  `instDecidableRelOpenGeometricGraphAdj`, `openGeometricGraph_mono`,
  `openGeometricGraph_le_geometricGraph`, `openGeometricGraph_eq_bot_of_nonpos`,
  `openGeometricGraph_comp_isometry`, `openGeometricGraphPermIso`,
  `openGeometricGraphPermIso_apply`, `openGeometricGraphPermIso_symm_apply`.
- `instFactTwoMulPiPos`, `angleRep`, `angleRep_def`, `measurable_angleRep`, `angleRep_mem_Ico`,
  `angleRep_nonneg`, `angleRep_lt_two_pi`, `coe_angleRep`, `angleRep_injective`,
  `angleRep_coe_of_mem`, `angleRep_zero`, `toCircle_coe`, `toCircle_eq_exp_angleRep`,
  `geodesicDist_toCircle_eq_dist`, `haarAddCircle_real_ball`,
  `measurableSet_angleRep_sub_mem_Ioo`, `haarAddCircle_real_angleRep_sub_mem_Ioo`,
  `haarAddCircle_real_ball_inter_ge`.
- `circleSampleMeasure`, `circleSampleMeasure_def`,
  `instIsProbabilityMeasureCircleSampleMeasure`, `measurePreserving_eval_circleSampleMeasure`,
  `iIndepFun_eval_circleSampleMeasure`, `infiniteCircleMeasure`, `infiniteCircleMeasure_def`,
  `instIsProbabilityMeasureInfiniteCircleMeasure`, `measurePreserving_eval_infiniteCircleMeasure`,
  `measurePreserving_prefix_infiniteCircleMeasure`, `ae_pairwise_ne_circleSampleMeasure`,
  `circleSortPerm`, `circleSortPerm_def`, `sortedCircleSample`, `sortedCircleSample_def`,
  `sortedCircleSample_apply`, `sortedAngleSample`, `sortedAngleSample_def`,
  `sortedAngleSample_apply`, `coe_sortedAngleSample`, `monotone_sortedAngleSample`,
  `sortedAngleSample_mem_Ico`, `strictMono_sortedAngleSample_of_pairwise_ne`,
  `ae_strictMono_sortedAngleSample`, `openGeometricGraphSortedIso`,
  `openGeometricGraphSortedIso_apply`, `openGeometricGraphSortedIso_symm_apply`.
- `eventually_pos_of_regime`, `tendsto_zero_of_regime`, `tendsto_mul_atTop_of_regime`,
  `tendsto_sq_mul_atTop_of_regime`, `tendsto_inv_add_inv_sq_mul_div_zero_of_regime`,
  `summable_pow_mul_exp_neg_mul_of_regime`, `summable_mul_one_sub_div_two_pi_pow_of_regime`,
  `tendsto_mul_rpow_neg_sq_zero`, `tendsto_mul_rpow_neg_div_log_atTop`,
  `tendsto_mul_rpow_neg_three_quarters_sq_zero`,
  `tendsto_mul_rpow_neg_three_quarters_div_log_atTop`.

## Source correspondence

- `main_arxiv.tex`:
  - Lines 231–236 (circle random geometric graph, geodesic metric, counterclockwise ordering).
  - Lines 238–243, `\label{condition}` (scaling regime `n ε_n² → 0` and `n ε_n / log n → ∞`,
    asymptotic limits, Borel–Cantelli summability, and power-law witness `ε_n = n^{-a}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_06744

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal Topology unitInterval ProbabilityTheory

/-! ### 1. Open-ball geometric graphs -/

section OpenGeometricGraph

open SimpleGraph

variable {V X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The **open-ball geometric graph** of an embedding `Ψ : V → X` at threshold `r : ℝ`: distinct
vertices `u` and `v` are adjacent if and only if `Dist.dist (Ψ u) (Ψ v) < r`. -/
def openGeometricGraph (Ψ : V → X) (r : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ Dist.dist (Ψ u) (Ψ v) < r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [_root_.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `openGeometricGraph`. -/
theorem openGeometricGraph_def (Ψ : V → X) (r : ℝ) :
    openGeometricGraph Ψ r =
      { Adj := fun u v ↦ u ≠ v ∧ Dist.dist (Ψ u) (Ψ v) < r
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [_root_.dist_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =]
theorem openGeometricGraph_adj (Ψ : V → X) (r : ℝ) (u v : V) :
    (openGeometricGraph Ψ r).Adj u v ↔ u ≠ v ∧ Dist.dist (Ψ u) (Ψ v) < r := by rfl

/-- Classical decidability of adjacency in `openGeometricGraph`. -/
instance instDecidableRelOpenGeometricGraphAdj (Ψ : V → X) (r : ℝ) :
    DecidableRel (openGeometricGraph Ψ r).Adj := Classical.decRel _

/-- Monotonicity of `openGeometricGraph` in the radius threshold. -/
theorem openGeometricGraph_mono (Ψ : V → X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    openGeometricGraph Ψ r₁ ≤ openGeometricGraph Ψ r₂ :=
  fun _ _ h ↦ ⟨h.1, h.2.trans_le hr⟩

/-- Every open-ball geometric graph is a subgraph of `SimpleGraph.geometricGraph` at radius `r`. -/
theorem openGeometricGraph_le_geometricGraph (Ψ : V → X) (r : ℝ) :
    openGeometricGraph Ψ r ≤ geometricGraph Ψ r :=
  fun u v h ↦ (geometricGraph_adj Ψ r u v).mpr ⟨h.1, h.2.le⟩

/-- A nonpositive threshold produces the edgeless graph. -/
theorem openGeometricGraph_eq_bot_of_nonpos (Ψ : V → X) {r : ℝ} (hr : r ≤ 0) :
    openGeometricGraph Ψ r = ⊥ := by
  ext u v; simp only [openGeometricGraph_adj, bot_adj, iff_false, not_and, not_lt]
  exact fun _ ↦ hr.trans dist_nonneg

@[simp, grind =]
theorem openGeometricGraph_comp_isometry {f : X → Y} (hf : Isometry f) (Ψ : V → X) (r : ℝ) :
    openGeometricGraph (f ∘ Ψ) r = openGeometricGraph Ψ r := by ext u v; simp [hf.dist_eq]

/-- Graph isomorphism induced by permuting vertex labels of `Ψ : V → X` via `τ : Equiv.Perm V`. -/
def openGeometricGraphPermIso (Ψ : V → X) (r : ℝ) (τ : Equiv.Perm V) :
    openGeometricGraph (Ψ ∘ τ) r ≃g openGeometricGraph Ψ r where
  toEquiv := τ
  map_rel_iff' := by intro u v; simp [τ.injective.ne_iff]

@[simp, grind =]
theorem openGeometricGraphPermIso_apply (Ψ : V → X) (r : ℝ) (τ : Equiv.Perm V) (u : V) :
    openGeometricGraphPermIso Ψ r τ u = τ u := by rfl

@[simp, grind =]
theorem openGeometricGraphPermIso_symm_apply (Ψ : V → X) (r : ℝ) (τ : Equiv.Perm V)
    (u : V) : (openGeometricGraphPermIso Ψ r τ).symm u = τ.symm u := by rfl

end OpenGeometricGraph


/-! ### 2. `AddCircle (2 * Real.pi)` metric, angle representative, and Haar measure formulas -/

section AngleRep

/-- Positivity of the standard period `2 * Real.pi` as a typeclass `Fact`. -/
scoped instance instFactTwoMulPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Canonical counterclockwise angle representative of `x : AddCircle (2 * Real.pi)` in
`[0, 2 * Real.pi)`. -/
def angleRep (x : AddCircle (2 * Real.pi)) : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 x : ℝ)

/-- Definitional unfolding of `angleRep`. -/
theorem angleRep_def (x : AddCircle (2 * Real.pi)) :
    angleRep x = (AddCircle.equivIco (2 * Real.pi) 0 x : ℝ) := by rfl

/-- Measurability of `angleRep`. -/
@[fun_prop]
theorem measurable_angleRep : Measurable angleRep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable

/-- Every canonical angle representative lies in `Set.Ico 0 (2 * Real.pi)`. -/
theorem angleRep_mem_Ico (x : AddCircle (2 * Real.pi)) :
    angleRep x ∈ Set.Ico 0 (2 * Real.pi) := by
  simpa [angleRep_def] using (AddCircle.equivIco (2 * Real.pi) 0 x).2

/-- `angleRep x` is nonnegative. -/
theorem angleRep_nonneg (x : AddCircle (2 * Real.pi)) : 0 ≤ angleRep x := (angleRep_mem_Ico x).1

/-- `angleRep x` is strictly less than `2 * Real.pi`. -/
theorem angleRep_lt_two_pi (x : AddCircle (2 * Real.pi)) : angleRep x < 2 * Real.pi :=
  (angleRep_mem_Ico x).2

@[simp, grind =]
theorem coe_angleRep (x : AddCircle (2 * Real.pi)) :
    ((angleRep x : ℝ) : AddCircle (2 * Real.pi)) = x := by
  rw [angleRep_def]; exact AddCircle.coe_equivIco

/-- `angleRep` is injective on `AddCircle (2 * Real.pi)`. -/
theorem angleRep_injective : Function.Injective angleRep := fun x y h ↦ by
  rw [← coe_angleRep x, ← coe_angleRep y, h]

/-- On `Set.Ico 0 (2 * Real.pi)`, `angleRep` recovers the real angle. -/
theorem angleRep_coe_of_mem {t : ℝ} (ht : t ∈ Set.Ico 0 (2 * Real.pi)) :
    angleRep (t : AddCircle (2 * Real.pi)) = t := by
  have hmem := angleRep_mem_Ico (t : AddCircle (2 * Real.pi))
  have hcoe : ((angleRep (t : AddCircle (2 * Real.pi)) : ℝ) : AddCircle (2 * Real.pi)) =
      (t : AddCircle (2 * Real.pi)) := coe_angleRep _
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hcoe
  obtain ⟨k, hk⟩ := hcoe
  rw [zsmul_eq_mul] at hk
  have hk_gt : (-1 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by
    linarith [ht.1, hmem.2, hk]
  have hk_lt : (k : ℝ) * (2 * Real.pi) < (1 : ℝ) * (2 * Real.pi) := by
    linarith [ht.2, hmem.1, hk]
  have h1 : (-1 : ℤ) < k := by
    exact_mod_cast lt_of_mul_lt_mul_right hk_gt Real.two_pi_pos.le
  have h2 : k < (1 : ℤ) := by
    exact_mod_cast lt_of_mul_lt_mul_right hk_lt Real.two_pi_pos.le
  have hk0 : k = 0 := by omega
  subst hk0; simp at hk; linarith

@[simp, grind =]
theorem angleRep_zero : angleRep 0 = 0 := by
  simpa using angleRep_coe_of_mem ⟨le_rfl, Real.two_pi_pos⟩

/-- On `AddCircle (2 * Real.pi)`, `AddCircle.toCircle` sends `(t : ℝ)` to `Circle.exp t`. -/
@[scoped simp]
theorem toCircle_coe (t : ℝ) :
    AddCircle.toCircle (t : AddCircle (2 * Real.pi)) = Circle.exp t := by
  rw [AddCircle.toCircle_apply_mk, show 2 * Real.pi / (2 * Real.pi) * t = t by
    field_simp [Real.two_pi_pos.ne']]

/-- `AddCircle.toCircle x` equals `Circle.exp (angleRep x)` on `AddCircle (2 * Real.pi)`. -/
theorem toCircle_eq_exp_angleRep (x : AddCircle (2 * Real.pi)) :
    AddCircle.toCircle x = Circle.exp (angleRep x) := by
  conv_lhs => rw [← coe_angleRep x]
  exact toCircle_coe (angleRep x)

/-- `AddCircle.toCircle` is an exact isometry from `(AddCircle (2 * Real.pi), dist)` onto
`(Circle, Circle.geodesicDist)`. -/
theorem geodesicDist_toCircle_eq_dist (x y : AddCircle (2 * Real.pi)) :
    Circle.geodesicDist (AddCircle.toCircle x) (AddCircle.toCircle y) = dist x y := by
  set z : AddCircle (2 * Real.pi) := y - x
  set θ : ℝ := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) z : ℝ)
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) z).2
  have hcoe : ((θ : ℝ) : AddCircle (2 * Real.pi)) = z := AddCircle.coe_equivIoc
  have hy : y = x + z := (add_sub_cancel x y).symm
  have htoC : AddCircle.toCircle z = Circle.exp θ := by rw [← hcoe, toCircle_coe]
  have hnorm : ‖z‖ = |θ| := by
    rw [← hcoe, (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2]
    rw [abs_of_pos Real.two_pi_pos, abs_le]
    exact ⟨by linarith [hθ_mem.1], by linarith [hθ_mem.2]⟩
  calc
    Circle.geodesicDist (AddCircle.toCircle x) (AddCircle.toCircle y)
        = Circle.geodesicDist (AddCircle.toCircle x * 1)
            (AddCircle.toCircle x * AddCircle.toCircle z) := by
          rw [mul_one, hy, AddCircle.toCircle_add]
    _ = Circle.geodesicDist 1 (AddCircle.toCircle z) := Circle.geodesicDist_mul_left _ _ _
    _ = |Complex.arg (AddCircle.toCircle z : ℂ)| := Circle.geodesicDist_one_left _
    _ = |θ| := by rw [htoC, Circle.arg_exp hθ_mem.1 (by linarith [hθ_mem.2])]
    _ = dist x y := by rw [← hnorm, dist_comm, dist_eq_norm]

/-- Normalized Haar measure of an open metric ball of radius `r ∈ [0, π]` on
`AddCircle (2 * Real.pi)` equals `r / π`. -/
theorem haarAddCircle_real_ball (x : AddCircle (2 * Real.pi)) {r : ℝ}
    (hr : r ∈ Set.Icc 0 Real.pi) :
    (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))).real (Metric.ball x r) =
      r / Real.pi := by
  have hvol_ball : (volume : Measure (AddCircle (2 * Real.pi))) (Metric.ball x r) =
      ENNReal.ofReal (2 * r) := by
    rw [← measure_congr (AddCircle.closedBall_ae_eq_ball (T := 2 * Real.pi) (x := x) (ε := r)),
      AddCircle.volume_closedBall, min_eq_right (by linarith [hr.2])]
  have hsmul : ENNReal.ofReal (2 * Real.pi) *
      (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) (Metric.ball x r) =
      ENNReal.ofReal (2 * r) := by
    rw [← smul_eq_mul, ← smul_apply, ← AddCircle.volume_eq_smul_haarAddCircle, hvol_ball]
  have hpos : (ENNReal.ofReal (2 * Real.pi)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have hhaar : (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) (Metric.ball x r) =
      ENNReal.ofReal (r / Real.pi) := by
    calc
      (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) (Metric.ball x r)
          = (ENNReal.ofReal (2 * Real.pi))⁻¹ * ENNReal.ofReal (2 * r) := by
            rw [← hsmul, ← mul_assoc, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_mul]
      _ = ENNReal.ofReal (2 * r / (2 * Real.pi)) := by
            rw [ENNReal.ofReal_div_of_pos Real.two_pi_pos, ENNReal.div_eq_inv_mul]
      _ = ENNReal.ofReal (r / Real.pi) := by congr 1; field_simp [Real.pi_ne_zero]
  rw [measureReal_def, hhaar, ENNReal.toReal_ofReal (div_nonneg hr.1 Real.pi_pos.le)]

/-- The open counterclockwise arc `{y | angleRep (y - x) ∈ Set.Ioo 0 r}` is measurable for all
`x : AddCircle (2 * Real.pi)` and `r : ℝ`. -/
theorem measurableSet_angleRep_sub_mem_Ioo (x : AddCircle (2 * Real.pi)) (r : ℝ) :
    MeasurableSet {y : AddCircle (2 * Real.pi) | angleRep (y - x) ∈ Set.Ioo 0 r} :=
  measurableSet_Ioo.preimage (measurable_angleRep.comp (continuous_sub_right x).measurable)

/-- Normalized Haar measure of `{y | angleRep (y - x) ∈ Set.Ioo 0 r}` equals `r / (2 * Real.pi)`
for `r ∈ [0, 2 * Real.pi]`. -/
theorem haarAddCircle_real_angleRep_sub_mem_Ioo (x : AddCircle (2 * Real.pi)) {r : ℝ}
    (hr : r ∈ Set.Icc 0 (2 * Real.pi)) :
    (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))).real
        {y : AddCircle (2 * Real.pi) | angleRep (y - x) ∈ Set.Ioo 0 r} =
      r / (2 * Real.pi) := by
  let μ : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  have hsub : MeasurePreserving (fun y : AddCircle (2 * Real.pi) ↦ y - x) μ μ :=
    measurePreserving_sub_right μ x
  have hm_arc : MeasurableSet (angleRep ⁻¹' Set.Ioo 0 r) :=
    measurableSet_Ioo.preimage measurable_angleRep
  have hmap : μ.map angleRep = TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) := by
    rw [show angleRep = fun θ ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ) from funext angleRep_def,
      TauCeti.Probability.map_coe_equivIco_haarAddCircle (T := 2 * Real.pi) 0, zero_add]
  have hinter : Set.Ioo 0 r ∩ Set.Ioc 0 (2 * Real.pi) = Set.Ioo 0 r :=
    Set.inter_eq_left.mpr fun t ht ↦ ⟨ht.1, ht.2.le.trans hr.2⟩
  have hval : μ {y : AddCircle (2 * Real.pi) | angleRep (y - x) ∈ Set.Ioo 0 r} =
      ENNReal.ofReal (r / (2 * Real.pi)) := by
    change μ ((fun y : AddCircle (2 * Real.pi) ↦ y - x) ⁻¹' (angleRep ⁻¹' Set.Ioo 0 r)) = _
    rw [hsub.measure_preimage hm_arc.nullMeasurableSet,
      ← Measure.map_apply measurable_angleRep measurableSet_Ioo, hmap,
      TauCeti.Probability.uniformMeasure_apply, sub_zero, hinter, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_div_of_pos Real.two_pi_pos, ENNReal.div_eq_inv_mul]
  change (μ {y : AddCircle (2 * Real.pi) | angleRep (y - x) ∈ Set.Ioo 0 r}).toReal = _
  rw [hval, ENNReal.toReal_ofReal (div_nonneg hr.1 Real.two_pi_pos.le)]

private lemma angleRep_sub_subset_ball_inter {x y : AddCircle (2 * Real.pi)} {r θ : ℝ}
    (hr : r ∈ Set.Ioc 0 Real.pi) (hθ_nn : 0 ≤ θ) (hθ_lt : θ < r)
    (hyx : y - x = ((θ : ℝ) : AddCircle (2 * Real.pi))) :
    {w : AddCircle (2 * Real.pi) | angleRep (w - x) ∈ Set.Ioo 0 r} ⊆
      Metric.ball x r ∩ Metric.ball y r := by
  rintro w ⟨hw_pos, hw_lt⟩
  have hwx : w - x = ((angleRep (w - x) : ℝ) : AddCircle (2 * Real.pi)) :=
    (coe_angleRep (w - x)).symm
  have hwy : w - y = (((angleRep (w - x) - θ : ℝ)) : AddCircle (2 * Real.pi)) := by
    conv_lhs => rw [show w - y = (w - x) - (y - x) by abel, hwx, hyx, ← QuotientAddGroup.mk_sub]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, hwx,
      (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2]
    · rw [abs_of_pos hw_pos]; exact hw_lt
    · rw [abs_of_pos hw_pos, abs_of_pos Real.two_pi_pos]; linarith [hr.2]
  · rw [Metric.mem_ball, dist_eq_norm, hwy,
      (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2]
    · rw [abs_lt]; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_pos Real.two_pi_pos, abs_le]; exact ⟨by linarith [hr.2], by linarith [hr.2]⟩

/-- If `dist x y < r` with `r ∈ (0, π]`, the overlap `Metric.ball x r ∩ Metric.ball y r` has
normalized Haar measure at least `r / (2 * Real.pi)`. -/
theorem haarAddCircle_real_ball_inter_ge {x y : AddCircle (2 * Real.pi)} {r : ℝ}
    (hr : r ∈ Set.Ioc 0 Real.pi) (hxy : dist x y < r) :
    r / (2 * Real.pi) ≤
      (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))).real
        (Metric.ball x r ∩ Metric.ball y r) := by
  set z : AddCircle (2 * Real.pi) := y - x
  set θ : ℝ := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) z : ℝ)
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) z).2
  have hcoe : ((θ : ℝ) : AddCircle (2 * Real.pi)) = z := AddCircle.coe_equivIoc
  have habs_lt : |θ| < r := by
    have hnorm : ‖z‖ = |θ| := by
      rw [← hcoe, (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2]
      rw [abs_of_pos Real.two_pi_pos, abs_le]
      exact ⟨by linarith [hθ_mem.1], by linarith [hθ_mem.2]⟩
    rwa [← hnorm, ← dist_eq_norm, dist_comm]
  have hr_two_pi : r ∈ Set.Icc 0 (2 * Real.pi) := ⟨hr.1.le, by linarith [hr.2, Real.pi_pos]⟩
  rcases le_or_gt 0 θ with hθ | hθ
  · rw [← haarAddCircle_real_angleRep_sub_mem_Ioo x hr_two_pi]
    exact measureReal_mono
      (angleRep_sub_subset_ball_inter hr hθ (by rwa [abs_of_nonneg hθ] at habs_lt) hcoe.symm)
  · have hxy_coe : x - y = (((-θ : ℝ)) : AddCircle (2 * Real.pi)) := by
      rw [show x - y = -z by dsimp only [z]; abel, ← hcoe, ← QuotientAddGroup.mk_neg]
    rw [Set.inter_comm, ← haarAddCircle_real_angleRep_sub_mem_Ioo y hr_two_pi]
    exact measureReal_mono (angleRep_sub_subset_ball_inter hr (by linarith)
      (by rwa [abs_of_neg hθ] at habs_lt) hxy_coe)

end AngleRep

/-! ### 3. Uniform circle sampling and counterclockwise sorted vertices -/


section CircleSampling

/-- The i.i.d. Haar probability law `(AddCircle.haarAddCircle)^n` on
`Fin n → AddCircle (2 * Real.pi)`. -/
def circleSampleMeasure (n : ℕ) : Measure (Fin n → AddCircle (2 * Real.pi)) :=
  uniformSampleMeasure (Fin n) AddCircle.haarAddCircle

/-- Definitional unfolding of `circleSampleMeasure`. -/
theorem circleSampleMeasure_def (n : ℕ) :
    circleSampleMeasure n = uniformSampleMeasure (Fin n) AddCircle.haarAddCircle := by rfl

/-- `circleSampleMeasure n` is a probability measure for every `n : ℕ`. -/
instance instIsProbabilityMeasureCircleSampleMeasure (n : ℕ) :
    IsProbabilityMeasure (circleSampleMeasure n) := by
  rw [circleSampleMeasure_def]; infer_instance

/-- Coordinate evaluation `ω ↦ ω i` is measure-preserving from `circleSampleMeasure n` to
`AddCircle.haarAddCircle`. -/
theorem measurePreserving_eval_circleSampleMeasure (n : ℕ) (i : Fin n) :
    MeasurePreserving (fun ω : Fin n → AddCircle (2 * Real.pi) ↦ ω i)
      (circleSampleMeasure n) AddCircle.haarAddCircle := by
  rw [circleSampleMeasure_def]
  exact measurePreserving_eval_uniformSampleMeasure AddCircle.haarAddCircle i

/-- The coordinates `ω ↦ ω i` are mutually independent under `circleSampleMeasure n`. -/
theorem iIndepFun_eval_circleSampleMeasure (n : ℕ) :
    iIndepFun (fun (i : Fin n) (ω : Fin n → AddCircle (2 * Real.pi)) ↦ ω i)
      (circleSampleMeasure n) := by
  rw [circleSampleMeasure_def]
  exact iIndepFun_eval_uniformSampleMeasure AddCircle.haarAddCircle

/-- Countable i.i.d. Haar probability law on `ℕ → AddCircle (2 * Real.pi)` coupling all finite
sample sizes `n : ℕ`. -/
def infiniteCircleMeasure : Measure (ℕ → AddCircle (2 * Real.pi)) :=
  Measure.infinitePi fun _ : ℕ ↦ AddCircle.haarAddCircle

/-- Definitional unfolding of `infiniteCircleMeasure`. -/
theorem infiniteCircleMeasure_def :
    infiniteCircleMeasure = Measure.infinitePi fun _ : ℕ ↦ AddCircle.haarAddCircle := by rfl

/-- `infiniteCircleMeasure` is a probability measure on `ℕ → AddCircle (2 * Real.pi)`. -/
instance instIsProbabilityMeasureInfiniteCircleMeasure :
    IsProbabilityMeasure infiniteCircleMeasure := by
  rw [infiniteCircleMeasure_def]; infer_instance

/-- Coordinate evaluation `ω ↦ ω k` is measure-preserving under `infiniteCircleMeasure`. -/
theorem measurePreserving_eval_infiniteCircleMeasure (k : ℕ) :
    MeasurePreserving (fun ω : ℕ → AddCircle (2 * Real.pi) ↦ ω k)
      infiniteCircleMeasure AddCircle.haarAddCircle := by
  rw [infiniteCircleMeasure_def]
  exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ AddCircle.haarAddCircle) k

/-- Restricting an infinite sequence `ω : ℕ → AddCircle (2 * Real.pi)` to its first `n` coordinates
pushes `infiniteCircleMeasure` forward to `circleSampleMeasure n`. -/
theorem measurePreserving_prefix_infiniteCircleMeasure (n : ℕ) :
    MeasurePreserving (fun (ω : ℕ → AddCircle (2 * Real.pi)) (i : Fin n) ↦ ω i.val)
      infiniteCircleMeasure (circleSampleMeasure n) := by
  let proj : (ℕ → AddCircle (2 * Real.pi)) → (Fin n → AddCircle (2 * Real.pi)) :=
    fun ω i ↦ ω i.val
  have hmeas : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  refine ⟨hmeas, ?_⟩
  rw [circleSampleMeasure_def, uniformSampleMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set (AddCircle (2 * Real.pi)) :=
    fun k ↦ if hk : k < n then s ⟨k, hk⟩ else Set.univ
  have hpre : proj ⁻¹' Set.univ.pi s = Set.pi (↑(Finset.range n)) t := by
    ext ω; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, proj, t]
    exact ⟨fun h k hk ↦ by simp [hk, h ⟨k, hk⟩ (Set.mem_univ _)],
      fun h i _ ↦ by simpa [i.isLt] using h i.val i.isLt⟩
  have ht_meas : ∀ k ∈ Finset.range n, MeasurableSet (t k) := fun k hk ↦ by
    have hk' : k < n := Finset.mem_range.mp hk
    simpa [t, hk'] using hs ⟨k, hk'⟩
  rw [hpre, infiniteCircleMeasure_def, Measure.infinitePi_pi _ ht_meas,
    ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [t, i.isLt]

private lemma haarAddCircle_singleton (x : AddCircle (2 * Real.pi)) :
    (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) {x} = 0 := by
  have hvol : (volume : Measure (AddCircle (2 * Real.pi))) {x} = 0 := by
    refine measure_mono_null (t := Metric.closedBall x 0) (fun y hy ↦ by simp [hy]) ?_
    rw [AddCircle.volume_closedBall, mul_zero, min_eq_right Real.two_pi_pos.le, ENNReal.ofReal_zero]
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul, mul_eq_zero] at hvol
  exact hvol.resolve_left (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'

/-- Almost every sample drawn from `circleSampleMeasure n` consists of pairwise distinct points on
`AddCircle (2 * Real.pi)`. -/
theorem ae_pairwise_ne_circleSampleMeasure (n : ℕ) :
    ∀ᵐ ω ∂circleSampleMeasure n, Pairwise (fun i j : Fin n ↦ ω i ≠ ω j) := by
  change ∀ᵐ ω ∂circleSampleMeasure n, ∀ i j : Fin n, i ≠ j → ω i ≠ ω j
  simp_rw [ae_all_iff]
  intro i j hij
  rw [ae_iff]
  have hpair : MeasurePreserving (fun ω : Fin n → AddCircle (2 * Real.pi) ↦ (ω i, ω j))
      (circleSampleMeasure n) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    rw [circleSampleMeasure_def, uniformSampleMeasure_def]
    exact TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ AddCircle.haarAddCircle) hij
  let diag : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) := {p | p.1 = p.2}
  have hdiag_meas : MeasurableSet diag := measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : {ω : Fin n → AddCircle (2 * Real.pi) | ¬ ω i ≠ ω j} =
      (fun ω : Fin n → AddCircle (2 * Real.pi) ↦ (ω i, ω j)) ⁻¹' diag := by ext ω; simp [diag]
  rw [hpre, hpair.measure_preimage hdiag_meas.nullMeasurableSet, Measure.prod_apply hdiag_meas]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hdiag_meas)).2
    (ae_of_all _ fun x ↦ ?_)
  have hslice : Prod.mk x ⁻¹' diag = {x} := by ext y; simp [diag, eq_comm]
  dsimp only; rw [hslice]; exact haarAddCircle_singleton x

/-- Permutation of `Fin n` sorting a sample `ω : Fin n → AddCircle (2 * Real.pi)` in
counterclockwise order of `angleRep`. -/
def circleSortPerm {n : ℕ} (ω : Fin n → AddCircle (2 * Real.pi)) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i ↦ angleRep (ω i))

/-- Definitional unfolding of `circleSortPerm`. -/
theorem circleSortPerm_def {n : ℕ} (ω : Fin n → AddCircle (2 * Real.pi)) :
    circleSortPerm ω = Tuple.sort (fun i ↦ angleRep (ω i)) := by rfl

/-- Counterclockwise sorted circle sample `ω ∘ circleSortPerm ω`. -/
def sortedCircleSample {n : ℕ} (ω : Fin n → AddCircle (2 * Real.pi)) :
    Fin n → AddCircle (2 * Real.pi) := ω ∘ circleSortPerm ω

/-- Definitional unfolding of `sortedCircleSample`. -/
theorem sortedCircleSample_def {n : ℕ} (ω : Fin n → AddCircle (2 * Real.pi)) :
    sortedCircleSample ω = ω ∘ circleSortPerm ω := by rfl

@[simp, grind =]
theorem sortedCircleSample_apply {n : ℕ} (ω : Fin n → AddCircle (2 * Real.pi)) (i : Fin n) :
    sortedCircleSample ω i = ω (circleSortPerm ω i) := by rfl

/-- Counterclockwise sorted angle representatives `i ↦ angleRep (sortedCircleSample ω i)`
in `[0, 2 * Real.pi)`. -/
def sortedAngleSample {n : ℕ} (ω : Fin n → AddCircle (2 * Real.pi)) : Fin n → ℝ :=
  fun i ↦ angleRep (sortedCircleSample ω i)

/-- Definitional unfolding of `sortedAngleSample`. -/
theorem sortedAngleSample_def {n : ℕ} (ω : Fin n → AddCircle (2 * Real.pi)) :
    sortedAngleSample ω = fun i ↦ angleRep (sortedCircleSample ω i) := by rfl

@[simp, grind =]
theorem sortedAngleSample_apply {n : ℕ} (ω : Fin n → AddCircle (2 * Real.pi)) (i : Fin n) :
    sortedAngleSample ω i = angleRep (sortedCircleSample ω i) := by rfl

/-- Projecting `sortedAngleSample ω i` modulo `2 * Real.pi` recovers `sortedCircleSample ω i`. -/
@[grind =]
theorem coe_sortedAngleSample {n : ℕ} (ω : Fin n → AddCircle (2 * Real.pi)) (i : Fin n) :
    ((sortedAngleSample ω i : ℝ) : AddCircle (2 * Real.pi)) = sortedCircleSample ω i :=
  coe_angleRep (sortedCircleSample ω i)

/-- `sortedAngleSample ω` is monotone nondecreasing on `Fin n` for every sample `ω`. -/
theorem monotone_sortedAngleSample {n : ℕ} (ω : Fin n → AddCircle (2 * Real.pi)) :
    Monotone (sortedAngleSample ω) := Tuple.monotone_sort (fun i ↦ angleRep (ω i))

/-- Every entry of `sortedAngleSample ω` lies in `Set.Ico 0 (2 * Real.pi)`. -/
theorem sortedAngleSample_mem_Ico {n : ℕ} (ω : Fin n → AddCircle (2 * Real.pi)) (i : Fin n) :
    sortedAngleSample ω i ∈ Set.Ico 0 (2 * Real.pi) :=
  angleRep_mem_Ico (sortedCircleSample ω i)

/-- When `ω` has pairwise distinct coordinates, `sortedAngleSample ω` is strictly increasing. -/
theorem strictMono_sortedAngleSample_of_pairwise_ne {n : ℕ}
    {ω : Fin n → AddCircle (2 * Real.pi)} (hne : Pairwise (fun i j : Fin n ↦ ω i ≠ ω j)) :
    StrictMono (sortedAngleSample ω) := by
  refine (monotone_sortedAngleSample ω).strictMono_of_injective fun i j hij ↦ ?_
  have hval : ω (circleSortPerm ω i) = ω (circleSortPerm ω j) := angleRep_injective hij
  by_contra hne_ij
  exact hne ((circleSortPerm ω).injective.ne hne_ij) hval

/-- Almost surely under `circleSampleMeasure n`, `sortedAngleSample ω` is strictly increasing. -/
theorem ae_strictMono_sortedAngleSample (n : ℕ) :
    ∀ᵐ ω ∂circleSampleMeasure n, StrictMono (sortedAngleSample ω) :=
  (ae_pairwise_ne_circleSampleMeasure n).mono fun _ ↦ strictMono_sortedAngleSample_of_pairwise_ne

/-- Graph isomorphism between the open-ball geometric graph of `sortedCircleSample ω` and that of
`ω` induced by `circleSortPerm ω`. -/
def openGeometricGraphSortedIso {n : ℕ}
    (ω : Fin n → AddCircle (2 * Real.pi)) (r : ℝ) :
    openGeometricGraph (sortedCircleSample ω) r ≃g
      openGeometricGraph ω r :=
  openGeometricGraphPermIso ω r (circleSortPerm ω)

@[simp, grind =]
theorem openGeometricGraphSortedIso_apply {n : ℕ}
    (ω : Fin n → AddCircle (2 * Real.pi)) (r : ℝ) (i : Fin n) :
    openGeometricGraphSortedIso ω r i = circleSortPerm ω i :=
  openGeometricGraphPermIso_apply ω r (circleSortPerm ω) i

@[simp, grind =]
theorem openGeometricGraphSortedIso_symm_apply {n : ℕ}
    (ω : Fin n → AddCircle (2 * Real.pi)) (r : ℝ) (i : Fin n) :
    (openGeometricGraphSortedIso ω r).symm i = (circleSortPerm ω).symm i :=
  openGeometricGraphPermIso_symm_apply ω r (circleSortPerm ω) i

end CircleSampling

/-! ### 4. Scaling-regime asymptotics, Borel–Cantelli summability, and power-law witnesses -/

section ScalingRegime

/-- If `(n : ℝ) * ε n / Real.log (n : ℝ) → +∞`, then `ε n` is eventually strictly positive. -/
theorem eventually_pos_of_regime {ε : ℕ → ℝ}
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) :
    ∀ᶠ n in atTop, 0 < ε n := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), hε_log.eventually_gt_atTop 0] with n hn hpos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hlog_pos).mp hpos) hn_pos.le

/-- If `(n : ℝ) * ε n ^ 2 → 0`, then `ε n → 0` as `n → ∞`. -/
theorem tendsto_zero_of_regime {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0)) :
    Tendsto ε atTop (𝓝 0) := by
  have hsq_le : ∀ᶠ n : ℕ in atTop, ε n ^ 2 ≤ (n : ℝ) * ε n ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [sq_nonneg (ε n)]
  have hsq0 : Tendsto (fun n : ℕ ↦ ε n ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε_sq
      (Eventually.of_forall fun n ↦ sq_nonneg (ε n)) hsq_le
  have habs0 : Tendsto (fun n : ℕ ↦ |ε n|) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hsq0
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs0)

/-- If `(n : ℝ) * ε n / Real.log (n : ℝ) → +∞`, then `(n : ℝ) * ε n → +∞` as `n → ∞`. -/
theorem tendsto_mul_atTop_of_regime {ε : ℕ → ℝ}
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ hε_log
  have hlog1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_pos_of_regime hε_log, hlog1] with
    n _ hε_pos hlog_ge_one
  exact div_le_self (by positivity) hlog_ge_one

/-- If `(n : ℝ) * ε n / Real.log (n : ℝ) → +∞`, then `(n : ℝ) ^ 2 * ε n → +∞` as `n → ∞`. -/
theorem tendsto_sq_mul_atTop_of_regime {ε : ℕ → ℝ}
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * ε n) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_mul_atTop_of_regime hε_log)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_pos_of_regime hε_log] with n hn hε_pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_right (by nlinarith) hε_pos.le

/-- If `(n : ℝ) * ε n / Real.log (n : ℝ) → +∞`, then `((1 / n) + 1 / (n ^ 2 * ε n)) / ε n → 0`. -/
theorem tendsto_inv_add_inv_sq_mul_div_zero_of_regime {ε : ℕ → ℝ}
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ ((1 / (n : ℝ)) + 1 / ((n : ℝ) ^ 2 * ε n)) / ε n) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) * ε n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_mul_atTop_of_regime hε_log)
  have hsum : Tendsto (fun n : ℕ ↦ ((n : ℝ) * ε n)⁻¹ + (((n : ℝ) * ε n)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using hinv.add (hinv.pow 2)
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_pos_of_regime hε_log] with n hn hε_pos
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hε0 : ε n ≠ 0 := hε_pos.ne'
  field_simp [hn0, hε0]

/-- **Borel–Cantelli exponential summability**: if `(n : ℝ) * ε n / Real.log (n : ℝ) → +∞`, then
for every `c > 0` and `k : ℕ`, `∑ n, (n : ℝ) ^ k * exp (-c * n * ε n)` is summable. -/
theorem summable_pow_mul_exp_neg_mul_of_regime {ε : ℕ → ℝ}
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (-c * (n : ℝ) * ε n)) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ k * Real.exp (-c * (n : ℝ) * ε n) ≤ 1 / (n : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      hε_log.eventually_ge_atTop (((k : ℝ) + 2) / c)] with n hn hge
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have h1 : ((k : ℝ) + 2) / c * Real.log (n : ℝ) ≤ (n : ℝ) * ε n :=
      (le_div_iff₀ hlog_pos).mp hge
    have h2 : ((k : ℝ) + 2) * Real.log (n : ℝ) ≤ c * ((n : ℝ) * ε n) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hc.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at hmul
    have hexp_le : Real.exp (-c * (n : ℝ) * ε n) ≤
        Real.exp (-(((k : ℝ) + 2) * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    have hexp_eq : Real.exp (-(((k : ℝ) + 2) * Real.log (n : ℝ))) = ((n : ℝ) ^ (k + 2))⁻¹ := by
      have hk2 : (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hn_pos, hk2, Real.rpow_natCast]
    calc
      (n : ℝ) ^ k * Real.exp (-c * (n : ℝ) * ε n)
          ≤ (n : ℝ) ^ k * ((n : ℝ) ^ (k + 2))⁻¹ := by
            rw [← hexp_eq]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 1 / (n : ℝ) ^ 2 := by rw [pow_add]; field_simp [hn_pos.ne']
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun m ↦ hN (m + N) (Nat.le_add_left N m))
    ((summable_nat_add_iff N).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))

/-- **Borel–Cantelli gap-avoidance summability**: under both scaling conditions `n * ε n ^ 2 → 0`
and `n * ε n / log n → +∞`, `∑ n, (n : ℝ) * (1 - ε n / (2 * π)) ^ (n - 1)` is summable. -/
theorem summable_mul_one_sub_div_two_pi_pow_of_regime {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) :
    Summable (fun n : ℕ ↦ (n : ℝ) * (1 - ε n / (2 * Real.pi)) ^ (n - 1)) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      0 ≤ (n : ℝ) * (1 - ε n / (2 * Real.pi)) ^ (n - 1) ∧
        (n : ℝ) * (1 - ε n / (2 * Real.pi)) ^ (n - 1) ≤
          (n : ℝ) ^ 1 * Real.exp (-(1 / (4 * Real.pi)) * (n : ℝ) * ε n) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_pos_of_regime hε_log,
      (tendsto_zero_of_regime hε_sq).eventually (gt_mem_nhds Real.two_pi_pos)] with
      n hn hε_pos hε_lt
    have hbase_nn : 0 ≤ 1 - ε n / (2 * Real.pi) :=
      sub_nonneg.mpr ((div_le_one Real.two_pi_pos).mpr hε_lt.le)
    have hpow_le : (1 - ε n / (2 * Real.pi)) ^ (n - 1) ≤
        Real.exp (-((n - 1 : ℕ) : ℝ) * (ε n / (2 * Real.pi))) := by
      calc
        (1 - ε n / (2 * Real.pi)) ^ (n - 1)
            ≤ Real.exp (-(ε n / (2 * Real.pi))) ^ (n - 1) :=
              pow_le_pow_left₀ hbase_nn
                (by linarith [Real.add_one_le_exp (-(ε n / (2 * Real.pi)))]) (n - 1)
        _ = Real.exp (-((n - 1 : ℕ) : ℝ) * (ε n / (2 * Real.pi))) := by
              rw [← Real.exp_nat_mul]; ring_nf
    have hn_half : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hexp_mono : Real.exp (-((n - 1 : ℕ) : ℝ) * (ε n / (2 * Real.pi))) ≤
        Real.exp (-(1 / (4 * Real.pi)) * (n : ℝ) * ε n) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_right hn_half (div_pos hε_pos Real.two_pi_pos).le
      linarith [show (n : ℝ) / 2 * (ε n / (2 * Real.pi)) =
        (1 / (4 * Real.pi)) * (n : ℝ) * ε n by ring]
    exact ⟨by positivity, by
      rw [pow_one]
      exact mul_le_mul_of_nonneg_left (hpow_le.trans hexp_mono) (Nat.cast_nonneg n)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun m ↦ (hN (m + N) (Nat.le_add_left N m)).1)
    (fun m ↦ (hN (m + N) (Nat.le_add_left N m)).2)
    ((summable_nat_add_iff N).mpr
      (summable_pow_mul_exp_neg_mul_of_regime hε_log (by positivity) 1))

/-- For every exponent `a > 1 / 2`, the power-law sequence `n ↦ (n : ℝ) ^ (-a)` satisfies the first
scaling condition `(n : ℝ) * ((n : ℝ) ^ (-a)) ^ 2 → 0`. -/
theorem tendsto_mul_rpow_neg_sq_zero {a : ℝ} (ha : 1 / 2 < a) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) ^ (-a)) ^ 2) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - 2 * a)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - 2 * a))).comp
      tendsto_natCast_atTop_atTop).congr (fun n ↦ by simp)
  refine hrpow.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc
    (n : ℝ) ^ (1 - 2 * a) = (n : ℝ) ^ ((1 : ℝ) + (-a * (2 : ℝ))) := by congr 1; ring
    _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-a * (2 : ℝ)) := Real.rpow_add hn_pos 1 (-a * 2)
    _ = (n : ℝ) * ((n : ℝ) ^ (-a)) ^ 2 := by
      rw [Real.rpow_one, Real.rpow_mul hn_pos.le, ← Real.rpow_natCast _ 2]; norm_num

/-- For every exponent `a < 1`, the power-law sequence `n ↦ (n : ℝ) ^ (-a)` satisfies the second
scaling condition `(n : ℝ) * (n : ℝ) ^ (-a) / Real.log (n : ℝ) → +∞`. -/
theorem tendsto_mul_rpow_neg_div_log_atTop {a : ℝ} (ha : a < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (n : ℝ) ^ (-a) / Real.log (n : ℝ)) atTop atTop := by
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 - a)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (sub_pos.mpr ha)).tendsto_div_nhds_zero
  have hlog_nhdsGT : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 - a)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlog_div ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)
  have hinv_real : Tendsto (fun x : ℝ ↦ x ^ (1 - a) / Real.log x) atTop atTop :=
    (Tendsto.inv_tendsto_nhdsGT_zero hlog_nhdsGT).congr (fun x ↦ inv_div _ _)
  refine (hinv_real.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  dsimp only [Function.comp_def]
  rw [show (1 - a : ℝ) = 1 + (-a) by ring, Real.rpow_add hn_pos, Real.rpow_one]

/-- Concrete power-law witness `a = 3 / 4 ∈ (1 / 2, 1)`: `n * (n ^ (-3 / 4)) ^ 2 → 0`. -/
theorem tendsto_mul_rpow_neg_three_quarters_sq_zero :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2) atTop (𝓝 0) :=
  tendsto_mul_rpow_neg_sq_zero (by norm_num)

/-- Concrete power-law witness `a = 3 / 4 ∈ (1 / 2, 1)`: `n * n ^ (-3 / 4) / log n → +∞`. -/
theorem tendsto_mul_rpow_neg_three_quarters_div_log_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ)) / Real.log (n : ℝ)) atTop atTop :=
  tendsto_mul_rpow_neg_div_log_atTop (by norm_num)

end ScalingRegime


end Papers.arxiv_2402_06744
