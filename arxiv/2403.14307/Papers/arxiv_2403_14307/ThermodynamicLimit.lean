module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alberici, Pierluigi Contucci,
   Emanuele Mingione, Filippo Zimmaro, "Ferromagnetic Ising Model on multiregular random
   graphs", arXiv:2403.14307 (v1), https://arxiv.org/abs/2403.14307v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14307.LocallyTreeLike
public import Papers.arxiv_2403_14307.SpectralPhase
public import Papers.arxiv_2403_14307.TreeBallIso

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Thermodynamic Limit of Magnetizations and Two-Point Correlations

Proves Theorem `main:magnetization` and Remark `remark:convergence_average` (with the
unordered-pair repair for Eq. (8)) from Alberici–Contucci–Mingione–Zimmaro
(`arXiv:2403.14307v1`, `Draft2.tex` Sections 2 and 4.1):

1. $L^r(\mathbb{P})$ bounded-convergence-in-probability bridge for uniform finset measures
   (`tendsto_eLpNorm_uniformFinsetMeasure_of_good`).
2. Uniqueness, strict positivity, and global convergence from arbitrary nonnegative boundary
   fields and arbitrary nonnegative real initializations under `IsPositiveFieldRegime`
   (`bp_unique_nonneg_of_positiveFieldRegime`).
3. Single-site magnetization and conditional edge two-point correlation convergence in
   $L^r(\mathbb{P})$ (`main_magnetization_convergence`, `main_twoPointCorr_convergence`).
4. Class-average and macroscopic average magnetization and two-point correlation convergence
   (`main_classAvgMagnetization_convergence`, `main_avgMagnetization_convergence`,
   `main_classEdgeTwoPointCorr_convergence`, `main_avgTwoPointCorr_convergence`).

## Main declarations
- $L^r$ bridge: `eLpNorm_uniformFinsetMeasure_ne_top`, `tendsto_eLpNorm_zero_of_toReal`,
  `tendsto_eLpNorm_uniformFinsetMeasure_of_good`,
  `tendsto_eLpNorm_uniformFinsetMeasure_of_good_eLpNorm`.
- Theorem `main:magnetization` (`Draft2.tex:165–195`, `1114–1173`): `IsPositiveFieldRegime`,
  `isPositiveFieldRegime_def`, `isPositiveFieldRegime_iff`, `IsPositiveFieldRegime.nonneg`,
  `iterate_bpStep_eq_bpIterReal`, `continuous_rootMagnetization`,
  `continuous_edgeCorrelationLimit`, `bp_unique_nonneg_of_positiveFieldRegime`,
  `main_magnetization_convergence_eLpNorm`, `main_magnetization_convergence`,
  `main_twoPointCorr_convergence`, `main_twoPointCorr_convergence_eLpNorm`.
- Remark `remark:convergence_average` & edge-class averages (`Draft2.tex:197–209`, `1254`):
  `classAvgMagnetization_tendsto_of_single`, `avgMagnetization_tendsto_of_classAvg`,
  `main_classAvgMagnetization_convergence`, `main_classAvgMagnetization_convergence_toReal`,
  `main_avgMagnetization_convergence`, `main_avgMagnetization_convergence_toReal`,
  `main_classEdgeTwoPointCorr_convergence`, `main_classEdgeTwoPointCorr_convergence_toReal`,
  `main_avgTwoPointCorr_convergence`, `main_avgTwoPointCorr_convergence_toReal`.

## Source correspondence (`Draft2.tex`, `arXiv:2403.14307v1`)
- Theorem `main:magnetization` (`Draft2.tex:165–195`, proof L1114–1173):
  `IsPositiveFieldRegime`, `bp_unique_nonneg_of_positiveFieldRegime`,
  `main_magnetization_convergence`, `main_twoPointCorr_convergence`.
- Remark `remark:convergence_average` (`Draft2.tex:197–209`) & Eq. `eq_edge_covergence` (L1254):
  `main_classAvgMagnetization_convergence`, `main_avgMagnetization_convergence`,
  `main_classEdgeTwoPointCorr_convergence`, `main_avgTwoPointCorr_convergence`.

## Formalization Notes
Eq. (8) (`Draft2.tex:205`) in `Remark remark:convergence_average` omits the $a \le a'$ restriction
(double-counting off-diagonal pairs $a \neq a'$); `main_avgTwoPointCorr_convergence` proves
convergence to the repaired unordered-pair limit `∑ a, ∑ b ≥ a, ...`.
-/

public section

namespace Papers.arxiv_2403_14307

open Finset Filter Matrix MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal Topology

/-! ### 1. Core `L^r` Bounded Convergence in Probability for Uniform Finset Measures -/

section LrBridge

/-- Finiteness of `eLpNorm f (ENNReal.ofReal r) (uniformFinsetMeasure S)` for `1 ≤ r`. -/
theorem eLpNorm_uniformFinsetMeasure_ne_top {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ)
    {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm f (ENNReal.ofReal r) (uniformFinsetMeasure S) ≠ ⊤ := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hrpos).ne'
  have hmeas : AEStronglyMeasurable f (uniformFinsetMeasure S) :=
    (show Measurable f from fun _ _ ↦ trivial).stronglyMeasurable.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hrpos.le]
  refine ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hrpos.le) ?_
  by_cases hS : S = ∅
  · subst hS; simp [uniformFinsetMeasure_def]
  · rw [uniformFinsetMeasure_def, lintegral_smul_measure, lintegral_finsetSum_measure]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr
      (Finset.nonempty_iff_ne_empty.mpr hS).card_pos.ne')) ?_
    refine ENNReal.sum_ne_top.mpr fun x _ ↦ ?_
    rw [lintegral_dirac' _ (by fun_prop), Real.eNorm_eq_ofReal_abs]
    exact ENNReal.rpow_ne_top_of_nonneg hrpos.le ENNReal.ofReal_ne_top

/-- Lift `(g a).toReal → 0` to `g a → 0` in `ℝ≥0∞` when `g a ≠ ⊤` eventually. -/
theorem tendsto_eLpNorm_zero_of_toReal {α : Type*} {F : Filter α} {g : α → ℝ≥0∞}
    (hfin : ∀ᶠ a in F, g a ≠ ⊤)
    (ht : Filter.Tendsto (fun a ↦ (g a).toReal) F (nhds 0)) :
    Filter.Tendsto g F (nhds 0) := by
  have h0 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  rw [Function.comp_def, ENNReal.ofReal_zero] at h0
  exact h0.congr' (hfin.mono fun _ ha ↦ ENNReal.ofReal_toReal ha)

/-- Pointwise agreement on `S` implies equal `eLpNorm` under `uniformFinsetMeasure S`. -/
theorem eLpNorm_uniformFinsetMeasure_congr {Ω : Type*} {S : Finset Ω} {f g : Ω → ℝ}
    {r : ℝ} (hr : 1 ≤ r) (hfg : ∀ x ∈ S, f x = g x) :
    eLpNorm f (ENNReal.ofReal r) (uniformFinsetMeasure S) =
      eLpNorm g (ENNReal.ofReal r) (uniformFinsetMeasure S) := by
  refine (ENNReal.toReal_eq_toReal_iff' (eLpNorm_uniformFinsetMeasure_ne_top S f hr)
    (eLpNorm_uniformFinsetMeasure_ne_top S g hr)).mp ?_
  rw [eLpNorm_uniformFinsetMeasure_eq S f hr, eLpNorm_uniformFinsetMeasure_eq S g hr]
  congr 2
  exact Finset.sum_congr rfl fun x hx ↦ by rw [hfg x hx]

/-- Bounded convergence in probability implies $L^r$ convergence for `uniformFinsetMeasure`
(`Draft2.tex:1131–1152`): if `|X N x| ≤ 1`, `|L| ≤ 1`, and for every `ε > 0` there is an event
`Good N x` of probability tending to `1` on which `|X N x - L| ≤ ε`, then
`‖X N - L‖_{L^r(uniformFinsetMeasure (S N))} → 0` along `F`. -/
theorem tendsto_eLpNorm_uniformFinsetMeasure_of_good {Ω : ℕ → Type*} {F : Filter ℕ}
    (S : (N : ℕ) → Finset (Ω N)) (X : (N : ℕ) → Ω N → ℝ) (L : ℝ) (r : ℝ) (hr : 1 ≤ r)
    (hS : ∀ᶠ N in F, (S N).Nonempty)
    (hX : ∀ᶠ N in F, ∀ x ∈ S N, |X N x| ≤ 1)
    (hL : |L| ≤ 1)
    (hgood : ∀ ε > 0, ∃ Good : (N : ℕ) → Ω N → Prop,
      (∀ᶠ N in F, ∀ x ∈ S N, Good N x → |X N x - L| ≤ ε) ∧
      Filter.Tendsto (fun N ↦ (uniformFinsetMeasure (S N) {x | Good N x}).toReal) F (nhds 1)) :
    Filter.Tendsto
      (fun N ↦ (eLpNorm (fun x ↦ X N x - L) (ENNReal.ofReal r)
        (uniformFinsetMeasure (S N))).toReal)
      F (nhds 0) := by
  classical
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ
  have hε_lt : ε < δ := half_lt_self hδ
  have hεr_lt : ε ^ r < δ ^ r := Real.rpow_lt_rpow hε_pos.le hε_lt hrpos
  obtain ⟨Good, hGood_le, hGood_prob⟩ := hgood ε hε_pos
  have hBad_prob : Filter.Tendsto
      (fun N ↦ 1 - (uniformFinsetMeasure (S N) {x | Good N x}).toReal) F (nhds 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hGood_prob
  have hBad_small : ∀ᶠ N in F,
      2 ^ r * (1 - (uniformFinsetMeasure (S N) {x | Good N x}).toReal) < δ ^ r - ε ^ r := by
    have hmul : Filter.Tendsto
        (fun N ↦ 2 ^ r * (1 - (uniformFinsetMeasure (S N) {x | Good N x}).toReal)) F
        (nhds 0) := by
      simpa only [mul_zero] using hBad_prob.const_mul (2 ^ r)
    exact hmul.eventually (gt_mem_nhds (sub_pos.mpr hεr_lt))
  filter_upwards [hS, hX, hGood_le, hBad_small] with N hSN hXN hGN hBN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg,
    eLpNorm_uniformFinsetMeasure_eq (S N) (fun x ↦ X N x - L) hr]
  have hScard_pos : (0 : ℝ) < ((S N).card : ℝ) := Nat.cast_pos.mpr hSN.card_pos
  let Sgood := (S N).filter (fun x ↦ Good N x)
  let Sbad := (S N).filter (fun x ↦ ¬ Good N x)
  have hsum_split : ∑ x ∈ S N, |X N x - L| ^ r =
      (∑ x ∈ Sgood, |X N x - L| ^ r) + ∑ x ∈ Sbad, |X N x - L| ^ r := by
    simpa only [Sgood, Sbad] using (Finset.sum_filter_add_sum_filter_not (S N) (Good N)
      (fun x ↦ |X N x - L| ^ r)).symm
  have hgood_sum : ∑ x ∈ Sgood, |X N x - L| ^ r ≤ ((S N).card : ℝ) * ε ^ r := by
    calc ∑ x ∈ Sgood, |X N x - L| ^ r
        ≤ ∑ _ ∈ Sgood, ε ^ r := Finset.sum_le_sum fun x hx ↦ by
            obtain ⟨hxS, hxG⟩ := Finset.mem_filter.mp hx
            exact Real.rpow_le_rpow (abs_nonneg _) (hGN x hxS hxG) hrpos.le
      _ = (Sgood.card : ℝ) * ε ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((S N).card : ℝ) * ε ^ r := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Real.rpow_nonneg hε_pos.le _)
  have hbad_sum : ∑ x ∈ Sbad, |X N x - L| ^ r ≤ (Sbad.card : ℝ) * (2 : ℝ) ^ r := by
    calc ∑ x ∈ Sbad, |X N x - L| ^ r
        ≤ ∑ _ ∈ Sbad, (2 : ℝ) ^ r := Finset.sum_le_sum fun x hx ↦ by
            obtain ⟨hxS, _⟩ := Finset.mem_filter.mp hx
            have habs : |X N x - L| ≤ 2 :=
              (abs_sub (X N x) L).trans (by linarith [hXN x hxS, hL])
            exact Real.rpow_le_rpow (abs_nonneg _) habs hrpos.le
      _ = (Sbad.card : ℝ) * (2 : ℝ) ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_add : (Sgood.card : ℝ) + (Sbad.card : ℝ) = ((S N).card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S N) (p := Good N)
  have hprob_eq : (uniformFinsetMeasure (S N) {x | Good N x}).toReal =
      (Sgood.card : ℝ) / ((S N).card : ℝ) := by
    rw [uniformFinsetMeasure_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]; rfl
  have hbad_ratio : (Sbad.card : ℝ) / ((S N).card : ℝ) =
      1 - (uniformFinsetMeasure (S N) {x | Good N x}).toReal := by
    rw [hprob_eq]; field_simp [hScard_pos.ne']; linarith
  have havg_lt : ((S N).card : ℝ)⁻¹ * ∑ x ∈ S N, |X N x - L| ^ r < δ ^ r := by
    calc ((S N).card : ℝ)⁻¹ * ∑ x ∈ S N, |X N x - L| ^ r
        = ((S N).card : ℝ)⁻¹ *
            ((∑ x ∈ Sgood, |X N x - L| ^ r) + ∑ x ∈ Sbad, |X N x - L| ^ r) := by
          rw [hsum_split]
      _ ≤ ((S N).card : ℝ)⁻¹ * (((S N).card : ℝ) * ε ^ r + (Sbad.card : ℝ) * (2 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left (add_le_add hgood_sum hbad_sum) (inv_nonneg.mpr hScard_pos.le)
      _ = ε ^ r + (2 : ℝ) ^ r * ((Sbad.card : ℝ) / ((S N).card : ℝ)) := by
          field_simp [hScard_pos.ne']
      _ = ε ^ r + (2 : ℝ) ^ r * (1 - (uniformFinsetMeasure (S N) {x | Good N x}).toReal) := by
          rw [hbad_ratio]
      _ < δ ^ r := by linarith
  have havg_nn : 0 ≤ ((S N).card : ℝ)⁻¹ * ∑ x ∈ S N, |X N x - L| ^ r :=
    mul_nonneg (inv_nonneg.mpr hScard_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  calc (((S N).card : ℝ)⁻¹ * ∑ x ∈ S N, |X N x - L| ^ r) ^ (1 / r)
      < (δ ^ r) ^ (1 / r) := Real.rpow_lt_rpow havg_nn havg_lt (one_div_pos.mpr hrpos)
    _ = δ := by rw [← Real.rpow_mul hδ.le, mul_one_div_cancel hrpos.ne', Real.rpow_one]

/-- `ℝ≥0∞`-valued companion to `tendsto_eLpNorm_uniformFinsetMeasure_of_good`. -/
theorem tendsto_eLpNorm_uniformFinsetMeasure_of_good_eLpNorm {Ω : ℕ → Type*} {F : Filter ℕ}
    (S : (N : ℕ) → Finset (Ω N)) (X : (N : ℕ) → Ω N → ℝ) (L : ℝ) (r : ℝ) (hr : 1 ≤ r)
    (hS : ∀ᶠ N in F, (S N).Nonempty)
    (hX : ∀ᶠ N in F, ∀ x ∈ S N, |X N x| ≤ 1)
    (hL : |L| ≤ 1)
    (hgood : ∀ ε > 0, ∃ Good : (N : ℕ) → Ω N → Prop,
      (∀ᶠ N in F, ∀ x ∈ S N, Good N x → |X N x - L| ≤ ε) ∧
      Filter.Tendsto (fun N ↦ (uniformFinsetMeasure (S N) {x | Good N x}).toReal) F (nhds 1)) :
    Filter.Tendsto
      (fun N ↦ eLpNorm (fun x ↦ X N x - L) (ENNReal.ofReal r) (uniformFinsetMeasure (S N)))
      F (nhds 0) :=
  tendsto_eLpNorm_zero_of_toReal
    (Filter.Eventually.of_forall fun N ↦
      eLpNorm_uniformFinsetMeasure_ne_top (S N) (fun x ↦ X N x - L) hr)
    (tendsto_eLpNorm_uniformFinsetMeasure_of_good S X L r hr hS hX hL hgood)

end LrBridge

/-! ### 2. Theorem `main:magnetization` (Positive External Fields) -/

section PositiveFieldThermodynamicLimit

/-- Positive external-field regime covering Conditions (i) and (ii) of Theorem `main:magnetization`
(`Draft2.tex:168–171`): either every external field is strictly positive, or all fields are
nonnegative with at least one strictly positive field and all total class degrees $k_a \ge 2$. -/
@[expose] def IsPositiveFieldRegime {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (h : Fin n → ℝ) : Prop :=
  (∀ a : Fin n, 0 < h a) ∨
    ((∀ a : Fin n, 0 ≤ h a) ∧ (∃ a₀ : Fin n, 0 < h a₀) ∧ (∀ a : Fin n, 2 ≤ classDeg k a))

/-- Definitional unfolding of `IsPositiveFieldRegime`. -/
theorem isPositiveFieldRegime_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (h : Fin n → ℝ) :
    IsPositiveFieldRegime k h =
      ((∀ a : Fin n, 0 < h a) ∨
        ((∀ a : Fin n, 0 ≤ h a) ∧ (∃ a₀ : Fin n, 0 < h a₀) ∧
          (∀ a : Fin n, 2 ≤ classDeg k a))) := rfl

/-- `Iff` unfolding of `IsPositiveFieldRegime`. -/
@[simp] theorem isPositiveFieldRegime_iff {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (h : Fin n → ℝ) :
    IsPositiveFieldRegime k h ↔
      (∀ a : Fin n, 0 < h a) ∨
        ((∀ a : Fin n, 0 ≤ h a) ∧ (∃ a₀ : Fin n, 0 < h a₀) ∧
          (∀ a : Fin n, 2 ≤ classDeg k a)) := Iff.rfl

/-- Every field in `IsPositiveFieldRegime k h` is componentwise nonnegative. -/
theorem IsPositiveFieldRegime.nonneg {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {h : Fin n → ℝ}
    (hh : IsPositiveFieldRegime k h) (a : Fin n) : 0 ≤ h a := by
  rcases hh with hpos | ⟨hnn, _, _⟩
  · exact (hpos a).le
  · exact hnn a

/-- Iterating `bpStep k β h` from a real initial vector `z₀` matches `bpIterReal` starting from the
boundary shift `z₀ - h`. -/
theorem iterate_bpStep_eq_bpIterReal {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (z₀ : EdgeIdx k → ℝ) (s : ℕ) :
    (bpStep k β h)^[s] z₀ = bpIterReal k β h (fun e ↦ ((z₀ e - h e.1.1 : ℝ) : EReal)) s := by
  induction s with
  | zero => ext e; rw [Function.iterate_zero_apply, bpIterReal_coe_zero]; ring
  | succ m ih => rw [Function.iterate_succ_apply', ih, bpIterReal_coe_succ]

/-- Continuity of the limiting class magnetization `rootMagnetization k β h · a` in the cavity
message vector `z : EdgeIdx k → ℝ`. -/
theorem continuous_rootMagnetization {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (a : Fin n) :
    Continuous (fun z : EdgeIdx k → ℝ ↦ rootMagnetization k β h z a) := by
  have hcav : Continuous (fun z : EdgeIdx k → ℝ ↦ rootCavity k β h z a) := by
    simp_rw [fun z ↦ rootCavity_def k β h z a]
    refine continuous_const.add (continuous_finsetSum _ fun c _ ↦ ?_)
    by_cases hc : k c a ≠ 0
    · simp_rw [dite_eq_left hc]
      exact continuous_const.mul ((continuous_cavityF (β a c)).comp (continuous_apply _))
    · simp_rw [dite_eq_right hc]; exact continuous_const
  simpa only [Function.comp_def, rootMagnetization_def] using
    (Real.continuous_tanh).comp hcav

/-- Continuity of the limiting two-point edge correlation `edgeCorrelationLimit k β · a b` in the
cavity message vector `z : EdgeIdx k → ℝ`. -/
theorem continuous_edgeCorrelationLimit {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) (hab : k a b ≠ 0) (hba : k b a ≠ 0) :
    Continuous (fun z : EdgeIdx k → ℝ ↦ edgeCorrelationLimit k β z a b hab hba) := by
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  simp_rw [fun w ↦ edgeCorrelationLimit_def k β w a b hab hba]
  have hmul : Continuous (fun w : EdgeIdx k → ℝ ↦
      Real.tanh (w ⟨(a, b), hab⟩) * Real.tanh (w ⟨(b, a), hba⟩)) :=
    ((Real.continuous_tanh).comp (continuous_apply _)).mul
      ((Real.continuous_tanh).comp (continuous_apply _))
  have hart : ContinuousAt (fun w : EdgeIdx k → ℝ ↦
      Real.artanh (Real.tanh (w ⟨(a, b), hab⟩) * Real.tanh (w ⟨(b, a), hba⟩))) z :=
    ContinuousAt.comp (g := Real.artanh) (x := z)
      (Real.continuousAt_artanh (tanh_mul_tanh_mem_Ioo (z ⟨(a, b), hab⟩) (z ⟨(b, a), hba⟩)))
      hmul.continuousAt
  exact (Real.continuous_tanh).continuousAt.comp (continuousAt_const.add hart)

/-- Uniqueness, strict positivity, and global convergence from arbitrary nonnegative extended-real
boundary fields and arbitrary nonnegative real initializations under `IsPositiveFieldRegime`
(`Draft2.tex:189–195`). -/
theorem bp_unique_nonneg_of_positiveFieldRegime {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : IsPositiveFieldRegime k h) :
    let zBar := bpLimit k β h (fun _ ↦ ⊤)
    IsBPFixedPoint k β h zBar ∧
    (∀ e : EdgeIdx k, 0 < zBar e) ∧
    (∃! z : EdgeIdx k → ℝ, (∀ e, 0 ≤ z e) ∧ IsBPFixedPoint k β h z) ∧
    (∀ hStar : EdgeIdx k → EReal, (∀ e, 0 ≤ hStar e) →
      Filter.Tendsto (fun s ↦ bpIterReal k β h hStar s) Filter.atTop (nhds zBar)) ∧
    (∀ z₀ : EdgeIdx k → ℝ, (∀ e, 0 ≤ z₀ e) →
      Filter.Tendsto (fun s ↦ (bpStep k β h)^[s] z₀) Filter.atTop (nhds zBar)) := by
  have hcommon :
      (∃! z : EdgeIdx k → ℝ, (∀ e, 0 ≤ z e) ∧ IsBPFixedPoint k β h z) ∧
      (∀ e : EdgeIdx k, 0 < bpLimit k β h 0 e) ∧
      IsBPFixedPoint k β h (bpLimit k β h 0) ∧
      (∀ hStar : EdgeIdx k → EReal, (∀ e, 0 ≤ hStar e) →
        Filter.Tendsto (fun s ↦ bpIterReal k β h hStar s) Filter.atTop
          (nhds (bpLimit k β h 0))) := by
    rcases hh with hpos | ⟨hnn, hex, hdeg⟩
    · obtain ⟨huniq, hfp, hle, hconv⟩ :=
        bp_unique_nonneg_of_pos_fields k hf.k_ne_zero_iff hβ hpos
      exact ⟨huniq, fun e ↦ (hpos e.1.1).trans_le (hle e), hfp, hconv⟩
    · exact bp_unique_nonneg_of_nonneg_one_pos hf hβ hdeg hnn hex
  obtain ⟨huniq, hpos0, hfp0, hconv0⟩ := hcommon
  have htop_eq : bpLimit k β h (fun _ ↦ ⊤) = bpLimit k β h 0 :=
    bpLimit_eq_of_tendsto k β h (hconv0 (fun _ ↦ ⊤) fun _ ↦ le_top)
  dsimp only
  rw [htop_eq]
  refine ⟨hfp0, hpos0, huniq, hconv0, fun z₀ hz₀ ↦ ?_⟩
  let z₁ : EdgeIdx k → ℝ := bpStep k β h z₀
  have hz₁_ge : ∀ e : EdgeIdx k, h e.1.1 ≤ z₁ e := fun e ↦ by
    rw [show z₁ e = bpStep k β h z₀ e from rfl, bpStep_def]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun c _ ↦ ?_)
    by_cases hc : k c e.1.1 ≠ 0
    · rw [dite_eq_left hc]
      exact mul_nonneg (Nat.cast_nonneg _) (cavityF_nonneg (hβ.nonneg _ _) (hz₀ _))
    · rw [dite_eq_right hc]
  have hconv₁ := hconv0 (fun e ↦ ((z₁ e - h e.1.1 : ℝ) : EReal)) fun e ↦ by
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; exact sub_nonneg.mpr (hz₁_ge e)
  have hshift : Filter.Tendsto (fun s ↦ (bpStep k β h)^[s + 1] z₀) Filter.atTop
      (nhds (bpLimit k β h 0)) := by
    refine hconv₁.congr fun s ↦ ?_
    rw [← iterate_bpStep_eq_bpIterReal, Function.iterate_succ_apply]
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift

/-- **Theorem `main:magnetization`, single-site magnetization convergence**
(`Draft2.tex:175`, Eq. `eq: main magnetization`): under `IsPositiveFieldRegime`, every vertex
magnetization $\langle \sigma_i \rangle_{G_N}$ ($i \in C_a$) converges in $L^r(\mathbb{P})$
($r \ge 1$) to `rootMagnetization k β h (bpLimit k β h (fun _ ↦ ⊤)) a`. -/
theorem main_magnetization_convergence_eLpNorm {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : IsPositiveFieldRegime k h) (a : Fin n) (idx : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun N ↦ eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (if hlt : idx < classCard α N a then
            graphMagnetization Sigma.fst G β h ⟨a, ⟨idx, hlt⟩⟩ else 0) -
          rootMagnetization k β h (bpLimit k β h (fun _ ↦ ⊤)) a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0) := by
  let zBar := bpLimit k β h (fun _ ↦ ⊤)
  let L : ℝ := rootMagnetization k β h zBar a
  let S : (N : ℕ) → Finset (SimpleGraph (VertexSet α N)) := fun N ↦ kRegularGraphs k α N
  let X : (N : ℕ) → SimpleGraph (VertexSet α N) → ℝ := fun N G ↦
    if hlt : idx < classCard α N a then graphMagnetization Sigma.fst G β h ⟨a, ⟨idx, hlt⟩⟩ else 0
  have hconv0 := (bp_unique_nonneg_of_positiveFieldRegime hf hβ hh).2.2.2.1 0 (fun _ ↦ le_refl 0)
  have hconvTop := tendsto_bpIterReal_top k h hβ.nonneg
  have hcont := (continuous_rootMagnetization k β h a).tendsto zBar
  have ht_free : Filter.Tendsto
      (fun t : ℕ ↦ rootMagnetization k β h (bpIterReal k β h 0 (t - 1)) a)
      Filter.atTop (nhds L) :=
    (hcont.comp hconv0).comp (Filter.tendsto_sub_atTop_nat 1)
  have ht_top : Filter.Tendsto
      (fun t : ℕ ↦ rootMagnetization k β h (bpIterReal k β h (fun _ ↦ ⊤) (t - 1)) a)
      Filter.atTop (nhds L) :=
    (hcont.comp hconvTop).comp (Filter.tendsto_sub_atTop_nat 1)
  have hX_bd : ∀ᶠ N in admissibleFilter k α, ∀ G ∈ S N, |X N G| ≤ 1 :=
    Filter.Eventually.of_forall fun N G _ ↦ by
      dsimp only [X]; split_ifs
      · exact abs_graphMagnetization_le_one Sigma.fst G β h _
      · norm_num
  have hL_bd : |L| ≤ 1 := by
    dsimp only [L]; rw [rootMagnetization_def]; exact (abs_tanh_lt_one _).le
  refine tendsto_eLpNorm_uniformFinsetMeasure_of_good_eLpNorm S X L r hr
    (eventually_nonempty_kRegularGraphs hf) hX_bd hL_bd fun ε hε ↦ ?_
  have hev_t : ∀ᶠ t : ℕ in Filter.atTop,
      2 ≤ t ∧
      |rootMagnetization k β h (bpIterReal k β h 0 (t - 1)) a - L| ≤ ε ∧
      |rootMagnetization k β h (bpIterReal k β h (fun _ ↦ ⊤) (t - 1)) a - L| ≤ ε :=
    (Filter.eventually_ge_atTop 2).and
      ((ht_free.eventually (Metric.closedBall_mem_nhds L hε)).and
        (ht_top.eventually (Metric.closedBall_mem_nhds L hε)))
  obtain ⟨t, ht2, hfree_le, htop_le⟩ := hev_t.exists
  let Good : (N : ℕ) → SimpleGraph (VertexSet α N) → Prop := fun N G ↦
    ∃ hi : idx < classCard α N a, (ballGraph G ⟨a, ⟨idx, hi⟩⟩ t).IsTree
  refine ⟨Good, Filter.Eventually.of_forall fun N G hGS hGgood ↦ ?_, ?_⟩
  · obtain ⟨hi, hTree⟩ := hGgood
    have hGreg : IsKRegularGraph k α N G := mem_kRegularGraphs.mp hGS
    have hX_eq : X N G = graphMagnetization Sigma.fst G β h ⟨a, ⟨idx, hi⟩⟩ := dite_eq_left hi
    have hbounds := gks_ball_magnetization_bounds Sigma.fst G hβ hh.nonneg ⟨a, ⟨idx, hi⟩⟩ t
    have hfree_eq := ballGraph_free_magnetization_of_isTree hGreg hf.k_ne_zero_iff hβ.symm h
      ⟨a, ⟨idx, hi⟩⟩ (by omega : 1 ≤ t) hTree
    have htop_eq := ballGraph_pinned_magnetization_plus_of_isTree hGreg hf.k_ne_zero_iff hβ.symm h
      ⟨a, ⟨idx, hi⟩⟩ ht2 hTree
    have hlo : L - ε ≤ X N G := by
      have := (abs_le.mp (by simpa [Real.dist_eq] using hfree_le)).1
      linarith [hbounds.1, hfree_eq]
    have hhi : X N G ≤ L + ε := by
      have := (abs_le.mp (by simpa [Real.dist_eq] using htop_le)).2
      linarith [hbounds.2, htop_eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact tendsto_prob_ball_isTree hf a idx t

/-- Real-valued `eLpNorm.toReal` form of `main_magnetization_convergence_eLpNorm`. -/
theorem main_magnetization_convergence {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : IsPositiveFieldRegime k h) (a : Fin n) (idx : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun N ↦ (eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (if hlt : idx < classCard α N a then
            graphMagnetization Sigma.fst G β h ⟨a, ⟨idx, hlt⟩⟩ else 0) -
          rootMagnetization k β h (bpLimit k β h (fun _ ↦ ⊤)) a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N)).toReal)
      (admissibleFilter k α) (nhds 0) :=
  (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (main_magnetization_convergence_eLpNorm hf hβ hh a idx hr)

/-- **Theorem `main:magnetization`, two-point correlation convergence** (`Draft2.tex:180`,
Eq. `eq: main two point correlation`): under `IsPositiveFieldRegime`, for every directed class edge
$e = (a, a') \in \mathcal{E}$ and vertex pair $(i, j) \in C_a \times C_{a'}$ conditioned on
$ij \in E_N$, $\langle \sigma_i \sigma_j \rangle_{G_N}$ converges in $L^r(\mathbb{P}_{ij})$
($r \ge 1$) to `edgeCorrelationLimit k β (bpLimit k β h (fun _ ↦ ⊤)) a a'`. -/
theorem main_twoPointCorr_convergence {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : IsPositiveFieldRegime k h) (e : EdgeIdx k) (idx₁ idx₂ : ℕ)
    (hne : e.1.1 = e.1.2 → idx₁ ≠ idx₂) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun N ↦ if hlt : idx₁ < classCard α N e.1.1 ∧ idx₂ < classCard α N e.1.2 then
        (eLpNorm
          (fun G : SimpleGraph (VertexSet α N) ↦
            graphTwoPointCorr Sigma.fst G β h ⟨e.1.1, ⟨idx₁, hlt.1⟩⟩ ⟨e.1.2, ⟨idx₂, hlt.2⟩⟩ -
            edgeCorrelationLimit k β (bpLimit k β h (fun _ ↦ ⊤)) e.1.1 e.1.2 e.2
              ((hf.k_ne_zero_iff _ _).mp e.2))
          (ENNReal.ofReal r)
          (randomKRegularEdgeMeasure k α N
            ⟨e.1.1, ⟨idx₁, hlt.1⟩⟩ ⟨e.1.2, ⟨idx₂, hlt.2⟩⟩)).toReal
      else 0)
      (admissibleFilter k α) (nhds 0) := by
  let a := e.1.1
  let b := e.1.2
  have hab : k a b ≠ 0 := e.2
  have hba : k b a ≠ 0 := (hf.k_ne_zero_iff a b).mp hab
  let zBar := bpLimit k β h (fun _ ↦ ⊤)
  let L : ℝ := edgeCorrelationLimit k β zBar a b hab hba
  let S : (N : ℕ) → Finset (SimpleGraph (VertexSet α N)) := fun N ↦
    if hlt : idx₁ < classCard α N a ∧ idx₂ < classCard α N b then
      kRegularGraphsWithEdge k α N ⟨a, ⟨idx₁, hlt.1⟩⟩ ⟨b, ⟨idx₂, hlt.2⟩⟩
    else ∅
  let X : (N : ℕ) → SimpleGraph (VertexSet α N) → ℝ := fun N G ↦
    if hlt : idx₁ < classCard α N a ∧ idx₂ < classCard α N b then
      graphTwoPointCorr Sigma.fst G β h ⟨a, ⟨idx₁, hlt.1⟩⟩ ⟨b, ⟨idx₂, hlt.2⟩⟩
    else L
  have hconv0 := (bp_unique_nonneg_of_positiveFieldRegime hf hβ hh).2.2.2.1 0 (fun _ ↦ le_refl 0)
  have hconvTop := tendsto_bpIterReal_top k h hβ.nonneg
  have hcont := (continuous_edgeCorrelationLimit k β a b hab hba).tendsto zBar
  have ht_free : Filter.Tendsto
      (fun t : ℕ ↦ edgeCorrelationLimit k β (bpIterReal k β h 0 t) a b hab hba)
      Filter.atTop (nhds L) := hcont.comp hconv0
  have ht_top : Filter.Tendsto
      (fun t : ℕ ↦ edgeCorrelationLimit k β (bpIterReal k β h (fun _ ↦ ⊤) t) a b hab hba)
      Filter.atTop (nhds L) := hcont.comp hconvTop
  have hL_bd : |L| ≤ 1 := by
    dsimp only [L]; rw [edgeCorrelationLimit_def]; exact (abs_tanh_lt_one _).le
  have hS_ne : ∀ᶠ N in admissibleFilter k α, (S N).Nonempty := by
    filter_upwards [eventually_nonempty_kRegularGraphsWithEdge hf e idx₁ idx₂ hne] with N hN
    rcases hN with ⟨h₁, h₂, hne'⟩
    dsimp only [S]; rw [dite_eq_left ⟨h₁, h₂⟩]; exact hne'
  have hX_bd : ∀ᶠ N in admissibleFilter k α, ∀ G ∈ S N, |X N G| ≤ 1 :=
    Filter.Eventually.of_forall fun N G _ ↦ by
      dsimp only [X]; split_ifs
      · exact abs_graphTwoPointCorr_le_one Sigma.fst G β h _ _
      · exact hL_bd
  have ht_main := tendsto_eLpNorm_uniformFinsetMeasure_of_good S X L r hr hS_ne hX_bd hL_bd
    fun ε hε ↦ by
      have hev_t : ∀ᶠ t : ℕ in Filter.atTop,
          1 ≤ t ∧
          |edgeCorrelationLimit k β (bpIterReal k β h 0 t) a b hab hba - L| ≤ ε ∧
          |edgeCorrelationLimit k β (bpIterReal k β h (fun _ ↦ ⊤) t) a b hab hba - L| ≤ ε :=
        (Filter.eventually_ge_atTop 1).and
          ((ht_free.eventually (Metric.closedBall_mem_nhds L hε)).and
            (ht_top.eventually (Metric.closedBall_mem_nhds L hε)))
      obtain ⟨t, ht1, hfree_le, htop_le⟩ := hev_t.exists
      let Good : (N : ℕ) → SimpleGraph (VertexSet α N) → Prop := fun N G ↦
        ∃ hlt : idx₁ < classCard α N a ∧ idx₂ < classCard α N b,
          (edgeBallGraph G ⟨a, ⟨idx₁, hlt.1⟩⟩ ⟨b, ⟨idx₂, hlt.2⟩⟩ t).IsTree
      refine ⟨Good, Filter.Eventually.of_forall fun N G hGS hGgood ↦ ?_, ?_⟩
      · obtain ⟨hlt, hTree⟩ := hGgood
        have hGS' : G ∈ kRegularGraphsWithEdge k α N
            ⟨a, ⟨idx₁, hlt.1⟩⟩ ⟨b, ⟨idx₂, hlt.2⟩⟩ := by
          simpa only [S, dite_eq_left hlt] using hGS
        obtain ⟨hGreg, hadj⟩ := mem_kRegularGraphsWithEdge.mp hGS'
        have hX_eq : X N G = graphTwoPointCorr Sigma.fst G β h
            ⟨a, ⟨idx₁, hlt.1⟩⟩ ⟨b, ⟨idx₂, hlt.2⟩⟩ := dite_eq_left hlt
        have hbounds := gks_ball_twoPointCorr_bounds Sigma.fst G hβ hh.nonneg hadj t
        have hfree_eq := edgeBallGraph_free_twoPointCorr_of_isTree hGreg hf.k_ne_zero_iff
          hβ.symm h hadj t hTree
        have htop_eq := edgeBallGraph_pinned_twoPointCorr_plus_of_isTree hGreg hf.k_ne_zero_iff
          hβ.symm h hadj ht1 hTree
        have hlo : L - ε ≤ X N G := by
          have := (abs_le.mp (by simpa [Real.dist_eq] using hfree_le)).1
          linarith [hbounds.1, hfree_eq]
        have hhi : X N G ≤ L + ε := by
          have := (abs_le.mp (by simpa [Real.dist_eq] using htop_le)).2
          linarith [hbounds.2, htop_eq]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · refine (tendsto_prob_edgeBall_isTree hf e idx₁ idx₂ hne t).congr' ?_
        filter_upwards [eventually_lt_classCard hf (max idx₁ idx₂)] with N hlt_all
        have h₁ : idx₁ < classCard α N a := lt_of_le_of_lt (le_max_left _ _) (hlt_all a)
        have h₂ : idx₂ < classCard α N b := lt_of_le_of_lt (le_max_right _ _) (hlt_all b)
        have hpair : idx₁ < classCard α N a ∧ idx₂ < classCard α N b := ⟨h₁, h₂⟩
        rw [dite_eq_left hpair, randomKRegularEdgeMeasure_def]
        have hS_eq : S N = kRegularGraphsWithEdge k α N ⟨a, ⟨idx₁, h₁⟩⟩ ⟨b, ⟨idx₂, h₂⟩⟩ :=
          dite_eq_left hpair
        have hset : {G : SimpleGraph (VertexSet α N) |
            (edgeBallGraph G ⟨a, ⟨idx₁, h₁⟩⟩ ⟨b, ⟨idx₂, h₂⟩⟩ t).IsTree} =
            {G | Good N G} := by
          ext G; exact ⟨fun h ↦ ⟨hpair, h⟩, fun ⟨_, h⟩ ↦ h⟩
        rw [hS_eq, hset]
  refine ht_main.congr' ?_
  filter_upwards [eventually_lt_classCard hf (max idx₁ idx₂)] with N hlt_all
  have h₁ : idx₁ < classCard α N a := lt_of_le_of_lt (le_max_left _ _) (hlt_all a)
  have h₂ : idx₂ < classCard α N b := lt_of_le_of_lt (le_max_right _ _) (hlt_all b)
  have hpair : idx₁ < classCard α N a ∧ idx₂ < classCard α N b := ⟨h₁, h₂⟩
  rw [dite_eq_left hpair, randomKRegularEdgeMeasure_def]
  have hS_eq : S N = kRegularGraphsWithEdge k α N ⟨a, ⟨idx₁, h₁⟩⟩ ⟨b, ⟨idx₂, h₂⟩⟩ :=
    dite_eq_left hpair
  have hX_eq : (fun G ↦ X N G - L) =
      fun G ↦ graphTwoPointCorr Sigma.fst G β h ⟨a, ⟨idx₁, h₁⟩⟩ ⟨b, ⟨idx₂, h₂⟩⟩ - L := by
    ext G; dsimp only [X]; rw [dite_eq_left hpair]
  rw [hS_eq, hX_eq]

/-- `ℝ≥0∞`-valued form of `main_twoPointCorr_convergence`. -/
theorem main_twoPointCorr_convergence_eLpNorm {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : IsPositiveFieldRegime k h) (e : EdgeIdx k) (idx₁ idx₂ : ℕ)
    (hne : e.1.1 = e.1.2 → idx₁ ≠ idx₂) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun N ↦ if hlt : idx₁ < classCard α N e.1.1 ∧ idx₂ < classCard α N e.1.2 then
        eLpNorm
          (fun G : SimpleGraph (VertexSet α N) ↦
            graphTwoPointCorr Sigma.fst G β h ⟨e.1.1, ⟨idx₁, hlt.1⟩⟩ ⟨e.1.2, ⟨idx₂, hlt.2⟩⟩ -
            edgeCorrelationLimit k β (bpLimit k β h (fun _ ↦ ⊤)) e.1.1 e.1.2 e.2
              ((hf.k_ne_zero_iff _ _).mp e.2))
          (ENNReal.ofReal r)
          (randomKRegularEdgeMeasure k α N ⟨e.1.1, ⟨idx₁, hlt.1⟩⟩ ⟨e.1.2, ⟨idx₂, hlt.2⟩⟩)
      else 0)
      (admissibleFilter k α) (nhds 0) := by
  refine tendsto_eLpNorm_zero_of_toReal (Filter.Eventually.of_forall fun N ↦ ?_) ?_
  · split_ifs
    · rw [randomKRegularEdgeMeasure_def]
      exact eLpNorm_uniformFinsetMeasure_ne_top _ _ hr
    · exact ENNReal.zero_ne_top
  · refine (main_twoPointCorr_convergence hf hβ hh e idx₁ idx₂ hne hr).congr fun N ↦ ?_
    split_ifs <;> simp

end PositiveFieldThermodynamicLimit

/-! ### 3. Remark `remark:convergence_average` (Repaired) and Class/Edge Averages -/

section MacroscopicAverages

/-- Class-average $L^r$ magnetization convergence from single-site convergence at index `0`. -/
theorem classAvgMagnetization_tendsto_of_single {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ} {L : Fin n → ℝ} {r : ℝ}
    (hf : IsFeasibleMultiregular k α) (hr : 1 ≤ r) (a : Fin n)
    (hsingle : Filter.Tendsto
      (fun N ↦ eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (if hlt : 0 < classCard α N a then
            graphMagnetization Sigma.fst G β h ⟨a, ⟨0, hlt⟩⟩ else 0) - L a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0)) :
    Filter.Tendsto
      (fun N ↦ eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ i : Fin (classCard α N a),
            graphMagnetization Sigma.fst G β h ⟨a, i⟩) -
          (α a : ℝ) * L a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0) := by
  have hr_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have hbd : ∀ᶠ N in admissibleFilter k α,
      eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ i : Fin (classCard α N a),
            graphMagnetization Sigma.fst G β h ⟨a, i⟩) -
          (α a : ℝ) * L a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N) ≤
      ENNReal.ofReal (α a : ℝ) *
        eLpNorm
          (fun G : SimpleGraph (VertexSet α N) ↦
            (if hlt : 0 < classCard α N a then
              graphMagnetization Sigma.fst G β h ⟨a, ⟨0, hlt⟩⟩ else 0) - L a)
          (ENNReal.ofReal r) (randomKRegularMeasure k α N) := by
    filter_upwards [eventually_admissibleFilter k α] with N hN
    let _ : MeasurableSpace (SimpleGraph (VertexSet α N)) := ⊤
    have hNa_pos : 0 < classCard α N a := hN.classCard_pos hf.alpha_pos a
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.1
    have hcard_cast : (classCard α N a : ℝ) = (α a : ℝ) * (N : ℝ) :=
      hN.classCard_cast_real (hf.alpha_pos a).le
    have hα_eq : (α a : ℝ) * L a =
        ∑ _ : Fin (classCard α N a), ((N : ℝ)⁻¹ * L a) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        hcard_cast]
      field_simp [hNpos.ne']
    have hrew :
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ i : Fin (classCard α N a),
            graphMagnetization Sigma.fst G β h ⟨a, i⟩) -
          (α a : ℝ) * L a) =
        ∑ i : Fin (classCard α N a),
          fun G : SimpleGraph (VertexSet α N) ↦
            (N : ℝ)⁻¹ • (graphMagnetization Sigma.fst G β h ⟨a, i⟩ - L a) := by
      ext G
      rw [Finset.mul_sum, hα_eq, ← Finset.sum_sub_distrib, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_eq_mul]; ring
    rw [hrew]
    refine (eLpNorm_sum_le hr_enn).trans ?_
    have hterm : ∀ i : Fin (classCard α N a),
        eLpNorm (fun G ↦ (N : ℝ)⁻¹ • (graphMagnetization Sigma.fst G β h ⟨a, i⟩ - L a))
          (ENNReal.ofReal r) (randomKRegularMeasure k α N) =
        ENNReal.ofReal (N : ℝ)⁻¹ *
          eLpNorm
            (fun G : SimpleGraph (VertexSet α N) ↦
              (if hlt : 0 < classCard α N a then
                graphMagnetization Sigma.fst G β h ⟨a, ⟨0, hlt⟩⟩ else 0) - L a)
            (ENNReal.ofReal r) (randomKRegularMeasure k α N) := fun i ↦ by
      change eLpNorm ((N : ℝ)⁻¹ • fun G : SimpleGraph (VertexSet α N) ↦
          graphMagnetization Sigma.fst G β h ⟨a, i⟩ - L a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N) = _
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hNpos.le)]
      congr 1
      have heq := eLpNorm_graphMagnetization_eq (k := k) (α := α) (N := N) β h
        (fun x ↦ x - L a) (ENNReal.ofReal r) (u₁ := ⟨a, i⟩) (u₂ := ⟨a, ⟨0, hNa_pos⟩⟩) rfl
      refine heq.trans ?_
      congr 1; ext G; rw [dite_eq_left hNa_pos]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc]
    have hcoeff : ((classCard α N a : ℕ) : ℝ≥0∞) * ENNReal.ofReal (N : ℝ)⁻¹ =
        ENNReal.ofReal (α a : ℝ) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hcard_cast,
        mul_assoc, mul_inv_cancel₀ hNpos.ne', mul_one]
    rw [hcoeff]
  have hmul_tend : Filter.Tendsto
      (fun N ↦ ENNReal.ofReal (α a : ℝ) *
        eLpNorm
          (fun G : SimpleGraph (VertexSet α N) ↦
            (if hlt : 0 < classCard α N a then
              graphMagnetization Sigma.fst G β h ⟨a, ⟨0, hlt⟩⟩ else 0) - L a)
          (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hsingle (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul_tend
    (Filter.Eventually.of_forall fun _ ↦ zero_le) hbd

/-- Total macroscopic $L^r$ magnetization convergence from class-average convergence. -/
theorem avgMagnetization_tendsto_of_classAvg {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ} {L : Fin n → ℝ} {r : ℝ}
    (hr : 1 ≤ r)
    (hcls : ∀ a : Fin n, Filter.Tendsto
      (fun N ↦ eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ i : Fin (classCard α N a),
            graphMagnetization Sigma.fst G β h ⟨a, i⟩) -
          (α a : ℝ) * L a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0)) :
    Filter.Tendsto
      (fun N ↦ eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ v : VertexSet α N, graphMagnetization Sigma.fst G β h v) -
          ∑ a : Fin n, (α a : ℝ) * L a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0) := by
  have hr_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have hle : ∀ N : ℕ,
      eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ v : VertexSet α N, graphMagnetization Sigma.fst G β h v) -
          ∑ a : Fin n, (α a : ℝ) * L a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N) ≤
      ∑ a : Fin n, eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ i : Fin (classCard α N a),
            graphMagnetization Sigma.fst G β h ⟨a, i⟩) -
          (α a : ℝ) * L a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N) := fun N ↦ by
    have hrew :
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ v : VertexSet α N, graphMagnetization Sigma.fst G β h v) -
          ∑ a : Fin n, (α a : ℝ) * L a) =
        ∑ a : Fin n, fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ i : Fin (classCard α N a),
            graphMagnetization Sigma.fst G β h ⟨a, i⟩) -
          (α a : ℝ) * L a := by
      ext G
      rw [Fintype.sum_sigma, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_apply]
    rw [hrew]
    exact eLpNorm_sum_le hr_enn
  have hsum_tend : Filter.Tendsto
      (fun N ↦ ∑ a : Fin n, eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ i : Fin (classCard α N a),
            graphMagnetization Sigma.fst G β h ⟨a, i⟩) -
          (α a : ℝ) * L a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0) := by
    have h0 : (0 : ℝ≥0∞) = ∑ _ : Fin n, (0 : ℝ≥0∞) := by simp
    rw [h0]
    exact tendsto_finsetSum Finset.univ fun a _ ↦ hcls a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
    (fun _ ↦ zero_le) hle

/-- Class-average magnetization convergence in $L^r(\mathbb{P})$ under `IsPositiveFieldRegime`.
-/
theorem main_classAvgMagnetization_convergence {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : IsPositiveFieldRegime k h) (a : Fin n) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun N ↦ eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ i : Fin (classCard α N a),
            graphMagnetization Sigma.fst G β h ⟨a, i⟩) -
          (α a : ℝ) * rootMagnetization k β h (bpLimit k β h (fun _ ↦ ⊤)) a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0) :=
  classAvgMagnetization_tendsto_of_single hf hr a
    (main_magnetization_convergence_eLpNorm hf hβ hh a 0 hr)

/-- Real-valued `eLpNorm.toReal` form of `main_classAvgMagnetization_convergence`. -/
theorem main_classAvgMagnetization_convergence_toReal {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : IsPositiveFieldRegime k h) (a : Fin n) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun N ↦ (eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ i : Fin (classCard α N a),
            graphMagnetization Sigma.fst G β h ⟨a, i⟩) -
          (α a : ℝ) * rootMagnetization k β h (bpLimit k β h (fun _ ↦ ⊤)) a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N)).toReal)
      (admissibleFilter k α) (nhds 0) :=
  (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (main_classAvgMagnetization_convergence hf hβ hh a hr)

/-- **Remark `remark:convergence_average`, macroscopic average magnetization**
(`Draft2.tex:201`, Eq. `eq: main magnetization _ average`): under `IsPositiveFieldRegime`,
$N^{-1} \sum_{i \in V_N} \langle \sigma_i \rangle_{G_N}$ converges in $L^r(\mathbb{P})$ ($r \ge 1$)
to $\sum_a \alpha_a \bar{m}_a$. -/
theorem main_avgMagnetization_convergence {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : IsPositiveFieldRegime k h) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun N ↦ eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ v : VertexSet α N, graphMagnetization Sigma.fst G β h v) -
          ∑ a : Fin n, (α a : ℝ) * rootMagnetization k β h (bpLimit k β h (fun _ ↦ ⊤)) a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0) :=
  avgMagnetization_tendsto_of_classAvg hr
    fun a ↦ main_classAvgMagnetization_convergence hf hβ hh a hr

/-- Real-valued `eLpNorm.toReal` form of `main_avgMagnetization_convergence`. -/
theorem main_avgMagnetization_convergence_toReal {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : IsPositiveFieldRegime k h) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun N ↦ (eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ v : VertexSet α N, graphMagnetization Sigma.fst G β h v) -
          ∑ a : Fin n, (α a : ℝ) * rootMagnetization k β h (bpLimit k β h (fun _ ↦ ⊤)) a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N)).toReal)
      (admissibleFilter k α) (nhds 0) :=
  (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (main_avgMagnetization_convergence hf hβ hh hr)

/-- **Class-edge average two-point correlation convergence** (`Draft2.tex:1254`, Eq.
`eq_edge_covergence`): for every directed class edge $e = (a, b) \in \mathcal{E}$ and $r \ge 1$,
$N^{-1} \sum_{ij \in E_N(a, b)} \langle \sigma_i \sigma_j \rangle_{G_N}$ converges in
$L^r(\mathbb{P})$ to
$\frac{\alpha_a k_{ab}}{2^{\delta_{ab}}} \bar{\gamma}_{ab}$. -/
theorem main_classEdgeTwoPointCorr_convergence {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : IsPositiveFieldRegime k h) (e : EdgeIdx k) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun N ↦ eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ edge ∈ classEdges G e.1.1 e.1.2,
            edgeTwoPointCorr Sigma.fst G β h edge) -
          ((α e.1.1 : ℝ) * (k e.1.1 e.1.2 : ℝ) /
              (if e.1.1 = e.1.2 then (2 : ℝ) else 1)) *
            edgeCorrelationLimit k β (bpLimit k β h (fun _ ↦ ⊤)) e.1.1 e.1.2 e.2
              ((hf.k_ne_zero_iff e.1.1 e.1.2).mp e.2))
        (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0) := by
  let a := e.1.1
  let b := e.1.2
  have hab : k a b ≠ 0 := e.2
  have hba : k b a ≠ 0 := (hf.k_ne_zero_iff a b).mp hab
  let zBar := bpLimit k β h (fun _ ↦ ⊤)
  let γBar : ℝ := edgeCorrelationLimit k β zBar a b hab hba
  let coeff : ℝ := (α a : ℝ) * (k a b : ℝ) / (if a = b then (2 : ℝ) else 1)
  have hcoeff_pos : 0 < coeff := div_pos
    (mul_pos (by exact_mod_cast hf.alpha_pos a) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hab)))
    (by split_ifs <;> norm_num)
  let idx₁ : ℕ := 0
  let idx₂ : ℕ := if a = b then 1 else 0
  have hne : a = b → idx₁ ≠ idx₂ := fun h_eq ↦ by simp [idx₁, idx₂, h_eq]
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hsingle := main_twoPointCorr_convergence hf hβ hh e idx₁ idx₂ hne hr
  have hle_toReal : ∀ᶠ N in admissibleFilter k α,
      (eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ edge ∈ classEdges G a b,
            edgeTwoPointCorr Sigma.fst G β h edge) - coeff * γBar)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N)).toReal ≤
      coeff * (if hlt : idx₁ < classCard α N a ∧ idx₂ < classCard α N b then
        (eLpNorm
          (fun G : SimpleGraph (VertexSet α N) ↦
            graphTwoPointCorr Sigma.fst G β h ⟨a, ⟨idx₁, hlt.1⟩⟩ ⟨b, ⟨idx₂, hlt.2⟩⟩ - γBar)
          (ENNReal.ofReal r)
          (randomKRegularEdgeMeasure k α N ⟨a, ⟨idx₁, hlt.1⟩⟩ ⟨b, ⟨idx₂, hlt.2⟩⟩)).toReal
      else 0) := by
    filter_upwards [eventually_admissibleFilter k α, eventually_nonempty_kRegularGraphs hf,
      eventually_lt_classCard hf (max idx₁ idx₂)] with N hN hΩne hlt_all
    have h₁ : idx₁ < classCard α N a := lt_of_le_of_lt (le_max_left _ _) (hlt_all a)
    have h₂ : idx₂ < classCard α N b := lt_of_le_of_lt (le_max_right _ _) (hlt_all b)
    have hpair : idx₁ < classCard α N a ∧ idx₂ < classCard α N b := ⟨h₁, h₂⟩
    rw [dite_eq_left hpair]
    let u : Fin (classCard α N a) := ⟨idx₁, h₁⟩
    let v : Fin (classCard α N b) := ⟨idx₂, h₂⟩
    have huv : (⟨a, u⟩ : VertexSet α N) ≠ ⟨b, v⟩ := edgeIdx_vertex_ne hne h₁ h₂
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.1
    let Cab : ℝ := (classCard α N a : ℝ) * (k a b : ℝ) / (if a = b then (2 : ℝ) else 1)
    have hCab_eq : Cab = coeff * (N : ℝ) := by
      dsimp only [Cab, coeff]
      rw [hN.classCard_cast_real (hf.alpha_pos a).le]; ring
    have hCab_pos : 0 < Cab := hCab_eq ▸ mul_pos hcoeff_pos hNpos
    have hpt_rpow : ∀ G ∈ kRegularGraphs k α N,
        |(N : ℝ)⁻¹ * (∑ edge ∈ classEdges G a b,
            edgeTwoPointCorr Sigma.fst G β h edge) - coeff * γBar| ^ r ≤
        (coeff ^ r / Cab) * ∑ edge ∈ classEdges G a b,
          |edgeTwoPointCorr Sigma.fst G β h edge - γBar| ^ r := fun G hG ↦ by
      have hGreg : IsKRegularGraph k α N G := mem_kRegularGraphs.mp hG
      have hcard_eq : ((classEdges G a b).card : ℝ) = Cab :=
        card_classEdges_cast_real hGreg a b
      have hsum_diff :
          (N : ℝ)⁻¹ * (∑ edge ∈ classEdges G a b,
            edgeTwoPointCorr Sigma.fst G β h edge) - coeff * γBar =
          (N : ℝ)⁻¹ * ∑ edge ∈ classEdges G a b,
            (edgeTwoPointCorr Sigma.fst G β h edge - γBar) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_eq, hCab_eq]
        field_simp [hNpos.ne']
      have hmean_abs :
          |(N : ℝ)⁻¹ * ∑ edge ∈ classEdges G a b,
              (edgeTwoPointCorr Sigma.fst G β h edge - γBar)| ≤
          coeff * ∑ edge ∈ classEdges G a b,
            Cab⁻¹ * |edgeTwoPointCorr Sigma.fst G β h edge - γBar| := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
        calc (N : ℝ)⁻¹ * |∑ edge ∈ classEdges G a b,
                (edgeTwoPointCorr Sigma.fst G β h edge - γBar)|
            ≤ (N : ℝ)⁻¹ * ∑ edge ∈ classEdges G a b,
                |edgeTwoPointCorr Sigma.fst G β h edge - γBar| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                (inv_nonneg.mpr hNpos.le)
          _ = coeff * ∑ edge ∈ classEdges G a b,
                Cab⁻¹ * |edgeTwoPointCorr Sigma.fst G β h edge - γBar| := by
              rw [← Finset.mul_sum (a := Cab⁻¹), hCab_eq]
              field_simp [hNpos.ne', hcoeff_pos.ne']
      have hw_nn : ∀ edge ∈ classEdges G a b, 0 ≤ (fun _ : Sym2 (VertexSet α N) ↦ Cab⁻¹) edge :=
        fun _ _ ↦ inv_nonneg.mpr hCab_pos.le
      have hw_sum : ∑ edge ∈ classEdges G a b, (fun _ : Sym2 (VertexSet α N) ↦ Cab⁻¹) edge = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_eq, mul_inv_cancel₀ hCab_pos.ne']
      have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow (classEdges G a b)
        (fun _ ↦ Cab⁻¹) (fun edge ↦ |edgeTwoPointCorr Sigma.fst G β h edge - γBar|)
        hw_nn hw_sum (fun _ _ ↦ abs_nonneg _) hr
      calc |(N : ℝ)⁻¹ * (∑ edge ∈ classEdges G a b,
              edgeTwoPointCorr Sigma.fst G β h edge) - coeff * γBar| ^ r
          = |(N : ℝ)⁻¹ * ∑ edge ∈ classEdges G a b,
              (edgeTwoPointCorr Sigma.fst G β h edge - γBar)| ^ r := by rw [hsum_diff]
        _ ≤ (coeff * ∑ edge ∈ classEdges G a b,
              Cab⁻¹ * |edgeTwoPointCorr Sigma.fst G β h edge - γBar|) ^ r :=
            Real.rpow_le_rpow (abs_nonneg _) hmean_abs hrpos.le
        _ = coeff ^ r * (∑ edge ∈ classEdges G a b,
              Cab⁻¹ * |edgeTwoPointCorr Sigma.fst G β h edge - γBar|) ^ r :=
            Real.mul_rpow hcoeff_pos.le (Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (inv_nonneg.mpr hCab_pos.le) (abs_nonneg _))
        _ ≤ coeff ^ r * ∑ edge ∈ classEdges G a b,
              Cab⁻¹ * |edgeTwoPointCorr Sigma.fst G β h edge - γBar| ^ r :=
            mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hcoeff_pos.le _)
        _ = (coeff ^ r / Cab) * ∑ edge ∈ classEdges G a b,
              |edgeTwoPointCorr Sigma.fst G β h edge - γBar| ^ r := by
            rw [← Finset.mul_sum]; ring
    have hΩene := nonempty_kRegularGraphsWithEdge_of_nonempty hΩne huv hab
    have hid := sum_graphTwoPointCorr_edge_identity (k := k) (α := α) (N := N) β h
      (fun x ↦ |x - γBar| ^ r) a b u v huv
    rw [randomKRegularMeasure_def, randomKRegularEdgeMeasure_def,
      integral_uniformFinsetMeasure, integral_uniformFinsetMeasure] at hid
    have havg_le :
        ((kRegularGraphs k α N).card : ℝ)⁻¹ * ∑ G ∈ kRegularGraphs k α N,
          |(N : ℝ)⁻¹ * (∑ edge ∈ classEdges G a b,
            edgeTwoPointCorr Sigma.fst G β h edge) - coeff * γBar| ^ r ≤
        coeff ^ r * (((kRegularGraphsWithEdge k α N ⟨a, u⟩ ⟨b, v⟩).card : ℝ)⁻¹ *
          ∑ G ∈ kRegularGraphsWithEdge k α N ⟨a, u⟩ ⟨b, v⟩,
            |graphTwoPointCorr Sigma.fst G β h ⟨a, u⟩ ⟨b, v⟩ - γBar| ^ r) := by
      calc ((kRegularGraphs k α N).card : ℝ)⁻¹ * ∑ G ∈ kRegularGraphs k α N,
            |(N : ℝ)⁻¹ * (∑ edge ∈ classEdges G a b,
              edgeTwoPointCorr Sigma.fst G β h edge) - coeff * γBar| ^ r
          ≤ ((kRegularGraphs k α N).card : ℝ)⁻¹ * ∑ G ∈ kRegularGraphs k α N,
              (coeff ^ r / Cab) * ∑ edge ∈ classEdges G a b,
                |edgeTwoPointCorr Sigma.fst G β h edge - γBar| ^ r :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_rpow)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = (coeff ^ r / Cab) * (((kRegularGraphs k α N).card : ℝ)⁻¹ *
              ∑ G ∈ kRegularGraphs k α N, ∑ edge ∈ classEdges G a b,
                |edgeTwoPointCorr Sigma.fst G β h edge - γBar| ^ r) := by
            rw [← Finset.mul_sum]; ring
        _ = (coeff ^ r / Cab) * (Cab * (((kRegularGraphsWithEdge k α N ⟨a, u⟩ ⟨b, v⟩).card : ℝ)⁻¹ *
              ∑ G ∈ kRegularGraphsWithEdge k α N ⟨a, u⟩ ⟨b, v⟩,
                |graphTwoPointCorr Sigma.fst G β h ⟨a, u⟩ ⟨b, v⟩ - γBar| ^ r)) := by
            rw [hid]
        _ = coeff ^ r * (((kRegularGraphsWithEdge k α N ⟨a, u⟩ ⟨b, v⟩).card : ℝ)⁻¹ *
              ∑ G ∈ kRegularGraphsWithEdge k α N ⟨a, u⟩ ⟨b, v⟩,
                |graphTwoPointCorr Sigma.fst G β h ⟨a, u⟩ ⟨b, v⟩ - γBar| ^ r) := by
            field_simp [hCab_pos.ne']
    have hrhs_nn : 0 ≤ ((kRegularGraphsWithEdge k α N ⟨a, u⟩ ⟨b, v⟩).card : ℝ)⁻¹ *
        ∑ G ∈ kRegularGraphsWithEdge k α N ⟨a, u⟩ ⟨b, v⟩,
          |graphTwoPointCorr Sigma.fst G β h ⟨a, u⟩ ⟨b, v⟩ - γBar| ^ r :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hlhs_nn : 0 ≤ ((kRegularGraphs k α N).card : ℝ)⁻¹ * ∑ G ∈ kRegularGraphs k α N,
        |(N : ℝ)⁻¹ * (∑ edge ∈ classEdges G a b,
          edgeTwoPointCorr Sigma.fst G β h edge) - coeff * γBar| ^ r :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    rw [randomKRegularMeasure_def, randomKRegularEdgeMeasure_def,
      eLpNorm_uniformFinsetMeasure_eq _ _ hr, eLpNorm_uniformFinsetMeasure_eq _ _ hr]
    calc _ ≤ (coeff ^ r * (((kRegularGraphsWithEdge k α N ⟨a, u⟩ ⟨b, v⟩).card : ℝ)⁻¹ *
            ∑ G ∈ kRegularGraphsWithEdge k α N ⟨a, u⟩ ⟨b, v⟩,
              |graphTwoPointCorr Sigma.fst G β h ⟨a, u⟩ ⟨b, v⟩ - γBar| ^ r)) ^ (1 / r) :=
          Real.rpow_le_rpow hlhs_nn havg_le (one_div_nonneg.mpr hrpos.le)
      _ = coeff * _ := by
          rw [Real.mul_rpow (Real.rpow_nonneg hcoeff_pos.le _) hrhs_nn,
            ← Real.rpow_mul hcoeff_pos.le, mul_one_div_cancel hrpos.ne', Real.rpow_one]
  have hmul_tend : Filter.Tendsto
      (fun N ↦ coeff * (if hlt : idx₁ < classCard α N a ∧ idx₂ < classCard α N b then
        (eLpNorm
          (fun G : SimpleGraph (VertexSet α N) ↦
            graphTwoPointCorr Sigma.fst G β h ⟨a, ⟨idx₁, hlt.1⟩⟩ ⟨b, ⟨idx₂, hlt.2⟩⟩ - γBar)
          (ENNReal.ofReal r)
          (randomKRegularEdgeMeasure k α N ⟨a, ⟨idx₁, hlt.1⟩⟩ ⟨b, ⟨idx₂, hlt.2⟩⟩)).toReal
      else 0))
      (admissibleFilter k α) (nhds 0) := by
    simpa only [mul_zero] using hsingle.const_mul coeff
  have htoReal : Filter.Tendsto
      (fun N ↦ (eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ edge ∈ classEdges G a b,
            edgeTwoPointCorr Sigma.fst G β h edge) - coeff * γBar)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N)).toReal)
      (admissibleFilter k α) (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul_tend
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hle_toReal
  exact tendsto_eLpNorm_zero_of_toReal
    (Filter.Eventually.of_forall fun N ↦ by
      rw [randomKRegularMeasure_def]; exact eLpNorm_uniformFinsetMeasure_ne_top _ _ hr)
    htoReal

/-- Real-valued `eLpNorm.toReal` form of `main_classEdgeTwoPointCorr_convergence`. -/
theorem main_classEdgeTwoPointCorr_convergence_toReal {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : IsPositiveFieldRegime k h) (e : EdgeIdx k) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun N ↦ (eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ edge ∈ classEdges G e.1.1 e.1.2,
            edgeTwoPointCorr Sigma.fst G β h edge) -
          ((α e.1.1 : ℝ) * (k e.1.1 e.1.2 : ℝ) /
              (if e.1.1 = e.1.2 then (2 : ℝ) else 1)) *
            edgeCorrelationLimit k β (bpLimit k β h (fun _ ↦ ⊤)) e.1.1 e.1.2 e.2
              ((hf.k_ne_zero_iff e.1.1 e.1.2).mp e.2))
        (ENNReal.ofReal r) (randomKRegularMeasure k α N)).toReal)
      (admissibleFilter k α) (nhds 0) :=
  (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (main_classEdgeTwoPointCorr_convergence hf hβ hh e hr)

private lemma sum_edgeFinset_eq_sum_classEdges {n N : ℕ} {α : Fin n → ℚ}
    (G : SimpleGraph (VertexSet α N)) [Fintype G.edgeSet] (f : Sym2 (VertexSet α N) → ℝ) :
    ∑ e ∈ G.edgeFinset, f e =
      ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
        ∑ e ∈ classEdges G a b, f e := by
  classical
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  have hPsum : ∀ g : Fin n → Fin n → ℝ,
      ∑ p ∈ P, g p.1 p.2 =
        ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b), g a b := fun g ↦ by
    rw [show P = Finset.univ.biUnion fun a : Fin n ↦
        (Finset.univ.filter fun b : Fin n ↦ a ≤ b).image (a, ·) by
      ext ⟨a, b⟩; simp [P], Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2]
    · intro a₁ _ a₂ _ hne; refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  rw [← hPsum fun a b ↦ ∑ e ∈ classEdges G a b, f e]
  have hpart : G.edgeFinset = P.biUnion fun p ↦ classEdges G p.1 p.2 := by
    ext e; simp only [Finset.mem_biUnion, mem_classEdges, SimpleGraph.mem_edgeFinset, P,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        rcases le_total u.1 v.1 with h | h
        · exact ⟨(u.1, v.1), h, he, rfl⟩
        · exact ⟨(v.1, u.1), h, he, by simp [Sym2.eq_swap]⟩
    · rintro ⟨_, _, he, _⟩; exact he
  rw [hpart, Finset.sum_biUnion]
  rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hne
  refine Finset.disjoint_left.mpr fun e he1 he2 ↦ hne ?_
  have hcls : s(a₁, b₁) = s(a₂, b₂) :=
    (mem_classEdges.mp he1).2.symm.trans (mem_classEdges.mp he2).2
  have hle1 : a₁ ≤ b₁ := (Finset.mem_filter.mp h1).2
  have hle2 : a₂ ≤ b₂ := (Finset.mem_filter.mp h2).2
  rcases Sym2.eq_iff.mp hcls with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Prod.ext (le_antisymm hle1 hle2) (le_antisymm hle2 hle1)

/-- **Remark `remark:convergence_average`, macroscopic average two-point correlation (repaired)**
(`Draft2.tex:205`, repaired Eq. `eq: main two point correlation _ average`): under
`IsPositiveFieldRegime`, $N^{-1} \sum_{ij \in E_N} \langle \sigma_i \sigma_j \rangle_{G_N}$
converges in $L^r(\mathbb{P})$ ($r \ge 1$) to the unordered-pair sum over $a \le b$ of
$\frac{\alpha_a k_{ab}}{2^{\delta_{ab}}} \bar{\gamma}_{ab}$. -/
theorem main_avgTwoPointCorr_convergence {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : IsPositiveFieldRegime k h) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun N ↦ eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ edge ∈ (by classical exact G.edgeFinset),
            edgeTwoPointCorr Sigma.fst G β h edge) -
          ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
            if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
              ((α a : ℝ) * (k a b : ℝ) / (if a = b then (2 : ℝ) else 1)) *
                edgeCorrelationLimit k β (bpLimit k β h (fun _ ↦ ⊤)) a b hab.1 hab.2
            else 0)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0) := by
  classical
  have hr_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have hle : ∀ N : ℕ,
      eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ edge ∈ (by classical exact G.edgeFinset),
            edgeTwoPointCorr Sigma.fst G β h edge) -
          ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
            if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
              ((α a : ℝ) * (k a b : ℝ) / (if a = b then (2 : ℝ) else 1)) *
                edgeCorrelationLimit k β (bpLimit k β h (fun _ ↦ ⊤)) a b hab.1 hab.2
            else 0)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N) ≤
      ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
        eLpNorm (fun G : SimpleGraph (VertexSet α N) ↦
          if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
            (N : ℝ)⁻¹ * (∑ edge ∈ classEdges G a b,
              edgeTwoPointCorr Sigma.fst G β h edge) -
            ((α a : ℝ) * (k a b : ℝ) / (if a = b then (2 : ℝ) else 1)) *
              edgeCorrelationLimit k β (bpLimit k β h (fun _ ↦ ⊤)) a b hab.1 hab.2
          else 0)
          (ENNReal.ofReal r) (randomKRegularMeasure k α N) := fun N ↦ by
    let _ : MeasurableSpace (SimpleGraph (VertexSet α N)) := ⊤
    have hcongr : eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ edge ∈ (by classical exact G.edgeFinset),
            edgeTwoPointCorr Sigma.fst G β h edge) -
          ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
            if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
              ((α a : ℝ) * (k a b : ℝ) / (if a = b then (2 : ℝ) else 1)) *
                edgeCorrelationLimit k β (bpLimit k β h (fun _ ↦ ⊤)) a b hab.1 hab.2
            else 0)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N) =
      eLpNorm
        (∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
          fun G : SimpleGraph (VertexSet α N) ↦
            if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
              (N : ℝ)⁻¹ * (∑ edge ∈ classEdges G a b,
                edgeTwoPointCorr Sigma.fst G β h edge) -
              ((α a : ℝ) * (k a b : ℝ) / (if a = b then (2 : ℝ) else 1)) *
                edgeCorrelationLimit k β (bpLimit k β h (fun _ ↦ ⊤)) a b hab.1 hab.2
            else 0)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N) := by
      rw [randomKRegularMeasure_def]
      refine eLpNorm_uniformFinsetMeasure_congr hr fun G hG ↦ ?_
      have hGreg : IsKRegularGraph k α N G := mem_kRegularGraphs.mp hG
      have hsumG : ∑ edge ∈ (by classical exact G.edgeFinset),
          edgeTwoPointCorr Sigma.fst G β h edge =
          ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
            ∑ edge ∈ classEdges G a b, edgeTwoPointCorr Sigma.fst G β h edge :=
        sum_edgeFinset_eq_sum_classEdges G _
      rw [hsumG, Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hab : k a b ≠ 0 ∧ k b a ≠ 0
      · simp only [dite_eq_left hab]
      · simp only [dite_eq_right hab]
        have hk0 : k a b = 0 := by
          by_contra hnz; exact hab ⟨hnz, (hf.k_ne_zero_iff a b).mp hnz⟩
        have hce0 : classEdges G a b = ∅ := by
          rw [← Finset.card_eq_zero, card_classEdges hGreg a b, hk0, mul_zero, Nat.zero_div]
        simp [hce0]
    rw [hcongr]
    refine (eLpNorm_sum_le hr_enn).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    exact eLpNorm_sum_le hr_enn
  have hsum_tend : Filter.Tendsto
      (fun N ↦ ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
        eLpNorm (fun G : SimpleGraph (VertexSet α N) ↦
          if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
            (N : ℝ)⁻¹ * (∑ edge ∈ classEdges G a b,
              edgeTwoPointCorr Sigma.fst G β h edge) -
            ((α a : ℝ) * (k a b : ℝ) / (if a = b then (2 : ℝ) else 1)) *
              edgeCorrelationLimit k β (bpLimit k β h (fun _ ↦ ⊤)) a b hab.1 hab.2
          else 0)
          (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0) := by
    have h0 : (0 : ℝ≥0∞) = ∑ a : Fin n, ∑ _ ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
        (0 : ℝ≥0∞) := by simp [Finset.sum_const_zero]
    rw [h0]
    refine tendsto_finsetSum Finset.univ fun a _ ↦
      tendsto_finsetSum _ fun b _ ↦ ?_
    by_cases hab : k a b ≠ 0 ∧ k b a ≠ 0
    · simp only [dite_eq_left hab]
      exact main_classEdgeTwoPointCorr_convergence hf hβ hh ⟨(a, b), hab.1⟩ hr
    · simp only [dite_eq_right hab]
      have hzero : ∀ N : ℕ, eLpNorm (fun _ : SimpleGraph (VertexSet α N) ↦ (0 : ℝ))
          (ENNReal.ofReal r) (randomKRegularMeasure k α N) = 0 := fun _ ↦ eLpNorm_zero
      simp_rw [hzero]
      exact tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
    (fun _ ↦ zero_le) hle

/-- Real-valued `eLpNorm.toReal` form of `main_avgTwoPointCorr_convergence`. -/
theorem main_avgTwoPointCorr_convergence_toReal {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : IsPositiveFieldRegime k h) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun N ↦ (eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ edge ∈ (by classical exact G.edgeFinset),
            edgeTwoPointCorr Sigma.fst G β h edge) -
          ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
            if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
              ((α a : ℝ) * (k a b : ℝ) / (if a = b then (2 : ℝ) else 1)) *
                edgeCorrelationLimit k β (bpLimit k β h (fun _ ↦ ⊤)) a b hab.1 hab.2
            else 0)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N)).toReal)
      (admissibleFilter k α) (nhds 0) :=
  (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (main_avgTwoPointCorr_convergence hf hβ hh hr)

end MacroscopicAverages

end Papers.arxiv_2403_14307
