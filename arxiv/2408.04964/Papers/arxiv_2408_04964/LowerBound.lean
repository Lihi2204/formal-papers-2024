module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Cabello, Panos Giannopoulos,
   "Searching in Euclidean Spaces with Predictions", arXiv:2408.04964,
   https://arxiv.org/abs/2408.04964. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04964.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2408_04964.Prelims
import TauCeti.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for Searching in Euclidean Spaces with Predictions

This module formalizes Section 5 of Cabello and Giannopoulos (*Searching in Euclidean Spaces
with Predictions*, `arXiv:2408.04964`):

- Lemma `lem:TSP` (`tsp_congruent_balls_lower_bound`): any curve visiting $n$ pairwise
  interior-disjoint balls of radius $\delta$ in $\mathbb{R}^d$ has length at least
  $(n / 2^d - 1) \cdot \delta \cdot \sqrt{\pi / d}$.
- Equation `eq:lambda` and Lemma `lem:valid` (`lowerPred`, `lowerPred_isCPrediction`,
  `lowerPred_eq_outside_balls`): the adversary's family of indistinguishable $c$-predictions.
- Theorem `thm:lower` (`exists_lower_bound_family`): for every $d \ge 1$ and $c \ge 4$,
  there is a family of $c$-predictions for targets in $B(0, 1/4)$ forcing length at least
  $(c^{d-1} / 16^d) \cdot \min\{\sqrt{\pi / d}, 1\}$.
- Corollary `col:bound` (`competitive_ratio_lower_bound`): any search strategy for
  $c$-predictions ($c \ge 4$) has competitive ratio at least
  $(1 / 4) \cdot (c / 16)^{d - 1} \cdot \min\{\sqrt{\pi / d}, 1\}$.
-/

open scoped unitInterval RealInnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2408_04964

public section

/-! ### Ball volume ratio and tube volume bound -/

/-- Volume of the unit Euclidean ball in `ℝ ^ k`. -/
private noncomputable def unitBallVol (k : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ k / Real.Gamma ((k : ℝ) / 2 + 1)

private theorem unitBallVol_pos (k : ℕ) : 0 < unitBallVol k := by
  unfold unitBallVol
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgam : 0 < Real.Gamma ((k : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Log-convexity of `Γ` implies `V_d(1) / V_{d-1}(1) ≥ √(π / d)` for every `d ≥ 1`. -/
private theorem unitBallVol_ratio_ge_sqrt_pi_div {d : ℕ} (hd : 0 < d) :
    Real.sqrt (Real.pi / (d : ℝ)) ≤ unitBallVol d / unitBallVol (d - 1) := by
  let x : ℝ := (d : ℝ) / 2 + 1 / 2
  have hx_pos : 0 < x := by positivity
  have hx1_pos : 0 < x + 1 := by linarith
  have hmid : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * (x + 1) = (d : ℝ) / 2 + 1 := by
    dsimp [x]; ring
  have hconv := Real.convexOn_log_Gamma.2 hx_pos hx1_pos
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  rw [hmid] at hconv
  have hgam_x : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx_pos
  have hgam_m : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hgam_x1 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx_pos.ne'
  have hlog_le : Real.log (Real.Gamma ((d : ℝ) / 2 + 1) ^ 2) ≤
      Real.log (Real.Gamma x * Real.Gamma (x + 1)) := by
    rw [Real.log_pow, Real.log_mul hgam_x.ne' (Real.Gamma_pos_of_pos hx1_pos).ne']
    push_cast
    linarith
  have hgam_sq : Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 ≤ x * Real.Gamma x ^ 2 := by
    have h1 := (Real.log_le_log_iff (by positivity)
      (mul_pos hgam_x (Real.Gamma_pos_of_pos hx1_pos))).mp hlog_le
    rw [hgam_x1] at h1
    linarith
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hx_le_d : x ≤ (d : ℝ) := by dsimp [x]; linarith
  have hgam_sq_d : Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 ≤ (d : ℝ) * Real.Gamma x ^ 2 :=
    hgam_sq.trans (mul_le_mul_of_nonneg_right hx_le_d (sq_nonneg _))
  have hratio : unitBallVol d / unitBallVol (d - 1) =
      Real.sqrt Real.pi * Real.Gamma x / Real.Gamma ((d : ℝ) / 2 + 1) := by
    unfold unitBallVol
    have hsub : ((d - 1 : ℕ) : ℝ) / 2 + 1 = x := by
      rw [Nat.cast_sub hd, Nat.cast_one]
      dsimp [x]; ring
    have hpow : Real.sqrt Real.pi ^ d = Real.sqrt Real.pi ^ (d - 1) * Real.sqrt Real.pi := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [hsub, hpow]
    have hsq_ne : Real.sqrt Real.pi ^ (d - 1) ≠ 0 :=
      (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _).ne'
    field_simp [hsq_ne, hgam_x.ne', hgam_m.ne']
  rw [hratio, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
    div_le_div_iff₀ (Nat.cast_pos.mpr hd) (by positivity)]
  nlinarith [Real.pi_pos]

/-- Exact volume of the incremental lune `B(y, δ) \ B(x, δ)` in `ℝ ^ (m + 1)`. -/
private theorem volume_closedBall_diff_le {m : ℕ}
    (x y : EuclideanSpace ℝ (Fin (m + 1))) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (Metric.closedBall y δ \ Metric.closedBall x δ) ≤
      ENNReal.ofReal (dist x y) * ((ENNReal.ofReal δ) ^ m * ENNReal.ofReal (unitBallVol m)) := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · set ℓ : ℝ := dist x y
    have hℓ_pos : 0 < ℓ := dist_pos.mpr hxy
    let u : EuclideanSpace ℝ (Fin (m + 1)) := ℓ⁻¹ • (y - x)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hℓ_pos), ← dist_eq_norm,
        dist_comm, inv_mul_cancel₀ hℓ_pos.ne']
    let s0 : Set (Fin (m + 1)) := {0}
    let v0 : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := fun _ => u
    have hv0 : Orthonormal ℝ (s0.domRestrict v0) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      have hi0 : i = 0 := Set.mem_singleton_iff.mp hi
      have hj0 : j = 0 := Set.mem_singleton_iff.mp hj
      have hij : (⟨i, hi⟩ : s0) = ⟨j, hj⟩ := Subtype.ext (hi0.trans hj0.symm)
      simp only [hij, ↓reduceIte, Set.domRestrict_apply, v0, real_inner_self_eq_norm_sq,
        hu_norm, one_pow]
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) =
        Fintype.card (Fin (m + 1)) := by
      simp
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv0
    have hb0 : b 0 = u := hb 0 (Set.mem_singleton 0)
    let R : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := b.repr
    have hR_yx : R (y - x) = ℓ • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
      have hyx : y - x = ℓ • u := by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ hℓ_pos.ne', one_smul]
      rw [hyx, map_smul, ← hb0]
      exact congrArg (ℓ • ·) (b.repr_self 0)
    let e1 : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
      MeasurableEquiv.addRight (-x)
    let e2 : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
      R.toHomeomorph.toMeasurableEquiv
    let e3 : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
    let e4 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) :=
      ((e1.trans e2).trans e3).trans e4
    have he_mp : MeasurePreserving e volume (volume.prod volume) := by
      have h1 : MeasurePreserving e1 volume volume :=
        measurePreserving_add_right volume (-x)
      have h2 : MeasurePreserving e2 volume volume := R.measurePreserving
      have h3 : MeasurePreserving e3 volume volume :=
        EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
      have h4 : MeasurePreserving e4 volume (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      exact h4.comp (h3.comp (h2.comp h1))
    let A : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      Metric.closedBall y δ \ Metric.closedBall x δ
    have hA_meas : MeasurableSet A :=
      Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet
    let S : Set (ℝ × (Fin m → ℝ)) := e.symm ⁻¹' A
    have hS_meas : MeasurableSet S := e.symm.measurable hA_meas
    have hvol_eq : volume A = (volume.prod volume) S := by
      have hpre : e ⁻¹' S = A := by
        ext z
        simp [S]
      rw [← hpre]
      exact he_mp.measure_preimage hS_meas.nullMeasurableSet
    have he_symm_apply (t : ℝ) (w : Fin m → ℝ) :
        e.symm (t, w) = R.symm (WithLp.toLp 2 (Fin.cons t w)) + x := by
      have h4 : e4.symm (t, w) = Fin.cons t w :=
        MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons t w
      change R.symm (WithLp.toLp 2 (e4.symm (t, w))) + -(-x) = _
      rw [h4, neg_neg]
    have hnorm_cons (t : ℝ) (w : Fin m → ℝ) :
        ‖(WithLp.toLp 2 (Fin.cons t w) : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 =
          t ^ 2 + ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [Real.norm_eq_abs, sq_abs]
    have hnorm_cons_sub (t : ℝ) (w : Fin m → ℝ) :
        ‖(WithLp.toLp 2 (Fin.cons t w) : EuclideanSpace ℝ (Fin (m + 1))) -
            ℓ • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ ^ 2 =
          (t - ℓ) ^ 2 + ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [EuclideanSpace.single, PiLp.sub_apply, PiLp.smul_apply, Real.norm_eq_abs, sq_abs]
    have hmem_S (t : ℝ) (w : Fin m → ℝ) :
        (t, w) ∈ S ↔
          (t - ℓ) ^ 2 + ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤ δ ^ 2 ∧
          ¬ (t ^ 2 + ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤ δ ^ 2) := by
      change e.symm (t, w) ∈ Metric.closedBall y δ ∧ e.symm (t, w) ∉ Metric.closedBall x δ ↔ _
      rw [he_symm_apply, Metric.mem_closedBall, Metric.mem_closedBall]
      set z : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (Fin.cons t w)
      have hdx : dist (R.symm z + x) x = ‖z‖ := by
        rw [dist_eq_norm, add_sub_cancel_right, R.symm.norm_map]
      have hdy : dist (R.symm z + x) y =
          ‖z - ℓ • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ := by
        rw [dist_eq_norm]
        have hrew : R.symm z + x - y =
            R.symm (z - ℓ • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) := by
          rw [map_sub, ← hR_yx, R.symm_apply_apply]
          abel
        rw [hrew, R.symm.norm_map]
      rw [hdx, hdy]
      have hle_iff (a : ℝ) (ha : 0 ≤ a) : a ≤ δ ↔ a ^ 2 ≤ δ ^ 2 := by
        constructor
        · intro h; exact pow_le_pow_left₀ ha h 2
        · intro h; exact le_of_sq_le_sq h hδ
      rw [hle_iff _ (norm_nonneg _), hle_iff _ (norm_nonneg _), hnorm_cons, hnorm_cons_sub]
    let B : Set (Fin m → ℝ) :=
      { w | ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m))‖ ≤ δ }
    have hB_meas : MeasurableSet B := by
      have hcont : Continuous (fun w : Fin m → ℝ =>
          ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m))‖) :=
        continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ))
      exact isClosed_le hcont continuous_const |>.measurableSet
    have hslice (w : Fin m → ℝ) :
        volume ((fun t => (t, w)) ⁻¹' S) ≤ B.indicator (fun _ => ENNReal.ofReal ℓ) w := by
      by_cases hw : w ∈ B
      · rw [Set.indicator_of_mem hw]
        have hw_le : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m))‖ ≤ δ := hw
        set W : ℝ := ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m))‖
        have hsq_nonneg : 0 ≤ δ ^ 2 - W ^ 2 := by
          have : W ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
          linarith
        set h : ℝ := Real.sqrt (δ ^ 2 - W ^ 2)
        have hh_nn : 0 ≤ h := Real.sqrt_nonneg _
        have hh_sq : h ^ 2 = δ ^ 2 - W ^ 2 := Real.sq_sqrt hsq_nonneg
        have hsub : ((fun t => (t, w)) ⁻¹' S) ⊆ Set.Icc h (h + ℓ) := by
          intro t ht
          have ⟨ht1, ht2⟩ := (hmem_S t w).mp ht
          have h1 : (t - ℓ) ^ 2 ≤ h ^ 2 := by linarith
          have h2 : h ^ 2 < t ^ 2 := by linarith
          have ht_le : t ≤ h + ℓ := by
            have : |t - ℓ| ≤ h := by
              rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_iff.mpr ⟨hh_nn, by simpa [sq_abs] using h1⟩
            linarith [(abs_le.mp this).2]
          have ht_ge : h ≤ t := by
            by_contra hlt
            push Not at hlt
            by_cases hneg : -h ≤ t
            · have : t ^ 2 ≤ h ^ 2 := by nlinarith
              linarith
            · push Not at hneg
              have : (t - ℓ) ^ 2 > h ^ 2 := by nlinarith
              linarith
          exact ⟨ht_ge, ht_le⟩
        calc volume ((fun t => (t, w)) ⁻¹' S)
            ≤ volume (Set.Icc h (h + ℓ)) := measure_mono hsub
          _ = ENNReal.ofReal (h + ℓ - h) := Real.volume_Icc
          _ = ENNReal.ofReal ℓ := by ring_nf
      · rw [Set.indicator_of_notMem hw]
        have hw_gt : δ < ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m))‖ := not_le.mp hw
        have hempty : ((fun t => (t, w)) ⁻¹' S) = ∅ := by
          ext t
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro ht
          have h1 := ((hmem_S t w).mp ht).1
          have hsq : δ ^ 2 < ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
            nlinarith [norm_nonneg (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m))]
          nlinarith [sq_nonneg (t - ℓ)]
        rw [hempty, measure_empty]
    have hvol_B : volume B = (ENNReal.ofReal δ) ^ m * ENNReal.ofReal (unitBallVol m) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hB_univ : B = Set.univ := by
          ext w
          simp only [B, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          rw [Subsingleton.elim (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 0)) 0, norm_zero]
          exact hδ
        rw [hB_univ, pow_zero, one_mul]
        have hvol_u : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
          have hpi : (Set.univ : Set (Fin 0 → ℝ)) =
              Set.univ.pi (fun _ : Fin 0 => (Set.univ : Set ℝ)) := by
            ext w; simp
          change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) _ = 1
          rw [hpi, Measure.pi_pi]
          simp
        rw [hvol_u]
        unfold unitBallVol
        simp
      · have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
        have hmp_m : MeasurePreserving
            (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm volume volume :=
          EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
        have hpre_B : (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm ⁻¹' B =
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) δ := by
          ext z
          simp [B, Metric.mem_closedBall, dist_zero_right]
        have hmeas_B : MeasurableSet B := hB_meas
        rw [← hmp_m.measure_preimage hmeas_B.nullMeasurableSet, hpre_B,
          EuclideanSpace.volume_closedBall]
        simp [unitBallVol]
    calc volume A
        = (volume.prod volume) S := hvol_eq
      _ = ∫⁻ w, volume ((fun t => (t, w)) ⁻¹' S) ∂volume :=
          Measure.prod_apply_symm hS_meas
      _ ≤ ∫⁻ w, B.indicator (fun _ => ENNReal.ofReal ℓ) w ∂volume :=
          lintegral_mono hslice
      _ = ENNReal.ofReal ℓ * volume B := by
          rw [lintegral_indicator_const hB_meas]
      _ = ENNReal.ofReal ℓ * ((ENNReal.ofReal δ) ^ m * ENNReal.ofReal (unitBallVol m)) := by
          rw [hvol_B]

/-- Tube volume inequality: the `δ`-neighborhood of a finite-length continuous curve `π` in
`ℝ ^ d` (`d ≥ 1`) has Lebesgue volume at most `V_d(δ) + L * V_{d-1}(δ)`. -/
private theorem volume_pathTube_le {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 ≤ δ)
    (π : C(I, EuclideanSpace ℝ (Fin d))) (hfin : pathLength π ≠ ⊤) :
    volume { x : EuclideanSpace ℝ (Fin d) | ∃ s : I, dist x (π s) ≤ δ } ≤
      ENNReal.ofReal (δ ^ d * unitBallVol d +
        (pathLength π).toReal * δ ^ (d - 1) * unitBallVol (d - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  set L : ℝ := (pathLength π).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have htube_le_eps : ∀ η : ℝ, 0 < η →
      volume { x : EuclideanSpace ℝ (Fin (m + 1)) | ∃ s : I, dist x (π s) ≤ δ } ≤
        ENNReal.ofReal ((δ + η) ^ (m + 1) * unitBallVol (m + 1) +
          L * (δ + η) ^ m * unitBallVol m) := by
    intro η hη
    have huc : UniformContinuous π := CompactSpace.uniformContinuous_of_continuous π.continuous
    obtain ⟨θ, hθ_pos, hθ⟩ := Metric.uniformContinuous_iff.mp huc η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / θ)
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0, Nat.cast_zero] at hN
      have : (0 : ℝ) < 1 / θ := by positivity
      linarith
    have hN_inv : 1 / (N : ℝ) < θ := by
      have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      rw [div_lt_iff₀ hN_r]
      have h1 := (div_lt_iff₀ hθ_pos).mp hN
      linarith
    let grid : ℕ → I := fun k =>
      ⟨min ((k : ℝ) / (N : ℝ)) 1, by
        refine ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩
    have hgrid_mono : Monotone grid := by
      intro a b hab
      change min ((a : ℝ) / (N : ℝ)) 1 ≤ min ((b : ℝ) / (N : ℝ)) 1
      exact min_le_min_right 1 (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity))
    have hcover : { x : EuclideanSpace ℝ (Fin (m + 1)) | ∃ s : I, dist x (π s) ≤ δ } ⊆
        ⋃ k ∈ Finset.range (N + 1), Metric.closedBall (π (grid k)) (δ + η) := by
      intro x ⟨s, hs⟩
      let k : ℕ := min ⌊(s : ℝ) * (N : ℝ)⌋₊ N
      have hk_le : k ≤ N := Nat.min_le_right _ _
      refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Metric.mem_closedBall]
      have hdist_grid : dist s (grid k) < θ := by
        have hgrid_k : (grid k : ℝ) = (k : ℝ) / (N : ℝ) := by
          dsimp [grid]
          exact min_eq_left ((div_le_one (Nat.cast_pos.mpr hN_pos)).mpr
            (Nat.cast_le.mpr hk_le))
        change |((s : ℝ) - (grid k : ℝ))| < θ
        rw [hgrid_k]
        rcases eq_or_lt_of_le s.2.2 with hs1 | hs_lt1
        · have hkN : k = N := by
            have hfl : ⌊(s : ℝ) * (N : ℝ)⌋₊ = N := by
              rw [hs1, one_mul, Nat.floor_natCast]
            simp [k, hfl]
          rw [hkN, hs1, div_self (Nat.cast_pos.mpr hN_pos).ne', sub_self, abs_zero]
          exact hθ_pos
        · have hfl_lt : ⌊(s : ℝ) * (N : ℝ)⌋₊ < N := by
            have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
            have hlt : (s : ℝ) * (N : ℝ) < (N : ℝ) := by nlinarith
            exact (Nat.floor_lt (by have := s.2.1; positivity)).mpr hlt
          have hk_eq : k = ⌊(s : ℝ) * (N : ℝ)⌋₊ := Nat.min_eq_left hfl_lt.le
          have hlo : (k : ℝ) ≤ (s : ℝ) * (N : ℝ) := by
            rw [hk_eq]
            exact Nat.floor_le (by have := s.2.1; positivity)
          have hhi : (s : ℝ) * (N : ℝ) < (k : ℝ) + 1 := by
            rw [hk_eq]
            exact Nat.lt_floor_add_one _
          have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
          have hdiff_nn : 0 ≤ (s : ℝ) - (k : ℝ) / (N : ℝ) := by
            rw [sub_nonneg, div_le_iff₀ hN_r]; exact hlo
          have hdiff_lt : (s : ℝ) - (k : ℝ) / (N : ℝ) < 1 / (N : ℝ) := by
            rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN_r]
            linarith
          rw [abs_of_nonneg hdiff_nn]
          exact hdiff_lt.trans hN_inv
      have hπ_dist : dist (π s) (π (grid k)) < η := hθ hdist_grid
      linarith [dist_triangle x (π s) (π (grid k))]
    have hchain_sub : ∀ n : ℕ,
        (⋃ k ∈ Finset.range (n + 1), Metric.closedBall (π (grid k)) (δ + η)) ⊆
          Metric.closedBall (π (grid 0)) (δ + η) ∪
            ⋃ k ∈ Finset.range n,
              (Metric.closedBall (π (grid (k + 1))) (δ + η) \
                Metric.closedBall (π (grid k)) (δ + η)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro x hx
        rw [Finset.range_add_one] at hx
        simp only [Set.mem_iUnion, Finset.mem_insert] at hx
        obtain ⟨k, hk_eq | hk_prev, hxk⟩ := hx
        · subst hk_eq
          by_cases hmem : x ∈ Metric.closedBall (π (grid n)) (δ + η)
          · have hx_prev : x ∈ ⋃ k ∈ Finset.range (n + 1),
                Metric.closedBall (π (grid k)) (δ + η) :=
              Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hmem⟩
            rcases ih hx_prev with h0 | hdiff
            · exact Or.inl h0
            · right
              obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hdiff
              exact Set.mem_iUnion₂.mpr
                ⟨j, Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self n)),
                  hxj⟩
          · right
            exact Set.mem_iUnion₂.mpr
              ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), ⟨hxk, hmem⟩⟩
        · have hx_prev : x ∈ ⋃ k ∈ Finset.range (n + 1),
              Metric.closedBall (π (grid k)) (δ + η) :=
            Set.mem_iUnion₂.mpr ⟨k, hk_prev, hxk⟩
          rcases ih hx_prev with h0 | hdiff
          · exact Or.inl h0
          · right
            obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hdiff
            exact Set.mem_iUnion₂.mpr
              ⟨j, Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self n)), hxj⟩
    have hsum_edist :
        ∑ k ∈ Finset.range N, edist (π (grid k)) (π (grid (k + 1))) ≤ pathLength π := by
      have hcomm : ∑ k ∈ Finset.range N, edist (π (grid k)) (π (grid (k + 1))) =
          ∑ k ∈ Finset.range N, edist (π (grid (k + 1))) (π (grid k)) :=
        Finset.sum_congr rfl fun _ _ => edist_comm _ _
      rw [hcomm, pathLength_eq_eVariationOn]
      exact eVariationOn.sum_le hgrid_mono (fun _ => Set.mem_univ _)
    have hδη : 0 ≤ δ + η := by linarith
    have hvol0 : volume (Metric.closedBall (π (grid 0)) (δ + η)) =
        ENNReal.ofReal ((δ + η) ^ (m + 1) * unitBallVol (m + 1)) := by
      rw [EuclideanSpace.volume_closedBall]
      simp only [Fintype.card_fin]
      rw [← ENNReal.ofReal_pow hδη, ← ENNReal.ofReal_mul (pow_nonneg hδη _)]
      rfl
    have hvol_tail :
        volume (⋃ k ∈ Finset.range N,
            (Metric.closedBall (π (grid (k + 1))) (δ + η) \
              Metric.closedBall (π (grid k)) (δ + η))) ≤
          ENNReal.ofReal (L * (δ + η) ^ m * unitBallVol m) := by
      calc volume (⋃ k ∈ Finset.range N,
              (Metric.closedBall (π (grid (k + 1))) (δ + η) \
                Metric.closedBall (π (grid k)) (δ + η)))
          ≤ ∑ k ∈ Finset.range N,
              volume (Metric.closedBall (π (grid (k + 1))) (δ + η) \
                Metric.closedBall (π (grid k)) (δ + η)) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ k ∈ Finset.range N,
              ENNReal.ofReal (dist (π (grid k)) (π (grid (k + 1)))) *
                ((ENNReal.ofReal (δ + η)) ^ m * ENNReal.ofReal (unitBallVol m)) :=
            Finset.sum_le_sum fun k _ => volume_closedBall_diff_le _ _ hδη
        _ = (∑ k ∈ Finset.range N, edist (π (grid k)) (π (grid (k + 1)))) *
              ((ENNReal.ofReal (δ + η)) ^ m * ENNReal.ofReal (unitBallVol m)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [edist_dist]
        _ ≤ pathLength π * ((ENNReal.ofReal (δ + η)) ^ m * ENNReal.ofReal (unitBallVol m)) :=
            mul_le_mul_left hsum_edist _
        _ = ENNReal.ofReal (L * (δ + η) ^ m * unitBallVol m) := by
            rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_pow hδη,
              ← ENNReal.ofReal_mul (pow_nonneg hδη _),
              ← ENNReal.ofReal_mul hL_nn, mul_assoc]
    calc volume { x : EuclideanSpace ℝ (Fin (m + 1)) | ∃ s : I, dist x (π s) ≤ δ }
        ≤ volume (Metric.closedBall (π (grid 0)) (δ + η) ∪
            ⋃ k ∈ Finset.range N,
              (Metric.closedBall (π (grid (k + 1))) (δ + η) \
                Metric.closedBall (π (grid k)) (δ + η))) :=
          measure_mono (hcover.trans (hchain_sub N))
      _ ≤ volume (Metric.closedBall (π (grid 0)) (δ + η)) +
            volume (⋃ k ∈ Finset.range N,
              (Metric.closedBall (π (grid (k + 1))) (δ + η) \
                Metric.closedBall (π (grid k)) (δ + η))) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal ((δ + η) ^ (m + 1) * unitBallVol (m + 1)) +
            ENNReal.ofReal (L * (δ + η) ^ m * unitBallVol m) := by
          rw [hvol0]
          exact add_le_add le_rfl hvol_tail
      _ = ENNReal.ofReal ((δ + η) ^ (m + 1) * unitBallVol (m + 1) +
            L * (δ + η) ^ m * unitBallVol m) :=
          (ENNReal.ofReal_add (mul_nonneg (pow_nonneg hδη _) (unitBallVol_pos _).le)
            (mul_nonneg (mul_nonneg hL_nn (pow_nonneg hδη _)) (unitBallVol_pos _).le)).symm
  have htube_fin :
      volume { x : EuclideanSpace ℝ (Fin (m + 1)) | ∃ s : I, dist x (π s) ≤ δ } ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htube_le_eps 1 zero_lt_one)
  have hreal_le : ∀ η : ℝ, 0 < η →
      (volume { x : EuclideanSpace ℝ (Fin (m + 1)) | ∃ s : I, dist x (π s) ≤ δ }).toReal ≤
        (δ + η) ^ (m + 1) * unitBallVol (m + 1) + L * (δ + η) ^ m * unitBallVol m := by
    intro η hη
    have h := htube_le_eps η hη
    rw [← ENNReal.ofReal_toReal htube_fin] at h
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (unitBallVol_pos _).le)
        (mul_nonneg (mul_nonneg hL_nn (pow_nonneg (by linarith) _))
          (unitBallVol_pos _).le))).mp h
  have htend : Filter.Tendsto
      (fun η : ℝ => (δ + η) ^ (m + 1) * unitBallVol (m + 1) + L * (δ + η) ^ m * unitBallVol m)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (δ ^ (m + 1) * unitBallVol (m + 1) + L * δ ^ m * unitBallVol m)) := by
    have hcont : Continuous (fun η : ℝ =>
        (δ + η) ^ (m + 1) * unitBallVol (m + 1) + L * (δ + η) ^ m * unitBallVol m) := by
      fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : (volume { x : EuclideanSpace ℝ (Fin (m + 1)) | ∃ s : I, dist x (π s) ≤ δ }).toReal ≤
      δ ^ (m + 1) * unitBallVol (m + 1) + L * δ ^ m * unitBallVol m :=
    ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin hreal_le)
  rw [← ENNReal.ofReal_toReal htube_fin]
  exact ENNReal.ofReal_le_ofReal hlim

/-! ### Lemma `lem:TSP` -/

/-- Lemma `lem:TSP` (`main.tex`, Section 5): any continuous curve in `ℝ ^ d` (`d ≥ 1`) that
visits every ball in a finite collection `C` of pairwise interior-disjoint balls of radius `δ`
has length at least `(|C| / 2 ^ d - 1) * δ * √(π / d)`. -/
theorem tsp_congruent_balls_lower_bound {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 ≤ δ)
    (C : Finset (EuclideanSpace ℝ (Fin d)))
    (hdisj : (C : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint (fun c => Metric.ball c δ))
    (π : C(I, EuclideanSpace ℝ (Fin d)))
    (hvisit : ∀ c ∈ C, ∃ s : I, π s ∈ Metric.closedBall c δ) :
    ENNReal.ofReal (((C.card : ℝ) / (2 : ℝ) ^ d - 1) * δ * Real.sqrt (Real.pi / (d : ℝ))) ≤
      pathLength π := by
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · simp
  by_cases htop : pathLength π = ⊤
  · rw [htop]; exact le_top
  set L : ℝ := (pathLength π).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  let tube : Set (EuclideanSpace ℝ (Fin d)) := { x | ∃ s : I, dist x (π s) ≤ δ }
  have htube_lower :
      ENNReal.ofReal ((C.card : ℝ) * (δ / 2) ^ d * unitBallVol d) ≤ volume tube := by
    classical
    choose sOf hsOf using fun c (hc : c ∈ C) => hvisit c hc
    let mid : (c : EuclideanSpace ℝ (Fin d)) → c ∈ C → EuclideanSpace ℝ (Fin d) :=
      fun c hc => (1 / 2 : ℝ) • (c + π (sOf c hc))
    let subBall : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
      fun c => if hc : c ∈ C then Metric.ball (mid c hc) (δ / 2) else ∅
    have hsub_ball (c : EuclideanSpace ℝ (Fin d)) (hc : c ∈ C) :
        subBall c ⊆ Metric.ball c δ := by
      intro x hx
      simp only [subBall, hc, ↓reduceDIte, Metric.mem_ball] at hx ⊢
      have hdist_p : dist (π (sOf c hc)) c ≤ δ := Metric.mem_closedBall.mp (hsOf c hc)
      have hdist_mid : dist (mid c hc) c = (1 / 2 : ℝ) * dist (π (sOf c hc)) c := by
        dsimp [mid]
        rw [dist_eq_norm, dist_eq_norm]
        have hrew : (1 / 2 : ℝ) • (c + π (sOf c hc)) - c =
            (1 / 2 : ℝ) • (π (sOf c hc) - c) := by
          rw [smul_add, smul_sub]
          module
        rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [dist_triangle x (mid c hc) c]
    have hsub_tube (c : EuclideanSpace ℝ (Fin d)) (hc : c ∈ C) :
        subBall c ⊆ tube := by
      intro x hx
      simp only [subBall, hc, ↓reduceDIte, Metric.mem_ball] at hx
      refine ⟨sOf c hc, ?_⟩
      have hdist_p : dist c (π (sOf c hc)) ≤ δ := by
        rw [dist_comm]; exact Metric.mem_closedBall.mp (hsOf c hc)
      have hdist_mid : dist (mid c hc) (π (sOf c hc)) = (1 / 2 : ℝ) * dist c (π (sOf c hc)) := by
        dsimp [mid]
        rw [dist_eq_norm, dist_eq_norm]
        have hrew : (1 / 2 : ℝ) • (c + π (sOf c hc)) - π (sOf c hc) =
            (1 / 2 : ℝ) • (c - π (sOf c hc)) := by
          rw [smul_add, smul_sub]
          module
        rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [dist_triangle x (mid c hc) (π (sOf c hc))]
    have hsub_disj : (C : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint subBall := by
      intro c₁ hc₁ c₂ hc₂ hne
      exact (hdisj hc₁ hc₂ hne).mono (hsub_ball c₁ hc₁) (hsub_ball c₂ hc₂)
    have hsub_meas : ∀ c ∈ C, MeasurableSet (subBall c) := fun c hc => by
      simp only [subBall, hc, ↓reduceDIte]
      exact Metric.isOpen_ball.measurableSet
    have hvol_one (c : EuclideanSpace ℝ (Fin d)) (hc : c ∈ C) :
        volume (subBall c) = ENNReal.ofReal ((δ / 2) ^ d * unitBallVol d) := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      simp only [subBall, hc, ↓reduceDIte]
      rw [EuclideanSpace.volume_ball]
      simp only [Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (pow_nonneg (by positivity) _)]
      rfl
    calc ENNReal.ofReal ((C.card : ℝ) * (δ / 2) ^ d * unitBallVol d)
        = ∑ _c ∈ C, ENNReal.ofReal ((δ / 2) ^ d * unitBallVol d) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
      _ = ∑ c ∈ C, volume (subBall c) := Finset.sum_congr rfl fun c hc => (hvol_one c hc).symm
      _ = volume (⋃ c ∈ C, subBall c) := (measure_biUnion_finset hsub_disj hsub_meas).symm
      _ ≤ volume tube := measure_mono (Set.iUnion₂_subset hsub_tube)
  have htube_upper : volume tube ≤
      ENNReal.ofReal (δ ^ d * unitBallVol d + L * δ ^ (d - 1) * unitBallVol (d - 1)) :=
    volume_pathTube_le hd hδ π htop
  have hvol_ineq : (C.card : ℝ) * (δ / 2) ^ d * unitBallVol d ≤
      δ ^ d * unitBallVol d + L * δ ^ (d - 1) * unitBallVol (d - 1) := by
    have hcomb := htube_lower.trans htube_upper
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (mul_nonneg (pow_nonneg hδ_pos.le _) (unitBallVol_pos d).le)
        (mul_nonneg (mul_nonneg hL_nn (pow_nonneg hδ_pos.le _))
          (unitBallVol_pos (d - 1)).le))).mp hcomb
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hcard : (C.card : ℝ) / (2 : ℝ) ^ d - 1 ≤ 0
  · have hneg : ((C.card : ℝ) / (2 : ℝ) ^ d - 1) * δ * Real.sqrt (Real.pi / (d : ℝ)) ≤ 0 := by
      have h1 : 0 ≤ δ * Real.sqrt (Real.pi / (d : ℝ)) := by positivity
      nlinarith
    exact hneg.trans hL_nn
  · push Not at hcard
    have hden_pos : 0 < δ ^ (d - 1) * unitBallVol (d - 1) :=
      mul_pos (pow_pos hδ_pos _) (unitBallVol_pos (d - 1))
    have hδ_pow : δ ^ d = δ ^ (d - 1) * δ := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have hL_ge_ratio :
        ((C.card : ℝ) / (2 : ℝ) ^ d - 1) * δ * (unitBallVol d / unitBallVol (d - 1)) ≤ L := by
      have hrew : ((C.card : ℝ) / (2 : ℝ) ^ d - 1) * δ * (unitBallVol d / unitBallVol (d - 1)) *
            (δ ^ (d - 1) * unitBallVol (d - 1)) =
          (C.card : ℝ) * (δ / 2) ^ d * unitBallVol d - δ ^ d * unitBallVol d := by
        rw [div_pow, hδ_pow]
        have hv_ne : unitBallVol (d - 1) ≠ 0 := (unitBallVol_pos (d - 1)).ne'
        field_simp [hv_ne]
      have hmul : ((C.card : ℝ) / (2 : ℝ) ^ d - 1) * δ * (unitBallVol d / unitBallVol (d - 1)) *
            (δ ^ (d - 1) * unitBallVol (d - 1)) ≤ L * (δ ^ (d - 1) * unitBallVol (d - 1)) := by
        rw [hrew]; linarith
      exact le_of_mul_le_mul_right hmul hden_pos
    have hfac_pos : 0 < ((C.card : ℝ) / (2 : ℝ) ^ d - 1) * δ := mul_pos hcard hδ_pos
    exact (mul_le_mul_of_nonneg_left (unitBallVol_ratio_ge_sqrt_pi_div hd) hfac_pos.le).trans
      hL_ge_ratio

/-! ### Lower-bound prediction family (Equation `eq:lambda` and Lemma `lem:valid`) -/

/-- The lower-bound prediction function `λ_t` from Equation `eq:lambda` (`main.tex:1190-1197`):
equals `c * dist p t` on `B(t, 1 / c)`, `1` on `B(0, 1 / 2) \ B(t, 1 / c)`, and `2 * dist p 0`
outside `B(0, 1 / 2)`. -/
noncomputable def lowerPred {d : ℕ} (c : ℝ) (t : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if p ∈ Metric.closedBall t (1 / c) then c * dist p t
    else if p ∈ Metric.closedBall 0 (1 / 2) then 1
    else 2 * dist p 0

/-- Lemma `lem:valid` (part 1, `main.tex:1218-1225`): for `c > 2` and `dist 0 t ≤ 1 / 2 - 1 / c`,
`lowerPred c t` is a valid `c`-prediction for target `t`. -/
theorem lowerPred_isCPrediction {d : ℕ} {c : ℝ} (hc : 2 < c)
    {t : EuclideanSpace ℝ (Fin d)} (ht : dist 0 t ≤ 1 / 2 - 1 / c) :
    IsCPrediction c t (lowerPred c t) := by
  have hc_pos : 0 < c := by linarith
  have hc_ge1 : 1 ≤ c := by linarith
  rw [isCPrediction_iff]
  intro p
  classical
  unfold lowerPred
  by_cases h1 : p ∈ Metric.closedBall t (1 / c)
  · simp only [h1, ↓reduceIte]
    refine ⟨?_, le_rfl⟩
    nlinarith [dist_nonneg (x := p) (y := t)]
  · simp only [h1, ↓reduceIte]
    rw [Metric.mem_closedBall, not_le] at h1
    by_cases h2 : p ∈ Metric.closedBall 0 (1 / 2)
    · simp only [h2, ↓reduceIte]
      rw [Metric.mem_closedBall] at h2
      refine ⟨?_, ?_⟩
      · have htri := dist_triangle p 0 t
        have h1c_pos : 0 < 1 / c := by positivity
        linarith
      · have := (mul_lt_mul_iff_right₀ hc_pos).mpr h1
        rw [mul_one_div_cancel hc_pos.ne'] at this
        exact this.le
    · simp only [h2, ↓reduceIte]
      rw [Metric.mem_closedBall, not_le] at h2
      refine ⟨?_, ?_⟩
      · have htri := dist_triangle p 0 t
        have h1c_pos : 0 < 1 / c := by positivity
        linarith
      · have htri := dist_triangle 0 t p
        rw [dist_comm t p, dist_comm 0 p] at htri
        have hsub : dist p 0 - dist 0 t ≤ dist p t := by linarith
        have hct : c * dist 0 t ≤ c / 2 - 1 := by
          have := mul_le_mul_of_nonneg_left ht hc_pos.le
          have hrew : c * (1 / 2 - 1 / c) = c / 2 - 1 := by field_simp [hc_pos.ne']
          linarith
        nlinarith

/-- Lemma `lem:valid` (part 2, `main.tex:1222-1225`): `lowerPred c t` and `lowerPred c t'` agree
at every point outside `B(t, 1 / c) ∪ B(t', 1 / c)`. -/
theorem lowerPred_eq_outside_balls {d : ℕ} {c : ℝ}
    {t t' p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∉ Metric.closedBall t (1 / c) ∪ Metric.closedBall t' (1 / c)) :
    lowerPred c t p = lowerPred c t' p := by
  have hp1 : p ∉ Metric.closedBall t (1 / c) := fun h => hp (Or.inl h)
  have hp2 : p ∉ Metric.closedBall t' (1 / c) := fun h => hp (Or.inr h)
  unfold lowerPred
  simp only [hp1, hp2, ↓reduceIte]

/-- Because `lowerPred c t` is continuous across `∂B(t, 1 / c)`, `lowerPred c t` and
`lowerPred c t'` already agree everywhere outside the open balls
`Metric.ball t (1 / c) ∪ Metric.ball t' (1 / c)`. -/
private theorem lowerPred_eq_outside_open_balls {d : ℕ} {c : ℝ} (hc : 0 < c)
    {t t' p : EuclideanSpace ℝ (Fin d)}
    (ht : dist 0 t ≤ 1 / 2 - 1 / c) (ht' : dist 0 t' ≤ 1 / 2 - 1 / c)
    (hp : p ∉ Metric.ball t (1 / c) ∪ Metric.ball t' (1 / c)) :
    lowerPred c t p = lowerPred c t' p := by
  classical
  have hval (q : EuclideanSpace ℝ (Fin d)) (hq : dist 0 q ≤ 1 / 2 - 1 / c)
      (hnot : p ∉ Metric.ball q (1 / c)) :
      lowerPred c q p = if p ∈ Metric.closedBall 0 (1 / 2) then 1 else 2 * dist p 0 := by
    rw [Metric.mem_ball, not_lt] at hnot
    unfold lowerPred
    by_cases hcl : p ∈ Metric.closedBall q (1 / c)
    · simp only [hcl, ↓reduceIte]
      have hdist : dist p q = 1 / c := le_antisymm (Metric.mem_closedBall.mp hcl) hnot
      have hp0 : p ∈ Metric.closedBall 0 (1 / 2) := by
        rw [Metric.mem_closedBall]
        have htri := dist_triangle p q 0
        rw [dist_comm q 0] at htri
        linarith
      simp only [hp0, ↓reduceIte, hdist]
      exact mul_one_div_cancel hc.ne'
    · simp only [hcl, ↓reduceIte]
  exact (hval t ht (fun h => hp (Or.inl h))).trans (hval t' ht' (fun h => hp (Or.inr h))).symm

/-! ### Theorem `thm:lower` and Corollary `col:bound` -/

private theorem norm_euclideanSingle_one {d : ℕ} (k : Fin d) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single k]
    · simp [EuclideanSpace.single]
    · intro b _ hb
      simp [EuclideanSpace.single, hb]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  nlinarith [norm_nonneg (EuclideanSpace.single k (1 : ℝ))]

/-- Theorem `thm:lower` (`main.tex:1274-1279`): for `d ≥ 1` and `c ≥ 4`, there is a family `Λ`
of `c`-predictions for targets in `B(0, 1 / 4)` such that any search strategy finding the target
for every `f` in `Λ` incurs path length at least `(c ^ (d - 1) / 16 ^ d) * min (√(π / d)) 1` on
some nonzero target `t ∈ B(0, 1 / 4)` with `Λ f`. -/
theorem exists_lower_bound_family {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 4 ≤ c) :
    ∃ (Λ : (EuclideanSpace ℝ (Fin d) → ℝ) → Prop),
      (∀ f, Λ f → ∃ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4),
        IsCPrediction c t f) ∧
      (∀ (S : SearchStrategy d Λ),
        (∀ f (hf : Λ f), ∀ t, IsCPrediction c t f → S.path f hf 1 = t) →
        ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Λ f)
          (t : EuclideanSpace ℝ (Fin d)),
          t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4) ∧
          t ≠ 0 ∧ IsCPrediction c t f ∧
          ENNReal.ofReal ((c ^ (d - 1) / (16 : ℝ) ^ d) *
            min (Real.sqrt (Real.pi / (d : ℝ))) 1) ≤
          pathLength (S.path f hf)) := by
  have hc2 : 2 < c := by linarith
  have hc_pos : 0 < c := by linarith
  have hquarter_le : (1 / 4 : ℝ) ≤ 1 / 2 - 1 / c := by
    have : 1 / c ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hc
    linarith
  by_cases hc16 : c ≤ 16
  · let t₀ : EuclideanSpace ℝ (Fin d) :=
      (1 / 4 : ℝ) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
    have ht₀_norm : ‖t₀‖ = 1 / 4 := by
      dsimp [t₀]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        norm_euclideanSingle_one, mul_one]
    have ht₀_dist : dist 0 t₀ = 1 / 4 := by rw [dist_zero_left, ht₀_norm]
    have ht₀_mem : t₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4) := by
      rw [Metric.mem_closedBall, dist_comm, ht₀_dist]
    have ht₀_ne : t₀ ≠ 0 := by
      intro h0
      rw [h0, dist_self] at ht₀_dist
      norm_num at ht₀_dist
    have hf₀ : IsCPrediction c t₀ (lowerPred c t₀) :=
      lowerPred_isCPrediction hc2 (ht₀_dist.le.trans hquarter_le)
    refine ⟨fun f => f = lowerPred c t₀, ?_, ?_⟩
    · intro f hf
      rw [hf]
      exact ⟨t₀, ht₀_mem, hf₀⟩
    · intro S hreach
      have hmem : lowerPred c t₀ = lowerPred c t₀ := rfl
      refine ⟨lowerPred c t₀, hmem, t₀, ht₀_mem, ht₀_ne, hf₀, ?_⟩
      have hlen_ge : ENNReal.ofReal (1 / 4) ≤ pathLength (S.path (lowerPred c t₀) hmem) := by
        have h0 := S.start_zero (lowerPred c t₀) hmem
        have h1 := hreach (lowerPred c t₀) hmem t₀ hf₀
        have hstep := dist_endpoints_le_pathLength (S.path (lowerPred c t₀) hmem)
        rwa [h0, h1, ht₀_dist] at hstep
      refine (ENNReal.ofReal_le_ofReal ?_).trans hlen_ge
      have hpow_le : c ^ (d - 1) / (16 : ℝ) ^ d ≤ 1 / 16 := by
        have h16 : (16 : ℝ) ^ d = 16 * (16 : ℝ) ^ (d - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hd]
        rw [h16]
        have hrat : c ^ (d - 1) ≤ (16 : ℝ) ^ (d - 1) :=
          pow_le_pow_left₀ hc_pos.le hc16 (d - 1)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hmin_le : min (Real.sqrt (Real.pi / (d : ℝ))) 1 ≤ 1 := min_le_right _ _
      have hpow_nn : 0 ≤ c ^ (d - 1) / (16 : ℝ) ^ d := by positivity
      nlinarith
  · push Not at hc16
    have hε_pos : 0 < 2 / c := by positivity
    have hε_le : 2 / c ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hc_pos (by norm_num)]
      linarith
    obtain ⟨N, hN_net, hN_card_ge, _⟩ :=
      exists_epsNet_closedBall_tight (d := d) 0 hε_pos hε_le
    have hN_sub : ∀ q ∈ N, q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4) :=
      fun _ hq => hN_net.mem_closedBall hq
    have hN_sep : ∀ {q₁ q₂ : EuclideanSpace ℝ (Fin d)},
        q₁ ∈ N → q₂ ∈ N → q₁ ≠ q₂ → 2 / c ≤ dist q₁ q₂ :=
      fun hq₁ hq₂ hne => hN_net.separated hq₁ hq₂ hne
    have hN_card_bound : (c / 8 : ℝ) ^ d ≤ (N.card : ℝ) := by
      have hrew : ((1 / 4 : ℝ) / (2 / c)) = c / 8 := by field_simp [hc_pos.ne']; ring
      rwa [hrew] at hN_card_ge
    have hN_card_gt_two_pow : (2 : ℝ) ^ d < (N.card : ℝ) := by
      have h1 : (2 : ℝ) ^ d < (c / 8 : ℝ) ^ d :=
        pow_lt_pow_left₀ (by linarith : (2 : ℝ) < c / 8) (by norm_num) hd.ne'
      exact h1.trans_le hN_card_bound
    have hN_card_gt2 : 2 < N.card := by
      have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
      have hlt : (2 : ℝ) < (N.card : ℝ) := h2d.trans_lt hN_card_gt_two_pow
      exact_mod_cast hlt
    have hN_nonempty : N.Nonempty := Finset.card_pos.mp (by omega)
    have hN_disj : (N : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
        (fun q => Metric.ball q (1 / c)) := by
      intro q₁ hq₁ q₂ hq₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      rw [Metric.mem_ball] at hx₁ hx₂
      have hsep := hN_sep hq₁ hq₂ hne
      have h2c : (1 / c : ℝ) + 1 / c = 2 / c := by ring
      linarith [dist_triangle q₁ x q₂, dist_comm q₁ x]
    have hN_valid : ∀ q ∈ N, IsCPrediction c q (lowerPred c q) := fun q hq => by
      have hq4 : dist 0 q ≤ 1 / 4 := by
        rw [dist_comm]; exact Metric.mem_closedBall.mp (hN_sub q hq)
      exact lowerPred_isCPrediction hc2 (hq4.trans hquarter_le)
    let Λ : (EuclideanSpace ℝ (Fin d) → ℝ) → Prop := fun f => ∃ q ∈ N, f = lowerPred c q
    refine ⟨Λ, ?_, ?_⟩
    · rintro f ⟨q, hq, rfl⟩
      exact ⟨q, hN_sub q hq, hN_valid q hq⟩
    · intro S hreach
      have hmemΛ : ∀ q ∈ N, Λ (lowerPred c q) := fun q hq => ⟨q, hq, rfl⟩
      let πOf : (q : EuclideanSpace ℝ (Fin d)) → q ∈ N → C(I, EuclideanSpace ℝ (Fin d)) :=
        fun q hq => S.path (lowerPred c q) (hmemΛ q hq)
      classical
      let hitSet : (q : EuclideanSpace ℝ (Fin d)) → q ∈ N → Set I :=
        fun q hq => { s : I | πOf q hq s ∈ Metric.ball q (1 / c) }
      have hhit_ne : ∀ q (hq : q ∈ N), (hitSet q hq).Nonempty := fun q hq => by
        refine ⟨1, ?_⟩
        change πOf q hq 1 ∈ Metric.ball q (1 / c)
        rw [hreach (lowerPred c q) (hmemΛ q hq) q (hN_valid q hq)]
        exact Metric.mem_ball_self (by positivity)
      let τ : EuclideanSpace ℝ (Fin d) → I :=
        fun q => if hq : q ∈ N then sInf (hitSet q hq) else 0
      have hτ_le : ∀ q (hq : q ∈ N) (s : I), πOf q hq s ∈ Metric.ball q (1 / c) → τ q ≤ s := by
        intro q hq s hs
        simp only [τ, hq, ↓reduceDIte]
        exact csInf_le ⟨0, fun u _ => u.2.1⟩ hs
      have hτ_avoid : ∀ q (hq : q ∈ N) (u : I), u < τ q →
          πOf q hq u ∉ Metric.ball q (1 / c) := by
        intro q hq u hu hmem
        exact not_le_of_gt hu (hτ_le q hq u hmem)
      have hτ_closed : ∀ q (hq : q ∈ N), πOf q hq (τ q) ∈ Metric.closedBall q (1 / c) := by
        intro q hq
        simp only [τ, hq, ↓reduceDIte]
        have hmem_cl : sInf (hitSet q hq) ∈ closure (hitSet q hq) :=
          csInf_mem_closure (hhit_ne q hq) ⟨0, fun u _ => u.2.1⟩
        have hcl_sub : closure (hitSet q hq) ⊆
            (πOf q hq) ⁻¹' Metric.closedBall q (1 / c) := by
          refine closure_minimal (fun u hu => Metric.ball_subset_closedBall hu) ?_
          exact Metric.isClosed_closedBall.preimage (πOf q hq).continuous
        exact hcl_sub hmem_cl
      have hτ_not_ball_of_pos : ∀ q (hq : q ∈ N), 0 < τ q →
          πOf q hq (τ q) ∉ Metric.ball q (1 / c) := by
        intro q hq hpos hball
        have hopen : IsOpen ((πOf q hq) ⁻¹' Metric.ball q (1 / c)) :=
          Metric.isOpen_ball.preimage (πOf q hq).continuous
        obtain ⟨ε, hε_pos', hε_ball⟩ := Metric.isOpen_iff.mp hopen (τ q) hball
        set δ' : ℝ := min (ε / 2) ((τ q : ℝ) / 2)
        have hδ'_pos : 0 < δ' := lt_min (by positivity) (by
          have : (0 : ℝ) < (τ q : ℝ) := hpos
          positivity)
        let u : I := ⟨(τ q : ℝ) - δ', by
          refine ⟨?_, ?_⟩
          · have : δ' ≤ (τ q : ℝ) / 2 := min_le_right _ _
            have : (0 : ℝ) < (τ q : ℝ) := hpos
            linarith
          · have : (τ q : ℝ) ≤ 1 := (τ q).2.2
            linarith⟩
        have hu_lt : u < τ q := by
          change (u : ℝ) < (τ q : ℝ)
          dsimp [u]
          linarith
        have hu_dist : dist u (τ q) < ε := by
          change |((u : ℝ) - (τ q : ℝ))| < ε
          dsimp [u]
          rw [show (τ q : ℝ) - δ' - (τ q : ℝ) = -δ' by ring, abs_neg, abs_of_pos hδ'_pos]
          have : δ' ≤ ε / 2 := min_le_left _ _
          linarith
        exact hτ_avoid q hq u hu_lt (hε_ball hu_dist)
      obtain ⟨tStar, htStar, hτ_max⟩ := Finset.exists_max_image N τ hN_nonempty
      have htStar_pos : 0 < τ tStar := by
        have hex_far : ∃ q' ∈ N,
            (0 : EuclideanSpace ℝ (Fin d)) ∉ Metric.closedBall q' (1 / c) := by
          by_contra hall
          push Not at hall
          obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, h12, h13, h23⟩ :=
            Finset.two_lt_card.mp hN_card_gt2
          have hnorm (q : EuclideanSpace ℝ (Fin d)) (hq : q ∈ N) : ‖q‖ ≤ 1 / c := by
            have := Metric.mem_closedBall.mp (hall q hq)
            rwa [dist_zero_left] at this
          have h1 : ‖q₁‖ ^ 2 ≤ (1 / c) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hnorm q₁ hq₁) 2
          have h2 : ‖q₂‖ ^ 2 ≤ (1 / c) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hnorm q₂ hq₂) 2
          have h3 : ‖q₃‖ ^ 2 ≤ (1 / c) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hnorm q₃ hq₃) 2
          have hd12 : (2 / c) ^ 2 ≤ ‖q₁ - q₂‖ ^ 2 := by
            rw [← dist_eq_norm]
            exact pow_le_pow_left₀ (by positivity) (hN_sep hq₁ hq₂ h12) 2
          have hd23 : (2 / c) ^ 2 ≤ ‖q₂ - q₃‖ ^ 2 := by
            rw [← dist_eq_norm]
            exact pow_le_pow_left₀ (by positivity) (hN_sep hq₂ hq₃ h23) 2
          have hd31 : (2 / c) ^ 2 ≤ ‖q₃ - q₁‖ ^ 2 := by
            rw [← dist_eq_norm]
            exact pow_le_pow_left₀ (by positivity) (hN_sep hq₃ hq₁ h13.symm) 2
          have hsum_id :
              ‖q₁ - q₂‖ ^ 2 + ‖q₂ - q₃‖ ^ 2 + ‖q₃ - q₁‖ ^ 2 + ‖q₁ + q₂ + q₃‖ ^ 2 =
                3 * (‖q₁‖ ^ 2 + ‖q₂‖ ^ 2 + ‖q₃‖ ^ 2) := by
            rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real,
              norm_add_sq_real, norm_add_sq_real, inner_add_left,
              real_inner_comm q₃ q₁]
            ring
          have hsq_pos : (0 : ℝ) < (1 / c) ^ 2 := by positivity
          have h2c : (2 / c) ^ 2 = 4 * (1 / c) ^ 2 := by ring
          nlinarith [sq_nonneg ‖q₁ + q₂ + q₃‖]
        obtain ⟨q', hq', hq'_far⟩ := hex_far
        have hτq'_pos : 0 < τ q' := by
          by_contra hle
          have h0eq : τ q' = 0 := le_antisymm (not_lt.mp hle) (τ q').2.1
          have hcl := hτ_closed q' hq'
          rw [h0eq, S.start_zero] at hcl
          exact hq'_far hcl
        exact hτq'_pos.trans_le (hτ_max q' hq')
      have htStar_dist_tau : dist (πOf tStar htStar (τ tStar)) tStar = 1 / c := by
        have hle := Metric.mem_closedBall.mp (hτ_closed tStar htStar)
        have hge : 1 / c ≤ dist (πOf tStar htStar (τ tStar)) tStar :=
          not_lt.mp (Metric.mem_ball.not.mp (hτ_not_ball_of_pos tStar htStar htStar_pos))
        exact le_antisymm hle hge
      have htStar_ne : tStar ≠ 0 := by
        intro h0
        have hstart : πOf tStar htStar 0 ∈ Metric.ball tStar (1 / c) := by
          rw [S.start_zero, h0]
          exact Metric.mem_ball_self (by positivity)
        have hle0 := hτ_le tStar htStar 0 hstart
        exact not_le_of_gt htStar_pos hle0
      have hvisit_all : ∀ q ∈ N, ∃ s : I, s ≤ τ tStar ∧
          πOf tStar htStar s ∈ Metric.closedBall q (1 / c) := by
        intro q hq
        by_cases hhit_q : ∃ s : I, s ≤ τ tStar ∧ πOf tStar htStar s ∈ Metric.ball q (1 / c)
        · obtain ⟨s, hs_le, hs_ball⟩ := hhit_q
          exact ⟨s, hs_le, Metric.ball_subset_closedBall hs_ball⟩
        · push Not at hhit_q
          have hfg : ∀ u ≤ τ tStar,
              lowerPred c tStar (πOf tStar htStar u) = lowerPred c q (πOf tStar htStar u) := by
            intro u hu
            have hnot_t : πOf tStar htStar u ∉ Metric.ball tStar (1 / c) := by
              rcases lt_or_eq_of_le hu with hlt | rfl
              · exact hτ_avoid tStar htStar u hlt
              · exact hτ_not_ball_of_pos tStar htStar htStar_pos
            have hnot_q : πOf tStar htStar u ∉ Metric.ball q (1 / c) := hhit_q u hu
            have ht1 : dist 0 tStar ≤ 1 / 2 - 1 / c := by
              have : dist tStar 0 ≤ 1 / 4 := Metric.mem_closedBall.mp (hN_sub tStar htStar)
              rw [dist_comm] at this
              exact this.trans hquarter_le
            have ht2 : dist 0 q ≤ 1 / 2 - 1 / c := by
              have : dist q 0 ≤ 1 / 4 := Metric.mem_closedBall.mp (hN_sub q hq)
              rw [dist_comm] at this
              exact this.trans hquarter_le
            exact lowerPred_eq_outside_open_balls hc_pos ht1 ht2 (by
              rintro (h | h)
              · exact hnot_t h
              · exact hnot_q h)
          have heq_prefix := S.causal (lowerPred c tStar) (hmemΛ tStar htStar)
            (lowerPred c q) (hmemΛ q hq) (τ tStar) hfg
          have hτq_le : τ q ≤ τ tStar := hτ_max q hq
          refine ⟨τ q, hτq_le, ?_⟩
          rw [heq_prefix (τ q) hτq_le]
          exact hτ_closed q hq
      -- Reparametrize the prefix `πOf tStar htStar |_[0, τ tStar]` to a continuous path on `I`
      let prefixMap : C(I, I) :=
        ⟨fun s => ⟨(s : ℝ) * (τ tStar : ℝ), by
          refine ⟨mul_nonneg s.2.1 (τ tStar).2.1, ?_⟩
          exact (mul_le_of_le_one_left (τ tStar).2.1 s.2.2).trans (τ tStar).2.2⟩,
          by fun_prop⟩
      let πPrefix : C(I, EuclideanSpace ℝ (Fin d)) := (πOf tStar htStar).comp prefixMap
      have hprefix_visit : ∀ q ∈ N, ∃ s : I, πPrefix s ∈ Metric.closedBall q (1 / c) := by
        intro q hq
        obtain ⟨u, hu_le, hu_cl⟩ := hvisit_all q hq
        have hτ_pos_r : (0 : ℝ) < (τ tStar : ℝ) := htStar_pos
        let s : I := ⟨(u : ℝ) / (τ tStar : ℝ), by
          refine ⟨div_nonneg u.2.1 hτ_pos_r.le, (div_le_one hτ_pos_r).mpr hu_le⟩⟩
        refine ⟨s, ?_⟩
        have hps : prefixMap s = u := by
          ext
          change (u : ℝ) / (τ tStar : ℝ) * (τ tStar : ℝ) = (u : ℝ)
          exact div_mul_cancel₀ _ hτ_pos_r.ne'
        simpa [πPrefix, hps] using hu_cl
      have hprefix_len_ge :
          ENNReal.ofReal (((N.card : ℝ) / (2 : ℝ) ^ d - 1) * (1 / c) *
            Real.sqrt (Real.pi / (d : ℝ))) ≤ pathLength πPrefix :=
        tsp_congruent_balls_lower_bound hd (by positivity) N hN_disj πPrefix hprefix_visit
      have hprefix_len_le : pathLength πPrefix ≤
          eVariationOn (πOf tStar htStar) (Set.Icc (0 : I) (τ tStar)) := by
        rw [pathLength_eq_eVariationOn]
        refine iSup_le fun ⟨n, u, hu_mono, _⟩ => ?_
        have hmono' : Monotone (fun i => prefixMap (u i)) := by
          intro a b hab
          change (u a : ℝ) * (τ tStar : ℝ) ≤ (u b : ℝ) * (τ tStar : ℝ)
          exact mul_le_mul_of_nonneg_right (hu_mono hab) (τ tStar).2.1
        have hmem' : ∀ i, prefixMap (u i) ∈ Set.Icc (0 : I) (τ tStar) := fun i => by
          refine ⟨(prefixMap (u i)).2.1, ?_⟩
          change (u i : ℝ) * (τ tStar : ℝ) ≤ (τ tStar : ℝ)
          nlinarith [(u i).2.2, (τ tStar).2.1]
        have hstep : ∑ i ∈ Finset.range n,
              edist (πOf tStar htStar (prefixMap (u (i + 1))))
                (πOf tStar htStar (prefixMap (u i))) ≤
            eVariationOn (πOf tStar htStar) (Set.Icc (0 : I) (τ tStar)) :=
          eVariationOn.sum_le hmono' hmem'
        simpa [πPrefix, Finset.sum_range] using hstep
      have hτ_le1 : τ tStar ≤ (1 : I) := (τ tStar).2.2
      have hτ_ge0 : (0 : I) ≤ τ tStar := (τ tStar).2.1
      have hsuffix_len_ge : ENNReal.ofReal (1 / c) ≤
          eVariationOn (πOf tStar htStar) (Set.Icc (τ tStar) (1 : I)) := by
        have hstep := eVariationOn.edist_le (πOf tStar htStar)
          (Set.left_mem_Icc.mpr hτ_le1) (Set.right_mem_Icc.mpr hτ_le1)
        rw [hreach (lowerPred c tStar) (hmemΛ tStar htStar) tStar (hN_valid tStar htStar),
          edist_dist, htStar_dist_tau] at hstep
        exact hstep
      have hsplit_len :
          eVariationOn (πOf tStar htStar) (Set.Icc (0 : I) (τ tStar)) +
            eVariationOn (πOf tStar htStar) (Set.Icc (τ tStar) (1 : I)) =
          pathLength (πOf tStar htStar) := by
        have h := eVariationOn.Icc_add_Icc (πOf tStar htStar) (s := Set.univ)
          hτ_ge0 hτ_le1 (Set.mem_univ _)
        have huniv : Set.Icc (0 : I) (1 : I) = Set.univ := by
          ext u
          simp only [Set.mem_Icc, Set.mem_univ, iff_true]
          exact ⟨u.2.1, u.2.2⟩
        rw [pathLength_eq_eVariationOn]
        simpa [huniv] using h
      refine ⟨lowerPred c tStar, hmemΛ tStar htStar, tStar, hN_sub tStar htStar, htStar_ne,
        hN_valid tStar htStar, ?_⟩
      have htotal_ge :
          ENNReal.ofReal (1 / c +
            ((N.card : ℝ) / (2 : ℝ) ^ d - 1) * (1 / c) * Real.sqrt (Real.pi / (d : ℝ))) ≤
          pathLength (πOf tStar htStar) := by
        have hcard_ge0 : 0 ≤ (N.card : ℝ) / (2 : ℝ) ^ d - 1 := by
          have hdiv : 1 < (N.card : ℝ) / (2 : ℝ) ^ d :=
            (one_lt_div (by positivity)).mpr hN_card_gt_two_pow
          linarith
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ← hsplit_len, add_comm]
        exact add_le_add (hprefix_len_ge.trans hprefix_len_le) hsuffix_len_ge
      refine (ENNReal.ofReal_le_ofReal ?_).trans htotal_ge
      set M : ℝ := min (Real.sqrt (Real.pi / (d : ℝ))) 1
      have hM_le_sqrt : M ≤ Real.sqrt (Real.pi / (d : ℝ)) := min_le_left _ _
      have hM_le_one : M ≤ 1 := min_le_right _ _
      have hM_nn : 0 ≤ M := le_min (Real.sqrt_nonneg _) zero_le_one
      have h1c_pos : (0 : ℝ) < 1 / c := by positivity
      have hcard_sub_nn : 0 ≤ (N.card : ℝ) / (2 : ℝ) ^ d - 1 := by
        have hdiv : 1 < (N.card : ℝ) / (2 : ℝ) ^ d :=
          (one_lt_div (by positivity)).mpr hN_card_gt_two_pow
        linarith
      have h1 : (1 / c) + ((N.card : ℝ) / (2 : ℝ) ^ d - 1) * (1 / c) * M ≤
          1 / c + ((N.card : ℝ) / (2 : ℝ) ^ d - 1) * (1 / c) *
            Real.sqrt (Real.pi / (d : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hM_le_sqrt (mul_nonneg hcard_sub_nn h1c_pos.le)
        linarith
      have h2 : ((N.card : ℝ) / (2 : ℝ) ^ d) * (1 / c) * M ≤
          (1 / c) + ((N.card : ℝ) / (2 : ℝ) ^ d - 1) * (1 / c) * M := by
        have : (1 / c) * M ≤ 1 / c := by nlinarith
        linarith
      have h3 : ((c / 8 : ℝ) ^ d / (2 : ℝ) ^ d) * (1 / c) * M ≤
          ((N.card : ℝ) / (2 : ℝ) ^ d) * (1 / c) * M := by
        have hdiv : (c / 8 : ℝ) ^ d / (2 : ℝ) ^ d ≤ (N.card : ℝ) / (2 : ℝ) ^ d :=
          div_le_div_of_nonneg_right hN_card_bound (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (by positivity)) hM_nn
      have h4 : (c ^ (d - 1) / (16 : ℝ) ^ d) * M =
          ((c / 8 : ℝ) ^ d / (2 : ℝ) ^ d) * (1 / c) * M := by
        have hc_pow : c ^ d = c ^ (d - 1) * c := by
          rw [← pow_succ, Nat.sub_add_cancel hd]
        have h16 : (16 : ℝ) ^ d = (8 : ℝ) ^ d * (2 : ℝ) ^ d := by
          rw [← mul_pow]; norm_num
        rw [div_pow, hc_pow, h16]
        field_simp [hc_pos.ne']
      linarith

/-- Corollary `col:bound` (`main.tex:1343-1348`): for `d ≥ 1` and `c ≥ 4`, any `α`-competitive
search strategy for `c`-predictions in `ℝ ^ d` satisfies
`(1 / 4) * (c / 16) ^ (d - 1) * min (√(π / d)) 1 ≤ α`. -/
theorem competitive_ratio_lower_bound {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 4 ≤ c)
    (S : SearchStrategy d (IsCPredictionFamily c)) {α : ℝ}
    (hcomp : S.IsCompetitive α) :
    (1 / 4 : ℝ) * (c / 16) ^ (d - 1) * min (Real.sqrt (Real.pi / (d : ℝ))) 1 ≤ α := by
  obtain ⟨Λ, hΛ_pred, hΛ_lower⟩ := exists_lower_bound_family hd hc
  have hsub : ∀ f, Λ f → IsCPredictionFamily c f := fun f hf =>
    isCPredictionFamily_iff.mpr (let ⟨t, _, ht⟩ := hΛ_pred f hf; ⟨t, ht⟩)
  let S' : SearchStrategy d Λ := S.restrict hsub
  have hcomp_iff := SearchStrategy.isCompetitive_iff.mp hcomp
  have hreach : ∀ f (hf : Λ f), ∀ t, IsCPrediction c t f → S'.path f hf 1 = t := by
    intro f hf t ht
    change (S.restrict hsub).path f hf 1 = t
    rw [SearchStrategy.restrict_path]
    exact (hcomp_iff t f ht).1
  obtain ⟨f, hf, t, ht_ball, ht_ne, ht_pred, hlen_ge⟩ := hΛ_lower S' hreach
  have hlen_le : pathLength (S'.path f hf) ≤ ENNReal.ofReal (α * dist 0 t) := by
    change pathLength ((S.restrict hsub).path f hf) ≤ _
    rw [SearchStrategy.restrict_path]
    exact (hcomp_iff t f ht_pred).2
  have hcomb : ENNReal.ofReal ((c ^ (d - 1) / (16 : ℝ) ^ d) *
        min (Real.sqrt (Real.pi / (d : ℝ))) 1) ≤
      ENNReal.ofReal (α * dist 0 t) := hlen_ge.trans hlen_le
  have hdt_pos : 0 < dist 0 t := dist_pos.mpr ht_ne.symm
  have hdt_le : dist 0 t ≤ 1 / 4 := by
    rw [dist_comm]; exact Metric.mem_closedBall.mp ht_ball
  have hlb_pos : 0 < (c ^ (d - 1) / (16 : ℝ) ^ d) *
      min (Real.sqrt (Real.pi / (d : ℝ))) 1 := by
    have hc_pos : 0 < c := by linarith
    have hmin_pos : 0 < min (Real.sqrt (Real.pi / (d : ℝ))) 1 :=
      lt_min (Real.sqrt_pos.mpr (div_pos Real.pi_pos (Nat.cast_pos.mpr hd))) zero_lt_one
    positivity
  have hαd_pos : 0 < α * dist 0 t := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hcomb
    have h0 := (ENNReal.ofReal_eq_zero.mp (le_antisymm hcomb bot_le))
    linarith
  have hreal : (c ^ (d - 1) / (16 : ℝ) ^ d) * min (Real.sqrt (Real.pi / (d : ℝ))) 1 ≤
      α * dist 0 t :=
    (ENNReal.ofReal_le_ofReal_iff hαd_pos.le).mp hcomb
  have hα_pos : 0 < α := pos_of_mul_pos_left hαd_pos hdt_pos.le
  have hα_quarter : (c ^ (d - 1) / (16 : ℝ) ^ d) * min (Real.sqrt (Real.pi / (d : ℝ))) 1 ≤
      α * (1 / 4) := hreal.trans (mul_le_mul_of_nonneg_left hdt_le hα_pos.le)
  have hrew : (1 / 4 : ℝ) * (c / 16) ^ (d - 1) = 4 * (c ^ (d - 1) / (16 : ℝ) ^ d) := by
    have h16 : (16 : ℝ) ^ d = 16 * (16 : ℝ) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    rw [div_pow, h16]
    field_simp
    ring
  rw [hrew]
  linarith

/-! ### Non-vacuity witness on concrete Euclidean targets -/

/-- Unconditional non-degenerate witness in `ℝ ^ 2` with `c = 4`: exhibits two distinct nonzero
targets `t₁, t₂ ∈ B(0, 1 / 4)` whose `lowerPred 4` functions are valid `4`-predictions, agree
outside `B(t₁, 1 / 4) ∪ B(t₂, 1 / 4)`, and whose `1 / 4`-balls are pairwise interior-disjoint. -/
theorem nonvacuity_witness_dim2 :
    ∃ (t₁ t₂ : EuclideanSpace ℝ (Fin 2)),
      t₁ ≠ 0 ∧ t₂ ≠ 0 ∧ t₁ ≠ t₂ ∧
      t₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) ∧
      t₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) ∧
      IsCPrediction 4 t₁ (lowerPred 4 t₁) ∧
      IsCPrediction 4 t₂ (lowerPred 4 t₂) ∧
      Disjoint (Metric.ball t₁ (1 / 4)) (Metric.ball t₂ (1 / 4)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := norm_euclideanSingle_one (0 : Fin 2)
  let t₁ : EuclideanSpace ℝ (Fin 2) := (1 / 4 : ℝ) • e₀
  let t₂ : EuclideanSpace ℝ (Fin 2) := (-(1 / 4 : ℝ)) • e₀
  have ht₁_norm : ‖t₁‖ = 1 / 4 := by
    dsimp [t₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he₀, mul_one]
  have ht₂_norm : ‖t₂‖ = 1 / 4 := by
    dsimp [t₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), he₀]
    norm_num
  have hdist12 : dist t₁ t₂ = 1 / 2 := by
    rw [dist_eq_norm]
    have hrew : t₁ - t₂ = (1 / 2 : ℝ) • e₀ := by
      dsimp [t₁, t₂]; module
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he₀, mul_one]
  refine ⟨t₁, t₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [h, norm_zero] at ht₁_norm; norm_num at ht₁_norm
  · intro h; rw [h, norm_zero] at ht₂_norm; norm_num at ht₂_norm
  · intro h; rw [h, dist_self] at hdist12; norm_num at hdist12
  · rw [Metric.mem_closedBall, dist_zero_right, ht₁_norm]
  · rw [Metric.mem_closedBall, dist_zero_right, ht₂_norm]
  · exact lowerPred_isCPrediction (by norm_num) (by rw [dist_zero_left, ht₁_norm]; norm_num)
  · exact lowerPred_isCPrediction (by norm_num) (by rw [dist_zero_left, ht₂_norm]; norm_num)
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Metric.mem_ball] at hx₁ hx₂
    linarith [dist_triangle t₁ x t₂, dist_comm t₁ x]

end

end Papers.arxiv_2408_04964
