module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio del Amo, George Datseris, Mark
   Holland, "Limitations of the Generalized Pareto Distribution-based estimators for the local
   dimension", arXiv:2411.14297 (v2), https://arxiv.org/abs/2411.14297v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14297.Basic
public import Papers.arxiv_2411_14297.MovingMaxPoT
public import Papers.arxiv_2411_14297.CantorRegularVariation
public import Papers.arxiv_2411_14297.FatCantor
public import Papers.arxiv_2411_14297.HenonMap
public import Papers.arxiv_2411_14297.SolenoidMeasureApprox
public import Papers.arxiv_2411_14297.ContinuousSystems
public import Papers.arxiv_2411_14297.HenonHeilesAndCorrelation
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Formalization Notes Disproofs and Joint Non-Vacuity Witnesses

Compiling disproofs on genuine canonical carriers for every typographical and mathematical
discrepancy logged in `README.md#formalization-notes` for `arXiv:2411.14297v2` (`MAIN.tex`),
together with joint non-vacuity witnesses for the main theorems across the formalization.

## Formalization Notes disproved
1. `erratum_cond_u_gt_threshold`, `erratum_cond_u_gt_threshold_limit` (`MAIN.tex:135, 139`):
   conditioning on `{u > g_q}` rather than `{X_n > g_q}`.
2. `erratum_blockMax_exp_wrong_scale`, `erratum_blockMax_movingMax_missing_log2`
   (`MAIN.tex:179, 185`): scaling `(y + log n) / λ` instead of `λ (y + log n)` and omitting the
   `+ log 2` quantile shift between `V_i` and `U_i`.
3. `erratum_pot_exp_minus_thresh`, `erratum_pot_movingMax_minus_thresh` (`MAIN.tex:193–200`):
   writing `F_V(y - g_p)` instead of `F_V(y + g_p)` in the PoT excess numerator.
4. `erratum_cantorEmbedding_missing_pow`, `erratum_cantorEmbedding_const_not_summable`
   (`MAIN.tex:227`): omitting the exponent `i` in `a_i / 3^i` in Eq. `(9)`.
5. `erratum_cantorBall_add_one_when_ge_one` (`MAIN.tex:242`): instructing to replace `C(x)` by
   `C(x) + 1` when `x ≥ 1` in the inline Cantor ball-measure formula (`MAIN.tex` lines 241–242).
6. `erratum_cantorBall_div_three_ne_half` (`MAIN.tex:246–251`): claiming
   `μ_C(B_{r/3}(ζ)) / μ_C(B_r(ζ)) = 1/2` for all `ζ ∈ C` and all `r > 0`.
7. `erratum_fatCantor_no_isolated_points` (`MAIN.tex:285`): describing `fatCantorSet` as a
   "nowhere dense set of isolated points" despite having no isolated points.
8. `erratum_solenoidTorus_boundary_and_noncompact` (`MAIN.tex:367–369`): writing `|v| < 1` in
   `𝕋_S` while defining `V = {(x, y) : x^2 + y^2 ≤ 1}`.
9. `erratum_solenoid_gamma_card`, `erratum_solenoid_unitVec_formula`
   (`MAIN.tex:579, 593–594`): writing `{0, 1}^{j-i}` (cardinality `2^{j-i}`) for
   `Γ_{i,j} = {a_i, ..., a_j}`, and mis-indexing the angle inside `overline{φ}_{j-1}^{Γ_{j,k}}`.
10. `erratum_solenoidCombMeasure_missing_sq` (`MAIN.tex:601–603`): omitting the square on
    `‖v_k^{Γ*} - v_k^{Γ_{1,k}}‖` inside Eq. `(B3)`.
-/

namespace Papers.arxiv_2411_14297

open Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Topology

public section

/-! ### Helper lemmas for `UnitAddCircle` volume and i.i.d. exponential product measures -/

private lemma unitAddCircle_volume_eq_haar :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private lemma unitAddCircle_volume_univ :
    (volume : Measure UnitAddCircle) Set.univ = 1 := by
  rw [unitAddCircle_volume_eq_haar, measure_univ]

private lemma unitAddCircle_volume_singleton (c : UnitAddCircle) :
    (volume : Measure UnitAddCircle) {c} = 0 := by
  have hsub : {c} ⊆ Metric.closedBall c 0 := by simp
  have hle : (volume : Measure UnitAddCircle) {c} ≤ 0 := by
    calc (volume : Measure UnitAddCircle) {c}
        ≤ volume (Metric.closedBall c 0) := measure_mono hsub
      _ = ENNReal.ofReal (min 1 (2 * 0)) := AddCircle.volume_closedBall 1 0
      _ = 0 := by simp
  exact le_zero_iff.mp hle

private lemma unitAddCircle_volume_ball_eq (c : UnitAddCircle) {ε : ℝ} (hε0 : 0 < ε)
    (hε2 : ε < 1 / 2) :
    (volume : Measure UnitAddCircle) (Metric.ball c ε) = ENNReal.ofReal (2 * ε) := by
  refine le_antisymm ?_ ?_
  · calc volume (Metric.ball c ε) ≤ volume (Metric.closedBall c ε) :=
          measure_mono Metric.ball_subset_closedBall
      _ = ENNReal.ofReal (min 1 (2 * ε)) := AddCircle.volume_closedBall 1 ε
      _ = ENNReal.ofReal (2 * ε) := by rw [min_eq_right (by linarith)]
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    let δr : ℝ := min (ε / 2) ((δ : ℝ) / 4)
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    have hδr_pos : 0 < δr := lt_min (half_pos hε0) (by positivity)
    have hsub : Metric.closedBall c (ε - δr) ⊆ Metric.ball c ε :=
      Metric.closedBall_subset_ball (sub_lt_self ε hδr_pos)
    have hvol_sub : ENNReal.ofReal (2 * (ε - δr)) ≤ volume (Metric.ball c ε) := by
      calc ENNReal.ofReal (2 * (ε - δr))
          = ENNReal.ofReal (min 1 (2 * (ε - δr))) := by rw [min_eq_right (by linarith)]
        _ = volume (Metric.closedBall c (ε - δr)) := (AddCircle.volume_closedBall 1 (ε - δr)).symm
        _ ≤ volume (Metric.ball c ε) := measure_mono hsub
    have hadd : ENNReal.ofReal (2 * ε) ≤ ENNReal.ofReal (2 * (ε - δr)) + (δ : ℝ≥0∞) := by
      have hmin : δr ≤ (δ : ℝ) / 4 := min_le_right _ _
      have hδr_le : 2 * δr ≤ (δ : ℝ) := by linarith
      calc ENNReal.ofReal (2 * ε)
          ≤ ENNReal.ofReal (2 * (ε - δr) + (δ : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal (2 * (ε - δr)) + ENNReal.ofReal (δ : ℝ) :=
            ENNReal.ofReal_add (by linarith [min_le_left (ε / 2) ((δ : ℝ) / 4)]) hδ_pos.le
        _ = ENNReal.ofReal (2 * (ε - δr)) + (δ : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]
    exact hadd.trans (add_le_add hvol_sub le_rfl)

private lemma unitAddCircle_volume_ball_pos (c : UnitAddCircle) {r : ℝ} (hr : 0 < r) :
    (volume : Measure UnitAddCircle) (Metric.ball c r) ≠ 0 := by
  let ε : ℝ := min r (1 / 4 : ℝ)
  have hε0 : 0 < ε := lt_min hr (by norm_num)
  have hε2 : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hsub : Metric.ball c ε ⊆ Metric.ball c r := Metric.ball_subset_ball (min_le_left _ _)
  have hpos : 0 < (volume : Measure UnitAddCircle) (Metric.ball c ε) := by
    rw [unitAddCircle_volume_ball_eq c hε0 hε2, ENNReal.ofReal_pos]
    exact mul_pos two_pos hε0
  exact ne_of_gt (lt_of_lt_of_le hpos (measure_mono hsub))

/-! ### Erratum 1 (`MAIN.tex:135, 139`): Conditioning on `{u > g_q}` vs `{X_n > g_q}` -/

/-- Conditioning on `{_x | g < u} = univ` instead of `{x | g < hittingObservable T x 0 0}` on the
ergodic measure-preserving doubling map `y ↦ 2 • y` on `UnitAddCircle` with `μ = volume`,
`ζ = 0`, `g = 1`, `u = 2` gives `1 - 2 * exp (-3) ≠ 1 - exp (-2)`. -/
theorem erratum_cond_u_gt_threshold :
    let T : UnitAddCircle → UnitAddCircle := fun y ↦ 2 • y
    Ergodic T volume ∧
      MeasurePreserving T volume volume ∧
      (volume : Measure UnitAddCircle) Set.univ = 1 ∧
      (volume : Measure UnitAddCircle) {(0 : UnitAddCircle)} = 0 ∧
      0 < (volume : Measure UnitAddCircle) (Metric.ball (0 : UnitAddCircle) (Real.exp (-1))) ∧
      ((volume[| {_x : UnitAddCircle | (1 : ℝ) < 2}]).real
          {x : UnitAddCircle | hittingObservable T x 0 0 - 1 ≤ 2} ≠
        1 - (volume : Measure UnitAddCircle).real
            (Metric.ball (0 : UnitAddCircle) (Real.exp (-2 - 1))) /
          (volume : Measure UnitAddCircle).real
            (Metric.ball (0 : UnitAddCircle) (Real.exp (-1)))) := by
  intro T
  have herg : Ergodic T volume := AddCircle.ergodic_nsmul (T := (1 : ℝ)) (by norm_num : 1 < 2)
  have hmp : MeasurePreserving T volume volume := herg.toMeasurePreserving
  have huniv : (volume : Measure UnitAddCircle) Set.univ = 1 := unitAddCircle_volume_univ
  have hsing : (volume : Measure UnitAddCircle) {(0 : UnitAddCircle)} = 0 :=
    unitAddCircle_volume_singleton 0
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp1_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, ← one_div, one_div_lt_one_div (Real.exp_pos 1) (by norm_num)]
    exact he_gt2
  have hexp3_lt : Real.exp (-3) < 1 / 2 :=
    (Real.exp_lt_exp.mpr (by norm_num : (-3 : ℝ) < -1)).trans hexp1_lt
  have hball1 :
      (volume : Measure UnitAddCircle) (Metric.ball 0 (Real.exp (-1))) =
        ENNReal.ofReal (2 * Real.exp (-1)) :=
    unitAddCircle_volume_ball_eq 0 (Real.exp_pos _) hexp1_lt
  have hball3 :
      (volume : Measure UnitAddCircle) (Metric.ball 0 (Real.exp (-3))) =
        ENNReal.ofReal (2 * Real.exp (-3)) :=
    unitAddCircle_volume_ball_eq 0 (Real.exp_pos _) hexp3_lt
  have hball1_pos :
      0 < (volume : Measure UnitAddCircle) (Metric.ball (0 : UnitAddCircle) (Real.exp (-1))) := by
    rw [hball1, ENNReal.ofReal_pos]
    exact mul_pos two_pos (Real.exp_pos _)
  refine ⟨herg, hmp, huniv, hsing, hball1_pos, ?_⟩
  have huniv_set : {_x : UnitAddCircle | (1 : ℝ) < 2} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ by norm_num
  have hcond_univ : (volume : Measure UnitAddCircle)[| Set.univ] = volume := by
    rw [ProbabilityTheory.cond, Measure.restrict_univ, unitAddCircle_volume_univ, inv_one,
      one_smul]
  have hae_set : ({x : UnitAddCircle | hittingObservable T x 0 0 - 1 ≤ 2} : Set UnitAddCircle)
      =ᵐ[volume] (Metric.ball (0 : UnitAddCircle) (Real.exp (-3)))ᶜ := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hsing,
      measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hsing⟩
    · by_contra hne
      have hd : dist x (0 : UnitAddCircle) ≠ 0 := fun h ↦ hne (dist_eq_zero.mp h)
      have hgt : (3 : ℝ) < hittingObservable T x 0 0 := by
        simpa [hittingObservable_def, Function.iterate_zero] using
          (hittingObservable_gt_iff_mem_ball (T := T) (x₀ := x) (ζ := 0) (i := 0) hd 3).mpr
            (not_not.mp hx2)
      have hx1' : hittingObservable T x 0 0 - 1 ≤ 2 := hx1
      linarith
    · by_contra hne
      have hd : dist x (0 : UnitAddCircle) ≠ 0 := fun h ↦ hne (dist_eq_zero.mp h)
      have hmem : x ∈ Metric.ball (0 : UnitAddCircle) (Real.exp (-3)) := by
        have hx2' : ¬ (hittingObservable T x 0 0 - 1 ≤ 2) := hx2
        have hlt : 3 < hittingObservable T x 0 0 := by linarith
        simpa [Function.iterate_zero] using
          (hittingObservable_gt_iff_mem_ball (T := T) (x₀ := x) (ζ := 0) (i := 0) hd 3).mp hlt
      exact hx1 hmem
  have hlhs :
      ((volume[| {_x : UnitAddCircle | (1 : ℝ) < 2}]).real
          {x : UnitAddCircle | hittingObservable T x 0 0 - 1 ≤ 2}) =
        1 - 2 * Real.exp (-3) := by
    rw [huniv_set, hcond_univ, Measure.real, measure_congr hae_set,
      measure_compl measurableSet_ball (measure_ne_top volume _), unitAddCircle_volume_univ, hball3]
    have hle1 : ENNReal.ofReal (2 * Real.exp (-3)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_ofReal (by positivity)]
  have hrhs :
      1 - (volume : Measure UnitAddCircle).real
            (Metric.ball (0 : UnitAddCircle) (Real.exp (-2 - 1))) /
          (volume : Measure UnitAddCircle).real
            (Metric.ball (0 : UnitAddCircle) (Real.exp (-1))) =
        1 - Real.exp (-2) := by
    rw [show (-2 - 1 : ℝ) = -3 by ring, Measure.real, Measure.real, hball3, hball1,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have hexp_split : Real.exp (-3) = Real.exp (-2) * Real.exp (-1) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp_split]
    have hexp1_ne : Real.exp (-1) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hexp1_ne]
  rw [hlhs, hrhs]
  have hlt : 2 * Real.exp (-3) < Real.exp (-2) := by
    have hsplit : Real.exp (-2) = Real.exp 1 * Real.exp (-3) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    exact mul_lt_mul_of_pos_right he_gt2 (Real.exp_pos _)
  linarith

/-- For any fixed `u > 0`, conditioning on `{_x | g < u}` gives the empty set for all `g ≥ u`, so
the literal limit as `g → ∞` is `0 ≠ 1 - exp (-u)`. -/
theorem erratum_cond_u_gt_threshold_limit (T : UnitAddCircle → UnitAddCircle) {u : ℝ}
    (hu : 0 < u) :
    Tendsto (fun g : ℝ ↦
        ((volume[| {_x : UnitAddCircle | g < u}]).real
          {x : UnitAddCircle | hittingObservable T x 0 0 - g ≤ u}))
      atTop (𝓝 0) ∧ (0 : ℝ) ≠ 1 - Real.exp (-1 * u) := by
  refine ⟨tendsto_const_nhds.congr' ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop u] with g hg
    have hemp : {_x : UnitAddCircle | g < u} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hx ↦ not_lt.mpr hg hx
    simp [hemp, ProbabilityTheory.cond]
  · intro heq
    have hexp_lt : Real.exp (-1 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith

/-! ### Erratum 2 (`MAIN.tex:179, 185`): Block-maxima scaling and missing `+ log 2` shift -/

private noncomputable def expIIDMeasure (lam : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ expMeasure lam⁻¹)

private lemma expIIDMeasure_isProbability {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (expIIDMeasure lam) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure lam⁻¹) :=
    fun _ ↦ isProbabilityMeasure_expMeasure (inv_pos.mpr hlam)
  dsimp only [expIIDMeasure]
  infer_instance

private lemma iIndepFun_expCoord {lam : ℝ} (hlam : 0 < lam) :
    iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) (expIIDMeasure lam) :=
  @TauCeti.Probability.iIndepFun_eval_infinitePi ℕ (fun _ ↦ ℝ) _
    (fun _ : ℕ ↦ expMeasure lam⁻¹) (fun _ ↦ isProbabilityMeasure_expMeasure (inv_pos.mpr hlam))

private lemma hasLaw_expCoord {lam : ℝ} (hlam : 0 < lam) (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω i) (expMeasure lam⁻¹) (expIIDMeasure lam) := by
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  exact @Measure.infinitePi_map_eval ℕ (fun _ ↦ ℝ) _ (fun _ : ℕ ↦ expMeasure lam⁻¹)
    (fun _ ↦ isProbabilityMeasure_expMeasure (inv_pos.mpr hlam)) i

/-- Normalizing block maxima by `(y + log n) / λ` instead of `λ (y + log n)` drives the
block-maxima probability at `λ = 2, y = 0` to `0 ≠ exp (-exp 0)`. -/
theorem erratum_blockMax_exp_wrong_scale :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure (2 : ℝ)⁻¹)
    let V : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure P ∧
      iIndepFun V P ∧
      (∀ i : ℕ, HasLaw (V i) (expMeasure (2 : ℝ)⁻¹) P) ∧
      Tendsto (fun n : ℕ ↦ P.real {ω | (Finset.range (n + 1)).sup'
          Finset.nonempty_range_add_one (fun i ↦ V i ω) <
            (0 + Real.log (n + 1 : ℕ)) / 2})
        atTop (𝓝 0) ∧
      (0 : ℝ) ≠ Real.exp (-Real.exp 0) := by
  intro P V
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hP : IsProbabilityMeasure P := expIIDMeasure_isProbability h2
  have hind : iIndepFun V P := iIndepFun_expCoord h2
  have hlaw : ∀ i : ℕ, HasLaw (V i) (expMeasure (2 : ℝ)⁻¹) P := fun i ↦ hasLaw_expCoord h2 i
  refine ⟨hP, hind, hlaw, ?_, (Real.exp_pos _).ne⟩
  have hup_lim : Tendsto (fun n : ℕ ↦
      Real.exp (-((n + 1 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)))))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
    have hrpow : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)) ^ (3 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine hrpow.congr fun n ↦ ?_
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    calc ((n + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ)
        = ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + -(1 / 4 : ℝ)) := by norm_num
      _ = ((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_add hpos 1 (-(1 / 4 : ℝ))
      _ = (n + 1 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup_lim
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  let x : ℝ := (0 + Real.log (n + 1 : ℕ)) / 2
  have hx0 : 0 ≤ x := by
    dsimp only [x]
    rw [zero_add]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)) (by norm_num)
  have hle_meas : P.real {ω | (Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one (fun i ↦ V i ω) < x} ≤
      P.real {ω | (Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one (fun i ↦ V i ω) ≤ x} :=
    measureReal_mono (fun _ h ↦ (mem_ofPred_eq.mp h).le)
  have hev : {ω | (Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one (fun i ↦ V i ω) ≤ x} =
      {ω | (Finset.univ.sup' Finset.univ_nonempty fun r : Fin (n + 1) ↦ V r ω) ≤ x} := by
    ext ω
    simp [Finset.sup'_le_iff, Fin.forall_iff]
  have hprob_eq : P.real {ω | (Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one (fun i ↦ V i ω) ≤ x} =
      (expMeanCDF 2 x) ^ (n + 1) := by
    rw [hev, TauCeti.Probability.measureReal_setOf_max_le_iid (hind.precomp Fin.val_injective)
      (fun r : Fin (n + 1) ↦ hlaw r), Fintype.card_fin, expMeanCDF_eq_cdf_expMeasure h2]
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hu_eq : Real.exp (-x / 2) = ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    dsimp only [x]
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1
    ring
  have hcdf_eq : expMeanCDF 2 x = 1 - ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [expMeanCDF_of_nonneg hx0, hu_eq]
  have hcdf_nn : 0 ≤ expMeanCDF 2 x := by
    rw [expMeanCDF_eq_cdf_expMeasure h2]
    exact cdf_nonneg _ _
  have hcdf_le_exp : expMeanCDF 2 x ≤ Real.exp (-(((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)))) := by
    rw [hcdf_eq]
    linarith [Real.add_one_le_exp (-(((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))))]
  calc P.real {ω | (Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one (fun i ↦ V i ω) < x}
      ≤ (expMeanCDF 2 x) ^ (n + 1) := hle_meas.trans_eq hprob_eq
    _ ≤ (Real.exp (-(((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))))) ^ (n + 1) :=
        pow_le_pow_left₀ hcdf_nn hcdf_le_exp _
    _ = Real.exp (-((n + 1 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring

/-- Omitting the `+ log 2` quantile shift for `movingMax` of i.i.d. exponentials gives limit
`exp (-exp (-y))` instead of `exp (-(1/2) * exp (-y))`, even at `λ = 1`. -/
theorem erratum_blockMax_movingMax_missing_log2 (y : ℝ) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure (1 : ℝ)⁻¹)
    let V : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    Tendsto (fun n : ℕ ↦ P.real {ω | (Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one (fun i ↦ movingMax (fun k ↦ V k ω) i) <
          (y + Real.log (n + 1 : ℕ)) / 1})
      atTop (𝓝 (Real.exp (-Real.exp (-y)))) ∧
      Real.exp (-Real.exp (-y)) ≠ Real.exp (-(1 / 2 : ℝ) * Real.exp (-y)) := by
  intro P V
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hlim := tendsto_prob_blockMax_movingMax_exp_same_thresh h1 (iIndepFun_expCoord h1)
    (hasLaw_expCoord h1) y
  refine ⟨hlim.congr fun n ↦ ?_, ?_⟩
  · dsimp only [P, V, expIIDMeasure]
    simp only [one_mul, div_one]
  · intro heq
    have harg := Real.exp_injective heq
    linarith [Real.exp_pos (-y)]

/-! ### Erratum 3 (`MAIN.tex:193–200`): `F_V(y - g_p)` instead of `F_V(y + g_p)` -/

/-- Using `F_V(y - g)` instead of `F_V(y + g)` causes the ratio
`(F_V(y - g) - F_V(g)) / (1 - F_V(g))` to diverge to `-∞` (`atBot`) as `g → ∞`. -/
theorem erratum_pot_exp_minus_thresh {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    Tendsto (fun g : ℝ ↦
        (expMeanCDF lam (y - g) - expMeanCDF lam g) / (1 - expMeanCDF lam g))
      atTop atBot ∧
      ¬ Tendsto (fun g : ℝ ↦
          (expMeanCDF lam (y - g) - expMeanCDF lam g) / (1 - expMeanCDF lam g))
        atTop (𝓝 (1 - Real.exp (-y / lam))) := by
  have hdiv : Tendsto (fun g : ℝ ↦
      (expMeanCDF lam (y - g) - expMeanCDF lam g) / (1 - expMeanCDF lam g))
      atTop atBot := by
    have hbot : Tendsto (fun g : ℝ ↦ 1 - Real.exp (g / lam)) atTop atBot :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atBot
        (tendsto_neg_atTop_atBot.comp
          (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hlam)))).congr
        (fun g ↦ (sub_eq_add_neg (1 : ℝ) (Real.exp (g / lam))).symm)
    refine hbot.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 y)] with g hg
    have hg0 : 0 ≤ g := (le_max_left 0 y).trans hg.le
    have hyg : y - g < 0 := sub_neg.mpr ((le_max_right 0 y).trans_lt hg)
    rw [expMeanCDF_of_neg hyg, expMeanCDF_of_nonneg hg0]
    have hexp_inv : (Real.exp (-g / lam))⁻¹ = Real.exp (g / lam) := by
      rw [← Real.exp_neg, neg_div, neg_neg]
    have hexp_ne : Real.exp (-g / lam) ≠ 0 := (Real.exp_pos _).ne'
    refine (?_ : _ = 1 - Real.exp (g / lam)).symm
    calc (0 - (1 - Real.exp (-g / lam))) / (1 - (1 - Real.exp (-g / lam)))
        = (Real.exp (-g / lam) - 1) / Real.exp (-g / lam) := by ring
      _ = 1 - (Real.exp (-g / lam))⁻¹ := by field_simp [hexp_ne]
      _ = 1 - Real.exp (g / lam) := by rw [hexp_inv]
  exact ⟨hdiv, not_tendsto_nhds_of_tendsto_atBot hdiv _⟩

/-- Using `F_V(y - g)^2` instead of `F_V(y + g)^2` makes the excess ratio strictly negative for
all `g > max 0 y` and diverge away from `1 - exp (-y / λ)`. -/
theorem erratum_pot_movingMax_minus_thresh {lam y : ℝ} (hlam : 0 < lam) (hy : 0 < y) :
    (∀ᶠ g : ℝ in atTop,
      ((expMeanCDF lam (y - g)) ^ 2 - (expMeanCDF lam g) ^ 2) /
        (1 - (expMeanCDF lam g) ^ 2) < 0) ∧
      ¬ Tendsto (fun g : ℝ ↦
          ((expMeanCDF lam (y - g)) ^ 2 - (expMeanCDF lam g) ^ 2) /
            (1 - (expMeanCDF lam g) ^ 2))
        atTop (𝓝 (1 - Real.exp (-y / lam))) := by
  have hev : ∀ᶠ g : ℝ in atTop,
      ((expMeanCDF lam (y - g)) ^ 2 - (expMeanCDF lam g) ^ 2) /
        (1 - (expMeanCDF lam g) ^ 2) < 0 := by
    filter_upwards [eventually_gt_atTop (max 0 y)] with g hg
    have hg0 : 0 < g := (le_max_left 0 y).trans_lt hg
    have hyg : y - g < 0 := sub_neg.mpr ((le_max_right 0 y).trans_lt hg)
    rw [expMeanCDF_of_neg hyg, expMeanCDF_of_nonneg hg0.le]
    have he0 : 0 < Real.exp (-g / lam) := Real.exp_pos _
    have he1 : Real.exp (-g / lam) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hlam)
    have hnum_neg : 0 ^ 2 - (1 - Real.exp (-g / lam)) ^ 2 < 0 := by nlinarith
    have hden_pos : 0 < 1 - (1 - Real.exp (-g / lam)) ^ 2 := by nlinarith
    exact div_neg_of_neg_of_pos hnum_neg hden_pos
  refine ⟨hev, fun hlim ↦ ?_⟩
  have hlim_pos : 0 < 1 - Real.exp (-y / lam) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hlam))
  obtain ⟨g, hneg, hpos⟩ := (hev.and (hlim.eventually (lt_mem_nhds hlim_pos))).exists
  linarith

/-! ### Erratum 4 (`MAIN.tex:227`): Missing exponent `i` in Eq. `(9)` -/

/-- On the finitely supported sequence `s i = (i = 1)`, the series without `3^i` in the
denominator is summable with sum `2 / 3`, whereas `cantorEmbedding s = 2 / 9`. -/
theorem erratum_cantorEmbedding_missing_pow :
    let s : ℕ → Bool := fun i ↦ decide (i = 1)
    Summable (fun i : ℕ ↦ (if s i then (2 : ℝ) else 0) / 3) ∧
      (∑' i : ℕ, (if s i then (2 : ℝ) else 0) / 3) ≠ cantorEmbedding s := by
  intro s
  have hfun : (fun i : ℕ ↦ (if s i then (2 : ℝ) else 0) / 3) =
      fun i ↦ if i = 1 then (2 / 3 : ℝ) else 0 := by
    ext i
    by_cases hi : i = 1 <;> simp [s, hi]
  have hs_emb : (fun i : ℕ ↦ (if s i then (2 : ℝ) else 0) / (3 : ℝ) ^ (i + 1)) =
      fun i ↦ if i = 1 then (2 / 9 : ℝ) else 0 := by
    ext i
    by_cases hi : i = 1 <;> simp [s, hi]; norm_num
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact summable_of_ne_finset_zero (s := {1}) fun i hi ↦ by
      simp only [Finset.mem_singleton] at hi
      simp [hi]
  · rw [hfun, tsum_ite_eq, cantorEmbedding_eq_tsum, hs_emb, tsum_ite_eq]
    norm_num

/-- On the constant-`true` sequence, the unindexed series `∑ 2 / 3` is not summable. -/
theorem erratum_cantorEmbedding_const_not_summable :
    ¬ Summable (fun _ : ℕ ↦ (2 : ℝ) / 3) := by
  intro h
  have hlim := h.tendsto_atTop_zero
  have hne : (2 / 3 : ℝ) ≠ 0 := by norm_num
  exact hne (tendsto_nhds_unique tendsto_const_nhds hlim)

/-! ### Erratum 5 (`MAIN.tex:242`): Replacing `C(x)` by `C(x) + 1` in the ball-measure formula -/

/-- At `ζ = 1 / 3 ∈ cantorSet`, `N = 0`, `r = 5 / 6`, we have `r ≥ 2 / 3^{N+1}` and
`x = 3^{N+1} (r - 3^{-(N+1)} - |ζ - x_e|) = 3 / 2 ≥ 1`, yet replacing `C(x)` by `C(x) + 1` gives
`3 / 2 ≠ 1 = μ_C(B_{5/6}(1/3))`. -/
theorem erratum_cantorBall_add_one_when_ge_one :
    let ζ : ℝ := 1 / 3
    ∃ hζ : ζ ∈ cantorSet,
      2 * ((3 : ℝ) ^ (0 + 1))⁻¹ ≤ (5 / 6 : ℝ) ∧
      (5 / 6 : ℝ) < ((3 : ℝ) ^ 0)⁻¹ ∧
      1 ≤ (3 : ℝ) ^ (0 + 1) * ((5 / 6 : ℝ) - ((3 : ℝ) ^ (0 + 1))⁻¹ -
        |ζ - cantorSiblingEndpoint 0 hζ|) ∧
      ((2 : ℝ) ^ (0 + 1))⁻¹ * (1 + (TauCeti.cantorFunction ((3 : ℝ) ^ (0 + 1) *
        ((5 / 6 : ℝ) - ((3 : ℝ) ^ (0 + 1))⁻¹ - |ζ - cantorSiblingEndpoint 0 hζ|)) + 1)) ≠
        cantorBernoulliMeasure.real (Metric.ball ζ (5 / 6)) := by
  intro ζ
  let w : Fin 1 → Bool := fun _ ↦ false
  have hζ_eq : ζ = cantorWordVal w + ((3 : ℝ) ^ 1)⁻¹ := by
    simp [ζ, w, cantorWordVal_def]
  have hζ : ζ ∈ cantorSet := hζ_eq ▸ cantorWordVal_add_inv_pow_mem_cantorSet w
  have hd0 : cantorSetEquivNatToBool ⟨ζ, hζ⟩ 0 = false := by
    by_contra htrue
    have hd_t : cantorSetEquivNatToBool ⟨ζ, hζ⟩ 0 = true := Bool.eq_true_of_ne_false htrue
    have hmem := mem_cantorCylinder_cantorPrefix hζ 1
    rw [cantorCylinder_def, cantorWordVal_def, mem_Icc, Fin.sum_univ_one] at hmem
    have hp0 : cantorPrefix (n := 1) hζ 0 = true := by
      simpa [cantorPrefix_apply] using hd_t
    rw [hp0] at hmem
    norm_num [ζ] at hmem
  have hxe : cantorSiblingEndpoint 0 hζ = 1 / 3 := by
    rw [cantorSiblingEndpoint_of_false hζ hd0]
    simp
  have harg : (3 : ℝ) ^ (0 + 1) *
      ((5 / 6 : ℝ) - ((3 : ℝ) ^ (0 + 1))⁻¹ - |ζ - cantorSiblingEndpoint 0 hζ|) = 3 / 2 := by
    rw [hxe]
    norm_num [ζ]
  have hball : cantorBernoulliMeasure.real (Metric.ball ζ (5 / 6)) = 1 := by
    rw [cantorBernoulliMeasureReal_ball_eq_cantorFunction (N := 0) hζ (by norm_num) (by norm_num),
      harg, TauCeti.cantorFunction_of_one_le (by norm_num)]
    norm_num
  refine ⟨hζ, by norm_num, by norm_num, by rw [harg]; norm_num, ?_⟩
  rw [harg, TauCeti.cantorFunction_of_one_le (by norm_num), hball]
  norm_num

/-! ### Erratum 6 (`MAIN.tex:246–251`): `b = 1/3` ball ratio is not identically `1/2` -/

/-- At `ζ = 1 / 3 ∈ cantorSet` and `r = 1 / 2`, the ratio
`μ_C(B_{(1/3) r}(ζ)) / μ_C(B_r(ζ))` equals `1 / 3 ≠ 1 / 2`. -/
theorem erratum_cantorBall_div_three_ne_half :
    (1 / 3 : ℝ) ∈ cantorSet ∧
      cantorBernoulliMeasure.real (Metric.ball (1 / 3 : ℝ) ((1 / 3 : ℝ) * (1 / 2))) /
        cantorBernoulliMeasure.real (Metric.ball (1 / 3 : ℝ) (1 / 2)) = 1 / 3 ∧
      (1 / 3 : ℝ) ≠ 1 / 2 := by
  let w : Fin 1 → Bool := fun _ ↦ false
  have hζ_mem : (1 / 3 : ℝ) ∈ cantorSet := by
    simpa [w, cantorWordVal_def] using cantorWordVal_add_inv_pow_mem_cantorSet w
  have hc13 : TauCeti.cantorFunction (1 / 3 : ℝ) = 1 / 2 := by
    simpa [w, cantorWordVal_def, dyadicWordVal_def] using cantorFunction_cantorWordVal_add_inv_pow w
  have hc23 : TauCeti.cantorFunction (2 / 3 : ℝ) = 1 / 2 := by
    let wt : Fin 1 → Bool := fun _ ↦ true
    simpa [wt, cantorWordVal_def, dyadicWordVal_def] using cantorFunction_cantorWordVal wt
  have hc12 : TauCeti.cantorFunction (1 / 2 : ℝ) = 1 / 2 := by
    have hle : TauCeti.cantorFunction (1 / 3 : ℝ) ≤ TauCeti.cantorFunction (1 / 2 : ℝ) :=
      TauCeti.monotone_cantorFunction (by norm_num)
    have hge : TauCeti.cantorFunction (1 / 2 : ℝ) ≤ TauCeti.cantorFunction (2 / 3 : ℝ) :=
      TauCeti.monotone_cantorFunction (by norm_num)
    linarith
  have hc16 : TauCeti.cantorFunction (1 / 6 : ℝ) = 1 / 4 := by
    have hsc := cantorFunction_cylinder_scale w (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hw0 : cantorWordVal w = 0 := by simp [w, cantorWordVal_def]
    have hdw0 : dyadicWordVal w = 0 := by simp [w, dyadicWordVal_def]
    rw [hw0, hdw0, hc12] at hsc
    norm_num at hsc
    exact hsc
  have hc56 : TauCeti.cantorFunction (5 / 6 : ℝ) = 3 / 4 := by
    rw [show (5 / 6 : ℝ) = 1 - 1 / 6 by norm_num, cantorFunction_one_sub, hc16]
    norm_num
  have hb1 : cantorBernoulliMeasure.real (Metric.ball (1 / 3 : ℝ) ((1 / 3 : ℝ) * (1 / 2))) =
      1 / 4 := by
    rw [show (1 / 3 : ℝ) * (1 / 2) = 1 / 6 by norm_num,
      cantorBernoulliMeasureReal_ball_eq (by norm_num : (0 : ℝ) < 1 / 6),
      show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by norm_num,
      show (1 / 3 : ℝ) - 1 / 6 = 1 / 6 by norm_num, hc12, hc16]
    norm_num
  have hb2 : cantorBernoulliMeasure.real (Metric.ball (1 / 3 : ℝ) (1 / 2)) = 3 / 4 := by
    rw [cantorBernoulliMeasureReal_ball_eq (by norm_num : (0 : ℝ) < 1 / 2),
      show (1 / 3 : ℝ) + 1 / 2 = 5 / 6 by norm_num,
      show (1 / 3 : ℝ) - 1 / 2 = -(1 / 6) by norm_num,
      hc56, TauCeti.cantorFunction_of_nonpos (by norm_num)]
    norm_num
  refine ⟨hζ_mem, ?_, by norm_num⟩
  rw [hb1, hb2]
  norm_num

/-! ### Erratum 7 (`MAIN.tex:285`): `fatCantorSet` has no isolated points -/

/-- `fatCantorSet` is closed with empty interior (nowhere dense) and has *no* isolated points —
every `x ∈ fatCantorSet` is a limit point of `fatCantorSet`. -/
theorem erratum_fatCantor_no_isolated_points :
    interior (closure fatCantorSet) = ∅ ∧
      IsClosed fatCantorSet ∧
      ∀ x ∈ fatCantorSet, ∀ ε : ℝ, 0 < ε →
        ∃ y ∈ fatCantorSet, y ≠ x ∧ dist y x < ε := by
  refine ⟨?_, isClosed_fatCantorSet, fun x hx ε hε ↦ ?_⟩
  · rw [isClosed_fatCantorSet.closure_eq, interior_fatCantorSet_eq_empty]
  · rw [← range_fatCantorCode, mem_range] at hx
    obtain ⟨α, rfl⟩ := hx
    obtain ⟨n, hn⟩ := (tendsto_fatCantorCylLen.eventually (gt_mem_nhds hε)).exists
    let β : ℕ → Bool := fun k ↦ if k = n then !(α n) else α k
    refine ⟨fatCantorCode β, range_fatCantorCode ▸ mem_range_self β, fun heq ↦ ?_, ?_⟩
    · have hfun := injective_fatCantorCode heq
      have hn_eq := congrFun hfun n
      simp [β] at hn_eq
    · let w : List Bool := List.ofFn fun i : Fin n ↦ α i
      have hw_eq : (List.ofFn fun i : Fin n ↦ β i) = w := by
        refine List.ext_getElem (by simp [w]) fun i hi _ ↦ ?_
        have hin : i < n := by simpa [w] using hi
        simp [w, β, hin.ne]
      have hx_mem := fatCantorCode_mem_fatCantorCylinder_prefix α n
      have hy_mem := fatCantorCode_mem_fatCantorCylinder_prefix β n
      rw [hw_eq] at hy_mem
      rw [fatCantorCylinder_def, List.length_ofFn, mem_Icc] at hx_mem hy_mem
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy_mem.1, hx_mem.2, hn], by linarith [hy_mem.2, hx_mem.1, hn]⟩

/-! ### Erratum 8 (`MAIN.tex:367–369`): Open disk `|v| < 1` vs compact solid torus -/

/-- `solenoidTorus` contains boundary points with `‖v‖ = 1`, and the open-disk torus
`{p | ‖p.2‖ < 1}` is not compact (whereas `isCompact_solenoidTorus` holds). -/
theorem erratum_solenoidTorus_boundary_and_noncompact :
    ((0 : AddCircle (2 * Real.pi)), (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))) ∈
        solenoidTorus ∧
      ¬ ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ < 1 ∧
      ¬ IsCompact
          {p : AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2) | ‖p.2‖ < 1} := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [solenoidTorus_def, mem_prod]
    refine ⟨mem_univ _, ?_⟩
    rw [solenoidDisk_def, mem_closedBall, dist_zero_right, he₀_norm]
  · rw [he₀_norm]
    norm_num
  · intro hcomp
    have hball_comp : IsCompact (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      have himg : Prod.snd ''
          {p : AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2) | ‖p.2‖ < 1} =
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        ext v
        simp only [mem_image, mem_ofPred_eq, Metric.mem_ball, dist_zero_right, Prod.exists,
          exists_eq_right]
        exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨0, hv⟩⟩
      rw [← himg]
      exact hcomp.image continuous_snd
    have hclosed : IsClosed (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      hball_comp.isClosed
    have hcl : e₀ ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := 1 - min (1 / 2) (ε / 2)
      let v : EuclideanSpace ℝ (Fin 2) := t • e₀
      refine ⟨v, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by
            have := min_le_left (1 / 2 : ℝ) (ε / 2)
            dsimp only [t]
            linarith), he₀_norm, mul_one]
        have hm_pos : 0 < min (1 / 2 : ℝ) (ε / 2) := lt_min (by norm_num) (half_pos hε)
        dsimp only [t]
        linarith
      · rw [dist_eq_norm, show e₀ - v = min (1 / 2 : ℝ) (ε / 2) • e₀ by dsimp only [v, t]; module,
          norm_smul, Real.norm_of_nonneg (le_min (by norm_num) (half_pos hε).le), he₀_norm, mul_one]
        exact (min_le_right _ _).trans_lt (half_lt_self hε)
    rw [hclosed.closure_eq, Metric.mem_ball, dist_zero_right, he₀_norm] at hcl
    linarith

/-! ### Erratum 9 (`MAIN.tex:579, 593–594`): Appendix B indexing and unit-vector angle -/

/-- The index block `{a_i, ..., a_j}` for `i = j = 1` has cardinality `2 ≠ 2^{1 - 1}`. -/
theorem erratum_solenoid_gamma_card :
    Fintype.card (Set.Icc (1 : ℕ) 1 → Fin 2) = 2 ∧
      Fintype.card (Set.Icc (1 : ℕ) 1 → Fin 2) ≠ 2 ^ (1 - 1) := by
  have hcard : Fintype.card (Set.Icc (1 : ℕ) 1 → Fin 2) = 2 := by
    simp
  exact ⟨hcard, by rw [hcard]; norm_num⟩

/-- At `k = 2, j = 1, φ_k = 0, a₁ = 0, a₂ = 1`, the mis-indexed angle
`φ_k / 2^{k-j} + ∑_{i=j}^{k-1} a_i π / 2^{i-1}` gives unit vector `(1, 0)`, whereas
`solenoidBackAngle` gives `φ₀ = π / 2` and unit vector `(0, 1)`. -/
theorem erratum_solenoid_unitVec_formula :
    let aBits : ℕ → Fin 2 := fun n ↦ if n = 2 then 1 else 0
    let literalAngle : ℝ :=
      0 / (2 : ℝ) ^ (2 - 1) +
        ∑ i ∈ Finset.Icc 1 (2 - 1), ((aBits i : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ (i - 1)
    solenoidUnitVec (literalAngle : AddCircle (2 * Real.pi)) = WithLp.toLp 2 ![1, 0] ∧
      solenoidUnitVec (solenoidBackAngle 0 aBits 2 0 : AddCircle (2 * Real.pi)) =
        WithLp.toLp 2 ![0, 1] ∧
      solenoidUnitVec (literalAngle : AddCircle (2 * Real.pi)) ≠
        solenoidUnitVec (solenoidBackAngle 0 aBits 2 0 : AddCircle (2 * Real.pi)) := by
  intro aBits literalAngle
  have hlit : literalAngle = 0 := by
    simp [literalAngle, aBits]
  have hback : solenoidBackAngle 0 aBits 2 0 = Real.pi / 2 := by
    rw [solenoidBackAngle_zero]
    simp [aBits, Finset.sum_range_succ, mul_comm]
  have h1 : solenoidUnitVec (literalAngle : AddCircle (2 * Real.pi)) =
      WithLp.toLp 2 ![1, 0] := by
    rw [hlit, solenoidUnitVec_coe, Real.cos_zero, Real.sin_zero]
  have h2 : solenoidUnitVec (solenoidBackAngle 0 aBits 2 0 : AddCircle (2 * Real.pi)) =
      WithLp.toLp 2 ![0, 1] := by
    rw [hback, solenoidUnitVec_coe, Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  rw [h1, h2] at heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  norm_num at h0

/-! ### Erratum 10 (`MAIN.tex:601–603`): Missing square inside Eq. `(B3)` -/

/-- Literal unsquared Cantor-comb term `sqrt(r^2 - ‖v* - v‖)` when `‖v* - v‖ ≤ r^2` and `0`
otherwise. -/
@[expose]
noncomputable def solenoidCombTermUnsquared (r : ℝ) (vStar v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if dist vStar v ≤ r ^ 2 then Real.sqrt (r ^ 2 - dist vStar v) else 0

/-- Definitional unfolding of `solenoidCombTermUnsquared`. -/
lemma solenoidCombTermUnsquared_def (r : ℝ) (vStar v : EuclideanSpace ℝ (Fin 2)) :
    solenoidCombTermUnsquared r vStar v =
      if dist vStar v ≤ r ^ 2 then Real.sqrt (r ^ 2 - dist vStar v) else 0 :=
  rfl

/-- Literal unsquared Cantor-comb sum over `γ : Fin k → Fin 2`. -/
@[expose]
noncomputable def solenoidCombMeasureUnsquared (a : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2))
    (φk : ℝ) (k : ℕ) (γStar : Fin k → Fin 2) (r : ℝ) : ℝ :=
  (1 / ((2 : ℝ) ^ k * Real.pi)) *
    ∑ γ : Fin k → Fin 2,
      solenoidCombTermUnsquared r (solenoidBranchPoint a v₀ φk γStar)
        (solenoidBranchPoint a v₀ φk γ)

/-- Definitional unfolding of `solenoidCombMeasureUnsquared`. -/
lemma solenoidCombMeasureUnsquared_def (a : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2))
    (φk : ℝ) (k : ℕ) (γStar : Fin k → Fin 2) (r : ℝ) :
    solenoidCombMeasureUnsquared a v₀ φk k γStar r =
      (1 / ((2 : ℝ) ^ k * Real.pi)) *
        ∑ γ : Fin k → Fin 2,
          solenoidCombTermUnsquared r (solenoidBranchPoint a v₀ φk γStar)
            (solenoidBranchPoint a v₀ φk γ) :=
  rfl

/-- At `a = solenoidDefaultA = 0.076`, `k = 2`, `v₀ = 0`, `φk = 0`, `γStar = fun _ ↦ 0`,
`r = √2 * a`, the literal unsquared formula drops the closest sibling branch (`r^2 = 2a^2 < a`),
disagreeing with both `solenoidCombMeasure` and the dip ratio `1 / (2 + √2) < 1 / 2`. -/
theorem erratum_solenoidCombMeasure_missing_sq :
    let γStar : Fin 2 → Fin 2 := fun _ ↦ 0
    let r : ℝ := Real.sqrt 2 * solenoidDefaultA
    solenoidCombMeasureUnsquared solenoidDefaultA 0 0 2 γStar r =
        r / ((2 : ℝ) ^ 2 * Real.pi) ∧
      solenoidCombMeasure solenoidDefaultA 0 0 2 γStar r =
        (r + solenoidDefaultA) / ((2 : ℝ) ^ 2 * Real.pi) ∧
      solenoidCombMeasureUnsquared solenoidDefaultA 0 0 2 γStar r ≠
        solenoidCombMeasure solenoidDefaultA 0 0 2 γStar r ∧
      solenoidCombMeasureUnsquared solenoidDefaultA 0 0 2 γStar (r / 2) /
          solenoidCombMeasureUnsquared solenoidDefaultA 0 0 2 γStar r = 1 / 2 ∧
      solenoidCombMeasure solenoidDefaultA 0 0 2 γStar (r / 2) /
          solenoidCombMeasure solenoidDefaultA 0 0 2 γStar r < 1 / 2 := by
  intro γStar r
  have ha0 : (0 : ℝ) < solenoidDefaultA := by rw [solenoidDefaultA_def]; norm_num
  have ha4 : solenoidDefaultA < 1 / 4 := by rw [solenoidDefaultA_def]; norm_num
  have hr_sq : r ^ 2 = 2 * solenoidDefaultA ^ 2 := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hsq_lt_a : r ^ 2 < solenoidDefaultA := by
    rw [hr_sq, solenoidDefaultA_def]
    norm_num
  have hhalf_sq_lt_a : (r / 2) ^ 2 < solenoidDefaultA := by
    rw [div_pow, hr_sq, solenoidDefaultA_def]
    norm_num
  have hk : (0 : ℕ) < 2 := by norm_num
  have hunsquared_eq : ∀ s : ℝ, 0 ≤ s → s ^ 2 < solenoidDefaultA →
      solenoidCombMeasureUnsquared solenoidDefaultA 0 0 2 γStar s =
        s / ((2 : ℝ) ^ 2 * Real.pi) := by
    intro s hs0 hs_sq
    rw [solenoidCombMeasureUnsquared_def]
    have hsum :
        ∑ γ : Fin 2 → Fin 2,
            solenoidCombTermUnsquared s (solenoidBranchPoint solenoidDefaultA 0 0 γStar)
              (solenoidBranchPoint solenoidDefaultA 0 0 γ) =
          solenoidCombTermUnsquared s (solenoidBranchPoint solenoidDefaultA 0 0 γStar)
            (solenoidBranchPoint solenoidDefaultA 0 0 γStar) := by
      refine Finset.sum_eq_single γStar (fun γ _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      rw [solenoidCombTermUnsquared_def]
      split_ifs with hle
      · exfalso
        by_cases hsib : γ = solenoidSibling hk γStar
        · rw [hsib, dist_solenoidBranchPoint_sibling ha0.le 0 0 hk γStar, pow_one] at hle
          linarith
        · have hgt := dist_solenoidBranchPoint_other_gt ha0 ha4 0 0 hk hne hsib
          rw [pow_one] at hgt
          linarith
      · rfl
    rw [hsum, solenoidCombTermUnsquared_def, dist_self,
      ite_eq_left_iff.mpr (fun h ↦ absurd (sq_nonneg s) h), sub_zero, Real.sqrt_sq hs0]
    ring
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hu1 := hunsquared_eq r hr_pos.le hsq_lt_a
  have hu2 := hunsquared_eq (r / 2) (by positivity) hhalf_sq_lt_a
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have htrue := solenoidCombMeasure_eq_two_branch ha0 ha4 0 0 hk γStar (r := r)
    (by dsimp only [r]; rw [pow_one]; nlinarith)
    (by dsimp only [r]; rw [pow_one]; nlinarith)
  rw [pow_one, show r ^ 2 - solenoidDefaultA ^ 2 = solenoidDefaultA ^ 2 by
      rw [hr_sq]; ring, Real.sqrt_sq ha0.le] at htrue
  have hdip := solenoidCombMeasure_half_ratio_lt_half ha0 ha4 0 0 hk γStar
  refine ⟨hu1, htrue, ?_, ?_, by simpa [r] using hdip.2⟩
  · rw [hu1, htrue]
    intro heq
    have hden : (2 : ℝ) ^ 2 * Real.pi ≠ 0 := by positivity
    have hnum := congrArg (fun x ↦ x * ((2 : ℝ) ^ 2 * Real.pi)) heq
    field_simp [hden] at hnum
    linarith
  · rw [hu2, hu1]
    have hden : (2 : ℝ) ^ 2 * Real.pi ≠ 0 := by positivity
    field_simp [hden, hr_pos.ne']

/-! ### Joint non-vacuity witnesses across sections -/

/-- Joint non-vacuity witness for the general observable framework: the ergodic doubling map
`y ↦ 2 • y` on `UnitAddCircle` with `volume` preserves `volume`, satisfies
`cond_hittingObservable_sub_le`, has local dimension `1`, is regularly varying with index `1`, and
satisfies `tendsto_exceedanceCDF_exponential` and `tendsto_cond_hittingObservable_exponential`. -/
theorem nonvacuity_unitAddCircle_doubling :
    let T : UnitAddCircle → UnitAddCircle := fun y ↦ 2 • y
    Ergodic T volume ∧
      MeasurePreserving T volume volume ∧
      (volume : Measure UnitAddCircle) Set.univ = 1 ∧
      (volume : Measure UnitAddCircle) {(0 : UnitAddCircle)} = 0 ∧
      HasLocalDimensionAt (volume : Measure UnitAddCircle) 0 1 ∧
      IsRegularlyVaryingMeasureAt (volume : Measure UnitAddCircle) 0 1 ∧
      (∀ (i : ℕ) (g : ℝ) {u : ℝ}, 0 ≤ u →
        ((volume : Measure UnitAddCircle)[| {x | g < hittingObservable T x 0 i}]).real
            {x | hittingObservable T x 0 i - g ≤ u} =
          1 - (volume : Measure UnitAddCircle).real (Metric.ball 0 (Real.exp (-u - g))) /
            (volume : Measure UnitAddCircle).real (Metric.ball 0 (Real.exp (-g)))) ∧
      (∀ (i : ℕ) {u : ℝ}, 0 ≤ u →
        Tendsto (fun g : ℝ ↦
            ((volume : Measure UnitAddCircle)[| {x | g < hittingObservable T x 0 i}]).real
              {x | hittingObservable T x 0 i - g ≤ u})
          atTop (𝓝 (1 - Real.exp (-1 * u)))) := by
  intro T
  have herg : Ergodic T volume := AddCircle.ergodic_nsmul (T := (1 : ℝ)) (by norm_num : 1 < 2)
  have hmp : MeasurePreserving T volume volume := herg.toMeasurePreserving
  have huniv : (volume : Measure UnitAddCircle) Set.univ = 1 := unitAddCircle_volume_univ
  have hsing : (volume : Measure UnitAddCircle) {(0 : UnitAddCircle)} = 0 :=
    unitAddCircle_volume_singleton 0
  have hrv : IsRegularlyVaryingMeasureAt (volume : Measure UnitAddCircle) 0 1 := by
    rw [isRegularlyVaryingMeasureAt_def]
    refine ⟨?_, fun b hb0 hb1 ↦ (tendsto_const_nhds (x := b ^ (1 : ℝ))).congr' ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r ⟨hr0, hr2⟩
      rw [Measure.real, unitAddCircle_volume_ball_eq 0 hr0 hr2,
        ENNReal.toReal_ofReal (by positivity)]
      positivity
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r ⟨hr0, hr2⟩
      have hbr0 : 0 < b * r := mul_pos hb0 hr0
      have hbr2 : b * r < 1 / 2 := (mul_le_of_le_one_left hr0.le hb1).trans_lt hr2
      rw [Measure.real, Measure.real, unitAddCircle_volume_ball_eq 0 hbr0 hbr2,
        unitAddCircle_volume_ball_eq 0 hr0 hr2, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity), Real.rpow_one]
      field_simp [hr0.ne']
  have hdim : HasLocalDimensionAt (volume : Measure UnitAddCircle) 0 1 :=
    hasLocalDimensionAt_of_isRegularlyVaryingMeasureAt hrv
  exact ⟨herg, hmp, huniv, hsing, hdim, hrv,
    fun i g _ hu ↦ cond_hittingObservable_sub_le hmp hsing i g hu
      (unitAddCircle_volume_ball_pos 0 (Real.exp_pos _)),
    fun i _ hu ↦ tendsto_cond_hittingObservable_exponential hmp hsing hrv i hu⟩

/-- Joint non-vacuity witness for the moving-maximum process: the concrete i.i.d. exponential
product space `(ℕ → ℝ, Measure.infinitePi (fun _ ↦ expMeasure 1⁻¹))` jointly satisfies
`hasExtremalIndex_movingMax_exp`, `tendsto_prob_blockMax_movingMax_exp_quantile`, and
`tendsto_prob_pot_movingMax_exp`. -/
theorem nonvacuity_expIID_movingMax :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure (1 : ℝ)⁻¹)
    let V : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure P ∧
      iIndepFun V P ∧
      (∀ i : ℕ, HasLaw (V i) (expMeasure (1 : ℝ)⁻¹) P) ∧
      HasExtremalIndex (fun i ω ↦ movingMax (fun k ↦ V k ω) i) P
        ((Measure.pi fun _ : Fin 2 ↦ expMeasure (1 : ℝ)⁻¹).map (fun p ↦ max (p 0) (p 1)))
        (1 / 2) ∧
      (∀ y : ℝ, Tendsto (fun n : ℕ ↦ P.real {ω | (Finset.range (n + 1)).sup'
          Finset.nonempty_range_add_one (fun i ↦ movingMax (fun k ↦ V k ω) i) <
            1 * (y + Real.log (2 * (n + 1 : ℕ)))})
        atTop (𝓝 (Real.exp (-(1 / 2 : ℝ) * Real.exp (-y))))) ∧
      (∀ (n : ℕ) {y : ℝ}, 0 ≤ y →
        Tendsto (fun g : ℝ ↦
            (P[| {ω | g < movingMax (fun k ↦ V k ω) n}]).real
              {ω | movingMax (fun k ↦ V k ω) n - g ≤ y})
          atTop (𝓝 (1 - Real.exp (-y / 1)))) := by
  intro P V
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hP : IsProbabilityMeasure P := expIIDMeasure_isProbability h1
  have hind : iIndepFun V P := iIndepFun_expCoord h1
  have hlaw : ∀ i : ℕ, HasLaw (V i) (expMeasure (1 : ℝ)⁻¹) P := fun i ↦ hasLaw_expCoord h1 i
  exact ⟨hP, hind, hlaw, hasExtremalIndex_movingMax_exp h1 hind hlaw,
    fun y ↦ tendsto_prob_blockMax_movingMax_exp_quantile h1 hind hlaw y,
    fun n _ hy ↦ tendsto_prob_pot_movingMax_exp h1 hind hlaw n hy⟩

/-- Joint non-vacuity witness for Cantor and fat-Cantor systems: exhibits `0 ∈ cantorSet` with
local dimension `cantorDim` and no regular variation, `0 ∈ selfSimilarCantorSet (1/5)` with zero
Lebesgue measure and no regular variation for `(1/3, 2/3)`-Bernoulli measure, and an inhabited
point `x ∈ fatCantorSet` with regular variation index `1` and local dimension `1`. -/
theorem nonvacuity_cantor_and_fatCantor :
    ((0 : ℝ) ∈ cantorSet ∧
      HasLocalDimensionAt cantorBernoulliMeasure 0 cantorDim ∧
      ∀ γ : ℝ, ¬ IsRegularlyVaryingMeasureAt cantorBernoulliMeasure 0 γ) ∧
    (volume (selfSimilarCantorSet (1 / 5 : ℝ)) = 0 ∧
      (0 : ℝ) ∈ selfSimilarCantorSet (1 / 5 : ℝ) ∧
      ∀ γ : ℝ, ¬ IsRegularlyVaryingMeasureAt (selfSimilarCantorMeasure (1 / 5 : ℝ) (3⁻¹ : ℝ≥0))
        0 γ) ∧
    (∃ x ∈ fatCantorSet,
      IsRegularlyVaryingMeasureAt fatCantorBernoulliMeasure x 1 ∧
      HasLocalDimensionAt fatCantorBernoulliMeasure x 1 ∧
      lowerLocalDim fatCantorBernoulliMeasure x = 1) := by
  have h0_mem5 : (0 : ℝ) ∈ selfSimilarCantorSet (1 / 5 : ℝ) :=
    ⟨fun _ ↦ false, by simp [selfSimilarCantorEmbedding_def]⟩
  refine ⟨⟨zero_mem_cantorSet,
      hasLocalDimensionAt_cantorBernoulliMeasure zero_mem_cantorSet,
      not_isRegularlyVaryingMeasureAt_cantorBernoulliMeasure zero_mem_cantorSet⟩,
    ⟨volume_selfSimilarCantorSet_eq_zero (by norm_num) (by norm_num), h0_mem5,
      not_isRegularlyVaryingMeasureAt_selfSimilarCantorMeasure (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) h0_mem5⟩, ?_⟩
  have hae_mem : ∀ᵐ x ∂fatCantorBernoulliMeasure, x ∈ fatCantorSet := by
    rw [fatCantorBernoulliMeasure_eq_inv_volume_smul_restrict]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_fatCantorSet) _
  obtain ⟨x, hxA, hrv, hdim, hlow⟩ :=
    (hae_mem.and (ae_isRegularlyVaryingMeasureAt_fatCantorBernoulliMeasure.and
      (ae_hasLocalDimensionAt_fatCantorBernoulliMeasure.and
        ae_lowerLocalDim_fatCantorBernoulliMeasure))).exists
  exact ⟨x, hxA, hrv, hdim, hlow⟩

/-- Joint non-vacuity witness for parallel-lines and Smale--Williams solenoid attractors: exhibits
`parallelLinesMeasure 1` satisfying both local regular variation and the macroscopic dip `< 1/3`,
and `solenoidAttractor solenoidDefaultA` with Hausdorff and upper box dimension
`solenoidDim solenoidDefaultA`, exact local dimension everywhere, and no regular variation. -/
theorem nonvacuity_parallelLines_and_solenoid :
    (HasLocalDimensionAt (parallelLinesMeasure 1) 0 1 ∧
      IsRegularlyVaryingMeasureAt (parallelLinesMeasure 1) 0 1 ∧
      (parallelLinesMeasure 1).real (Metric.ball 0 (Real.sqrt 2 * 1 / 2)) /
        (parallelLinesMeasure 1).real (Metric.ball 0 (Real.sqrt 2 * 1)) < 1 / 3 ∧
      Tendsto (fun r : ℝ ↦ (parallelLinesMeasure 1).real (Metric.ball 0 (r / 2)) /
          (parallelLinesMeasure 1).real (Metric.ball 0 r)) atTop (𝓝 (1 / 2))) ∧
    (dimH (solenoidAttractor solenoidDefaultA) =
        ENNReal.ofReal (solenoidDim solenoidDefaultA) ∧
      Metric.upperBoxDim (solenoidAttractor solenoidDefaultA) =
        ENNReal.ofReal (solenoidDim solenoidDefaultA) ∧
      solenoidEmbed solenoidDefaultA 0 ∈ solenoidAttractor solenoidDefaultA ∧
      HasLocalDimensionAt (solenoidMeasure solenoidDefaultA)
        (solenoidEmbed solenoidDefaultA 0) (solenoidDim solenoidDefaultA) ∧
      ∀ γ : ℝ, ¬ IsRegularlyVaryingMeasureAt (solenoidMeasure solenoidDefaultA)
        (solenoidEmbed solenoidDefaultA 0) γ) := by
  have ha0 : (0 : ℝ) < solenoidDefaultA := by rw [solenoidDefaultA_def]; norm_num
  have ha4 : solenoidDefaultA < 1 / 4 := by rw [solenoidDefaultA_def]; norm_num
  have hmem : solenoidEmbed solenoidDefaultA 0 ∈ solenoidAttractor solenoidDefaultA := by
    rw [← range_solenoidEmbed ha0 ha4]
    exact mem_range_self 0
  exact ⟨⟨hasLocalDimensionAt_parallelLinesMeasure zero_lt_one,
      isRegularlyVaryingMeasureAt_parallelLinesMeasure zero_lt_one,
      parallelLinesMeasure_ball_ratio_sqrtTwo_mul_lt_one_third zero_lt_one,
      tendsto_parallelLinesMeasure_ball_ratio_atTop 1⟩,
    ⟨dimH_solenoidAttractor ha0 ha4,
      upperBoxDim_solenoidAttractor ha0 ha4,
      hmem,
      hasLocalDimensionAt_solenoidMeasure ha0 ha4 hmem,
      not_isRegularlyVaryingMeasureAt_solenoidMeasure ha0 ha4 hmem⟩⟩

/-- Joint non-vacuity witness for continuous-time ODE systems and empirical correlation sums:
exercises `sqrtQuantile`, `meanClusterDuration`, Lorenz 63 global forward ODE trapping and
divergence at classical parameters, 4D Lorenz 96 advection orthogonality and global trapping,
Hénon–Heiles energy conservation and sub-escape initial condition, and correlation-sum
local-dimension equivalence on `UnitAddCircle`. -/
theorem nonvacuity_continuousSystems :
    ((0 ≤ sqrtQuantile 1000 0.1 ∧ sqrtQuantile 1000 0.1 < 1) ∧
      (1 - sqrtQuantile 1000 0.1) * (1000 / 0.1) = Real.sqrt (1000 / 0.1) ∧
      meanClusterDuration 0.1 (1 / 2) = meanClusterSize (1 / 2) * 0.1) ∧
    (lorenz63VecField lorenz63Sigma lorenz63Rho lorenz63Beta
        (lorenz63PosEq lorenz63Rho lorenz63Beta) = 0 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (fderiv ℝ (lorenz63VecField lorenz63Sigma lorenz63Rho lorenz63Beta) 0).toLinearMap =
        -(lorenz63Sigma + 1 + lorenz63Beta) ∧
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
        γ 0 = WithLp.toLp 2 ![1, 0, 0] ∧
        (∀ t ∈ Ici (0 : ℝ),
          lorenz63Lyapunov lorenz63Sigma lorenz63Rho (γ t) ≤
            max (lorenz63Lyapunov lorenz63Sigma lorenz63Rho (WithLp.toLp 2 ![1, 0, 0]))
              (lorenz63Beta * (lorenz63Rho + lorenz63Sigma) ^ 2 /
                min (2 * lorenz63Sigma) (min 2 lorenz63Beta)) ∧
          HasDerivAt γ (lorenz63VecField lorenz63Sigma lorenz63Rho lorenz63Beta (γ t)) t)) ∧
    (lorenz96DefaultN = 4 ∧
      (let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 2, 3, 4]
      ∑ j : Fin 4, x j * (x (j - 1) * (x (j + 1) - x (j - 2))) = 0) ∧
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin 4),
        γ 0 = 0 ∧
        (∀ t ∈ Ici (0 : ℝ),
          ‖γ t‖ ^ 2 ≤ max (‖(0 : EuclideanSpace ℝ (Fin 4))‖ ^ 2)
            ((4 : ℝ) * lorenz96DefaultF ^ 2) ∧
          HasDerivAt γ (lorenz96VecField 4 lorenz96DefaultF (γ t)) t)) ∧
    (henonHeilesEnergy henonHeilesInitCond = 47377 / 500000 ∧
      henonHeilesEnergy henonHeilesInitCond < 1 / 6 ∧
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 4)))
        (henonHeilesVecField 0) t) ∧
      (∀ t : ℝ, henonHeilesEnergy ((fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 4))) t) =
        henonHeilesEnergy 0)) ∧
    (0 ≤ correlationSum (fun i : ℕ ↦ ((i : ℝ) : UnitAddCircle)) 10 0 (1 / 4) ∧
      correlationSum (fun i : ℕ ↦ ((i : ℝ) : UnitAddCircle)) 10 0 (1 / 4) ≤ 1 ∧
      Tendsto (fun ε : ℝ ↦ Real.log (2 * ε * (1 + ε)) / Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 1)) := by
  have hσ : (0 : ℝ) < lorenz63Sigma := by change (0 : ℝ) < 10; norm_num
  have hβ : (0 : ℝ) < lorenz63Beta := by change (0 : ℝ) < 8 / 3; norm_num
  have hρ : (1 : ℝ) ≤ lorenz63Rho := by change (1 : ℝ) ≤ 28; norm_num
  obtain ⟨γ63, hγ63_0, hγ63_eq, _⟩ :=
    existsUnique_globalForward_lorenz63 hσ hβ (WithLp.toLp 2 ![1, 0, 0])
  obtain ⟨γ96, hγ96_0, hγ96_eq, _⟩ :=
    existsUnique_globalForward_lorenz96 4 lorenz96DefaultF 0
  have hhh_zero : henonHeilesVecField 0 = 0 := by
    ext i
    fin_cases i <;> simp
  have hhh_deriv : ∀ t : ℝ,
      HasDerivAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 4))) (henonHeilesVecField 0) t :=
    fun t ↦ by rw [hhh_zero]; exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 4))
  have hrv : IsRegularlyVaryingMeasureAt (volume : Measure UnitAddCircle) 0 1 :=
    nonvacuity_unitAddCircle_doubling.2.2.2.2.2.1
  have hdim : HasLocalDimensionAt (volume : Measure UnitAddCircle) 0 1 :=
    nonvacuity_unitAddCircle_doubling.2.2.2.2.1
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < (volume : Measure UnitAddCircle).real (Metric.ball 0 ε) := hrv.1
  have hratio : Tendsto
      (fun ε ↦ (2 * ε * (1 + ε)) / (volume : Measure UnitAddCircle).real (Metric.ball 0 ε))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hlim : Tendsto (fun ε : ℝ ↦ 1 + ε) (𝓝[>] (0 : ℝ)) (𝓝 (1 + 0)) :=
      (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, hε2⟩
    rw [Measure.real, unitAddCircle_volume_ball_eq 0 hε0 hε2,
      ENNReal.toReal_ofReal (by positivity)]
    have h2ε : 2 * ε ≠ 0 := (mul_pos two_pos hε0).ne'
    field_simp [h2ε]
  refine ⟨⟨⟨sqrtQuantile_nonneg (by norm_num) (by norm_num),
        sqrtQuantile_lt_one (by norm_num) (by norm_num)⟩,
      one_sub_sqrtQuantile_mul_eq_sqrt (by norm_num) (by norm_num),
      meanClusterDuration_eq_meanClusterSize_mul _ _⟩,
    ⟨lorenz63VecField_posEq hβ.le hρ,
      trace_fderiv_lorenz63VecField lorenz63Sigma lorenz63Rho lorenz63Beta 0,
      γ63, hγ63_0, hγ63_eq⟩,
    ⟨rfl, lorenz96_advection_orthogonal 4 (WithLp.toLp 2 ![1, 2, 3, 4]), γ96, hγ96_0, hγ96_eq⟩,
    ⟨henonHeilesEnergy_initCond, henonHeilesEnergy_initCond_lt_one_sixth, hhh_deriv,
      fun t ↦ henonHeilesEnergy_eq_const hhh_deriv t⟩,
    ⟨correlationSum_nonneg _ 10 0 (1 / 4), correlationSum_le_one _ 10 0 (1 / 4),
      (tendsto_log_div_log_iff_hasLocalDimensionAt hpos hratio).mpr hdim⟩⟩

end

end Papers.arxiv_2411_14297
