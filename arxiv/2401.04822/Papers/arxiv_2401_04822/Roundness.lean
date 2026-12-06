module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otis Chodosh, Ian Ruohoniemi, "On
   minimizers in the liquid drop model", arXiv:2401.04822, https://arxiv.org/abs/2401.04822.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.LiquidDrop.RegularityExistence
public import PaperLib.Geometry.Euclidean.SmoothBoundary.HuiskenMinkowski

import Papers.arxiv_2401_04822.FirstVariation
import Papers.arxiv_2401_04822.OuterMinimizing

/-!
# Roundness of Liquid-Drop Minimizers of Volume at Most One

Complete formalization of Section 1 (Introduction, lines 251–311), Section 6
(`\section{Roundness via the Minkowski inequality}\label{sec:Mink}`, lines 604–655), and Section 7
(`\section{Proof of Theorem \ref{theo:roundness}}\label{sec:roundness}`, lines 659–688) of
O. Chodosh and I. Ruohoniemi, *On minimizers in the liquid drop model* (`arXiv:2401.04822`),
culminating in the quantitative spherical uniqueness theorem for Gamow's three-dimensional
liquid-drop model on `0 ≤ V ≤ 1` (and `0 ≤ V ≤ 1 + ε`):

1. **Introduction identities, binary fission threshold `V_*`, and `LiquidDropConjecture`
   (Section 1, lines 251–303)**:
   paper-facing identities for the Gamow liquid-drop functional `ℰ(Ω) = P(Ω) + D(Ω)`, the double
   product Bochner integral representation `D(Ω) = (1 / 2) ∫_{Ω × Ω} ‖x - y‖⁻¹`, the ground-state
   infimum profile `E(V)`, both exact formulas and the hundredths numerical enclosure
   `ballFissionMass ∈ (3.51, 3.52)` for the symmetric splitting threshold `V_*`, the `0.28 V_* ≤ 1`
   comparison, the two-equal-balls splitting equivalence `2 E_B(V / 2) < E_B(V) ↔ V_* < V`, and
   standard Lean axioms conditional consequences of the canonical
   `PaperLib.LiquidDrop.LiquidDropConjecture`.
2. **Minkowski inequality, Huisken's theorem, and conditional roundness
   (Section 6, lines 604–655)**:
   three-dimensional reformulation `(16 * π * P(Ω)) ^ (1 / 2) ≤ ∫_{∂Ω} H dσ` of
   `SatisfiesMinkowskiInequality Ω`, Huisken's Minkowski inequality and round-ball equality
   characterization for compact outer-minimizing smooth-boundary domains (together with the
   `Ω = ∅` degenerate boundary analysis), the geometric first-variation inequality for smooth
   minimizers satisfying Minkowski's inequality, and a derivative-free polynomial proof under
   standard Lean axioms
   that every compact smooth-boundary minimizer of volume `V ≤ 1` satisfying Minkowski's inequality
   is a round ball.
3. **Continuity argument, `1 < sphericalOptimalityThreshold`, and Main Theorem
   (Section 7, lines 659–688)**:
   continuity of `liquidDropGroundState`, exact spherical uniqueness across the half-open
   sub-threshold interval `[0, sphericalOptimalityThreshold)`, the critical-threshold non-ball
   continuation lemma, the contradiction proof `1 < sphericalOptimalityThreshold`, spherical
   uniqueness for all `0 ≤ V ≤ 1` (in both volume-parameterized and ball-radius forms) and for
   `0 ≤ V ≤ 1 + ε` (`ε > 0`), and a joint positive-volume non-vacuity and strict uniqueness witness
   at `V = 1 / 2`.

## Main declarations

* `Papers.arxiv_2401_04822.liquidDropEnergy_eq_perimeter_add_coulombEnergy`,
  `Papers.arxiv_2401_04822.liquidDropEnergyReal_eq_perimeter_add_coulombEnergyReal`,
  `Papers.arxiv_2401_04822.coulombEnergyReal_eq_half_prod_integral`,
  `Papers.arxiv_2401_04822.liquidDropGroundState_eq_iInf_toReal`,
  `Papers.arxiv_2401_04822.ballFissionMass_eq_unitBall_ratio`,
  `Papers.arxiv_2401_04822.ballFissionMass_approx`,
  `Papers.arxiv_2401_04822.zero_point_two_eight_mul_ballFissionMass_le_one`,
  `Papers.arxiv_2401_04822.two_balls_half_lt_single_ball_iff`,
  `Papers.arxiv_2401_04822.liquidDropConjecture_iff`,
  `Papers.arxiv_2401_04822.liquidDropConjecture_roundBalls_uniquely_minimize`,
  `Papers.arxiv_2401_04822.liquidDropConjecture_no_minimizer_of_gt`.
* `Papers.arxiv_2401_04822.satisfiesMinkowskiInequality_iff_rpow`,
  `Papers.arxiv_2401_04822.huisken_minkowski_inequality`,
  `Papers.arxiv_2401_04822.huisken_minkowski_eq_iff_closedBall`,
  `Papers.arxiv_2401_04822.huisken_minkowski_eq_iff_empty_or_closedBall`,
  `Papers.arxiv_2401_04822.empty_minkowski_eq_and_not_closedBall`,
  `Papers.arxiv_2401_04822.roundness_geometric_inequality`,
  `Papers.arxiv_2401_04822.eq_closedBall_of_isLiquidDropMinimizer_of_minkowski`,
  `Papers.arxiv_2401_04822.ae_eq_ball_of_isLiquidDropMinimizer_of_minkowski`.
* `Papers.arxiv_2401_04822.continuousOn_liquidDropGroundState`, and in
  `Papers.arxiv_2401_04822`:
  `isLiquidDropMinimizer_iff_ae_eq_ball_of_lt_sphericalOptimalityThreshold`,
  `Papers.arxiv_2401_04822.exists_nonBall_minimizer_at_sphericalOptimalityThreshold`,
  `Papers.arxiv_2401_04822.one_lt_sphericalOptimalityThreshold`,
  `Papers.arxiv_2401_04822.roundBalls_uniquely_minimize_le_one`,
  `Papers.arxiv_2401_04822.roundBalls_uniquely_minimize_ball_radius`,
  `Papers.arxiv_2401_04822.exists_eps_roundBalls_uniquely_minimize_le_one_add`,
  `Papers.arxiv_2401_04822.roundBalls_uniquely_minimize_half_witness`.

## Source correspondence

* `Chodosh_Ruohoniemi_-_Liquid_Drop.tex`:
  - Section 1 (lines 251–311): `\eqref{eq:defn-E}`, `\eqref{eq:defn-D}`, `\eqref{eq:profile}`,
    `\eqref{eq:mass-to-split}`, Conjecture `\ref{conj:min-LD}`, Theorem `\ref{theo:roundness}`, and
    Remark 1 (`1 + ε`, line 307).
  - Section `\ref{sec:Mink}` (lines 604–655): `\eqref{eq:Mink}`, Theorem `\ref{theo:huisken-mink}`,
    Proposition `\ref{prop:mink-implies-roundness-min}`, and `\eqref{eq:roundness-geo-expression}`.
  - Section `\ref{sec:roundness}` (lines 659–688): `\eqref{eq:definVB}`, continuity of `E(V)` and
    sub-`V_B` spherical uniqueness (lines 661–665), Lemma `\ref{lemm:cont-method}`, and the proof of
    Theorem `\ref{theo:roundness}` (`1 < V_B`, lines 682–687).

## Formalization notes

* **Degenerate empty-set boundary case (`Ω = ∅`, `V = 0`) in Theorem `\ref{theo:huisken-mink}`
  (line 611) and Proposition `\ref{prop:mink-implies-roundness-min}` (line 616)**:
  In `ℝ³`, `Ω = ∅` is a compact outer-minimizing smooth-boundary domain achieving `0 = 0` in
  `\eqref{eq:Mink}`, yet `∅ ≠ closedBall c R` for all `c ∈ ℝ³` and `R ≥ 0` (`c ∈ closedBall c R`).
  Closed-ball equality rigidity therefore requires `Ω.Nonempty`
  (`huisken_minkowski_eq_iff_closedBall`), while the unrestricted `↔` characterizes
  `Ω = ∅ ∨ ∃ c R, 0 < R ∧ Ω = closedBall c R` (`huisken_minkowski_eq_iff_empty_or_closedBall`,
  `empty_minkowski_eq_and_not_closedBall`). Likewise in Proposition
  `\ref{prop:mink-implies-roundness-min}`, lines 621–629 divide by `|Ω|` and `P(Ω)`; for
  `0 < V ≤ 1`, `Ω = closedBall c (ballRadiusOfVolume V)` holds literally
  (`eq_closedBall_of_isLiquidDropMinimizer_of_minkowski`), while
  `Ω =ᵐ[volume] ball c (ballRadiusOfVolume V)` holds for all `0 ≤ V ≤ 1`
  (`ae_eq_ball_of_isLiquidDropMinimizer_of_minkowski`).
* **Numerical ratio typo on line 299**: line 299 writes `$V_N \leq 8 \approx 2.38 V_*$`, whereas
  `V_* ∈ (3.51, 3.52)` (`ballFissionMass_approx`) gives `8 / V_* ∈ (2.272, 2.280) ≈ 2.28`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_04822

open Filter Function MeasureTheory Metric Module PaperLib.LiquidDrop PaperLib.SmoothBoundary Set
  TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise symmDiff Topology

/-! ### 1. Introduction Identities, Fission Mass `V_*`, and `LiquidDropConjecture` -/

section Introduction

/-- Additive decomposition of Gamow's liquid-drop functional in `[0, ∞]`:
`liquidDropEnergy Ω = perimeter volume ⊤ Ω + coulombEnergy Ω`. -/
theorem liquidDropEnergy_eq_perimeter_add_coulombEnergy
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    liquidDropEnergy Ω = perimeter volume ⊤ Ω + coulombEnergy Ω :=
  liquidDropEnergy_def Ω

/-- Real-valued additive decomposition `liquidDropEnergyReal Ω = P(Ω) + D(Ω)` for any finite-volume
null-measurable set `Ω ⊆ ℝ³` of finite perimeter. -/
theorem liquidDropEnergyReal_eq_perimeter_add_coulombEnergyReal
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : NullMeasurableSet Ω volume)
    (hvol : volume Ω ≠ ⊤) (hP : perimeter volume ⊤ Ω ≠ ⊤) :
    liquidDropEnergyReal Ω = (perimeter volume ⊤ Ω).toReal + coulombEnergyReal Ω :=
  liquidDropEnergyReal_eq_add hP (coulombEnergy_ne_top hΩ hvol)

/-- Double product Bochner integral formula `D(Ω) = (1 / 2) * ∫ p in Ω ×ˢ Ω, ‖p.1 - p.2‖⁻¹` for any
finite-volume null-measurable set `Ω ⊆ ℝ³`. -/
theorem coulombEnergyReal_eq_half_prod_integral
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : NullMeasurableSet Ω volume)
    (hvol : volume Ω ≠ ⊤) :
    coulombEnergyReal Ω = (1 / 2 : ℝ) * ∫ p in Ω ×ˢ Ω, ‖p.1 - p.2‖⁻¹ := by
  let Ω' := toMeasurable volume Ω
  have hΩ'_m : MeasurableSet Ω' := measurableSet_toMeasurable volume Ω
  have hΩ'_ae : Ω' =ᵐ[volume] Ω := hΩ.toMeasurable_ae_eq
  have hΩ'_fin : volume Ω' ≠ ⊤ := by rwa [measure_toMeasurable]
  have hiter : (∫ p in Ω ×ˢ Ω, ‖p.1 - p.2‖⁻¹) = (coulombInteraction Ω' Ω').toReal := by
    rw [← setIntegral_newtonianPotential hΩ'_m.nullMeasurableSet hΩ'_fin
      hΩ'_m.nullMeasurableSet hΩ'_fin]
    change ∫ p, ‖p.1 - p.2‖⁻¹ ∂(Measure.prod volume volume).restrict (Ω ×ˢ Ω) = _
    rw [← Measure.prod_restrict, ← Measure.restrict_congr_set hΩ'_ae,
      integral_prod _ ((Measure.prod_restrict (μ := volume) (ν := volume) Ω' Ω').symm ▸ by
        refine ⟨(measurable_fst.sub measurable_snd).norm.inv.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal
          (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (norm_nonneg _))]
        have hle : (∫⁻ p in Ω' ×ˢ Ω', ENNReal.ofReal ‖p.1 - p.2‖⁻¹) ≤
            ∫⁻ p in Ω' ×ˢ Ω', (‖p.1 - p.2‖ₑ)⁻¹ := lintegral_mono fun p ↦ by
          rcases eq_or_ne ‖p.1 - p.2‖ 0 with h0 | hne
          · simp [h0]
          · rw [ENNReal.ofReal_inv_of_pos
              (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)), ofReal_norm]
        have hprod : (∫⁻ p in Ω' ×ˢ Ω', (‖p.1 - p.2‖ₑ)⁻¹) = coulombInteraction Ω' Ω' := by
          change ∫⁻ p, (‖p.1 - p.2‖ₑ)⁻¹ ∂(Measure.prod volume volume).restrict (Ω' ×ˢ Ω') = _
          rw [← Measure.prod_restrict,
            lintegral_prod
              (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ (‖p.1 - p.2‖ₑ)⁻¹)
              ((measurable_fst.sub measurable_snd).eNorm.inv.aemeasurable),
            ← coulombInteraction_def]
        exact hle.trans_lt (hprod.trans_lt
          (coulombInteraction_ne_top hΩ'_m.nullMeasurableSet hΩ'_fin
            hΩ'_m.nullMeasurableSet hΩ'_fin).lt_top))]
    rfl
  rw [← coulombEnergyReal_congr_ae hΩ'_ae, hiter,
    coulombEnergyReal_def, coulombEnergy_eq_half_coulombInteraction, ENNReal.toReal_mul]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.toReal_inv]; norm_num
  rw [hhalf]

/-- Ground-state profile `liquidDropGroundState V` expressed as the real coercion of the constrained
infimum of `liquidDropEnergy Ω` over Borel-measurable sets of volume `V`. -/
theorem liquidDropGroundState_eq_iInf_toReal (V : ℝ) :
    liquidDropGroundState V =
      (⨅ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (_ : MeasurableSet Ω)
        (_ : volume Ω = ENNReal.ofReal V), liquidDropEnergy Ω).toReal := by
  rw [liquidDropGroundState_def, liquidDropGroundStateENNReal_def]

/-- Both exact formulas for the binary fission mass `V_*` (`ballFissionMass`): the dimensional
unit-ball ratio `((2 - 2 ^ (2 / 3)) / (2 ^ (2 / 3) - 1)) * (|B₁| * P(B₁) / D(B₁))` and the
simplified form `5 * ((2 - 2 ^ (2 / 3)) / (2 ^ (2 / 3) - 1))`. -/
theorem ballFissionMass_eq_unitBall_ratio :
    ballFissionMass =
        ((2 - (2 : ℝ) ^ (2 / 3 : ℝ)) / ((2 : ℝ) ^ (2 / 3 : ℝ) - 1)) *
          (volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) *
            (perimeter volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal /
            coulombEnergyReal (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      ballFissionMass = 5 * ((2 - (2 : ℝ) ^ (2 / 3 : ℝ)) / ((2 : ℝ) ^ (2 / 3 : ℝ) - 1)) := by
  let B₁ : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
  have hv : volume.real B₁ = 4 * Real.pi / 3 := by
    rw [measureReal_def, volume_ball_fin_three_of_nonneg 0 zero_le_one, one_pow, mul_one,
      ENNReal.toReal_ofReal (by positivity)]
  have hp : (perimeter volume ⊤ B₁).toReal = 4 * Real.pi := by
    rw [perimeter_ball_fin_three 0 zero_le_one, one_pow, mul_one,
      ENNReal.toReal_ofReal (by positivity)]
  have hd : coulombEnergyReal B₁ = 16 * Real.pi ^ 2 / 15 := by
    rw [coulombEnergyReal_def, coulombEnergy_ball 0 zero_le_one, one_pow, mul_one,
      ENNReal.toReal_ofReal (by positivity)]
  have hratio : volume.real B₁ * (perimeter volume ⊤ B₁).toReal / coulombEnergyReal B₁ = 5 := by
    rw [hv, hp, hd]; field_simp [Real.pi_ne_zero]; ring
  have h5 : ballFissionMass = 5 * ((2 - (2 : ℝ) ^ (2 / 3 : ℝ)) / ((2 : ℝ) ^ (2 / 3 : ℝ) - 1)) := by
    rw [ballFissionMass_eq_sub_div_sub, mul_div_assoc]
  exact ⟨by rw [hratio, h5, mul_comm], h5⟩

/-- Sharp hundredths numerical enclosure `ballFissionMass ∈ Set.Ioo 3.51 3.52`
(`ballFissionMass = 3.51214... ≈ 3.51`). -/
theorem ballFissionMass_approx : ballFissionMass ∈ Set.Ioo (3.51 : ℝ) 3.52 := by
  rw [ballFissionMass_def, Set.mem_Ioo]
  set q := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hq_pos : 0 < q := by positivity
  have hq3 : q ^ 3 = 2 := by
    dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have hq2 : (2 : ℝ) ^ (2 / 3 : ℝ) = q ^ 2 := by
    dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have hq_lo : (2519 / 2000 : ℝ) < q :=
    (pow_lt_pow_iff_left₀ (by norm_num) hq_pos.le (by norm_num : 3 ≠ 0)).mp (by rw [hq3]; norm_num)
  have hq_hi : q < 63 / 50 :=
    (pow_lt_pow_iff_left₀ hq_pos.le (by norm_num) (by norm_num : 3 ≠ 0)).mp (by rw [hq3]; norm_num)
  rw [hq2]
  refine ⟨(lt_div_iff₀ (by positivity)).mpr ?_, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  · have hpos : 0 < 5 * (q - 2519 / 2000) ^ 2 + (1805 / 200) * (q - 2519 / 2000) := by
      nlinarith [hq_lo]
    nlinarith [hq_lo, hpos]
  · have hneg : 5 * (q - 63 / 50) * (q + 63 / 50 - 352 / 500) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith [hq_hi, hneg]

/-- Quantitative fraction comparison `0.28 * ballFissionMass ≤ 1` (`1 / V_* ≈ 0.2847 > 0.28`). -/
theorem zero_point_two_eight_mul_ballFissionMass_le_one :
    (0.28 : ℝ) * ballFissionMass ≤ 1 := by
  linarith [ballFissionMass_approx.2]

/-- Physical characterization of the symmetric fission mass `ballFissionMass`: for `0 < V`, two
infinitely separated balls of volume `V / 2` have strictly lower total liquid-drop energy than a
single ball of volume `V` if and only if `ballFissionMass < V`. -/
theorem two_balls_half_lt_single_ball_iff {V : ℝ} (hV : 0 < V) :
    2 * ballLiquidDropOfVolume (V / 2) < ballLiquidDropOfVolume V ↔ ballFissionMass < V :=
  two_mul_half_lt_ballLiquidDropOfVolume_iff hV

/-- Explicit two-part characterization of the canonical open conjecture
`PaperLib.LiquidDrop.LiquidDropConjecture`. -/
theorem liquidDropConjecture_iff :
    LiquidDropConjecture ↔
      (∀ V : ℝ, 0 < V → V ≤ ballFissionMass → ∀ Ω : Set (EuclideanSpace ℝ (Fin 3)),
        IsLiquidDropMinimizer V Ω ↔
          (MeasurableSet Ω ∧ ∃ c : EuclideanSpace ℝ (Fin 3),
            Ω =ᵐ[volume] ball c (ballRadiusOfVolume V))) ∧
      (∀ V : ℝ, ballFissionMass < V →
        ¬ ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)), IsLiquidDropMinimizer V Ω) := by
  rw [liquidDropConjecture_def]

/-- Conditional sub-fission spherical uniqueness under `PaperLib.LiquidDrop.LiquidDropConjecture`
across the full closed interval `0 ≤ V ≤ ballFissionMass`. -/
theorem liquidDropConjecture_roundBalls_uniquely_minimize
    (h : LiquidDropConjecture) {V : ℝ} (hV0 : 0 ≤ V) (hV : V ≤ ballFissionMass)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} :
    IsLiquidDropMinimizer V Ω ↔
      MeasurableSet Ω ∧ ∃ c : EuclideanSpace ℝ (Fin 3),
        Ω =ᵐ[volume] ball c (ballRadiusOfVolume V) := by
  rcases eq_or_lt_of_le hV0 with rfl | hpos
  · rw [isLiquidDropMinimizer_zero_iff, ballRadiusOfVolume_of_nonpos le_rfl]
    refine and_congr_right fun _ ↦ ⟨fun hae ↦ ⟨0, by simpa using hae⟩, ?_⟩
    rintro ⟨_, hae⟩; simpa using hae
  · exact h.isLiquidDropMinimizer_iff_ae_eq_ball hpos hV Ω

/-- Conditional super-fission nonexistence of minimizers under
`PaperLib.LiquidDrop.LiquidDropConjecture`. -/
theorem liquidDropConjecture_no_minimizer_of_gt
    (h : LiquidDropConjecture) {V : ℝ} (hV : ballFissionMass < V) :
    ¬ ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)), IsLiquidDropMinimizer V Ω :=
  (liquidDropConjecture_iff.mp h).2 V hV

end Introduction

/-! ### 2. Minkowski Inequality, Huisken's Theorem, and Conditional Roundness -/

section MinkowskiRoundness

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma volume_pos_and_eq_of_isLiquidDropMinimizer
    {V : ℝ} {Ω : Set E3} (hΩ : IsCompactSmoothDomain Ω) (hne : Ω.Nonempty)
    (hmin : IsLiquidDropMinimizer V Ω) :
    volume Ω ≠ ⊤ ∧ 0 < volume.real Ω ∧ volume.real Ω = V ∧ 0 < V := by
  obtain ⟨_, hvol_eq, _, _⟩ := isLiquidDropMinimizer_iff_real.mp hmin
  have hv_pos_enn : 0 < volume Ω :=
    (isOpen_interior.measure_pos volume (hΩ.nonempty_interior_iff.mpr hne)).trans_le
      (measure_mono interior_subset)
  have hv_fin : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  have hv0 : 0 < volume.real Ω := ENNReal.toReal_pos hv_pos_enn.ne' hv_fin
  have hV_nn : 0 ≤ V := by
    by_contra! hneg; rw [ENNReal.ofReal_of_nonpos hneg.le] at hvol_eq; exact hv_pos_enn.ne' hvol_eq
  have hV_eq : volume.real Ω = V := by rw [measureReal_def, hvol_eq, ENNReal.toReal_ofReal hV_nn]
  exact ⟨hv_fin, hv0, hV_eq, hV_eq ▸ hv0⟩

/-- Three-dimensional equivalence between `SatisfiesMinkowskiInequality Ω` and
`(16 * π * P(Ω)) ^ (1 / 2) ≤ ∫_{∂Ω} H_{∂Ω} dσ` on compact smooth-boundary domains. -/
theorem satisfiesMinkowskiInequality_iff_rpow
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    SatisfiesMinkowskiInequality Ω ↔
      (16 * Real.pi * (perimeter volume ⊤ Ω).toReal) ^ (1 / 2 : ℝ) ≤
        ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) :=
  satisfiesMinkowskiInequality_three_iff_rpow hΩ

/-- **Huisken's Minkowski Inequality**: every compact outer-minimizing smooth-boundary domain
`Ω ⊆ ℝ³` satisfies `(16 * π * P(Ω)) ^ (1 / 2) ≤ ∫_{∂Ω} H_{∂Ω} dσ`. -/
theorem huisken_minkowski_inequality
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    (hOM : IsOuterMinimizing Ω) :
    (16 * Real.pi * (perimeter volume ⊤ Ω).toReal) ^ (1 / 2 : ℝ) ≤
      ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) :=
  huisken_minkowski_three_rpow hΩ hOM

/-- **Equality Rigidity in Huisken's Minkowski Inequality (Nonempty Case)**: for any nonempty
compact outer-minimizing smooth-boundary domain `Ω ⊆ ℝ³`, equality holds in Minkowski's inequality
if and only if `Ω = closedBall c R` for some `c ∈ ℝ³` and `R > 0`. -/
theorem huisken_minkowski_eq_iff_closedBall
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    (hOM : IsOuterMinimizing Ω) (hne : Ω.Nonempty) :
    (16 * Real.pi * (perimeter volume ⊤ Ω).toReal) ^ (1 / 2 : ℝ) =
        ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) ↔
      ∃ (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ), 0 < R ∧ Ω = closedBall c R :=
  huisken_minkowski_three_rpow_eq_iff_closedBall hΩ hOM hne

/-- **Unrestricted Equality Characterization in Huisken's Minkowski Inequality**: for every compact
outer-minimizing smooth-boundary domain `Ω ⊆ ℝ³` (including `Ω = ∅`), equality holds in Minkowski's
inequality if and only if either `Ω = ∅` or `Ω = closedBall c R` for some `c ∈ ℝ³` and `R > 0`. -/
theorem huisken_minkowski_eq_iff_empty_or_closedBall
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    (hOM : IsOuterMinimizing Ω) :
    (16 * Real.pi * (perimeter volume ⊤ Ω).toReal) ^ (1 / 2 : ℝ) =
        ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) ↔
      Ω = ∅ ∨ ∃ (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ), 0 < R ∧ Ω = closedBall c R := by
  rcases eq_empty_or_nonempty Ω with rfl | hne
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ?_⟩
    rw [interior_empty, surfaceMeasure_def, frontier_empty, Measure.restrict_empty, perimeter_empty]
    simp
  · rw [huisken_minkowski_eq_iff_closedBall hΩ hOM hne]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hne.ne_empty⟩

/-- **Empty-Set Boundary Witness for Minkowski Equality**: `∅ ⊆ ℝ³` is a compact outer-minimizing
smooth-boundary domain attaining equality `0 = 0` in `(16 * π * P(Ω)) ^ (1 / 2) = ∫_{∂Ω} H dσ`, yet
`∅ ≠ closedBall c R` for every `c ∈ ℝ³` and `R ≥ 0`. -/
theorem empty_minkowski_eq_and_not_closedBall :
    IsCompactSmoothDomain (∅ : Set (EuclideanSpace ℝ (Fin 3))) ∧
      IsOuterMinimizing (∅ : Set (EuclideanSpace ℝ (Fin 3))) ∧
      (16 * Real.pi * (perimeter volume ⊤ (∅ : Set (EuclideanSpace ℝ (Fin 3)))).toReal) ^
          (1 / 2 : ℝ) =
        ∫ x, boundaryMeanCurvature (∅ : Set (EuclideanSpace ℝ (Fin 3))) x
          ∂surfaceMeasure (interior (∅ : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      ∀ (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ), 0 ≤ R →
        (∅ : Set (EuclideanSpace ℝ (Fin 3))) ≠ closedBall c R := by
  refine ⟨isCompactSmoothDomain_empty, isOuterMinimizing_empty, ?_, fun c R hR heq ↦ ?_⟩
  · rw [interior_empty, surfaceMeasure_def, frontier_empty, Measure.restrict_empty, perimeter_empty]
    simp
  · exact notMem_empty c (heq.symm ▸ mem_closedBall_self hR)

/-- **Geometric First-Variation Inequality for Smooth Minimizers**: every nonempty compact
smooth-boundary liquid-drop minimizer `Ω ⊆ ℝ³` satisfying `SatisfiesMinkowskiInequality Ω` obeys
`(16 * π * P(Ω)) ^ (1 / 2) + 12 * π * |Ω| ^ 2 / P(Ω) ≤ (5 * P(Ω) / (3 * |Ω|)) * E_B(|Ω|) -
P(Ω) ^ 2 / |Ω|`. -/
theorem roundness_geometric_inequality
    {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    (hne : Ω.Nonempty) (hmin : IsLiquidDropMinimizer V Ω)
    (hMink : SatisfiesMinkowskiInequality Ω) :
    (16 * Real.pi * (perimeter volume ⊤ Ω).toReal) ^ (1 / 2 : ℝ) +
        12 * Real.pi * (volume.real Ω) ^ 2 / (perimeter volume ⊤ Ω).toReal ≤
      5 * (perimeter volume ⊤ Ω).toReal / (3 * volume.real Ω) *
          ballLiquidDropOfVolume (volume.real Ω) -
        (perimeter volume ⊤ Ω).toReal ^ 2 / volume.real Ω := by
  obtain ⟨hv_fin, hv0, hV_eq, _⟩ := volume_pos_and_eq_of_isLiquidDropMinimizer hΩ hne hmin
  set P := (perimeter volume ⊤ Ω).toReal
  set D := coulombEnergyReal Ω
  have hP_fin : perimeter volume ⊤ Ω ≠ ⊤ :=
    (PaperLib.SmoothBoundary.IsCompactSmoothDomain.perimeter_lt_top (by decide) hΩ).ne
  have hD_fin : coulombEnergy Ω ≠ ⊤ :=
    coulombEnergy_ne_top hΩ.isClosed.measurableSet.nullMeasurableSet hv_fin
  have hiso : ballPerimeterOfVolume (volume.real Ω) ≤ P :=
    (ENNReal.ofReal_le_iff_le_toReal hP_fin).mp
      (ballPerimeterOfVolume_le_perimeter hΩ.isClosed.measurableSet.nullMeasurableSet hv_fin)
  have hP_pos : 0 < P := lt_of_lt_of_le
    (by rw [ballPerimeterOfVolume_def, max_eq_left hv0.le]; positivity) hiso
  have hfv := integral_boundaryMeanCurvature_add_boundaryCoulombInteraction_eq hΩ hne hmin
  have hm_le := (satisfiesMinkowskiInequality_iff_rpow hΩ).mp hMink
  have hs_le : 12 * Real.pi * (volume.real Ω) ^ 2 / P ≤ boundaryCoulombInteraction Ω := by
    have hs0 := volume_real_sq_le_mul_perimeter_boundaryCoulombInteraction hΩ
    rw [div_le_iff₀ hP_pos]
    have hmul := mul_le_mul_of_nonneg_left hs0 (by positivity : (0 : ℝ) ≤ 12 * Real.pi)
    have hrhs : 12 * Real.pi * (1 / (12 * Real.pi) * P * boundaryCoulombInteraction Ω) =
        boundaryCoulombInteraction Ω * P := by field_simp [Real.pi_ne_zero]
    linarith
  have hD_le : D ≤ ballLiquidDropOfVolume (volume.real Ω) - P := by
    have hsum : P + D ≤ ballLiquidDropOfVolume (volume.real Ω) := by
      rw [← liquidDropEnergyReal_eq_add hP_fin hD_fin,
        (isLiquidDropMinimizer_iff_real.mp hmin).2.2.2, hV_eq]
      exact liquidDropGroundState_le_ballLiquidDropOfVolume V
    linarith
  have hD_term : 5 * P * D / (3 * volume.real Ω) ≤
      5 * P / (3 * volume.real Ω) * (ballLiquidDropOfVolume (volume.real Ω) - P) :=
    (by ring : 5 * P * D / (3 * volume.real Ω) = (5 * P / (3 * volume.real Ω)) * D).trans_le
      (mul_le_mul_of_nonneg_left hD_le (by positivity))
  have halg : 2 * P ^ 2 / (3 * volume.real Ω) +
      5 * P / (3 * volume.real Ω) * (ballLiquidDropOfVolume (volume.real Ω) - P) =
      5 * P / (3 * volume.real Ω) * ballLiquidDropOfVolume (volume.real Ω) -
        P ^ 2 / volume.real Ω := by field_simp [hv0.ne']; ring
  linarith

private lemma eq_closedBall_of_minkowski_and_poly_nonpos
    {V : ℝ} {Ω : Set E3} (hΩ : IsCompactSmoothDomain Ω) (hne : Ω.Nonempty)
    (hmin : IsLiquidDropMinimizer V Ω) (hMink : SatisfiesMinkowskiInequality Ω)
    (hpoly : let t := Real.sqrt (perimeter volume ⊤ Ω).toReal /
        (2 * Real.sqrt Real.pi * ballRadiusOfVolume V)
      (V - 1) * (t ^ 4 - 1) -
        (t - 1) ^ 2 * (3 * t ^ 4 + 6 * t ^ 3 + 3 * t ^ 2 + 2 * t + 1) ≤ 0) :
    ∃ c : E3, Ω = closedBall c (ballRadiusOfVolume V) := by
  obtain ⟨hv_fin, _, hV_symm, hV_pos⟩ := volume_pos_and_eq_of_isLiquidDropMinimizer hΩ hne hmin
  have hV_eq : V = volume.real Ω := hV_symm.symm
  set P := (perimeter volume ⊤ Ω).toReal
  set D := coulombEnergyReal Ω
  set R := ballRadiusOfVolume V
  set P₀ := ballPerimeterOfVolume V
  set u₀ := 2 * Real.sqrt Real.pi * R
  set t := Real.sqrt P / u₀
  have hR_pos : 0 < R := ballRadiusOfVolume_pos hV_pos
  have h4piR3 : 4 * Real.pi * R ^ 3 = 3 * V := by
    have hR3 := ballRadiusOfVolume_pow_three V
    rw [max_eq_left hV_pos.le] at hR3; dsimp only [R]; rw [hR3]; field_simp [Real.pi_ne_zero]
  have hP₀_R : P₀ = 4 * Real.pi * R ^ 2 := (four_pi_mul_ballRadiusOfVolume_sq V).symm
  have hP₀_pos : 0 < P₀ := by rw [hP₀_R]; positivity
  have hu₀_pos : 0 < u₀ := by dsimp only [u₀]; positivity
  have hu₀_sq : u₀ ^ 2 = P₀ := by
    dsimp only [u₀]; rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, hP₀_R]; ring
  have hP_fin : perimeter volume ⊤ Ω ≠ ⊤ :=
    (PaperLib.SmoothBoundary.IsCompactSmoothDomain.perimeter_lt_top (by decide) hΩ).ne
  have hD_fin : coulombEnergy Ω ≠ ⊤ :=
    coulombEnergy_ne_top hΩ.isClosed.measurableSet.nullMeasurableSet hv_fin
  have hP₀_le_P : P₀ ≤ P := by
    dsimp only [P₀, P]; rw [hV_eq]
    exact (ENNReal.ofReal_le_iff_le_toReal hP_fin).mp
      (ballPerimeterOfVolume_le_perimeter hΩ.isClosed.measurableSet.nullMeasurableSet hv_fin)
  have hP_pos : 0 < P := hP₀_pos.trans_le hP₀_le_P
  have hu₀_le : u₀ ≤ Real.sqrt P :=
    (Real.sqrt_sq hu₀_pos.le).symm.trans_le (hu₀_sq ▸ Real.sqrt_le_sqrt hP₀_le_P)
  have ht_pos : 0 < t := zero_lt_one.trans_le ((one_le_div hu₀_pos).mpr hu₀_le)
  have hP_t : P = t ^ 2 * P₀ := by
    have hsqrt_t : Real.sqrt P = t * u₀ := (div_mul_cancel₀ _ hu₀_pos.ne').symm
    rw [← Real.sq_sqrt hP_pos.le, hsqrt_t, mul_pow, hu₀_sq]
  have h16piP : (16 * Real.pi * P) ^ (1 / 2 : ℝ) = 8 * Real.pi * R * t := by
    rw [← Real.sqrt_eq_rpow, hP_t, hP₀_R,
      show 16 * Real.pi * (t ^ 2 * (4 * Real.pi * R ^ 2)) = (8 * Real.pi * R * t) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hP₀_cube : P₀ ^ 3 = 36 * Real.pi * V ^ 2 := by
    calc P₀ ^ 3 = 4 * Real.pi * (4 * Real.pi * R ^ 3) ^ 2 := by rw [hP₀_R]; ring
      _ = 36 * Real.pi * V ^ 2 := by rw [h4piR3]; ring
  have h8piR_3V : (8 * Real.pi * R) * (3 * V) = 2 * P₀ ^ 2 := by
    calc (8 * Real.pi * R) * (3 * V) = (8 * Real.pi * R) * (4 * Real.pi * R ^ 3) := by rw [h4piR3]
      _ = 2 * P₀ ^ 2 := by rw [hP₀_R]; ring
  have h5EB : 5 * ballLiquidDropOfVolume V = (5 + V) * P₀ := by
    rw [ballLiquidDropOfVolume_def, ballCoulombOfVolume_eq_mul_ballPerimeterOfVolume,
      max_eq_left hV_pos.le]; dsimp only [P₀]; ring
  let δ₁ := (∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω)) -
    (16 * Real.pi * P) ^ (1 / 2 : ℝ)
  let δ₂ := P * boundaryCoulombInteraction Ω - 12 * Real.pi * V ^ 2
  let δ₃ := ballLiquidDropOfVolume V - (P + D)
  have hδ₁_nn : 0 ≤ δ₁ := sub_nonneg.mpr ((satisfiesMinkowskiInequality_iff_rpow hΩ).mp hMink)
  have hδ₂_nn : 0 ≤ δ₂ := by
    have hs0 := hV_eq ▸ volume_real_sq_le_mul_perimeter_boundaryCoulombInteraction hΩ
    have hmul := mul_le_mul_of_nonneg_left hs0 (by positivity : (0 : ℝ) ≤ 12 * Real.pi)
    have hrhs : 12 * Real.pi * (1 / (12 * Real.pi) * P * boundaryCoulombInteraction Ω) =
        P * boundaryCoulombInteraction Ω := by field_simp [Real.pi_ne_zero]
    dsimp only [δ₂]; linarith
  have hδ₃_nn : 0 ≤ δ₃ := sub_nonneg.mpr <| by
    rw [← liquidDropEnergyReal_eq_add hP_fin hD_fin, (isLiquidDropMinimizer_iff_real.mp hmin).2.2.2]
    exact liquidDropGroundState_le_ballLiquidDropOfVolume V
  have hfv := hV_eq ▸
    integral_boundaryMeanCurvature_add_boundaryCoulombInteraction_eq hΩ hne hmin
  have hfv_cleared :
      3 * V * P * (∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω)) +
        3 * V * (P * boundaryCoulombInteraction Ω) = 2 * P ^ 3 + 5 * P ^ 2 * D := by
    have hmul := congrArg (fun z ↦ 3 * V * P * z) hfv
    dsimp only [P, D] at hmul ⊢; field_simp [hV_pos.ne'] at hmul; linarith
  have hid : 3 * V * P * δ₁ + 3 * V * δ₂ + 5 * P ^ 2 * δ₃ =
      P₀ ^ 3 * ((V - 1) * (t ^ 4 - 1) -
        (t - 1) ^ 2 * (3 * t ^ 4 + 6 * t ^ 3 + 3 * t ^ 2 + 2 * t + 1)) := by
    have hterm1 : 3 * V * P * (16 * Real.pi * P) ^ (1 / 2 : ℝ) = 2 * P₀ ^ 3 * t ^ 3 := by
      rw [h16piP, hP_t]
      calc 3 * V * (t ^ 2 * P₀) * (8 * Real.pi * R * t)
          = ((8 * Real.pi * R) * (3 * V)) * P₀ * t ^ 3 := by ring
        _ = 2 * P₀ ^ 3 * t ^ 3 := by rw [h8piR_3V]; ring
    have hterm2 : 3 * V * (12 * Real.pi * V ^ 2) = P₀ ^ 3 * V := by
      calc 3 * V * (12 * Real.pi * V ^ 2) = (36 * Real.pi * V ^ 2) * V := by ring
        _ = P₀ ^ 3 * V := by rw [hP₀_cube]
    have hterm3 : 5 * P ^ 2 * ballLiquidDropOfVolume V - 3 * P ^ 3 =
        P₀ ^ 3 * ((5 + V) * t ^ 4 - 3 * t ^ 6) := by
      calc 5 * P ^ 2 * ballLiquidDropOfVolume V - 3 * P ^ 3
          = P ^ 2 * (5 * ballLiquidDropOfVolume V) - 3 * P ^ 3 := by ring
        _ = P₀ ^ 3 * ((5 + V) * t ^ 4 - 3 * t ^ 6) := by rw [h5EB, hP_t]; ring
    dsimp only [δ₁, δ₂, δ₃]
    linear_combination hfv_cleared - hterm1 - hterm2 + hterm3
  have hrhs_le : P₀ ^ 3 * ((V - 1) * (t ^ 4 - 1) -
      (t - 1) ^ 2 * (3 * t ^ 4 + 6 * t ^ 3 + 3 * t ^ 2 + 2 * t + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hpoly
  have h1_nn : 0 ≤ 3 * V * P * δ₁ := mul_nonneg (by positivity) hδ₁_nn
  have h3_nn : 0 ≤ 5 * P ^ 2 * δ₃ := mul_nonneg (by positivity) hδ₃_nn
  have hδ₂_zero : δ₂ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith : 3 * V * δ₂ ≤ 0) (by positivity)) hδ₂_nn
  have hsant_eq : (volume.real Ω) ^ 2 =
      1 / (12 * Real.pi) * P * boundaryCoulombInteraction Ω := by
    rw [← hV_eq]; dsimp only [δ₂] at hδ₂_zero; field_simp [Real.pi_ne_zero]; linarith
  obtain ⟨c, R', hR'_pos, hΩ_eq⟩ :=
    (volume_real_sq_eq_mul_perimeter_boundaryCoulombInteraction_iff hΩ hne).mp hsant_eq
  have hv_R' : V = 4 * Real.pi / 3 * R' ^ 3 := by
    rw [hV_eq, hΩ_eq, measureReal_def, measure_congr (closedBall_ae_eq_ball_fin_three c R'),
      volume_ball_fin_three_of_nonneg c hR'_pos.le, ENNReal.toReal_ofReal (by positivity)]
  have hR'_eq : R' = ballRadiusOfVolume V := by
    rw [hv_R', ballRadiusOfVolume_four_pi_div_three_mul_cube hR'_pos.le]
  exact ⟨c, by rwa [hR'_eq] at hΩ_eq⟩

/-- **Conditional Roundness via the Minkowski Inequality (Closed-Ball Form, `0 < V ≤ 1`)**: if
`Ω ⊆ ℝ³` is a compact smooth-boundary liquid-drop minimizer at volume `0 < V ≤ 1` satisfying
`SatisfiesMinkowskiInequality Ω`, then `Ω = closedBall c (ballRadiusOfVolume V)` for some center
`c ∈ ℝ³` (proved under standard Lean axioms). -/
theorem eq_closedBall_of_isLiquidDropMinimizer_of_minkowski
    {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    (hV0 : 0 < V) (hV1 : V ≤ 1) (hmin : IsLiquidDropMinimizer V Ω)
    (hMink : SatisfiesMinkowskiInequality Ω) :
    ∃ c : EuclideanSpace ℝ (Fin 3), Ω = closedBall c (ballRadiusOfVolume V) := by
  have hne : Ω.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hv := (isLiquidDropMinimizer_iff.mp hmin).2.1
    rw [hemp, measure_empty, eq_comm, ENNReal.ofReal_eq_zero] at hv; linarith
  refine eq_closedBall_of_minkowski_and_poly_nonpos hΩ hne hmin hMink ?_
  dsimp only
  set u₀ := 2 * Real.sqrt Real.pi * ballRadiusOfVolume V
  set t := Real.sqrt (perimeter volume ⊤ Ω).toReal / u₀
  have hu₀_pos : 0 < u₀ := mul_pos (by positivity) (ballRadiusOfVolume_pos hV0)
  have hu₀_sq : u₀ ^ 2 = ballPerimeterOfVolume V := by
    rw [← four_pi_mul_ballRadiusOfVolume_sq]; dsimp only [u₀]
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
  obtain ⟨hv_fin, _, hV_eq, _⟩ := volume_pos_and_eq_of_isLiquidDropMinimizer hΩ hne hmin
  have hP₀_le_P : ballPerimeterOfVolume V ≤ (perimeter volume ⊤ Ω).toReal := by
    rw [← hV_eq]
    exact (ENNReal.ofReal_le_iff_le_toReal
      (PaperLib.SmoothBoundary.IsCompactSmoothDomain.perimeter_lt_top (by decide) hΩ).ne).mp
      (ballPerimeterOfVolume_le_perimeter hΩ.isClosed.measurableSet.nullMeasurableSet hv_fin)
  have ht_ge : 1 ≤ t := (one_le_div hu₀_pos).mpr
    ((Real.sqrt_sq hu₀_pos.le).symm.trans_le (hu₀_sq ▸ Real.sqrt_le_sqrt hP₀_le_P))
  have ht4_ge : 1 ≤ t ^ 4 := one_le_pow₀ ht_ge
  have h1 : (V - 1) * (t ^ 4 - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (t - 1) ^ 2 * (3 * t ^ 4 + 6 * t ^ 3 + 3 * t ^ 2 + 2 * t + 1) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- **Conditional Roundness via the Minkowski Inequality (Open-Ball `=ᵐ` Form, `0 ≤ V ≤ 1`)**: for
every `0 ≤ V ≤ 1`, any compact smooth-boundary liquid-drop minimizer `Ω ⊆ ℝ³` at volume `V`
satisfying `SatisfiesMinkowskiInequality Ω` coincides Lebesgue almost everywhere with
`ball c (ballRadiusOfVolume V)` for some center `c ∈ ℝ³`. -/
theorem ae_eq_ball_of_isLiquidDropMinimizer_of_minkowski
    {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    (hV0 : 0 ≤ V) (hV1 : V ≤ 1) (hmin : IsLiquidDropMinimizer V Ω)
    (hMink : SatisfiesMinkowskiInequality Ω) :
    ∃ c : EuclideanSpace ℝ (Fin 3), Ω =ᵐ[volume] ball c (ballRadiusOfVolume V) := by
  rcases eq_or_lt_of_le hV0 with rfl | hpos
  · refine ⟨0, ?_⟩
    rw [ballRadiusOfVolume_of_nonpos le_rfl, ball_zero]
    exact (isLiquidDropMinimizer_zero_iff.mp hmin).2
  · obtain ⟨c, rfl⟩ := eq_closedBall_of_isLiquidDropMinimizer_of_minkowski hΩ hpos hV1 hmin hMink
    exact ⟨c, closedBall_ae_eq_ball_fin_three c _⟩

end MinkowskiRoundness

/-! ### 3. Continuity Argument, `1 < V_B`, and Main Theorem `roundBalls_uniquely_minimize` -/

section MainTheorem

/-- Continuity of the ground-state profile `liquidDropGroundState` on `Set.Ici 0`. -/
theorem continuousOn_liquidDropGroundState :
    ContinuousOn liquidDropGroundState (Ici 0) :=
  continuous_liquidDropGroundState.continuousOn

private lemma isOuterMinimizing_of_perimeter_eq_ballPerimeterOfVolume
    {V : ℝ} {Ω : Set E3} (hvol : volume Ω = ENNReal.ofReal V) (hV0 : 0 < V)
    (hP : perimeter volume ⊤ Ω = ENNReal.ofReal (ballPerimeterOfVolume V)) :
    IsOuterMinimizing Ω := by
  refine isOuterMinimizing_iff.mpr fun F hF_m hsub hdiff_fin ↦ ?_
  have hΩ_fin : volume Ω ≠ ⊤ := hvol ▸ ENNReal.ofReal_ne_top
  have hF_fin : volume F ≠ ⊤ := by
    have hsub_u : F ⊆ Ω ∪ (F \ Ω) := fun x hx ↦
      (Classical.em (x ∈ Ω)).elim Or.inl fun hxΩ ↦ Or.inr ⟨hx, hxΩ⟩
    have hle : volume F ≤ volume Ω + volume (F \ Ω) :=
      (measure_mono hsub_u).trans (measure_union_le Ω (F \ Ω))
    exact (hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hΩ_fin.lt_top, hdiff_fin.lt_top⟩)).ne
  have hV_le : V ≤ volume.real F := by
    have hm := ENNReal.toReal_mono hF_fin (measure_mono hsub)
    rwa [hvol, ENNReal.toReal_ofReal hV0.le, ← measureReal_def] at hm
  have hP_mono : ballPerimeterOfVolume V ≤ ballPerimeterOfVolume (volume.real F) := by
    rw [ballPerimeterOfVolume_def, ballPerimeterOfVolume_def, max_eq_left hV0.le,
      max_eq_left (hV0.le.trans hV_le)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hV0.le hV_le (by norm_num)) (by positivity)
  calc perimeter volume ⊤ Ω
      = ENNReal.ofReal (ballPerimeterOfVolume V) := hP
    _ ≤ ENNReal.ofReal (ballPerimeterOfVolume (volume.real F)) := ENNReal.ofReal_le_ofReal hP_mono
    _ ≤ perimeter volume ⊤ F := ballPerimeterOfVolume_le_perimeter hF_m.nullMeasurableSet hF_fin

/-- **Spherical Uniqueness Below `sphericalOptimalityThreshold`**: for every volume
`0 ≤ V < sphericalOptimalityThreshold` and subset `Ω ⊆ ℝ³`, `IsLiquidDropMinimizer V Ω` holds if
and only if `Ω` is Borel measurable and coincides Lebesgue almost everywhere with an open ball
`ball c (ballRadiusOfVolume V)`. -/
theorem isLiquidDropMinimizer_iff_ae_eq_ball_of_lt_sphericalOptimalityThreshold
    {V : ℝ} (hV0 : 0 ≤ V) (hV : V < sphericalOptimalityThreshold)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} :
    IsLiquidDropMinimizer V Ω ↔
      MeasurableSet Ω ∧ ∃ c : EuclideanSpace ℝ (Fin 3),
        Ω =ᵐ[volume] ball c (ballRadiusOfVolume V) := by
  refine ⟨fun hmin ↦ ⟨(isLiquidDropMinimizer_iff.mp hmin).1, ?_⟩, fun ⟨hmeas, c, hae⟩ ↦ ?_⟩
  · rcases eq_or_lt_of_le hV0 with rfl | hpos
    · refine ⟨0, ?_⟩
      rw [ballRadiusOfVolume_of_nonpos le_rfl, ball_zero]
      exact (isLiquidDropMinimizer_zero_iff.mp hmin).2
    · obtain ⟨Ω_reg, hne, hsm, hae_reg, hmin_reg, -, -⟩ :=
        bonaciniCristoferi_smoothRegularity_of_isLiquidDropMinimizer hpos hmin
      have hP_eq := IsLiquidDropMinimizer.perimeter_eq_ballPerimeterOfVolume hmin_reg ⟨hpos, hV⟩
      have hP_real := IsLiquidDropMinimizer.perimeter_toReal_eq_ballPerimeterOfVolume
        hmin_reg ⟨hpos, hV⟩
      have hOM := isOuterMinimizing_of_perimeter_eq_ballPerimeterOfVolume
        (isLiquidDropMinimizer_iff.mp hmin_reg).2.1 hpos hP_eq
      have hMink : SatisfiesMinkowskiInequality Ω_reg :=
        (satisfiesMinkowskiInequality_iff_rpow hsm).mpr (huisken_minkowski_inequality hsm hOM)
      have ht1 : Real.sqrt (perimeter volume ⊤ Ω_reg).toReal /
          (2 * Real.sqrt Real.pi * ballRadiusOfVolume V) = 1 := by
        have hu₀_pos : 0 < 2 * Real.sqrt Real.pi * ballRadiusOfVolume V :=
          mul_pos (by positivity) (ballRadiusOfVolume_pos hpos)
        have hsqrt_eq : Real.sqrt (perimeter volume ⊤ Ω_reg).toReal =
            2 * Real.sqrt Real.pi * ballRadiusOfVolume V := by
          rw [hP_real, ← four_pi_mul_ballRadiusOfVolume_sq,
            show 4 * Real.pi * ballRadiusOfVolume V ^ 2 =
              (2 * Real.sqrt Real.pi * ballRadiusOfVolume V) ^ 2 by
                rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring,
            Real.sqrt_sq hu₀_pos.le]
        rw [hsqrt_eq, div_self hu₀_pos.ne']
      obtain ⟨c, hΩ_eq⟩ := eq_closedBall_of_minkowski_and_poly_nonpos hsm hne hmin_reg hMink
        (by dsimp only; rw [ht1]; norm_num)
      exact ⟨c, hae_reg.trans (hΩ_eq ▸ closedBall_ae_eq_ball_fin_three c _)⟩
  · have hball := isLiquidDropMinimizer_ball_of_le_sphericalOptimalityThreshold hV.le c
    obtain ⟨_, hv, hE⟩ := isLiquidDropMinimizer_iff.mp hball
    exact isLiquidDropMinimizer_iff.mpr
      ⟨hmeas, (measure_congr hae).trans hv, (liquidDropEnergy_congr_ae hae).trans hE⟩

/-- **Continuation Method Non-Ball Minimizer Lemma**: if
`sphericalOptimalityThreshold < ballFissionMass`, there exists a nonempty compact smooth-boundary
domain `Ω ⊆ ℝ³` of volume `sphericalOptimalityThreshold` attaining
`liquidDropEnergyReal Ω = liquidDropGroundState sphericalOptimalityThreshold` that is not a round
closed ball. -/
theorem exists_nonBall_minimizer_at_sphericalOptimalityThreshold
    (hVB : sphericalOptimalityThreshold < ballFissionMass) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
      Ω.Nonempty ∧ IsCompactSmoothDomain Ω ∧ volume.real Ω = sphericalOptimalityThreshold ∧
        liquidDropEnergyReal Ω = liquidDropGroundState sphericalOptimalityThreshold ∧
        IsLiquidDropMinimizer sphericalOptimalityThreshold Ω ∧
        ∀ c : EuclideanSpace ℝ (Fin 3),
          Ω ≠ closedBall c (ballRadiusOfVolume sphericalOptimalityThreshold) := by
  obtain ⟨Ω, hne, hsm, hmin, hnot_ball⟩ :=
    exists_nonBall_compactSmoothDomain_minimizer_at_sphericalOptimalityThreshold hVB
  obtain ⟨_, hvol, _, hEreal⟩ := isLiquidDropMinimizer_iff_real.mp hmin
  refine ⟨Ω, hne, hsm, ?_, hEreal, hmin, hnot_ball⟩
  rw [measureReal_def, hvol, ENNReal.toReal_ofReal sphericalOptimalityThreshold_nonneg]

/-- **Strict Lower Bound `1 < sphericalOptimalityThreshold`**: the spherical optimality threshold
strictly exceeds `1`. -/
theorem one_lt_sphericalOptimalityThreshold : 1 < sphericalOptimalityThreshold := by
  by_contra! hVB_le
  obtain ⟨Ω, _, hsm, _, _, hmin, hnot_ball⟩ :=
    exists_nonBall_minimizer_at_sphericalOptimalityThreshold
      (hVB_le.trans_lt ((by norm_num : (1 : ℝ) < 3).trans three_lt_ballFissionMass))
  have hOM := isOuterMinimizing_of_isLiquidDropMinimizer sphericalOptimalityThreshold_nonneg hVB_le
    (liquidDropGroundState_eq_ballLiquidDropOfVolume_of_le le_rfl) hmin
  obtain ⟨c, hΩ_eq⟩ := eq_closedBall_of_isLiquidDropMinimizer_of_minkowski hsm
    sphericalOptimalityThreshold_pos hVB_le hmin
    ((satisfiesMinkowskiInequality_iff_rpow hsm).mpr (huisken_minkowski_inequality hsm hOM))
  exact hnot_ball c hΩ_eq

/-- **Main Theorem (Volume Form): Round Balls Uniquely Minimize Gamow's Liquid-Drop Energy for
`0 ≤ V ≤ 1`.** -/
theorem roundBalls_uniquely_minimize_le_one
    {V : ℝ} (hV0 : 0 ≤ V) (hV1 : V ≤ 1) {Ω : Set (EuclideanSpace ℝ (Fin 3))} :
    IsLiquidDropMinimizer V Ω ↔
      MeasurableSet Ω ∧ ∃ c : EuclideanSpace ℝ (Fin 3),
        Ω =ᵐ[volume] ball c (ballRadiusOfVolume V) :=
  isLiquidDropMinimizer_iff_ae_eq_ball_of_lt_sphericalOptimalityThreshold hV0
    (hV1.trans_lt one_lt_sphericalOptimalityThreshold)

/-- **Main Theorem (Ball-Radius Form)**: for any ball `ball c₀ R` (`0 ≤ R`) in `ℝ³` with
`volume.real (ball c₀ R) ≤ 1` and any Borel-measurable set `Ω ⊆ ℝ³` with
`volume Ω = volume (ball c₀ R)`, `Ω` minimizes `liquidDropEnergy` among all Borel-measurable sets of
volume `volume (ball c₀ R)` if and only if `Ω =ᵐ[volume] ball c R` for some `c ∈ ℝ³`. -/
theorem roundBalls_uniquely_minimize_ball_radius
    (c₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) (hB : volume.real (ball c₀ R) ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    (hvol : volume Ω = volume (ball c₀ R)) :
    (∀ Ω' : Set (EuclideanSpace ℝ (Fin 3)), MeasurableSet Ω' → volume Ω' = volume (ball c₀ R) →
        liquidDropEnergy Ω ≤ liquidDropEnergy Ω') ↔
      ∃ c : EuclideanSpace ℝ (Fin 3), Ω =ᵐ[volume] ball c R := by
  let V : ℝ := volume.real (ball c₀ R)
  have hv_ball : volume (ball c₀ R) = ENNReal.ofReal V :=
    (ofReal_measureReal measure_ball_ne_top).symm
  have hrad : ballRadiusOfVolume V = R := by
    have hvR : V = 4 * Real.pi / 3 * R ^ 3 := by
      rw [show V = volume.real (ball c₀ R) from rfl, measureReal_def,
        volume_ball_fin_three_of_nonneg c₀ hR, ENNReal.toReal_ofReal (by positivity)]
    rw [hvR, ballRadiusOfVolume_four_pi_div_three_mul_cube hR]
  have hmin_iff : IsLiquidDropMinimizer V Ω ↔
      (∀ Ω' : Set E3, MeasurableSet Ω' → volume Ω' = volume (ball c₀ R) →
        liquidDropEnergy Ω ≤ liquidDropEnergy Ω') := by
    rw [isLiquidDropMinimizer_iff]
    refine ⟨fun ⟨_, _, hE⟩ Ω' hΩ' hv' ↦ ?_, fun hall ↦ ⟨hΩ, hvol.trans hv_ball, ?_⟩⟩
    · rw [hE, liquidDropGroundStateENNReal_def]
      exact iInf_le_of_le Ω' (iInf_le_of_le hΩ' (iInf_le _ (hv'.trans hv_ball)))
    · rw [liquidDropGroundStateENNReal_def]
      exact le_antisymm
        (le_iInf fun Ω' ↦ le_iInf fun hΩ' ↦ le_iInf fun hv' ↦ hall Ω' hΩ' (hv'.trans hv_ball.symm))
        (iInf_le_of_le Ω (iInf_le_of_le hΩ (iInf_le _ (hvol.trans hv_ball))))
  rw [← hmin_iff, roundBalls_uniquely_minimize_le_one (V := V) measureReal_nonneg hB, hrad]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hΩ, h⟩⟩

/-- **`1 + ε` Extension of Round-Ball Uniqueness**: there exists `ε > 0` such that round balls
uniquely minimize `liquidDropEnergy` at every fixed volume `0 ≤ V ≤ 1 + ε`. -/
theorem exists_eps_roundBalls_uniquely_minimize_le_one_add :
    ∃ ε > (0 : ℝ), ∀ ⦃V : ℝ⦄, 0 ≤ V → V ≤ 1 + ε → ∀ ⦃Ω : Set (EuclideanSpace ℝ (Fin 3))⦄,
      IsLiquidDropMinimizer V Ω ↔
        MeasurableSet Ω ∧ ∃ c : EuclideanSpace ℝ (Fin 3),
          Ω =ᵐ[volume] ball c (ballRadiusOfVolume V) :=
  ⟨(sphericalOptimalityThreshold - 1) / 2,
    half_pos (sub_pos.mpr one_lt_sphericalOptimalityThreshold), fun {V} hV0 hV1 {Ω} ↦
      isLiquidDropMinimizer_iff_ae_eq_ball_of_lt_sphericalOptimalityThreshold (V := V) (Ω := Ω) hV0
        (by linarith [hV1, one_lt_sphericalOptimalityThreshold])⟩

/-- **Joint Positive-Volume Non-Vacuity and Strict Uniqueness Witness at `V = 1 / 2`**:
at `R₀ := ballRadiusOfVolume (1 / 2)` (`V = 1 / 2 ∈ (0, 1]`), `ball 0 R₀` has positive radius,
volume `1 / 2 ≤ 1`, and minimizes `liquidDropEnergy`, whereas the equal-volume union `Ω_bad` of two
disjoint closed balls of volume `1 / 4` is not a.e.-equal to any ball and has strictly larger
`liquidDropEnergy`. -/
theorem roundBalls_uniquely_minimize_half_witness :
    let R₀ := ballRadiusOfVolume (1 / 2)
    0 < R₀ ∧ volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) R₀) = 1 / 2 ∧
      volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) R₀) ≤ 1 ∧
      IsLiquidDropMinimizer (1 / 2) (ball (0 : EuclideanSpace ℝ (Fin 3)) R₀) ∧
      ∃ Ω_bad : Set (EuclideanSpace ℝ (Fin 3)), MeasurableSet Ω_bad ∧
        volume Ω_bad = volume (ball (0 : EuclideanSpace ℝ (Fin 3)) R₀) ∧
        (∀ c : EuclideanSpace ℝ (Fin 3), ¬ (Ω_bad =ᵐ[volume] ball c R₀)) ∧
        liquidDropEnergy (ball (0 : EuclideanSpace ℝ (Fin 3)) R₀) < liquidDropEnergy Ω_bad := by
  intro R₀
  have hR₀ : 0 < R₀ := ballRadiusOfVolume_pos (by norm_num)
  have hv_ball : volume (ball (0 : E3) R₀) = ENNReal.ofReal (1 / 2) :=
    volume_ball_ballRadiusOfVolume 0 (1 / 2)
  have hvr_ball : volume.real (ball (0 : E3) R₀) = 1 / 2 := by
    rw [measureReal_def, hv_ball, ENNReal.toReal_ofReal (by norm_num)]
  have hmin_ball : IsLiquidDropMinimizer (1 / 2) (ball (0 : E3) R₀) :=
    (roundBalls_uniquely_minimize_le_one (by norm_num) (by norm_num)).mpr
      ⟨measurableSet_ball, 0, EventuallyEqSet.rfl⟩
  let r : ℝ := ballRadiusOfVolume (1 / 4)
  have hr : 0 < r := ballRadiusOfVolume_pos (by norm_num)
  let e₀ : E3 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let c₂ : E3 := (4 * r) • e₀
  let Ω_bad : Set E3 := closedBall 0 r ∪ closedBall c₂ r
  have hdisj : Disjoint (closedBall (0 : E3) r) (closedBall c₂ r) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have hx1' : ‖x‖ ≤ r := by simpa using mem_closedBall.mp hx1
      have hx2' : ‖x - c₂‖ ≤ r := mem_closedBall.mp hx2
      have hc₂_norm : ‖c₂‖ = 4 * r := by
        rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith [(by congr 1; abel : ‖c₂‖ = ‖x - (x - c₂)‖).trans_le (norm_sub_le _ _)]
  have hsm_bad : IsCompactSmoothDomain Ω_bad :=
    (isCompactSmoothDomain_closedBall 0 hr).union_of_disjoint
      (isCompactSmoothDomain_closedBall c₂ hr) hdisj
  have hmeas_bad : MeasurableSet Ω_bad := hsm_bad.isClosed.measurableSet
  have hv_bad : volume Ω_bad = volume (ball (0 : E3) R₀) := by
    rw [measure_union hdisj measurableSet_closedBall, volume_closedBall_ballRadiusOfVolume,
      volume_closedBall_ballRadiusOfVolume, hv_ball,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hnot_ae : ∀ c : E3, ¬ (Ω_bad =ᵐ[volume] ball c R₀) := fun c hae ↦ by
    have heq : Ω_bad = closedBall c R₀ := IsCompactSmoothDomain.eq_of_ae_eq hsm_bad
      (isCompactSmoothDomain_closedBall c hR₀)
      (hae.trans (closedBall_ae_eq_ball_fin_three c R₀).symm)
    have hmid_mem := (heq ▸ convex_closedBall c R₀) (Or.inl (mem_closedBall_self hr.le))
      (Or.inr (mem_closedBall_self hr.le)) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) • (0 : E3) + (1 / 2 : ℝ) • c₂ = (2 * r) • e₀ by
      simp [c₂, smul_smul]; ring_nf] at hmid_mem
    rcases hmid_mem with hm1 | hm2
    · have h1 : ‖(2 * r) • e₀‖ ≤ r := by simpa using mem_closedBall.mp hm1
      rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)] at h1; linarith
    · have h2 : ‖(2 * r) • e₀ - (4 * r) • e₀‖ ≤ r := mem_closedBall.mp hm2
      rw [show (2 * r) • e₀ - (4 * r) • e₀ = (-(2 * r)) • e₀ by rw [← sub_smul]; ring_nf,
        norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)] at h2
      linarith
  have hle_bad : liquidDropEnergy (ball (0 : E3) R₀) ≤ liquidDropEnergy Ω_bad :=
    hmin_ball.le_liquidDropEnergy hmeas_bad.nullMeasurableSet (hv_bad.trans hv_ball)
  have hne_bad : liquidDropEnergy (ball (0 : E3) R₀) ≠ liquidDropEnergy Ω_bad := fun heq ↦ by
    obtain ⟨_, c, hae⟩ := (roundBalls_uniquely_minimize_le_one (by norm_num) (by norm_num)).mp
      (isLiquidDropMinimizer_iff.mpr ⟨hmeas_bad, hv_bad.trans hv_ball,
        heq.symm.trans (isLiquidDropMinimizer_iff.mp hmin_ball).2.2⟩)
    exact hnot_ae c hae
  exact ⟨hR₀, hvr_ball, by linarith, hmin_ball, Ω_bad, hmeas_bad, hv_bad, hnot_ae,
    lt_of_le_of_ne hle_bad hne_bad⟩

end MainTheorem

end Papers.arxiv_2401_04822
