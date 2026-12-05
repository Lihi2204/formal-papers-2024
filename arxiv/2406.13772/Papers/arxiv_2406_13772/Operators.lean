module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Hoang, Kabe Moen, Carlos Pérez, "A new
   look at subrepresentation formulas", arXiv:2406.13772 (v1), https://arxiv.org/abs/2406.13772.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Harmonic.Muckenhoupt.Defs
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.Average

/-!
# Weighted Potential Operators and Nonlinear Fractional Derivatives

This module formalizes the Muckenhoupt $A_1$ ball-dilation properties, the weighted potential
operators $T_w$ and $T_{w, \alpha}$, and the nonlinear fractional differential operator
$\mathcal{D}^\alpha f$ on $\mathbb{R}^n$ studied in Cong Hoang, Kabe Moen, and Carlos Pérez,
*"A new look at subrepresentation formulas"*, `arXiv:2406.13772v1`, under standard Lean axioms:

1. **Muckenhoupt $A_1$ characteristic equivalence and weighted ball doubling**: equality of the
   maximal-function and ball-essential-infimum $A_1$ characteristics on $\mathbb{R}^n$
   (`muckenhouptOneConst_eq_muckenhouptA1Char`), positive finite weighted ball mass, and exact
   dilation bound $(w\mathrm{d}x)(B(x, t r)) \le t^n [w]_{A_1} (w\mathrm{d}x)(B(x, r))$ for
   $t \ge 1$.
2. **Weighted potential operators $T_w$ and $T_{w, \alpha}$**: extended-nonnegative and Bochner
   integral realizations (`ePotentialOp`, `potentialOp`, `eFracPotentialOp`, `fracPotentialOp`),
   algebraic/order properties, exact `ENNReal.ofReal` bridges, and pointwise integrability at
   every $x \in \mathbb{R}^n$ under boundedness and $|x - y|^{-n - \alpha}$ decay.
3. **Nonlinear fractional differential operator $\mathcal{D}^\alpha f$**: extended-nonnegative and
   Bochner integral definitions (`eNonlinearFracDeriv`, `nonlinearFracDeriv`), Borel measurability,
   everywhere integrability, uniform boundedness, and far-field $|x - y|^{-n - \alpha}$ decay for
   compactly supported Lipschitz functions when $0 < \alpha < 1$, yielding everywhere integrability
   of $T_{w, \alpha}(\mathcal{D}^\alpha f)(x)$ for $w \in A_1$.

## Main declarations

* `Papers.arxiv_2406_13772.muckenhouptOneConst_eq_muckenhouptA1Char`,
  `Papers.arxiv_2406_13772.isMuckenhouptOne_iff_isMuckenhouptA1`,
  `Papers.arxiv_2406_13772.withDensity_ball_pos_of_isMuckenhouptOne`,
  `Papers.arxiv_2406_13772.withDensity_ball_lt_top_of_isMuckenhouptOne`,
  `Papers.arxiv_2406_13772.withDensity_ball_mul_le_of_isMuckenhouptOne`,
  `Papers.arxiv_2406_13772.withDensity_ball_two_mul_le_of_isMuckenhouptOne`
* `Papers.arxiv_2406_13772.ePotentialOp`, `Papers.arxiv_2406_13772.potentialOp`,
  `Papers.arxiv_2406_13772.eFracPotentialOp`, `Papers.arxiv_2406_13772.fracPotentialOp`,
  `Papers.arxiv_2406_13772.ofReal_fracPotentialOp_eq_eFracPotentialOp`,
  `Papers.arxiv_2406_13772.ofReal_potentialOp_eq_ePotentialOp`,
  `Papers.arxiv_2406_13772.integrable_fracPotentialOp_of_bdd_decay`,
  `Papers.arxiv_2406_13772.integrable_potentialOp_of_bdd_decay`,
  `Papers.arxiv_2406_13772.integrable_fracPotentialOp_of_hasCompactSupport`
* `Papers.arxiv_2406_13772.eNonlinearFracDeriv`, `Papers.arxiv_2406_13772.nonlinearFracDeriv`,
  `Papers.arxiv_2406_13772.integrable_nonlinearFracDeriv_integrand`,
  `Papers.arxiv_2406_13772.ofReal_nonlinearFracDeriv_eq_eNonlinearFracDeriv`,
  `Papers.arxiv_2406_13772.exists_bdd_and_decay_nonlinearFracDeriv`,
  `Papers.arxiv_2406_13772.integrable_fracPotentialOp_nonlinearFracDeriv`

## Source correspondence

* `main.tex` (`arXiv:2406.13772v1`):
  - Section 1 (`\eqref{PotA1}`, lines 353–409): `ePotentialOp`, `potentialOp`, `eFracPotentialOp`,
    `fracPotentialOp`, `eNonlinearFracDeriv`, `nonlinearFracDeriv`.
  - Section 2–3 (lines 515–909): Muckenhoupt $A_1$ ball-dilation and pointwise integrability of
    weighted potential operators applied to compactly supported Lipschitz inputs and their
    nonlinear fractional derivatives.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2406_13772

/-! ### 1. Euclidean Geometry Helpers and Muckenhoupt $A_1$ Characteristic Equivalence -/

section MuckenhouptA1

private lemma nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  exact Module.finrank_pos_iff.mp hpos

private lemma volume_singleton_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    volume ({x} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  have := nontrivial_euclideanSpace_of_one_le hn
  exact measure_singleton x

private lemma volume_sphere_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    volume (Metric.sphere x r) = 0 := by
  have := nontrivial_euclideanSpace_of_one_le hn
  exact Measure.addHaar_sphere volume x r

private lemma withDensity_singleton_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    (volume.withDensity w) ({x} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  rw [withDensity_apply _ (measurableSet_singleton x),
    setLIntegral_measure_zero _ _ (volume_singleton_eq_zero hn x)]

private lemma withDensity_sphere_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    (volume.withDensity w) (Metric.sphere x r) = 0 := by
  rw [withDensity_apply _ isClosed_sphere.measurableSet,
    setLIntegral_measure_zero _ _ (volume_sphere_eq_zero hn x r)]

private lemma volume_ball_mul {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) :
    volume (Metric.ball x (t * r)) =
      ENNReal.ofReal (t ^ n) * volume (Metric.ball x r) := by
  rw [Measure.addHaar_ball_of_pos volume x (mul_pos ht hr),
    Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
    mul_pow, ENNReal.ofReal_mul (pow_nonneg ht.le n), mul_assoc]

private lemma ae_withDensity_ball_pos {n : ℕ} (hn : 1 ≤ n)
    (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ y ∂(volume.withDensity w),
      0 < (volume.withDensity w) (Metric.ball x ‖x - y‖) := by
  let μw := volume.withDensity w
  let S : Set ℝ := {r : ℝ | 0 < r ∧ μw (Metric.ball x r) = 0}
  by_cases hS_empty : S = ∅
  · rw [ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) (withDensity_singleton_eq_zero hn w x)
    simp only [not_lt, nonpos_iff_eq_zero, mem_singleton_iff] at hy ⊢
    by_contra hyx
    have hnorm : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr (Ne.symm hyx)
    have hmem : ‖x - y‖ ∈ S := ⟨hnorm, hy⟩
    rw [hS_empty] at hmem
    exact hmem
  · obtain ⟨r₁, hr₁⟩ := nonempty_iff_ne_empty.mpr hS_empty
    by_cases hS_bdd : BddAbove S
    · let r₀ : ℝ := sSup S
      have hr₀_pos : 0 < r₀ := hr₁.1.trans_le (le_csSup hS_bdd hr₁)
      have hball_r₀ : μw (Metric.ball x r₀) = 0 := by
        have hunion : Metric.ball x r₀ =
            ⋃ k : ℕ, Metric.ball x (r₀ - r₀ / ((k : ℝ) + 2)) := by
          ext z; simp only [mem_ball, mem_iUnion]; refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
          · obtain ⟨k, hk⟩ := exists_nat_gt (r₀ / (r₀ - dist z x))
            have hsub : 0 < r₀ - dist z x := sub_pos.mpr hz
            refine ⟨k, ?_⟩
            have hk' : r₀ / ((k : ℝ) + 2) < r₀ - dist z x := by
              rw [div_lt_iff₀ (by positivity), mul_comm]
              have hk2 : r₀ / (r₀ - dist z x) < (k : ℝ) + 2 := by linarith
              exact (div_lt_iff₀ hsub).mp hk2
            linarith
          · have hpos : 0 < r₀ / ((k : ℝ) + 2) := by positivity
            linarith
        rw [hunion]
        refine measure_iUnion_null fun k ↦ ?_
        have hlt : r₀ - r₀ / ((k : ℝ) + 2) < r₀ :=
          sub_lt_self r₀ (div_pos hr₀_pos (by positivity))
        obtain ⟨rk, hrkS, hrk_gt⟩ := (lt_csSup_iff hS_bdd ⟨r₁, hr₁⟩).mp hlt
        exact measure_mono_null (ball_subset_ball hrk_gt.le) hrkS.2
      rw [ae_iff]
      have hsub : {y | ¬ 0 < μw (Metric.ball x ‖x - y‖)} ⊆
          ({x} ∪ Metric.ball x r₀) ∪ Metric.sphere x r₀ := fun y hy ↦ by
        simp only [mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hy
        by_cases hyx : y = x
        · exact Or.inl (Or.inl hyx)
        · have hnorm : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr (Ne.symm hyx)
          have hle : ‖x - y‖ ≤ r₀ := le_csSup hS_bdd ⟨hnorm, hy⟩
          rcases hle.lt_or_eq with hlt | heq
          · exact Or.inl (Or.inr (by rw [mem_ball, dist_comm, dist_eq_norm]; exact hlt))
          · exact Or.inr (by rw [mem_sphere, dist_comm, dist_eq_norm]; exact heq)
      exact measure_mono_null hsub (measure_union_null
        (measure_union_null (withDensity_singleton_eq_zero hn w x) hball_r₀)
        (withDensity_sphere_eq_zero hn w x r₀))
    · have huniv : μw univ = 0 := by
        have hunion : (univ : Set (EuclideanSpace ℝ (Fin n))) =
            ⋃ k : ℕ, Metric.ball x ((k : ℝ) + 1) := by
          ext z; simp only [mem_univ, mem_iUnion, mem_ball, true_iff]
          obtain ⟨k, hk⟩ := exists_nat_gt (dist z x)
          exact ⟨k, hk.trans (by linarith)⟩
        rw [hunion]
        refine measure_iUnion_null fun k ↦ ?_
        rw [not_bddAbove_iff] at hS_bdd
        obtain ⟨rk, hrkS, hrk_gt⟩ := hS_bdd ((k : ℝ) + 1)
        exact measure_mono_null (ball_subset_ball hrk_gt.le) hrkS.2
      rw [ae_iff]
      exact measure_mono_null (subset_univ _) huniv

/-- On Euclidean space $\mathbb{R}^n$, for any weight $w : \mathbb{R}^n \to [0, \infty]$ satisfying
$0 < w(x) < \infty$ almost everywhere with respect to Lebesgue measure, the uncentered maximal
$A_1$ characteristic `MeasureTheory.muckenhouptOneConst volume w` coincides with the ball
essential-infimum $A_1$ characteristic `MeasureTheory.muckenhouptA1Char volume w`. -/
theorem muckenhouptOneConst_eq_muckenhouptA1Char {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hw : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) :
    MeasureTheory.muckenhouptOneConst volume w =
      MeasureTheory.muckenhouptA1Char volume w := by
  refine le_antisymm ?_ ?_
  · refine (MeasureTheory.muckenhouptOneConst_le_iff hw).mpr ?_
    rcases eq_or_ne (MeasureTheory.muckenhouptA1Char volume w) ∞ with htop | hfin
    · filter_upwards [hw] with y ⟨hy0, _⟩
      simp [htop, ENNReal.top_mul hy0.ne']
    · set K := MeasureTheory.muckenhouptA1Char volume w
      have hballs := (MeasureTheory.muckenhouptA1Char_le_iff hw).mp (le_refl K)
      let c : ℕ → EuclideanSpace ℝ (Fin n) :=
        TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin n))
      have hdense : DenseRange c :=
        TopologicalSpace.denseRange_denseSeq (EuclideanSpace ℝ (Fin n))
      have hcnt : ∀ᵐ y ∂volume, ∀ (k : ℕ) (q : ℚ), (0 : ℝ) < q →
          y ∈ Metric.ball (c k) q →
            ⨍⁻ z in Metric.ball (c k) q, w z ∂volume ≤ K * w y := by
        rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro q
        by_cases hq : (0 : ℝ) < q
        · have hB0 : volume (Metric.ball (c k) (q : ℝ)) ≠ 0 :=
            (Metric.measure_ball_pos volume (c k) hq).ne'
          have hBtop : volume (Metric.ball (c k) (q : ℝ)) ≠ ∞ := measure_ball_lt_top.ne
          filter_upwards [(ae_restrict_iff' measurableSet_ball).mp
            (hballs (c k) q hq hB0 hBtop)] with y hy _ hy_mem using hy hy_mem
        · exact .of_forall fun _ hq' ↦ (hq hq').elim
      filter_upwards [hw, hcnt] with y ⟨_, hytop⟩ hy_balls
      refine TauCeti.uncenteredMaximalFunction_le fun x R hyx ↦ ?_
      have hR : 0 < R := pos_of_mem_ball hyx
      have hstep : ∀ m : ℕ, ⨍⁻ z in Metric.ball x R, ‖w z‖ₑ ∂volume ≤
          ENNReal.ofReal ((1 + ((m : ℝ) + 1)⁻¹) ^ n) * (K * w y) := fun m ↦ by
        set ε : ℝ := R / (2 * ((m : ℝ) + 1))
        have hε : 0 < ε := by positivity
        obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hdense x ε hε
        obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show R + ε < R + 2 * ε by linarith)
        have hq_pos : (0 : ℝ) < q := by linarith
        have hsub : Metric.ball x R ⊆ Metric.ball (c k) q := fun z hz ↦ by
          rw [mem_ball] at hz ⊢
          calc dist z (c k) ≤ dist z x + dist x (c k) := dist_triangle z x (c k)
            _ < R + ε := add_lt_add hz hk
            _ < q := hq_gt
        have hvol_le : volume (Metric.ball (c k) (q : ℝ)) / volume (Metric.ball x R) ≤
            ENNReal.ofReal ((1 + ((m : ℝ) + 1)⁻¹) ^ n) := by
          have hR0 : volume (Metric.ball x R) ≠ 0 :=
            (Metric.measure_ball_pos volume x hR).ne'
          have hRtop : volume (Metric.ball x R) ≠ ∞ := measure_ball_lt_top.ne
          have hq_bound : (q : ℝ) ≤ (1 + ((m : ℝ) + 1)⁻¹) * R := by
            have h2ε : R + 2 * ε = (1 + ((m : ℝ) + 1)⁻¹) * R := by
              dsimp [ε]; field_simp
            linarith
          have hvol_eq : volume (Metric.ball (c k) ((1 + ((m : ℝ) + 1)⁻¹) * R)) =
              ENNReal.ofReal ((1 + ((m : ℝ) + 1)⁻¹) ^ n) * volume (Metric.ball x R) := by
            rw [Measure.addHaar_ball_center volume (c k),
              ← Measure.addHaar_ball_center volume x,
              volume_ball_mul x (by positivity) hR]
          calc volume (Metric.ball (c k) (q : ℝ)) / volume (Metric.ball x R)
              ≤ volume (Metric.ball (c k) ((1 + ((m : ℝ) + 1)⁻¹) * R)) /
                  volume (Metric.ball x R) :=
                ENNReal.div_le_div_right (measure_mono (ball_subset_ball hq_bound)) _
            _ = ENNReal.ofReal ((1 + ((m : ℝ) + 1)⁻¹) ^ n) := by
                rw [hvol_eq, ENNReal.mul_div_cancel_right hR0 hRtop]
        calc ⨍⁻ z in Metric.ball x R, ‖w z‖ₑ ∂volume
            ≤ (volume (Metric.ball (c k) (q : ℝ)) / volume (Metric.ball x R)) *
                ⨍⁻ z in Metric.ball (c k) (q : ℝ), ‖w z‖ₑ ∂volume :=
              TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hsub measure_ball_lt_top.ne
          _ ≤ ENNReal.ofReal ((1 + ((m : ℝ) + 1)⁻¹) ^ n) * (K * w y) := by
              simp only [eNorm_eq_self]
              exact mul_le_mul' hvol_le (hy_balls k q hq_pos (hsub hyx))
      have htend_inv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have htend_fac : Tendsto
          (fun m : ℕ ↦ ENNReal.ofReal ((1 + ((m : ℝ) + 1)⁻¹) ^ n)) atTop (𝓝 1) := by
        simpa using ENNReal.tendsto_ofReal
          (((tendsto_const_nhds (x := (1 : ℝ))).add htend_inv).pow n)
      have hKw_fin : K * w y ≠ ∞ := ENNReal.mul_ne_top hfin hytop.ne
      have htend : Tendsto
          (fun m : ℕ ↦ ENNReal.ofReal ((1 + ((m : ℝ) + 1)⁻¹) ^ n) * (K * w y))
          atTop (𝓝 (K * w y)) := by
        simpa only [one_mul] using ENNReal.Tendsto.mul_const htend_fac (.inr hKw_fin)
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend hstep
  · refine (MeasureTheory.muckenhouptA1Char_le_iff hw).mpr fun x r _ _ _ ↦ ?_
    filter_upwards [ae_restrict_of_ae
      (MeasureTheory.ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hw),
      ae_restrict_mem measurableSet_ball] with y hy hyB
    have h1 : ⨍⁻ z in Metric.ball x r, w z ∂volume ≤
        TauCeti.uncenteredMaximalFunction volume w y := by
      simpa only [eNorm_eq_self] using
        TauCeti.setLAverage_le_uncenteredMaximalFunction (μ := volume) w hyB
    exact h1.trans hy

/-- On Euclidean space $\mathbb{R}^n$, `MeasureTheory.IsMuckenhouptOne volume w` holds if and only
if `w` is Lebesgue almost everywhere measurable and satisfies
`MeasureTheory.IsMuckenhouptA1 volume w`. -/
theorem isMuckenhouptOne_iff_isMuckenhouptA1 {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} :
    MeasureTheory.IsMuckenhouptOne volume w ↔
      AEMeasurable w volume ∧ MeasureTheory.IsMuckenhouptA1 volume w := by
  rw [MeasureTheory.isMuckenhouptOne_iff_muckenhouptOneConst_lt_top,
    MeasureTheory.isMuckenhouptA1_iff_muckenhouptA1Char_lt_top]
  exact and_congr_right fun _ ↦ and_congr_right fun hw ↦ by
    rw [muckenhouptOneConst_eq_muckenhouptA1Char hw]

/-- Every open ball of positive radius in $\mathbb{R}^n$ has strictly positive weighted mass under
an $A_1$ weight. -/
theorem withDensity_ball_pos_of_isMuckenhouptOne {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : MeasureTheory.IsMuckenhouptOne volume w)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    0 < (volume.withDensity w) (Metric.ball x r) :=
  MeasureTheory.withDensity_ball_pos hw.1 (hw.2.1.mono fun _ h ↦ h.1)
    (Metric.measure_ball_pos volume x hr)

/-- Every open ball of positive radius in $\mathbb{R}^n$ has finite weighted mass under an $A_1$
weight. -/
theorem withDensity_ball_lt_top_of_isMuckenhouptOne {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : MeasureTheory.IsMuckenhouptOne volume w)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (volume.withDensity w) (Metric.ball x r) < ∞ :=
  (hw.isMuckenhouptWeight one_lt_two).withDensity_ball_lt_top one_lt_two hr measure_ball_lt_top

/-- Quantitative ball-dilation bound for an $A_1$ weight on $\mathbb{R}^n$: for $r > 0$ and
$t \ge 1$, the weighted mass of $B(x, t r)$ is at most $t^n [w]_{A_1}$ times the weighted mass of
$B(x, r)$. -/
theorem withDensity_ball_mul_le_of_isMuckenhouptOne {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : MeasureTheory.IsMuckenhouptOne volume w)
    (x : EuclideanSpace ℝ (Fin n)) {r t : ℝ} (hr : 0 < r) (ht : 1 ≤ t) :
    (volume.withDensity w) (Metric.ball x (t * r)) ≤
      ENNReal.ofReal (t ^ n) * MeasureTheory.muckenhouptOneConst volume w *
        (volume.withDensity w) (Metric.ball x r) := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  set B := Metric.ball x r
  set Bt := Metric.ball x (t * r)
  have hsub : B ⊆ Bt := ball_subset_ball (le_mul_of_one_le_left hr.le ht)
  have hB0 : volume B ≠ 0 := (Metric.measure_ball_pos volume x hr).ne'
  have hBtop : volume B ≠ ∞ := measure_ball_lt_top.ne
  have htn0 : ENNReal.ofReal (t ^ n) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos ht_pos n)).ne'
  have htntop : ENNReal.ofReal (t ^ n) ≠ ∞ := ENNReal.ofReal_ne_top
  have hae : ∀ᵐ y ∂volume.restrict B,
      ⨍⁻ z in Bt, w z ∂volume ≤ MeasureTheory.muckenhouptOneConst volume w * w y := by
    filter_upwards [ae_restrict_of_ae
      (MeasureTheory.ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hw.2.1),
      ae_restrict_mem measurableSet_ball] with y hy hyB
    have h1 : ⨍⁻ z in Bt, w z ∂volume ≤
        TauCeti.uncenteredMaximalFunction volume w y := by
      simpa only [eNorm_eq_self] using
        TauCeti.setLAverage_le_uncenteredMaximalFunction (μ := volume) w (hsub hyB)
    exact h1.trans hy
  have hint : volume B * ⨍⁻ z in Bt, w z ∂volume ≤
      MeasureTheory.muckenhouptOneConst volume w * (volume.withDensity w) B := by
    calc volume B * ⨍⁻ z in Bt, w z ∂volume
        = ∫⁻ _ in B, (⨍⁻ z in Bt, w z ∂volume) ∂volume := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in B, MeasureTheory.muckenhouptOneConst volume w * w y ∂volume :=
          lintegral_mono_ae hae
      _ = MeasureTheory.muckenhouptOneConst volume w * (volume.withDensity w) B := by
          rw [lintegral_const_mul'' _ hw.1.restrict, withDensity_apply _ measurableSet_ball]
  have hlhs : volume B * ⨍⁻ z in Bt, w z ∂volume =
      (volume.withDensity w) Bt / ENNReal.ofReal (t ^ n) := by
    rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball, volume_ball_mul x ht_pos hr,
      ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inl htn0) (.inl htntop)]
    calc volume B * ((ENNReal.ofReal (t ^ n))⁻¹ * (volume B)⁻¹ * (volume.withDensity w) Bt)
        = (volume B * (volume B)⁻¹) *
            ((ENNReal.ofReal (t ^ n))⁻¹ * (volume.withDensity w) Bt) := by ring
      _ = (volume.withDensity w) Bt / ENNReal.ofReal (t ^ n) := by
          rw [ENNReal.mul_inv_cancel hB0 hBtop, one_mul, ENNReal.div_eq_inv_mul]
  rw [hlhs] at hint
  calc (volume.withDensity w) Bt
      = ENNReal.ofReal (t ^ n) * ((volume.withDensity w) Bt / ENNReal.ofReal (t ^ n)) := by
        rw [ENNReal.mul_div_cancel htn0 htntop]
    _ ≤ ENNReal.ofReal (t ^ n) *
          (MeasureTheory.muckenhouptOneConst volume w * (volume.withDensity w) B) :=
        mul_le_mul_right hint _
    _ = ENNReal.ofReal (t ^ n) * MeasureTheory.muckenhouptOneConst volume w *
          (volume.withDensity w) B := by ring

/-- Open-ball doubling bound for an $A_1$ weight on $\mathbb{R}^n$: for $r > 0$,
$(w\mathrm{d}x)(B(x, 2 r)) \le 2^n [w]_{A_1} (w\mathrm{d}x)(B(x, r))$. -/
theorem withDensity_ball_two_mul_le_of_isMuckenhouptOne {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : MeasureTheory.IsMuckenhouptOne volume w)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (volume.withDensity w) (Metric.ball x (2 * r)) ≤
      ENNReal.ofReal (2 ^ n) * MeasureTheory.muckenhouptOneConst volume w *
        (volume.withDensity w) (Metric.ball x r) :=
  withDensity_ball_mul_le_of_isMuckenhouptOne hw x hr one_le_two

end MuckenhouptA1

/-! ### 2. Weighted Potential Operators $T_w$ and $T_{w, \alpha}$ -/

section WeightedPotential

/-- Extended-nonnegative weighted potential operator
$T_w f(x) = \int_{\mathbb{R}^n} \frac{\|x - y\|}{w(B(x, \|x - y\|))} f(y) w(y)\,\mathrm{d}y$. -/
def ePotentialOp {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ‖x - y‖ / (volume.withDensity w) (Metric.ball x ‖x - y‖) * f y
    ∂(volume.withDensity w)

/-- Definitional unfolding of `ePotentialOp`. -/
theorem ePotentialOp_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ePotentialOp w f = fun x ↦ ∫⁻ y,
      ENNReal.ofReal ‖x - y‖ / (volume.withDensity w) (Metric.ball x ‖x - y‖) * f y
        ∂(volume.withDensity w) := rfl

theorem ePotentialOp_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    ePotentialOp w f x = ∫⁻ y,
      ENNReal.ofReal ‖x - y‖ / (volume.withDensity w) (Metric.ball x ‖x - y‖) * f y
        ∂(volume.withDensity w) := rfl

/-- Real-valued Bochner weighted potential operator
$T_w f(x) = \int_{\mathbb{R}^n} \frac{\|x - y\|}{w(B(x, \|x - y\|))} f(y) w(y)\,\mathrm{d}y$. -/
def potentialOp {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, (‖x - y‖ / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) * f y
    ∂(volume.withDensity w)

/-- Definitional unfolding of `potentialOp`. -/
theorem potentialOp_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    potentialOp w f = fun x ↦ ∫ y,
      (‖x - y‖ / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) * f y
        ∂(volume.withDensity w) := rfl

theorem potentialOp_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    potentialOp w f x = ∫ y,
      (‖x - y‖ / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) * f y
        ∂(volume.withDensity w) := rfl

/-- Extended-nonnegative fractional weighted potential operator
$T_{w, \alpha} f(x) = \int_{\mathbb{R}^n} \frac{\|x - y\|^\alpha}{w(B(x, \|x - y\|))} f(y)
w(y)\,\mathrm{d}y$. -/
def eFracPotentialOp {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ α) / (volume.withDensity w) (Metric.ball x ‖x - y‖) * f y
    ∂(volume.withDensity w)

/-- Definitional unfolding of `eFracPotentialOp`. -/
theorem eFracPotentialOp_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    eFracPotentialOp w α f = fun x ↦ ∫⁻ y,
      ENNReal.ofReal (‖x - y‖ ^ α) / (volume.withDensity w) (Metric.ball x ‖x - y‖) * f y
        ∂(volume.withDensity w) := rfl

theorem eFracPotentialOp_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    eFracPotentialOp w α f x = ∫⁻ y,
      ENNReal.ofReal (‖x - y‖ ^ α) / (volume.withDensity w) (Metric.ball x ‖x - y‖) * f y
        ∂(volume.withDensity w) := rfl

/-- Real-valued Bochner fractional weighted potential operator
$T_{w, \alpha} f(x) = \int_{\mathbb{R}^n} \frac{\|x - y\|^\alpha}{w(B(x, \|x - y\|))} f(y)
w(y)\,\mathrm{d}y$. -/
def fracPotentialOp {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, (‖x - y‖ ^ α / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) * f y
    ∂(volume.withDensity w)

/-- Definitional unfolding of `fracPotentialOp`. -/
theorem fracPotentialOp_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    fracPotentialOp w α f = fun x ↦ ∫ y,
      (‖x - y‖ ^ α / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) * f y
        ∂(volume.withDensity w) := rfl

theorem fracPotentialOp_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fracPotentialOp w α f x = ∫ y,
      (‖x - y‖ ^ α / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) * f y
        ∂(volume.withDensity w) := rfl

/-- At order $\alpha = 1$, `eFracPotentialOp` coincides with `ePotentialOp`. -/
@[simp, grind =]
theorem eFracPotentialOp_one {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    eFracPotentialOp w 1 f = ePotentialOp w f := by
  ext x; simp [eFracPotentialOp, ePotentialOp]

/-- At order $\alpha = 1$, `fracPotentialOp` coincides with `potentialOp`. -/
@[simp, grind =]
theorem fracPotentialOp_one {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    fracPotentialOp w 1 f = potentialOp w f := by
  ext x; simp [fracPotentialOp, potentialOp]

@[simp, grind =]
theorem eFracPotentialOp_zero {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    eFracPotentialOp w α 0 x = 0 := by
  simp [eFracPotentialOp]

@[simp, grind =]
theorem ePotentialOp_zero {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin n)) :
    ePotentialOp w 0 x = 0 := by
  rw [← eFracPotentialOp_one, eFracPotentialOp_zero]

@[simp, grind =]
theorem fracPotentialOp_zero {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fracPotentialOp w α 0 x = 0 := by
  simp [fracPotentialOp]

@[simp, grind =]
theorem potentialOp_zero {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin n)) :
    potentialOp w 0 x = 0 := by
  rw [← fracPotentialOp_one, fracPotentialOp_zero]

/-- Scalar homogeneity of `eFracPotentialOp` under finite nonnegative scalar multiplication. -/
theorem eFracPotentialOp_smul {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (α : ℝ) (c : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    eFracPotentialOp w α (c • f) x = (c : ℝ≥0∞) * eFracPotentialOp w α f x := by
  rw [eFracPotentialOp_apply, eFracPotentialOp_apply, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_congr fun y ↦ ?_
  simp only [Pi.smul_apply, ENNReal.smul_def]
  ring

/-- Scalar homogeneity of `ePotentialOp` under finite nonnegative scalar multiplication. -/
theorem ePotentialOp_smul {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (c : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    ePotentialOp w (c • f) x = (c : ℝ≥0∞) * ePotentialOp w f x := by
  rw [← eFracPotentialOp_one, eFracPotentialOp_smul, eFracPotentialOp_one]

/-- Scalar homogeneity of `fracPotentialOp` over $\mathbb{R}$. -/
theorem fracPotentialOp_smul {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (α : ℝ) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fracPotentialOp w α (c • f) x = c * fracPotentialOp w α f x := by
  rw [fracPotentialOp_apply, fracPotentialOp_apply, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Scalar homogeneity of `potentialOp` over $\mathbb{R}$. -/
theorem potentialOp_smul {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    potentialOp w (c • f) x = c * potentialOp w f x := by
  rw [← fracPotentialOp_one, fracPotentialOp_smul, fracPotentialOp_one]

/-- Nonnegativity of `fracPotentialOp` for $(w\mathrm{d}x)$-almost everywhere nonnegative inputs. -/
theorem fracPotentialOp_nonneg {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {α : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ᵐ y ∂(volume.withDensity w), 0 ≤ f y)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fracPotentialOp w α f x := by
  rw [fracPotentialOp_apply]
  refine integral_nonneg_of_ae (hf.mono fun y hy ↦ ?_)
  exact mul_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) measureReal_nonneg) hy

/-- Nonnegativity of `potentialOp` for $(w\mathrm{d}x)$-almost everywhere nonnegative inputs. -/
theorem potentialOp_nonneg {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ᵐ y ∂(volume.withDensity w), 0 ≤ f y)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ potentialOp w f x := by
  rw [← fracPotentialOp_one]
  exact fracPotentialOp_nonneg hf x

/-- Almost-everywhere monotonicity of `eFracPotentialOp`. -/
theorem eFracPotentialOp_mono_ae {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {α : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hle : f₁ ≤ᵐ[volume.withDensity w] f₂) (x : EuclideanSpace ℝ (Fin n)) :
    eFracPotentialOp w α f₁ x ≤ eFracPotentialOp w α f₂ x :=
  lintegral_mono_ae (hle.mono fun _ hy ↦ mul_le_mul_right hy _)

/-- Pointwise monotonicity of `eFracPotentialOp`. -/
theorem eFracPotentialOp_mono {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {α : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hle : f₁ ≤ f₂) (x : EuclideanSpace ℝ (Fin n)) :
    eFracPotentialOp w α f₁ x ≤ eFracPotentialOp w α f₂ x :=
  eFracPotentialOp_mono_ae (.of_forall hle) x

/-- Almost-everywhere monotonicity of `ePotentialOp`. -/
theorem ePotentialOp_mono_ae {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hle : f₁ ≤ᵐ[volume.withDensity w] f₂) (x : EuclideanSpace ℝ (Fin n)) :
    ePotentialOp w f₁ x ≤ ePotentialOp w f₂ x := by
  rw [← eFracPotentialOp_one, ← eFracPotentialOp_one]
  exact eFracPotentialOp_mono_ae hle x

/-- Pointwise monotonicity of `ePotentialOp`. -/
theorem ePotentialOp_mono {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hle : f₁ ≤ f₂) (x : EuclideanSpace ℝ (Fin n)) :
    ePotentialOp w f₁ x ≤ ePotentialOp w f₂ x :=
  ePotentialOp_mono_ae (.of_forall hle) x

/-- Monotonicity of `fracPotentialOp` for integrable $(w\mathrm{d}x)$-ordered inputs. -/
theorem fracPotentialOp_mono {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {α : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf₁ : Integrable
      (fun y ↦ (‖x - y‖ ^ α / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) * f₁ y)
      (volume.withDensity w))
    (hf₂ : Integrable
      (fun y ↦ (‖x - y‖ ^ α / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) * f₂ y)
      (volume.withDensity w))
    (hle : f₁ ≤ᵐ[volume.withDensity w] f₂) :
    fracPotentialOp w α f₁ x ≤ fracPotentialOp w α f₂ x :=
  integral_mono_ae hf₁ hf₂ (hle.mono fun _ hy ↦
    mul_le_mul_of_nonneg_left hy
      (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) measureReal_nonneg))

/-- Monotonicity of `potentialOp` for integrable $(w\mathrm{d}x)$-ordered inputs. -/
theorem potentialOp_mono {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf₁ : Integrable
      (fun y ↦ (‖x - y‖ / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) * f₁ y)
      (volume.withDensity w))
    (hf₂ : Integrable
      (fun y ↦ (‖x - y‖ / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) * f₂ y)
      (volume.withDensity w))
    (hle : f₁ ≤ᵐ[volume.withDensity w] f₂) :
    potentialOp w f₁ x ≤ potentialOp w f₂ x := by
  rw [← fracPotentialOp_one, ← fracPotentialOp_one]
  exact fracPotentialOp_mono (by simpa using hf₁) (by simpa using hf₂) hle

/-- Exact bridge from `fracPotentialOp` to `eFracPotentialOp` for $(w\mathrm{d}x)$-almost everywhere
nonnegative inputs whose weighted integrand is Bochner integrable and whose centered balls have
finite weighted mass. -/
theorem ofReal_fracPotentialOp_eq_eFracPotentialOp {n : ℕ} (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {α : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf_nn : ∀ᵐ y ∂(volume.withDensity w), 0 ≤ f y)
    (hball : ∀ r > 0, (volume.withDensity w) (Metric.ball x r) < ∞)
    (hint : Integrable
      (fun y ↦ (‖x - y‖ ^ α / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) * f y)
      (volume.withDensity w)) :
    ENNReal.ofReal (fracPotentialOp w α f x) =
      eFracPotentialOp w α (fun y ↦ ENNReal.ofReal (f y)) x := by
  have hae_ne : ∀ᵐ y ∂(volume.withDensity w), y ≠ x := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) (withDensity_singleton_eq_zero hn w x)
    simpa using hy
  have hker_nn : ∀ᵐ y ∂(volume.withDensity w),
      0 ≤ (‖x - y‖ ^ α / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) * f y :=
    hf_nn.mono fun y hy ↦
      mul_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) measureReal_nonneg) hy
  rw [fracPotentialOp_apply, ofReal_integral_eq_lintegral_ofReal hint hker_nn,
    eFracPotentialOp_apply]
  refine lintegral_congr_ae ?_
  filter_upwards [hf_nn, hae_ne, ae_withDensity_ball_pos hn w x] with y _ hy_ne hy_pos
  have hr : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr (Ne.symm hy_ne)
  have htop : (volume.withDensity w) (Metric.ball x ‖x - y‖) ≠ ∞ := (hball ‖x - y‖ hr).ne
  have hreal_pos : 0 < (volume.withDensity w).real (Metric.ball x ‖x - y‖) :=
    ENNReal.toReal_pos hy_pos.ne' htop
  rw [ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hr.le _) hreal_pos.le),
    ENNReal.ofReal_div_of_pos hreal_pos, measureReal_def, ENNReal.ofReal_toReal htop]

/-- Exact bridge from `potentialOp` to `ePotentialOp` for $(w\mathrm{d}x)$-almost everywhere
nonnegative inputs whose weighted integrand is Bochner integrable and whose centered balls have
finite weighted mass. -/
theorem ofReal_potentialOp_eq_ePotentialOp {n : ℕ} (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf_nn : ∀ᵐ y ∂(volume.withDensity w), 0 ≤ f y)
    (hball : ∀ r > 0, (volume.withDensity w) (Metric.ball x r) < ∞)
    (hint : Integrable
      (fun y ↦ (‖x - y‖ / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) * f y)
      (volume.withDensity w)) :
    ENNReal.ofReal (potentialOp w f x) =
      ePotentialOp w (fun y ↦ ENNReal.ofReal (f y)) x := by
  rw [← fracPotentialOp_one, ← eFracPotentialOp_one]
  exact ofReal_fracPotentialOp_eq_eFracPotentialOp hn hf_nn hball (by simpa using hint)

/-- Pointwise Bochner integrability at every $x \in \mathbb{R}^n$ ($n \ge 1$) of the fractional
weighted potential integrand for $w \in A_1$, $\alpha > 0$, and any Lebesgue almost-everywhere
strongly measurable $g$ that is globally bounded and decays as $|x - y|^{-n - \alpha}$ at
infinity. -/
theorem integrable_fracPotentialOp_of_bdd_decay {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : MeasureTheory.IsMuckenhouptOne volume w)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    (x : EuclideanSpace ℝ (Fin n))
    (hg_decay : ∃ M R : ℝ, 0 ≤ M ∧ 1 ≤ R ∧ (∀ y, |g y| ≤ M) ∧
      (∀ y, R ≤ ‖x - y‖ → |g y| ≤ M * ‖x - y‖ ^ (-(n : ℝ) - α))) :
    Integrable
      (fun y ↦ (‖x - y‖ ^ α / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) * g y)
      (volume.withDensity w) := by
  obtain ⟨M, R, hM, hR1, hg_bdd, hg_far⟩ := hg_decay
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  set μw := volume.withDensity w
  have hmeas_ball : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      μw.real (Metric.ball x ‖x - y‖)) := by
    have hmono : Monotone (fun r : ℝ ↦ μw (Metric.ball x r)) :=
      fun _ _ hr ↦ measure_mono (ball_subset_ball hr)
    exact ENNReal.measurable_toReal.comp
      (hmono.measurable.comp (continuous_const.sub continuous_id).norm.measurable)
  have hmeas_ker : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖x - y‖ ^ α / μw.real (Metric.ball x ‖x - y‖)) :=
    ((continuous_const.sub continuous_id).norm.measurable.pow_const α).div hmeas_ball
  refine ⟨hmeas_ker.aestronglyMeasurable.mul
    (hg_meas.mono_ac (withDensity_absolutelyContinuous volume w)), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  set F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦
    ‖(‖x - y‖ ^ α / μw.real (Metric.ball x ‖x - y‖)) * g y‖ₑ
  have hK_fin : MeasureTheory.muckenhouptOneConst volume w < ∞ :=
    (MeasureTheory.isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2
  set C_dbl : ℝ≥0∞ := ENNReal.ofReal (2 ^ n) * MeasureTheory.muckenhouptOneConst volume w
  have hC_dbl_lt : C_dbl < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_fin
  -- Near shells: A_k = ball x (R / 2^k) \ ball x (R / 2^(k+1))
  let rn : ℕ → ℝ := fun k ↦ R / (2 : ℝ) ^ k
  have hrn_pos : ∀ k, 0 < rn k := fun k ↦ div_pos hR_pos (pow_pos two_pos k)
  have hnear_shell : ∀ k : ℕ, ∫⁻ y in Metric.ball x (rn k) \ Metric.ball x (rn (k + 1)), F y ∂μw ≤
      (ENNReal.ofReal (M * R ^ α) * C_dbl) * ENNReal.ofReal (2 ^ (-α)) ^ k := fun k ↦ by
    set S := Metric.ball x (rn k) \ Metric.ball x (rn (k + 1))
    have hr1 : 0 < rn (k + 1) := hrn_pos (k + 1)
    have h2r1 : 2 * rn (k + 1) = rn k := by dsimp [rn]; rw [pow_succ']; field_simp
    have hB1_pos : 0 < μw (Metric.ball x (rn (k + 1))) :=
      withDensity_ball_pos_of_isMuckenhouptOne hw x hr1
    have hB1_top : μw (Metric.ball x (rn (k + 1))) < ∞ :=
      withDensity_ball_lt_top_of_isMuckenhouptOne hw x hr1
    have hpt : ∀ y ∈ S, F y ≤ ENNReal.ofReal (M * (rn k) ^ α) /
        μw (Metric.ball x (rn (k + 1))) := fun y ⟨hy_in, hy_out⟩ ↦ by
      rw [mem_ball, dist_comm, dist_eq_norm] at hy_in hy_out
      push Not at hy_out
      have hy_pos : 0 < ‖x - y‖ := hr1.trans_le hy_out
      have hBy_top : μw (Metric.ball x ‖x - y‖) < ∞ :=
        withDensity_ball_lt_top_of_isMuckenhouptOne hw x hy_pos
      have hBy_le : μw.real (Metric.ball x (rn (k + 1))) ≤ μw.real (Metric.ball x ‖x - y‖) :=
        ENNReal.toReal_mono hBy_top.ne (measure_mono (ball_subset_ball hy_out))
      have hB1_real_pos : 0 < μw.real (Metric.ball x (rn (k + 1))) :=
        ENNReal.toReal_pos hB1_pos.ne' hB1_top.ne
      have hreal_bound : ‖(‖x - y‖ ^ α / μw.real (Metric.ball x ‖x - y‖)) * g y‖ ≤
          M * (rn k) ^ α / μw.real (Metric.ball x (rn (k + 1))) := by
        rw [Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_nonneg (Real.rpow_nonneg hy_pos.le α), abs_of_nonneg measureReal_nonneg]
        calc (‖x - y‖ ^ α / μw.real (Metric.ball x ‖x - y‖)) * |g y|
            ≤ ((rn k) ^ α / μw.real (Metric.ball x (rn (k + 1)))) * M :=
              mul_le_mul (div_le_div₀ (Real.rpow_nonneg (hrn_pos k).le α)
                (Real.rpow_le_rpow hy_pos.le hy_in.le hα.le) hB1_real_pos hBy_le)
                (hg_bdd y) (abs_nonneg _) (div_nonneg (Real.rpow_nonneg (hrn_pos k).le α)
                  hB1_real_pos.le)
          _ = M * (rn k) ^ α / μw.real (Metric.ball x (rn (k + 1))) := by ring
      dsimp [F]
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal hreal_bound).trans_eq <| by
        rw [ENNReal.ofReal_div_of_pos hB1_real_pos, measureReal_def,
          ENNReal.ofReal_toReal hB1_top.ne]
    calc ∫⁻ y in S, F y ∂μw
        ≤ ∫⁻ _ in S, (ENNReal.ofReal (M * (rn k) ^ α) / μw (Metric.ball x (rn (k + 1)))) ∂μw :=
          setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt
      _ ≤ (ENNReal.ofReal (M * (rn k) ^ α) / μw (Metric.ball x (rn (k + 1)))) *
            μw (Metric.ball x (rn k)) := by
          rw [setLIntegral_const]
          exact mul_le_mul_right (measure_mono sdiff_subset) _
      _ ≤ ENNReal.ofReal (M * (rn k) ^ α) * C_dbl := by
          have hdbl : μw (Metric.ball x (rn k)) ≤ C_dbl * μw (Metric.ball x (rn (k + 1))) :=
            h2r1 ▸ withDensity_ball_two_mul_le_of_isMuckenhouptOne hw x hr1
          rw [div_eq_mul_inv, mul_assoc]
          refine mul_le_mul_right ?_ _
          calc (μw (Metric.ball x (rn (k + 1))))⁻¹ * μw (Metric.ball x (rn k))
              ≤ (μw (Metric.ball x (rn (k + 1))))⁻¹ *
                  (C_dbl * μw (Metric.ball x (rn (k + 1)))) := mul_le_mul_right hdbl _
            _ = C_dbl * ((μw (Metric.ball x (rn (k + 1))))⁻¹ *
                  μw (Metric.ball x (rn (k + 1)))) := by ring
            _ = C_dbl := by rw [ENNReal.inv_mul_cancel hB1_pos.ne' hB1_top.ne, mul_one]
      _ = (ENNReal.ofReal (M * R ^ α) * C_dbl) * ENNReal.ofReal (2 ^ (-α)) ^ k := by
          have hrnk : M * (rn k) ^ α = M * R ^ α * (2 ^ (-α)) ^ k := by
            dsimp [rn]
            rw [Real.div_rpow hR_pos.le (pow_nonneg two_pos.le k), div_eq_mul_inv,
              ← Real.rpow_natCast 2 k, ← Real.rpow_mul two_pos.le,
              ← Real.rpow_neg two_pos.le, ← Real.rpow_natCast (2 ^ (-α)) k,
              ← Real.rpow_mul two_pos.le]
            ring_nf
          rw [hrnk, ENNReal.ofReal_mul (mul_nonneg hM (Real.rpow_nonneg hR_pos.le α)),
            ENNReal.ofReal_pow (Real.rpow_nonneg two_pos.le _)]
          ring
  -- Far shells: B_k = ball x (2^(k+1) * R) \ ball x (2^k * R)
  let rf : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * R
  have hrf_pos : ∀ k, 0 < rf k := fun k ↦ mul_pos (pow_pos two_pos k) hR_pos
  have hfar_shell : ∀ k : ℕ, ∫⁻ y in Metric.ball x (rf (k + 1)) \ Metric.ball x (rf k), F y ∂μw ≤
      (ENNReal.ofReal (M * R ^ (-(n : ℝ))) * C_dbl) * ENNReal.ofReal (2 ^ (-(n : ℝ))) ^ k :=
    fun k ↦ by
      set S := Metric.ball x (rf (k + 1)) \ Metric.ball x (rf k)
      have hrk : 0 < rf k := hrf_pos k
      have h2rk : 2 * rf k = rf (k + 1) := by dsimp [rf]; rw [pow_succ']; ring
      have hBk_pos : 0 < μw (Metric.ball x (rf k)) :=
        withDensity_ball_pos_of_isMuckenhouptOne hw x hrk
      have hBk_top : μw (Metric.ball x (rf k)) < ∞ :=
        withDensity_ball_lt_top_of_isMuckenhouptOne hw x hrk
      have hpt : ∀ y ∈ S, F y ≤ ENNReal.ofReal (M * (rf k) ^ (-(n : ℝ))) /
          μw (Metric.ball x (rf k)) := fun y ⟨_, hy_out⟩ ↦ by
        rw [mem_ball, dist_comm, dist_eq_norm] at hy_out
        push Not at hy_out
        have hy_pos : 0 < ‖x - y‖ := hrk.trans_le hy_out
        have hyR : R ≤ ‖x - y‖ := by
          have h1k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
          calc R = 1 * R := (one_mul R).symm
            _ ≤ (2 : ℝ) ^ k * R := mul_le_mul_of_nonneg_right h1k hR_pos.le
            _ ≤ ‖x - y‖ := hy_out
        have hBy_top : μw (Metric.ball x ‖x - y‖) < ∞ :=
          withDensity_ball_lt_top_of_isMuckenhouptOne hw x hy_pos
        have hBy_le : μw.real (Metric.ball x (rf k)) ≤ μw.real (Metric.ball x ‖x - y‖) :=
          ENNReal.toReal_mono hBy_top.ne (measure_mono (ball_subset_ball hy_out))
        have hBk_real_pos : 0 < μw.real (Metric.ball x (rf k)) :=
          ENNReal.toReal_pos hBk_pos.ne' hBk_top.ne
        have hpow_le : ‖x - y‖ ^ (-(n : ℝ)) ≤ (rf k) ^ (-(n : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hrk hy_out (neg_nonpos.mpr (Nat.cast_nonneg n))
        have hreal_bound : ‖(‖x - y‖ ^ α / μw.real (Metric.ball x ‖x - y‖)) * g y‖ ≤
            M * (rf k) ^ (-(n : ℝ)) / μw.real (Metric.ball x (rf k)) := by
          rw [Real.norm_eq_abs, abs_mul, abs_div,
            abs_of_nonneg (Real.rpow_nonneg hy_pos.le α), abs_of_nonneg measureReal_nonneg]
          have hnum : ‖x - y‖ ^ α * |g y| ≤ M * (rf k) ^ (-(n : ℝ)) := by
            calc ‖x - y‖ ^ α * |g y|
                ≤ ‖x - y‖ ^ α * (M * ‖x - y‖ ^ (-(n : ℝ) - α)) :=
                  mul_le_mul_of_nonneg_left (hg_far y hyR) (Real.rpow_nonneg hy_pos.le α)
              _ = M * (‖x - y‖ ^ α * ‖x - y‖ ^ (-(n : ℝ) - α)) := by ring
              _ = M * ‖x - y‖ ^ (-(n : ℝ)) := by
                  rw [← Real.rpow_add hy_pos, show α + (-(n : ℝ) - α) = -(n : ℝ) by ring]
              _ ≤ M * (rf k) ^ (-(n : ℝ)) := mul_le_mul_of_nonneg_left hpow_le hM
          calc (‖x - y‖ ^ α / μw.real (Metric.ball x ‖x - y‖)) * |g y|
              = (‖x - y‖ ^ α * |g y|) / μw.real (Metric.ball x ‖x - y‖) := div_mul_eq_mul_div _ _ _
            _ ≤ (M * (rf k) ^ (-(n : ℝ))) / μw.real (Metric.ball x (rf k)) :=
                div_le_div₀ (mul_nonneg hM (Real.rpow_nonneg hrk.le _)) hnum hBk_real_pos hBy_le
        dsimp [F]
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal hreal_bound).trans_eq <| by
          rw [ENNReal.ofReal_div_of_pos hBk_real_pos, measureReal_def,
            ENNReal.ofReal_toReal hBk_top.ne]
      calc ∫⁻ y in S, F y ∂μw
          ≤ ∫⁻ _ in S, (ENNReal.ofReal (M * (rf k) ^ (-(n : ℝ))) /
              μw (Metric.ball x (rf k))) ∂μw :=
            setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt
        _ ≤ (ENNReal.ofReal (M * (rf k) ^ (-(n : ℝ))) / μw (Metric.ball x (rf k))) *
              μw (Metric.ball x (rf (k + 1))) := by
            rw [setLIntegral_const]
            exact mul_le_mul_right (measure_mono sdiff_subset) _
        _ ≤ ENNReal.ofReal (M * (rf k) ^ (-(n : ℝ))) * C_dbl := by
            have hdbl : μw (Metric.ball x (rf (k + 1))) ≤ C_dbl * μw (Metric.ball x (rf k)) :=
              h2rk ▸ withDensity_ball_two_mul_le_of_isMuckenhouptOne hw x hrk
            rw [div_eq_mul_inv, mul_assoc]
            refine mul_le_mul_right ?_ _
            calc (μw (Metric.ball x (rf k)))⁻¹ * μw (Metric.ball x (rf (k + 1)))
                ≤ (μw (Metric.ball x (rf k)))⁻¹ * (C_dbl * μw (Metric.ball x (rf k))) :=
                  mul_le_mul_right hdbl _
              _ = C_dbl * ((μw (Metric.ball x (rf k)))⁻¹ * μw (Metric.ball x (rf k))) := by ring
              _ = C_dbl := by rw [ENNReal.inv_mul_cancel hBk_pos.ne' hBk_top.ne, mul_one]
        _ = (ENNReal.ofReal (M * R ^ (-(n : ℝ))) * C_dbl) *
              ENNReal.ofReal (2 ^ (-(n : ℝ))) ^ k := by
            have hrfk : M * (rf k) ^ (-(n : ℝ)) = M * R ^ (-(n : ℝ)) * (2 ^ (-(n : ℝ))) ^ k := by
              dsimp [rf]
              rw [Real.mul_rpow (pow_nonneg two_pos.le k) hR_pos.le,
                ← Real.rpow_natCast 2 k, ← Real.rpow_mul two_pos.le,
                ← Real.rpow_natCast (2 ^ (-(n : ℝ))) k, ← Real.rpow_mul two_pos.le]
              ring_nf
            rw [hrfk, ENNReal.ofReal_mul (mul_nonneg hM (Real.rpow_nonneg hR_pos.le _)),
              ENNReal.ofReal_pow (Real.rpow_nonneg two_pos.le _)]
            ring
  -- Cover univ by {x} ∪ ⋃_k near_k ∪ ⋃_k far_k
  have hcover : (univ : Set (EuclideanSpace ℝ (Fin n))) =
      {x} ∪ (⋃ k : ℕ, Metric.ball x (rn k) \ Metric.ball x (rn (k + 1))) ∪
        (⋃ k : ℕ, Metric.ball x (rf (k + 1)) \ Metric.ball x (rf k)) := by
    ext y; simp only [mem_univ, true_iff, mem_union, mem_singleton_iff, mem_iUnion, Set.mem_sdiff,
      mem_ball]
    by_cases hyx : y = x
    · exact Or.inl (Or.inl hyx)
    have hd_pos : 0 < dist y x := dist_pos.mpr hyx
    by_cases hyR : dist y x < R
    · left; right
      obtain ⟨k, hk⟩ := exists_nat_gt (Real.logb 2 (R / dist y x))
      have hex : ∃ m : ℕ, rn (m + 1) ≤ dist y x := by
        refine ⟨k, ?_⟩
        dsimp [rn]
        rw [div_le_iff₀ (pow_pos two_pos (k + 1)), ← div_le_iff₀' hd_pos]
        have hpos_div : 0 < R / dist y x := div_pos hR_pos hd_pos
        calc R / dist y x = (2 : ℝ) ^ Real.logb 2 (R / dist y x) :=
              (Real.rpow_logb two_pos (by norm_num) hpos_div).symm
          _ ≤ (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
          _ = (2 : ℝ) ^ (k + 1) := Real.rpow_natCast 2 (k + 1)
      classical
      let m := Nat.find hex
      refine ⟨m, ?_, not_lt.mpr (Nat.find_spec hex)⟩
      rcases eq_or_ne m 0 with hm0 | hm0
      · rw [hm0]; simpa [rn] using hyR
      · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hlt_m : m' < m := by omega
        have hmin : dist y x < rn (m' + 1) := not_le.mp (Nat.find_min hex hlt_m)
        rwa [hm']
    · right
      push Not at hyR
      obtain ⟨k, hk⟩ := exists_nat_gt (Real.logb 2 (dist y x / R))
      have hex : ∃ m : ℕ, dist y x < rf (m + 1) := by
        refine ⟨k, ?_⟩
        dsimp [rf]
        rw [← div_lt_iff₀ hR_pos]
        have hpos_div : 0 < dist y x / R := div_pos hd_pos hR_pos
        calc dist y x / R = (2 : ℝ) ^ Real.logb 2 (dist y x / R) :=
              (Real.rpow_logb two_pos (by norm_num) hpos_div).symm
          _ < (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by push_cast; linarith)
          _ = (2 : ℝ) ^ (k + 1) := Real.rpow_natCast 2 (k + 1)
      classical
      let m := Nat.find hex
      refine ⟨m, Nat.find_spec hex, ?_⟩
      rcases eq_or_ne m 0 with hm0 | hm0
      · rw [hm0]; simpa [rf] using hyR
      · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hlt_m : m' < m := by omega
        have hmin : ¬ dist y x < rf (m' + 1) := Nat.find_min hex hlt_m
        rwa [hm']
  have hsum_near_lt : ∑' k : ℕ, ∫⁻ y in Metric.ball x (rn k) \ Metric.ball x (rn (k + 1)),
      F y ∂μw < ∞ := by
    refine (tsum_le_tsum hnear_shell).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_dbl_lt) ?_
    rw [ENNReal.tsum_geometric]
    have hlt1 : ENNReal.ofReal (2 ^ (-α)) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα))
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt1)
  have hsum_far_lt : ∑' k : ℕ, ∫⁻ y in Metric.ball x (rf (k + 1)) \ Metric.ball x (rf k),
      F y ∂μw < ∞ := by
    refine (tsum_le_tsum hfar_shell).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_dbl_lt) ?_
    rw [ENNReal.tsum_geometric]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlt1 : ENNReal.ofReal (2 ^ (-(n : ℝ))) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hn_pos))
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt1)
  calc ∫⁻ y, F y ∂μw
      = ∫⁻ y in univ, F y ∂μw := setLIntegral_univ F |>.symm
    _ ≤ ∫⁻ y in {x}, F y ∂μw +
          (∫⁻ y in ⋃ k : ℕ, Metric.ball x (rn k) \ Metric.ball x (rn (k + 1)), F y ∂μw) +
          ∫⁻ y in ⋃ k : ℕ, Metric.ball x (rf (k + 1)) \ Metric.ball x (rf k), F y ∂μw := by
        rw [hcover]
        exact (lintegral_union_le _ _ _).trans
          (add_le_add_left (lintegral_union_le _ _ _) _)
    _ ≤ 0 + (∑' k : ℕ, ∫⁻ y in Metric.ball x (rn k) \ Metric.ball x (rn (k + 1)), F y ∂μw) +
          ∑' k : ℕ, ∫⁻ y in Metric.ball x (rf (k + 1)) \ Metric.ball x (rf k), F y ∂μw := by
        rw [setLIntegral_measure_zero _ _ (withDensity_singleton_eq_zero hn w x)]
        exact add_le_add (add_le_add le_rfl (lintegral_iUnion_le _ _)) (lintegral_iUnion_le _ _)
    _ < ∞ := by
        rw [zero_add]
        exact ENNReal.add_lt_top.mpr ⟨hsum_near_lt, hsum_far_lt⟩

/-- Pointwise Bochner integrability at every $x \in \mathbb{R}^n$ ($n \ge 1$) of the first-order
weighted potential integrand for $w \in A_1$ and any bounded, compactly or polynomially decaying
Lebesgue almost-everywhere strongly measurable $g$. -/
theorem integrable_potentialOp_of_bdd_decay {n : ℕ} (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : MeasureTheory.IsMuckenhouptOne volume w)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    (x : EuclideanSpace ℝ (Fin n))
    (hg_decay : ∃ M R : ℝ, 0 ≤ M ∧ 1 ≤ R ∧ (∀ y, |g y| ≤ M) ∧
      (∀ y, R ≤ ‖x - y‖ → |g y| ≤ M * ‖x - y‖ ^ (-(n : ℝ) - 1))) :
    Integrable
      (fun y ↦ (‖x - y‖ / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) * g y)
      (volume.withDensity w) := by
  simpa using integrable_fracPotentialOp_of_bdd_decay hn zero_lt_one hw hg_meas x hg_decay

/-- Pointwise Bochner integrability at every $x \in \mathbb{R}^n$ ($n \ge 1$) of the fractional
weighted potential integrand for $w \in A_1$, $\alpha > 0$, and any bounded compactly supported
Lebesgue almost-everywhere strongly measurable $g$. -/
theorem integrable_fracPotentialOp_of_hasCompactSupport {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : 0 < α) {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hw : MeasureTheory.IsMuckenhouptOne volume w) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_supp : HasCompactSupport g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable
      (fun y ↦ (‖x - y‖ ^ α / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) * g y)
      (volume.withDensity w) := by
  obtain ⟨M₀, hM₀⟩ := hg_bdd
  obtain ⟨S, hS⟩ := hg_supp.isBounded.subset_ball x
  refine integrable_fracPotentialOp_of_bdd_decay hn hα hw hg_meas x
    ⟨max 0 M₀, max 1 S, le_max_left 0 M₀, le_max_left 1 S,
      fun y ↦ (hM₀ y).trans (le_max_right 0 M₀), fun y hy ↦ ?_⟩
  have hy_out : y ∉ Metric.ball x S := by
    rw [mem_ball, dist_comm, dist_eq_norm, not_lt]
    exact (le_max_right 1 S).trans hy
  have hgy0 : g y = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hy_out (hS hmem)
  rw [hgy0, abs_zero]
  exact mul_nonneg (le_max_left 0 M₀) (Real.rpow_nonneg (norm_nonneg _) _)

end WeightedPotential

/-! ### 3. Nonlinear Fractional Differential Operator $\mathcal{D}^\alpha f$ -/

section NonlinearFracDeriv

/-- Extended-nonnegative nonlinear fractional differential operator
$\mathcal{D}^\alpha f(x) = \int_{\mathbb{R}^n} \frac{|f(x) - f(y)|}{\|x - y\|^{n + \alpha}}
\,\mathrm{d}y$. -/
def eNonlinearFracDeriv {n : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume

/-- Definitional unfolding of `eNonlinearFracDeriv`. -/
theorem eNonlinearFracDeriv_def {n : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    eNonlinearFracDeriv α f = fun x ↦
      ∫⁻ y, ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume := rfl

theorem eNonlinearFracDeriv_apply {n : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    eNonlinearFracDeriv α f x =
      ∫⁻ y, ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume := rfl

/-- Real-valued Bochner nonlinear fractional differential operator
$\mathcal{D}^\alpha f(x) = \int_{\mathbb{R}^n} \frac{|f(x) - f(y)|}{\|x - y\|^{n + \alpha}}
\,\mathrm{d}y$. -/
def nonlinearFracDeriv {n : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, |f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α) ∂volume

/-- Definitional unfolding of `nonlinearFracDeriv`. -/
theorem nonlinearFracDeriv_def {n : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    nonlinearFracDeriv α f = fun x ↦
      ∫ y, |f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α) ∂volume := rfl

theorem nonlinearFracDeriv_apply {n : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nonlinearFracDeriv α f x =
      ∫ y, |f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α) ∂volume := rfl

theorem eNonlinearFracDeriv_const {n : ℕ} (α : ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    eNonlinearFracDeriv α (fun _ ↦ c) x = 0 := by
  simp [eNonlinearFracDeriv]

@[simp, grind =]
theorem eNonlinearFracDeriv_zero {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    eNonlinearFracDeriv α 0 x = 0 :=
  eNonlinearFracDeriv_const α 0 x

theorem nonlinearFracDeriv_const {n : ℕ} (α : ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonlinearFracDeriv α (fun _ ↦ c) x = 0 := by
  simp [nonlinearFracDeriv]

@[simp, grind =]
theorem nonlinearFracDeriv_zero {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonlinearFracDeriv α 0 x = 0 :=
  nonlinearFracDeriv_const α 0 x

/-- Absolute scalar homogeneity of `eNonlinearFracDeriv`. -/
theorem eNonlinearFracDeriv_smul {n : ℕ} (α : ℝ) (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    eNonlinearFracDeriv α (c • f) x = ENNReal.ofReal |c| * eNonlinearFracDeriv α f x := by
  rw [eNonlinearFracDeriv_apply, eNonlinearFracDeriv_apply,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, mul_div_assoc]
  rw [ENNReal.ofReal_mul (abs_nonneg c)]

/-- Absolute scalar homogeneity of `nonlinearFracDeriv`. -/
theorem nonlinearFracDeriv_smul {n : ℕ} (α : ℝ) (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nonlinearFracDeriv α (c • f) x = |c| * nonlinearFracDeriv α f x := by
  rw [nonlinearFracDeriv_apply, nonlinearFracDeriv_apply, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, mul_div_assoc]

/-- Pointwise nonnegativity of `nonlinearFracDeriv`. -/
theorem nonlinearFracDeriv_nonneg {n : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ nonlinearFracDeriv α f x :=
  integral_nonneg fun _ ↦ div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Borel measurability of `eNonlinearFracDeriv α f` for Borel-measurable `f`. -/
@[fun_prop]
theorem measurable_eNonlinearFracDeriv {n : ℕ} (α : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) :
    Measurable (eNonlinearFracDeriv α f) := by
  have hsub : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |f p.1 - f p.2|) :=
    continuous_abs.measurable.comp ((hf.comp measurable_fst).sub (hf.comp measurable_snd))
  have hnorm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.1 - p.2‖ ^ ((n : ℝ) + α)) :=
    ((continuous_fst.sub continuous_snd).norm.measurable).pow_const _
  have hf_prod : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (|f p.1 - f p.2| / ‖p.1 - p.2‖ ^ ((n : ℝ) + α))) :=
    ENNReal.measurable_ofReal.comp (hsub.div hnorm)
  simpa only [eNonlinearFracDeriv_def] using hf_prod.lintegral_prod_right'

/-- Borel measurability of `nonlinearFracDeriv α f` for Borel-measurable `f`. -/
@[fun_prop]
theorem measurable_nonlinearFracDeriv {n : ℕ} (α : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) :
    Measurable (nonlinearFracDeriv α f) := by
  have hsub : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |f p.1 - f p.2|) :=
    continuous_abs.measurable.comp ((hf.comp measurable_fst).sub (hf.comp measurable_snd))
  have hnorm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.1 - p.2‖ ^ ((n : ℝ) + α)) :=
    ((continuous_fst.sub continuous_snd).norm.measurable).pow_const _
  simpa only [nonlinearFracDeriv_def] using
    (hsub.div hnorm).stronglyMeasurable.integral_prod_right.measurable

/-- Almost-everywhere strong measurability of `nonlinearFracDeriv α f` for continuous `f`. -/
theorem aestronglyMeasurable_nonlinearFracDeriv_of_continuous {n : ℕ} (α : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    AEStronglyMeasurable (nonlinearFracDeriv α f) volume :=
  (measurable_nonlinearFracDeriv α hf.measurable).aestronglyMeasurable

private lemma lintegral_radial_near {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα1 : α < 1) :
    ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ENNReal.ofReal (‖z‖ ^ (1 - (n : ℝ) - α)) ∂volume < ∞ := by
  have := nontrivial_euclideanSpace_of_one_le hn
  have hnn : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
      fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (1 - (n : ℝ) - α) :=
    .of_forall fun z ↦ Real.rpow_nonneg (norm_nonneg z) _
  have hint : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (1 - (n : ℝ) - α))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume := by
    rw [integrableOn_fun_norm_addHaar volume (f := fun t ↦ t ^ (1 - (n : ℝ) - α)),
      finrank_euclideanSpace_fin]
    have hcongr : EqOn (fun y : ℝ ↦ y ^ (n - 1) • y ^ (1 - (n : ℝ) - α))
        (fun y : ℝ ↦ y ^ (-α)) (Ioo 0 1) := fun y hy ↦ by
      simp only [smul_eq_mul, ← Real.rpow_natCast y (n - 1), ← Real.rpow_add hy.1]
      congr 1; rw [Nat.cast_sub hn]; ring
    rw [integrableOn_congr_fun hcongr measurableSet_Ioo]
    exact (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (by linarith)).1.mono_set Ioo_subset_Ioc_self
  exact ((lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable hnn).mpr hint).lt_top

private lemma lintegral_radial_far {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) :
    ∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
      ENNReal.ofReal (‖z‖ ^ (-(n : ℝ) - α)) ∂volume < ∞ := by
  have := nontrivial_euclideanSpace_of_one_le hn
  let g : ℝ → ℝ := (Ici 1).indicator fun t ↦ t ^ (-(n : ℝ) - α)
  have hint_g : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ g ‖z‖) volume := by
    rw [integrable_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
    have hsupp : Function.support (fun y : ℝ ↦ y ^ (n - 1) • g y) ⊆ Ici 1 := fun y hy ↦ by
      by_contra hy1
      simp [g, hy1] at hy
    refine Integrable.integrableOn ((integrableOn_iff_integrable_of_support_subset hsupp).mp ?_)
    have hcongr : EqOn (fun y : ℝ ↦ y ^ (n - 1) • g y)
        (fun y : ℝ ↦ y ^ (-1 - α)) (Ici 1) := fun y hy ↦ by
      have hy0 : 0 < y := zero_lt_one.trans_le (mem_Ici.mp hy)
      simp only [g, indicator_of_mem hy, smul_eq_mul, ← Real.rpow_natCast y (n - 1),
        ← Real.rpow_add hy0]
      congr 1; rw [Nat.cast_sub hn]; ring
    rw [integrableOn_congr_fun hcongr measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have heq : ∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
      ENNReal.ofReal (‖z‖ ^ (-(n : ℝ) - α)) ∂volume =
      ∫⁻ z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (g ‖z‖) ∂volume := by
    rw [← lintegral_indicator measurableSet_ball.compl]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · have hz1 : ¬ (1 ≤ ‖z‖) := not_le.mpr (by simpa using hz)
      simp [g, hz, hz1]
    · have hz1 : 1 ≤ ‖z‖ := not_lt.mp (by simpa using hz)
      simp [g, hz, hz1]
  rw [heq]
  have hnn : 0 ≤ᵐ[volume] fun z : EuclideanSpace ℝ (Fin n) ↦ g ‖z‖ := .of_forall fun z ↦
    indicator_nonneg (fun _ ht ↦ Real.rpow_nonneg (zero_le_one.trans (mem_Ici.mp ht)) _) _
  exact ((lintegral_ofReal_ne_top_iff_integrable hint_g.aestronglyMeasurable hnn).mpr hint_g).lt_top

/-- Uniform upper bound in $\mathbb{R}_{\ge 0 \infty}$ on `eNonlinearFracDeriv α f` for compactly
supported Lipschitz `f` when $n \ge 1$ and $0 < \alpha < 1$. -/
private lemma exists_eNonlinearFracDeriv_le_lt_top {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_lip : LipschitzWith K f) (hf_supp : HasCompactSupport f) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ x, eNonlinearFracDeriv α f x ≤ C := by
  obtain ⟨B, hB⟩ := hf_lip.continuous.bounded_above_of_compact_support hf_supp
  have hB0 : 0 ≤ B := (norm_nonneg (f 0)).trans (hB 0)
  set I_near := ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
    ENNReal.ofReal (‖z‖ ^ (1 - (n : ℝ) - α)) ∂volume
  set I_far := ∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
    ENNReal.ofReal (‖z‖ ^ (-(n : ℝ) - α)) ∂volume
  refine ⟨ENNReal.ofReal (K : ℝ) * I_near + ENNReal.ofReal (2 * B) * I_far,
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_radial_near hn hα1),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_radial_far hn hα0)⟩, fun x ↦ ?_⟩
  -- Change of variables z = x - y (Measure.measurePreserving_sub_left)
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin n) ↦ x - y) volume volume :=
    Measure.measurePreserving_sub_left volume x
  have hchg : eNonlinearFracDeriv α f x =
      ∫⁻ z, ENNReal.ofReal (|f x - f (x - z)| / ‖z‖ ^ ((n : ℝ) + α)) ∂volume := by
    have hg_m : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (|f x - f (x - z)| / ‖z‖ ^ ((n : ℝ) + α))) := by
      have hf_sub : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ |f x - f (x - z)|) :=
        continuous_abs.comp (continuous_const.sub (hf_lip.continuous.comp
          (continuous_const.sub continuous_id)))
      exact ENNReal.measurable_ofReal.comp
        (hf_sub.measurable.div (continuous_norm.measurable.pow_const _))
    rw [eNonlinearFracDeriv_apply]
    symm
    rw [← hmp.lintegral_comp hg_m]
    refine lintegral_congr fun y ↦ ?_
    simp [sub_sub_cancel]
  rw [hchg, ← lintegral_add_compl _
    (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1))]
  refine add_le_add ?_ ?_
  · -- Near ball: 0 < ‖z‖ < 1 (and {0} has measure 0)
    have h0_null : volume ({(0 : EuclideanSpace ℝ (Fin n))} : Set _) = 0 :=
      volume_singleton_eq_zero hn 0
    have hae0 : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1), z ≠ 0 := by
      rw [ae_restrict_iff' measurableSet_ball, ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) h0_null
      simp only [not_imp, not_ne_iff] at hz
      exact hz.2
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hae0.mono fun z hz0 ↦ ?_)
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hlip : |f x - f (x - z)| ≤ (K : ℝ) * ‖z‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hf_lip.dist_le_mul x (x - z)
    rw [← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |f x - f (x - z)| / ‖z‖ ^ ((n : ℝ) + α)
        ≤ ((K : ℝ) * ‖z‖) / ‖z‖ ^ ((n : ℝ) + α) :=
          div_le_div_of_nonneg_right hlip (Real.rpow_nonneg hzn.le _)
      _ = (K : ℝ) * ‖z‖ ^ (1 - (n : ℝ) - α) := by
          rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg hzn.le]
          congr 1
          nth_rw 1 [← Real.rpow_one ‖z‖]
          rw [← Real.rpow_add hzn]
          congr 1; ring
  · -- Far complement: 1 ≤ ‖z‖
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball.compl fun z hz ↦ ?_
    have hz1 : 1 ≤ ‖z‖ := not_lt.mp (by simpa using hz)
    have hzn : 0 < ‖z‖ := zero_lt_one.trans_le hz1
    have h2B : |f x - f (x - z)| ≤ 2 * B := by
      calc |f x - f (x - z)| ≤ |f x| + |f (x - z)| := abs_sub _ _
        _ ≤ B + B := add_le_add (by simpa using hB x) (by simpa using hB (x - z))
        _ = 2 * B := by ring
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |f x - f (x - z)| / ‖z‖ ^ ((n : ℝ) + α)
        ≤ (2 * B) / ‖z‖ ^ ((n : ℝ) + α) :=
          div_le_div_of_nonneg_right h2B (Real.rpow_nonneg hzn.le _)
      _ = 2 * B * ‖z‖ ^ (-(n : ℝ) - α) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hzn.le,
            show -((n : ℝ) + α) = -(n : ℝ) - α by ring]

/-- Pointwise Lebesgue integrability at every $x \in \mathbb{R}^n$ ($n \ge 1$) of the
$\mathcal{D}^\alpha f(x)$ integrand when $0 < \alpha < 1$ and $f$ is Lipschitz with compact
support. -/
theorem integrable_nonlinearFracDeriv_integrand {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_lip : LipschitzWith K f) (hf_supp : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ |f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) volume := by
  obtain ⟨C, hC_lt, hC⟩ := exists_eNonlinearFracDeriv_le_lt_top hn hα0 hα1 hf_lip hf_supp
  have hmeas : Measurable (fun y ↦ |f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) :=
    (continuous_abs.measurable.comp (measurable_const.sub hf_lip.continuous.measurable)).div
      ((continuous_const.sub continuous_id).norm.measurable.pow_const _)
  have hnn : 0 ≤ᵐ[volume] fun y : EuclideanSpace ℝ (Fin n) ↦
      |f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α) :=
    .of_forall fun y ↦ div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  exact (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hnn).mp
    ((hC x).trans_lt hC_lt).ne

/-- Exact `ENNReal.ofReal` bridge between `nonlinearFracDeriv α f x` and
`eNonlinearFracDeriv α f x` for compactly supported Lipschitz `f` when $n \ge 1$ and
$0 < \alpha < 1$. -/
theorem ofReal_nonlinearFracDeriv_eq_eNonlinearFracDeriv {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_lip : LipschitzWith K f) (hf_supp : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (nonlinearFracDeriv α f x) = eNonlinearFracDeriv α f x := by
  rw [nonlinearFracDeriv_apply, eNonlinearFracDeriv_apply]
  exact ofReal_integral_eq_lintegral_ofReal
    (integrable_nonlinearFracDeriv_integrand hn hα0 hα1 hf_lip hf_supp x)
    (.of_forall fun y ↦ div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))

/-- Global uniform boundedness of `nonlinearFracDeriv α f` on $\mathbb{R}^n$ ($n \ge 1$) for
$0 < \alpha < 1$ and compactly supported Lipschitz `f`. -/
theorem exists_nonlinearFracDeriv_le {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_lip : LipschitzWith K f) (hf_supp : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, nonlinearFracDeriv α f y ≤ M := by
  obtain ⟨C, hC_lt, hC⟩ := exists_eNonlinearFracDeriv_le_lt_top hn hα0 hα1 hf_lip hf_supp
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun y ↦ ?_⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal hC_lt.ne,
    ofReal_nonlinearFracDeriv_eq_eNonlinearFracDeriv hn hα0 hα1 hf_lip hf_supp y]
  exact hC y

/-- Combined global boundedness and $|x - y|^{-n - \alpha}$ far-field decay of
`nonlinearFracDeriv α f` around any base point $x \in \mathbb{R}^n$ ($n \ge 1$) for
$0 < \alpha < 1$ and compactly supported Lipschitz `f`. -/
theorem exists_bdd_and_decay_nonlinearFracDeriv {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_lip : LipschitzWith K f) (hf_supp : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ M R : ℝ, 0 ≤ M ∧ 1 ≤ R ∧ (∀ y, |nonlinearFracDeriv α f y| ≤ M) ∧
      (∀ y, R ≤ ‖x - y‖ → |nonlinearFracDeriv α f y| ≤ M * ‖x - y‖ ^ (-(n : ℝ) - α)) := by
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_nonlinearFracDeriv_le hn hα0 hα1 hf_lip hf_supp
  obtain ⟨S₀, hS₀⟩ := hf_supp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  set S : ℝ := max 1 S₀
  have hsupp_S : tsupport f ⊆ Metric.ball 0 S := hS₀.trans (ball_subset_ball (le_max_right 1 S₀))
  set R : ℝ := 2 * (‖x‖ + S + 1)
  have hR1 : 1 ≤ R := by
    have : 1 ≤ S := le_max_left 1 S₀
    have := norm_nonneg x
    linarith
  have hint_f : Integrable (fun z ↦ |f z|) volume :=
    (hf_lip.continuous.integrable_of_hasCompactSupport hf_supp).norm
  set M₂ : ℝ := 2 ^ ((n : ℝ) + α) * ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) S,
    |f z| ∂volume
  refine ⟨max M₁ M₂, R, le_trans hM₁_nn (le_max_left M₁ M₂), hR1, fun y ↦ ?_, fun y hyR ↦ ?_⟩
  · rw [abs_of_nonneg (nonlinearFracDeriv_nonneg α f y)]
    exact (hM₁ y).trans (le_max_left M₁ M₂)
  · rw [abs_of_nonneg (nonlinearFracDeriv_nonneg α f y)]
    have hy_pos : 0 < ‖x - y‖ := (zero_lt_one.trans_le hR1).trans_le hyR
    have hy_out : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) S := by
      rw [mem_ball, dist_zero_right, not_lt]
      have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := by
        calc ‖x - y‖ = ‖x + (-y)‖ := by rw [sub_eq_add_neg]
          _ ≤ ‖x‖ + ‖-y‖ := norm_add_le x (-y)
          _ = ‖x‖ + ‖y‖ := by rw [norm_neg]
      dsimp [R] at hyR
      linarith
    have hfy0 : f y = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hy_out (hsupp_S hmem)
    have hrestrict : nonlinearFracDeriv α f y =
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) S,
          |f z| / ‖y - z‖ ^ ((n : ℝ) + α) ∂volume := by
      rw [nonlinearFracDeriv_apply]
      symm
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_).trans
        (integral_congr_ae (.of_forall fun z ↦ by simp [hfy0]))
      have hfz0 : f z = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (hsupp_S hmem)
      simp [hfz0]
    rw [hrestrict]
    have hpt : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) S,
        |f z| / ‖y - z‖ ^ ((n : ℝ) + α) ≤
          (2 ^ ((n : ℝ) + α) * ‖x - y‖ ^ (-(n : ℝ) - α)) * |f z| := fun z hz ↦ by
      rw [mem_ball, dist_zero_right] at hz
      have hyz_lb : ‖x - y‖ / 2 ≤ ‖y - z‖ := by
        have h1 : ‖x - y‖ ≤ ‖x - (y - z)‖ + ‖z‖ := by
          rw [show x - y = x - (y - z) - z by abel]
          exact norm_sub_le (x - (y - z)) z
        have h2 : ‖x - (y - z)‖ ≤ ‖x‖ + ‖y - z‖ := norm_sub_le x (y - z)
        have hhalf : ‖x‖ + S < ‖x - y‖ / 2 := by dsimp [R] at hyR; linarith
        linarith
      have hexp_pos : 0 ≤ (n : ℝ) + α := by positivity
      calc |f z| / ‖y - z‖ ^ ((n : ℝ) + α)
          ≤ |f z| / (‖x - y‖ / 2) ^ ((n : ℝ) + α) :=
            div_le_div_of_nonneg_left (abs_nonneg _)
              (Real.rpow_pos_of_pos (half_pos hy_pos) _)
              (Real.rpow_le_rpow (half_pos hy_pos).le hyz_lb hexp_pos)
        _ = (2 ^ ((n : ℝ) + α) * ‖x - y‖ ^ (-(n : ℝ) - α)) * |f z| := by
            rw [Real.div_rpow hy_pos.le two_pos.le, div_div_eq_mul_div, mul_div_assoc,
              div_eq_mul_inv, ← Real.rpow_neg hy_pos.le,
              show -((n : ℝ) + α) = -(n : ℝ) - α by ring]
            ring
    have hint_sub : IntegrableOn (fun z ↦ |f z| / ‖y - z‖ ^ ((n : ℝ) + α))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) S) volume := by
      have hcongr := (integrable_nonlinearFracDeriv_integrand hn hα0 hα1 hf_lip hf_supp y).restrict
        (s := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) S)
      exact Integrable.congr hcongr (.of_forall fun z ↦ by simp [hfy0])
    calc ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) S,
            |f z| / ‖y - z‖ ^ ((n : ℝ) + α) ∂volume
        ≤ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) S,
            (2 ^ ((n : ℝ) + α) * ‖x - y‖ ^ (-(n : ℝ) - α)) * |f z| ∂volume :=
          setIntegral_mono_on hint_sub (hint_f.integrableOn.const_mul _) measurableSet_ball hpt
      _ = M₂ * ‖x - y‖ ^ (-(n : ℝ) - α) := by
          rw [integral_const_mul]; dsimp [M₂]; ring
      _ ≤ max M₁ M₂ * ‖x - y‖ ^ (-(n : ℝ) - α) :=
          mul_le_mul_of_nonneg_right (le_max_right M₁ M₂) (Real.rpow_nonneg hy_pos.le _)

/-- Pointwise Bochner integrability at every $x \in \mathbb{R}^n$ ($n \ge 1$) of the
$T_{w, \alpha}(\mathcal{D}^\alpha f)(x)$ integrand when $w \in A_1$, $0 < \alpha < 1$, and $f$ is
Lipschitz with compact support. -/
theorem integrable_fracPotentialOp_nonlinearFracDeriv {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hw : MeasureTheory.IsMuckenhouptOne volume w) {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_lip : LipschitzWith K f)
    (hf_supp : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable
      (fun y ↦ (‖x - y‖ ^ α / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) *
        nonlinearFracDeriv α f y)
      (volume.withDensity w) :=
  integrable_fracPotentialOp_of_bdd_decay hn hα0 hw
    (aestronglyMeasurable_nonlinearFracDeriv_of_continuous α hf_lip.continuous) x
    (exists_bdd_and_decay_nonlinearFracDeriv hn hα0 hα1 hf_lip hf_supp x)

end NonlinearFracDeriv

end Papers.arxiv_2406_13772

end
