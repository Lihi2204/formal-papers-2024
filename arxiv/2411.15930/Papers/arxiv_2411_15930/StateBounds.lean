module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Giles, "Strong convergence of
   path sensitivities", arXiv:2411.15930, https://arxiv.org/abs/2411.15930. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15930.LocalizedGronwall
public import Papers.arxiv_2411_15930.Setup

import TauCeti.Probability.Finance.SimpleStrategy.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Coupled Vector Sensitivity SDE, Non-Lipschitz Counterexample, and State $L^p$ Bounds

Formalizes the coupled $(S_t, \dot{S}_t)$ system, the non-Lipschitz counterexample for
$(v_1, v_2) \mapsto b'(\theta, v_1) v_2$, and the four foundational $L^p(P)$ state SDE and
Euler–Maruyama estimates from Section 1 (`SDE_analysis.tex:116-128, 153-183`) of Michael B. Giles,
*Strong convergence of path sensitivities* (`arXiv:2411.15930v1`), proved unconditionally under
standard Lean axioms from
`Papers.«arxiv-2411.15930».localized_linearItoProcess_rpow_sSup_sub_const_le`
and `Papers.«arxiv-2411.15930».localized_linearItoProcess_memLp_and_rpow_sSup_sub_le`:
1. **Coupled 2D vector SDE and non-Lipschitz remark** (`SDE_analysis.tex:153-168`):
   `combinedSensitivityDrift`, `combinedSensitivityDiff`, `IsCombinedSensitivitySDE`, and
   `not_lipschitzWith_mul_b'` showing that $(v_1, v_2) \mapsto b'(\theta, v_1) v_2$ fails to be
   globally Lipschitz whenever $b'(\theta, u_1) \ne b'(\theta, v_1)$.
2. **State SDE $L^p$ running-supremum bound** (`SDE_analysis.tex:179`):
   $\sup_{t \in [0, T]} |S_t| \in L^p(P)$ and
   $\mathbb{E}[\sup_{t \in [0, T]} |S_t|^p] \le c_p^{(1)}$.
3. **State SDE $L^p$ increment bounds** (`SDE_analysis.tex:180`):
   $\mathbb{E}[\sup_{s \in [t_0, t]} |S_s - S_{t_0}|^p] \le c_p^{(2)} (t - t_0)^{p/2}$ and
   $\mathbb{E}[|S_t - S_{t_0}|^p] \le c_p^{(2)} (t - t_0)^{p/2}$ for $0 \le t_0 \le t \le T$.
4. **Euler–Maruyama state interpolation $L^p$ running-supremum bound**:
   $\sup_{t \in [0, T]} |\widehat{S}_t| \in L^p(P)$ and
   $\mathbb{E}[\sup_{t \in [0, T]} |\widehat{S}_t|^p] \le \hat{c}_p^{(1)}$ uniformly in $h$.
5. **Euler–Maruyama $O(h^{1/2})$ strong convergence** (`SDE_analysis.tex:121, 182`):
   $\sup_{t \in [0, T]} |\widehat{S}_t - S_t| \in L^p(P)$ and
   $\mathbb{E}[\sup_{t \in [0, T]} |\widehat{S}_t - S_t|^p] \le c_p^{(3)} h^{p/2}$ for all $h > 0$.

## Main declarations

* `Papers.«arxiv-2411.15930».combinedSensitivityDrift`,
  `Papers.«arxiv-2411.15930».combinedSensitivityDiff`,
  `Papers.«arxiv-2411.15930».IsCombinedSensitivitySDE`,
  `Papers.«arxiv-2411.15930».not_lipschitzWith_mul_b'`.
* `Papers.«arxiv-2411.15930».stateSDE_memLp_and_rpow_sSup_le`.
* `Papers.«arxiv-2411.15930».stateSDE_rpow_sSup_sub_le`,
  `Papers.«arxiv-2411.15930».stateSDE_rpow_sub_le`.
* `Papers.«arxiv-2411.15930».eulerStateSDE_memLp_and_rpow_sSup_le`.
* `Papers.«arxiv-2411.15930».eulerStateSDE_memLp_and_rpow_sSup_sub_le`.

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 1 (`SDE_analysis.tex:153-168`): `combinedSensitivityDrift`,
    `combinedSensitivityDiff`, `IsCombinedSensitivitySDE`, `not_lipschitzWith_mul_b'`.
  * Section 1 (`SDE_analysis.tex:116-128, 175-183`): `stateSDE_memLp_and_rpow_sSup_le`,
    `stateSDE_rpow_sSup_sub_le`, `stateSDE_rpow_sub_le`, `eulerStateSDE_memLp_and_rpow_sSup_le`,
    `eulerStateSDE_memLp_and_rpow_sSup_sub_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

/-! ### Coupled 2D vector SDE and non-Lipschitz diffusion remark (`SDE_analysis.tex:153-168`) -/

section CombinedVectorSDE

/-- Combined 2D vector drift $\mathbf{a}(\theta, (v_1, v_2)) = (a(\theta, v_1),
\dot{a}(\theta, v_1) + a'(\theta, v_1) v_2)$ for the coupled system $(S_t, \dot{S}_t)$
(`SDE_analysis.tex:153-156`). -/
@[expose] def combinedSensitivityDrift (a a' da : ℝ → ℝ → ℝ) (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (a θ v.1, da θ v.1 + a' θ v.1 * v.2)

/-- Unapplied definition of `combinedSensitivityDrift`. -/
theorem combinedSensitivityDrift_def (a a' da : ℝ → ℝ → ℝ) (θ : ℝ) :
    combinedSensitivityDrift a a' da θ = fun v : ℝ × ℝ ↦ (a θ v.1, da θ v.1 + a' θ v.1 * v.2) :=
  rfl

/-- Pointwise evaluation of `combinedSensitivityDrift`. -/
@[simp] theorem combinedSensitivityDrift_apply (a a' da : ℝ → ℝ → ℝ) (θ : ℝ) (v : ℝ × ℝ) :
    combinedSensitivityDrift a a' da θ v = (a θ v.1, da θ v.1 + a' θ v.1 * v.2) :=
  rfl

/-- Combined 2D vector diffusion $\mathbf{b}(\theta, (v_1, v_2)) = (b(\theta, v_1),
\dot{b}(\theta, v_1) + b'(\theta, v_1) v_2)$ for the coupled system $(S_t, \dot{S}_t)$
(`SDE_analysis.tex:153-156`). -/
@[expose] def combinedSensitivityDiff (b b' db : ℝ → ℝ → ℝ) (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (b θ v.1, db θ v.1 + b' θ v.1 * v.2)

/-- Unapplied definition of `combinedSensitivityDiff`. -/
theorem combinedSensitivityDiff_def (b b' db : ℝ → ℝ → ℝ) (θ : ℝ) :
    combinedSensitivityDiff b b' db θ = fun v : ℝ × ℝ ↦ (b θ v.1, db θ v.1 + b' θ v.1 * v.2) :=
  rfl

/-- Pointwise evaluation of `combinedSensitivityDiff`. -/
@[simp] theorem combinedSensitivityDiff_apply (b b' db : ℝ → ℝ → ℝ) (θ : ℝ) (v : ℝ × ℝ) :
    combinedSensitivityDiff b b' db θ v = (b θ v.1, db θ v.1 + b' θ v.1 * v.2) :=
  rfl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- Combined 2D vector SDE representation $\mathrm{d}\mathbf{S}_t =
\mathbf{a}(\theta, \mathbf{S}_t)\,\mathrm{d}t + \mathbf{b}(\theta, \mathbf{S}_t)\,\mathrm{d}W_t$
for $\mathbf{S}_t = (S_t, \dot{S}_t)$ (`SDE_analysis.tex:153-156`): the first coordinate solves
the state SDE and the second coordinate solves the linear pathwise sensitivity SDE driven by the
first coordinate. -/
def IsCombinedSensitivitySDE (hW : IsFilteredPreBrownianReal ℱ W P)
    (a a' da b b' db : ℝ → ℝ → ℝ) (θ : ℝ)
    (S₀_vec : Ω → ℝ × ℝ) (S_vec : ℝ≥0 → Ω → ℝ × ℝ) : Prop :=
  IsStateSDE hW a b θ (fun ω ↦ (S₀_vec ω).1) (fun t ω ↦ (S_vec t ω).1) ∧
    IsSensitivitySDE hW a' da b' db θ (fun t ω ↦ (S_vec t ω).1)
      (fun ω ↦ (S₀_vec ω).2) (fun t ω ↦ (S_vec t ω).2)

/-- Unfolding characterization of `IsCombinedSensitivitySDE`. -/
@[simp] theorem isCombinedSensitivitySDE_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    (a a' da b b' db : ℝ → ℝ → ℝ) (θ : ℝ)
    (S₀_vec : Ω → ℝ × ℝ) (S_vec : ℝ≥0 → Ω → ℝ × ℝ) :
    IsCombinedSensitivitySDE hW a a' da b b' db θ S₀_vec S_vec ↔
      IsStateSDE hW a b θ (fun ω ↦ (S₀_vec ω).1) (fun t ω ↦ (S_vec t ω).1) ∧
        IsSensitivitySDE hW a' da b' db θ (fun t ω ↦ (S_vec t ω).1)
          (fun ω ↦ (S₀_vec ω).2) (fun t ω ↦ (S_vec t ω).2) :=
  Iff.rfl

/-- When `S_vec 0 = S₀_vec`, `IsCombinedSensitivitySDE` expresses the coupled system purely in
terms of the coordinates of `S_vec` and `S_vec 0`. -/
theorem isCombinedSensitivitySDE_iff_of_zero_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (a a' da b b' db : ℝ → ℝ → ℝ) (θ : ℝ)
    {S₀_vec : Ω → ℝ × ℝ} {S_vec : ℝ≥0 → Ω → ℝ × ℝ} (h0 : S_vec 0 = S₀_vec) :
    IsCombinedSensitivitySDE hW a a' da b b' db θ S₀_vec S_vec ↔
      IsStateSDE hW a b θ (fun ω ↦ (S_vec 0 ω).1) (fun t ω ↦ (S_vec t ω).1) ∧
        IsSensitivitySDE hW a' da b' db θ (fun t ω ↦ (S_vec t ω).1)
          (fun ω ↦ (S_vec 0 ω).2) (fun t ω ↦ (S_vec t ω).2) := by
  subst h0
  rfl

/-- **Failure of global Lipschitz continuity for the coupled sensitivity diffusion**
(`SDE_analysis.tex:161-168`): whenever $b'(\theta, u_1) \ne b'(\theta, v_1)$, the bilinear
product $(v_1, v_2) \mapsto b'(\theta, v_1) v_2$ is not globally Lipschitz on
$\mathbb{R} \times \mathbb{R}$, because taking $u_2 = v_2 = y$ yields
$|b'(\theta, v_1) y - b'(\theta, u_1) y| = |b'(\theta, v_1) - b'(\theta, u_1)| |y| \to \infty$ as
$|y| \to \infty$ while $\|(v_1, y) - (u_1, y)\| = |v_1 - u_1|$ remains constant. -/
theorem not_lipschitzWith_mul_b' {b' : ℝ → ℝ → ℝ} {θ u₁ v₁ : ℝ}
    (hne : b' θ u₁ ≠ b' θ v₁) :
    ¬ ∃ K : ℝ≥0, LipschitzWith K (fun v : ℝ × ℝ ↦ b' θ v.1 * v.2) := by
  rintro ⟨K, hlip⟩
  have hd_pos : 0 < |b' θ v₁ - b' θ u₁| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  let d : ℝ := |b' θ v₁ - b' θ u₁|
  let y : ℝ := ((K : ℝ) * |v₁ - u₁| + 1) / d
  have hy_pos : 0 < y := div_pos (by positivity) hd_pos
  have hdist := hlip.dist_le_mul (v₁, y) (u₁, y)
  have hlhs : dist (b' θ v₁ * y) (b' θ u₁ * y) = (K : ℝ) * |v₁ - u₁| + 1 := by
    rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos hy_pos]
    change d * (((K : ℝ) * |v₁ - u₁| + 1) / d) = (K : ℝ) * |v₁ - u₁| + 1
    exact mul_div_cancel₀ _ hd_pos.ne'
  have hrhs : (K : ℝ) * dist (v₁, y) (u₁, y) = (K : ℝ) * |v₁ - u₁| := by
    congr 1
    rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
  linarith

end CombinedVectorSDE

/-! ### Helper lemmas for $L^p$ running-supremum and step-lag estimates -/

section Helpers

private lemma clampedRat_mem_Icc {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (q : ℚ) :
    max t₀ (min t (Real.toNNReal q)) ∈ Set.Icc t₀ t :=
  ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩

private lemma exists_clampedRat_dist_lt {t₀ t s : ℝ≥0} (hs : s ∈ Set.Icc t₀ t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ, dist (max t₀ (min t (Real.toNNReal q))) s < δ := by
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show (s : ℝ) - δ < (s : ℝ) + δ by linarith)
  refine ⟨q, ?_⟩
  rw [NNReal.dist_eq, NNReal.coe_max, NNReal.coe_min, Real.coe_toNNReal']
  have hr_eq : max (t₀ : ℝ) (min (t : ℝ) (max (q : ℝ) 0)) =
      max (t₀ : ℝ) (min (t : ℝ) (q : ℝ)) := by
    rcases le_total (q : ℝ) 0 with hq0 | hq0
    · have ht0 : (0 : ℝ) ≤ (t₀ : ℝ) := NNReal.coe_nonneg t₀
      have ht : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
      rw [max_eq_right hq0, min_eq_right ht, min_eq_right (hq0.trans ht),
        max_eq_left ht0, max_eq_left (hq0.trans ht0)]
    · rw [max_eq_left hq0]
  have hs_ge : (t₀ : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hs.1
  have hs_le : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hs.2
  rw [hr_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · have h1 : (s : ℝ) - δ < min (t : ℝ) (q : ℝ) := lt_min (by linarith) hq_gt
    linarith [le_max_right (t₀ : ℝ) (min (t : ℝ) (q : ℝ))]
  · have h2 : max (t₀ : ℝ) (min (t : ℝ) (q : ℝ)) < (s : ℝ) + δ :=
      max_lt (by linarith) ((min_le_right _ _).trans_lt hq_lt)
    linarith

private lemma aestronglyMeasurable_sSup_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t)
    (hZ_adap : ∀ s ∈ Set.Icc t₀ t, StronglyMeasurable[ℱ s] (Z s))
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω)) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t)) P := by
  let r (q : ℚ) : ℝ≥0 := max t₀ (min t (Real.toNNReal q))
  have heq : (fun ω ↦ sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t)) =ᵐ[P]
      fun ω ↦ ⨆ q : ℚ, Z (r q) ω := by
    filter_upwards [hZ_cont] with ω hω
    apply le_antisymm
    · refine csSup_le ⟨Z t₀ ω, ⟨t₀, ⟨le_rfl, ht⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hω.continuousAt (x := s)) ε hε
      obtain ⟨q, hdist⟩ := exists_clampedRat_dist_lt hs hδ_pos
      have hnear := hδ hdist
      rw [Real.dist_eq, abs_lt] at hnear
      have hle_sup : Z (r q) ω ≤ ⨆ q' : ℚ, Z (r q') ω :=
        le_ciSup
          ⟨sSup ((fun s ↦ Z s ω) '' Set.Icc t₀ t), by
            rintro _ ⟨q', rfl⟩
            exact le_csSup (isCompact_Icc.image hω).bddAbove
              ⟨r q', clampedRat_mem_Icc ht q', rfl⟩⟩ q
      linarith
    · refine ciSup_le fun q ↦ ?_
      exact le_csSup (isCompact_Icc.image hω).bddAbove
        ⟨r q, clampedRat_mem_Icc ht q, rfl⟩
  refine (Measurable.iSup fun q ↦ ?_).aestronglyMeasurable.congr heq.symm
  exact ((hZ_adap (r q) (clampedRat_mem_Icc ht q)).mono (ℱ.le _)).measurable

private lemma sSup_abs_Icc_nonneg {Z : ℝ≥0 → ℝ} {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (hcont : Continuous Z) :
    0 ≤ sSup ((fun s ↦ |Z s|) '' Set.Icc t₀ t) :=
  (abs_nonneg (Z t₀)).trans
    (le_csSup (isCompact_Icc.image hcont.abs).bddAbove ⟨t₀, ⟨le_rfl, ht⟩, rfl⟩)

private lemma isStronglyPredictable_ite_gt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (t₀ : ℝ≥0) {B₀ : Ω → ℝ} (hB₀ : StronglyMeasurable[ℱ t₀] B₀) :
    IsStronglyPredictable ℱ (fun s ω ↦ if t₀ < s then B₀ ω else 0) := by
  refine StronglyAdapted.isStronglyPredictable_of_isLeftContinuous (fun s ↦ ?_) (fun ω s ↦ ?_)
  · by_cases hts : t₀ < s
    · have heq : (fun ω ↦ if t₀ < s then B₀ ω else 0) = B₀ := by
        ext ω; exact ite_eq_left_iff.mpr fun h ↦ absurd hts h
      rw [heq]
      exact hB₀.mono (ℱ.mono hts.le)
    · have heq : (fun ω ↦ if t₀ < s then B₀ ω else 0) = 0 := by
        ext ω; exact ite_eq_right_iff.mpr fun h ↦ absurd h hts
      rw [heq]
      exact stronglyMeasurable_const
  · by_cases hts : t₀ < s
    · have hnhds : Set.Ioi t₀ ∈ nhdsWithin s (Set.Iio s) :=
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hts)
      refine continuousWithinAt_const.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hnhds fun u hu ↦
          ite_eq_left_iff.mpr fun h ↦ absurd hu h)
        (ite_eq_left_iff.mpr fun h ↦ absurd hts h)
    · have hst : s ≤ t₀ := not_lt.mp hts
      refine continuousWithinAt_const.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun u (hu : u < s) ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hu.le.trans hst)))
        (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hst))

private lemma nnvolume_Ioc_real' {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    (nnvolume.restrict (Set.Ioc t₀ t)).real Set.univ = (t : ℝ) - (t₀ : ℝ) := by
  rw [Measure.real, Measure.restrict_apply_univ, nnvolume_def,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  have himg : NNReal.toReal '' Set.Ioc t₀ t = Set.Ioc (t₀ : ℝ) (t : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioc]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      exact ⟨NNReal.coe_lt_coe.mpr hu1, NNReal.coe_le_coe.mpr hu2⟩
    · rintro ⟨hx1, hx2⟩
      have hx0 : 0 ≤ x := (NNReal.coe_nonneg t₀).trans hx1.le
      exact ⟨⟨x, hx0⟩, ⟨NNReal.coe_lt_coe.mp hx1, NNReal.coe_le_coe.mp hx2⟩, rfl⟩
  rw [himg, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))]

private lemma isFiniteMeasure_timeMeasure' (T : ℝ≥0) : IsFiniteMeasure (timeMeasure T) := ⟨by
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  exact (measure_mono (Set.subset_univ _)).trans_lt (by simp)⟩

/-- Time-independent forcing specialization of
`localized_linearItoProcess_memLp_and_rpow_sSup_sub_le` requiring only `ℱ t₀`-measurability of
`B₀` (by extending `B₀` by `0` on `s ≤ t₀`). -/
private lemma localized_linearItoProcess_rpow_sSup_sub_const_adapted_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {μ σ X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ μ σ X)
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {p : ℝ} (hp : 2 ≤ p)
    {A₀ B₀ : Ω → ℝ} {K_μ K_σ : ℝ} (hK_μ : 0 ≤ K_μ) (hK_σ : 0 ≤ K_σ)
    (hB₀_meas : StronglyMeasurable[ℱ t₀] B₀)
    (hA₀_lp : MemLp A₀ (ENNReal.ofReal p) P)
    (hB₀_lp : MemLp B₀ (ENNReal.ofReal p) P)
    (hμ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |μ s ω| ≤ A₀ ω + K_μ * sSup ((fun u ↦ |X u ω - X t₀ ω|) '' Set.Icc t₀ s))
    (hσ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |σ s ω| ≤ B₀ ω + K_σ * sSup ((fun u ↦ |X u ω - X t₀ ω|) '' Set.Icc t₀ s)) :
    MemLp (fun ω ↦ sSup ((fun s ↦ |X s ω - X t₀ ω|) '' Set.Icc t₀ T))
        (ENNReal.ofReal p) P ∧
      ∀ t ∈ Set.Icc t₀ T,
        ∫ ω, (sSup ((fun s ↦ |X s ω - X t₀ ω|) '' Set.Icc t₀ t)) ^ p ∂P ≤
          (5 : ℝ) ^ (p - 1) *
            (((t : ℝ) - (t₀ : ℝ)) ^ p * (∫ ω, |A₀ ω| ^ p ∂P) +
              brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) * (∫ ω, |B₀ ω| ^ p ∂P)) *
            Real.exp ((5 : ℝ) ^ (p - 1) *
              (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p +
                brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p) *
              ((t : ℝ) - (t₀ : ℝ))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure' T
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let A : ℝ≥0 → Ω → ℝ := fun _ ω ↦ A₀ ω
  let B : ℝ≥0 → Ω → ℝ := fun s ω ↦ if t₀ < s then B₀ ω else 0
  have hB_pred : IsStronglyPredictable ℱ B := isStronglyPredictable_ite_gt t₀ hB₀_meas
  have hA₀_pow : Integrable (fun ω ↦ |A₀ ω| ^ p) P := by
    refine (hA₀_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs]
  have hB₀_pow : Integrable (fun ω ↦ |B₀ ω| ^ p) P := by
    refine (hB₀_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs]
  have hA_int : Integrable (fun z : ℝ≥0 × Ω ↦ |A z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    simpa [A] using (integrable_const (1 : ℝ) (μ := timeMeasure T)).mul_prod hA₀_pow
  have hB₀_prod : Integrable (fun z : ℝ≥0 × Ω ↦ |B₀ z.2| ^ p) ((timeMeasure T).prod P) := by
    simpa using (integrable_const (1 : ℝ) (μ := timeMeasure T)).mul_prod hB₀_pow
  have hB_int : Integrable (fun z : ℝ≥0 × Ω ↦ |B z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    refine hB₀_prod.mono'
      (((hB_pred.mono (ℱ.predictable_le_prod)).measurable.norm.pow_const p).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
    dsimp only [B]
    split_ifs
    · exact le_rfl
    · simp
  have hσ_bound' : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |σ s ω| ≤ B s ω + K_σ * sSup ((fun u ↦ |X u ω - X t₀ ω|) '' Set.Icc t₀ s) :=
    hσ_bound.mono fun ω hω s hs ↦ by
      have hB_eq : B s ω = B₀ ω := ite_eq_left_iff.mpr fun h ↦ absurd hs.1 h
      rw [hB_eq]
      exact hω s hs
  let E_A : ℝ := ∫ ω, |A₀ ω| ^ p ∂P
  let E_B : ℝ := ∫ ω, |B₀ ω| ^ p ∂P
  have hEA_nn : 0 ≤ E_A := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hEB_nn : 0 ≤ E_B := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  let C_μ : ℝ≥0 → ℝ := fun t ↦ ((t : ℝ) - (t₀ : ℝ)) * E_A
  let C_σ : ℝ≥0 → ℝ := fun t ↦ ((t : ℝ) - (t₀ : ℝ)) * E_B
  have hC_μ_mono : MonotoneOn C_μ (Set.Icc t₀ T) := fun t₁ _ t₂ _ h12 ↦
    mul_le_mul_of_nonneg_right (sub_le_sub_right (NNReal.coe_le_coe.mpr h12) _) hEA_nn
  have hC_σ_mono : MonotoneOn C_σ (Set.Icc t₀ T) := fun t₁ _ t₂ _ h12 ↦
    mul_le_mul_of_nonneg_right (sub_le_sub_right (NNReal.coe_le_coe.mpr h12) _) hEB_nn
  have hC_μ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_μ t := fun t ht ↦
    mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.1)) hEA_nn
  have hC_σ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_σ t := fun t ht ↦
    mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.1)) hEB_nn
  have hC_μ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∫ ω, (∫ s in Set.Ioc t₀ t, |A s ω| ^ p ∂nnvolume) ∂P ≤ C_μ t := by
    intro t ht
    simp_rw [A, integral_const, smul_eq_mul, nnvolume_Ioc_real' ht.1]
    rw [integral_const_mul]
  have hC_σ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∫ ω, (∫ s in Set.Ioc t₀ t, |B s ω| ^ p ∂nnvolume) ∂P ≤ C_σ t := by
    intro t ht
    have hinner (ω : Ω) :
        (∫ s in Set.Ioc t₀ t, |B s ω| ^ p ∂nnvolume) = ((t : ℝ) - (t₀ : ℝ)) * |B₀ ω| ^ p := by
      have hcongr : Set.EqOn (fun s ↦ |B s ω| ^ p) (fun _ ↦ |B₀ ω| ^ p) (Set.Ioc t₀ t) :=
        fun s hs ↦ by dsimp [B]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.1 h]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const, smul_eq_mul,
        nnvolume_Ioc_real' ht.1]
    simp_rw [hinner]
    rw [integral_const_mul]
  obtain ⟨hmem, hbound⟩ := localized_linearItoProcess_memLp_and_rpow_sSup_sub_le hW hc hX ht₀T hp
    hK_μ hK_σ hB_pred hA_int hB_int hμ_bound hσ_bound' hC_μ_mono hC_σ_mono hC_μ_nn hC_σ_nn
    hC_μ_bound hC_σ_bound
  refine ⟨hmem, fun t ht ↦ (hbound t ht).trans_eq ?_⟩
  have hdt_nn : 0 ≤ (t : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.1)
  have hpow1 : ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * C_μ t =
      ((t : ℝ) - (t₀ : ℝ)) ^ p * E_A := by
    dsimp only [C_μ]
    rw [← mul_assoc]
    congr 1
    rcases hdt_nn.eq_or_lt with hd0 | hd_pos
    · rw [← hd0, mul_zero, Real.zero_rpow hp0.ne']
    · have hr1 : ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ)) =
          ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * ((t : ℝ) - (t₀ : ℝ)) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      rw [hr1, ← Real.rpow_add hd_pos, sub_add_cancel]
  have hpow2 : brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * C_σ t =
      brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) * E_B := by
    dsimp only [C_σ]
    have hp2_pos : 0 < p / 2 := half_pos hp0
    have hsub : ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * ((t : ℝ) - (t₀ : ℝ)) =
        ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
      rcases hdt_nn.eq_or_lt with hd0 | hd_pos
      · rw [← hd0, mul_zero, Real.zero_rpow hp2_pos.ne']
      · have hr1 : ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * ((t : ℝ) - (t₀ : ℝ)) =
            ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * ((t : ℝ) - (t₀ : ℝ)) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        rw [hr1, ← Real.rpow_add hd_pos, sub_add_cancel]
    calc brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
          (((t : ℝ) - (t₀ : ℝ)) * E_B)
        = brownianBdgConst p *
            (((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * ((t : ℝ) - (t₀ : ℝ))) * E_B := by
          ring
      _ = brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) * E_B := by rw [hsub]
  dsimp only [E_A, E_B] at hpow1 hpow2
  rw [hpow1, hpow2]

private lemma rpow_le_rpow_half_mul_top {x M p : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) (hp : 2 ≤ p) :
    x ^ p ≤ M ^ (p / 2) * x ^ (p / 2) := by
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp2 : 0 < p / 2 := half_pos hp0
  rcases hx0.eq_or_lt with rfl | hx_pos
  · rw [Real.zero_rpow hp0.ne', Real.zero_rpow hp2.ne', mul_zero]
  · have hhalf_add : p / 2 + p / 2 = p := add_halves p
    conv_lhs => rw [← hhalf_add, Real.rpow_add hx_pos]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hx_pos.le hxM hp2.le) (Real.rpow_nonneg hx_pos.le (p / 2))

private lemma piecewise_itoProcess_memLp_and_rpow_sSup_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) {S₀ : Ω → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hS₀_lp : MemLp S₀ (ENNReal.ofReal p) P) (T : ℝ≥0)
    (τ : ℝ≥0 → ℝ≥0) (hτ_le : ∀ s : ℝ≥0, τ s ≤ s)
    {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW S₀
      (fun t ω ↦ a θ (X (τ t) ω)) (fun t ω ↦ b θ (X (τ t) ω)) X) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |X t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∫ ω, (sSup ((fun t ↦ |X t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
        (2 : ℝ) ^ (p - 1) * ((∫ ω, |S₀ ω| ^ p ∂P) +
          (5 : ℝ) ^ (p - 1) *
            ((T : ℝ) ^ p * (∫ ω, (|a θ 0| + L_a * |S₀ ω|) ^ p ∂P) +
              brownianBdgConst p * (T : ℝ) ^ (p / 2) *
                (∫ ω, (|b θ 0| + L_b * |S₀ ω|) ^ p ∂P)) *
            Real.exp ((5 : ℝ) ^ (p - 1) *
              ((T : ℝ) ^ (p - 1) * L_a ^ p +
                brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p) * (T : ℝ))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hX0_ae : X 0 =ᵐ[P] S₀ := hX.zero_ae_eq hc
  have hX0_lp : MemLp (X 0) (ENNReal.ofReal p) P := hS₀_lp.ae_eq hX0_ae.symm
  let A₀ : Ω → ℝ := fun ω ↦ |a θ 0| + L_a * |X 0 ω|
  let B₀ : Ω → ℝ := fun ω ↦ |b θ 0| + L_b * |X 0 ω|
  have hA₀_lp : MemLp A₀ (ENNReal.ofReal p) P :=
    (memLp_const |a θ 0|).add (hX0_lp.norm.const_mul L_a)
  have hB₀_lp : MemLp B₀ (ENNReal.ofReal p) P :=
    (memLp_const |b θ 0|).add (hX0_lp.norm.const_mul L_b)
  have hB₀_meas : StronglyMeasurable[ℱ 0] B₀ :=
    stronglyMeasurable_const.add ((hX.stronglyAdapted 0).norm.const_mul L_b)
  have hB₀_adap : StronglyAdapted ℱ (fun _ ω ↦ B₀ ω) :=
    fun _ ↦ hB₀_meas.mono (ℱ.mono bot_le)
  have hB₀_pred : IsStronglyPredictable ℱ (fun _ ω ↦ B₀ ω) :=
    hB₀_adap.isStronglyPredictable_of_continuous fun _ ↦ continuous_const
  have hμ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |a θ (X (τ s) ω)| ≤ A₀ ω + L_a * sSup ((fun u ↦ |X u ω - X 0 ω|) '' Set.Icc 0 s) := by
    filter_upwards [hX.ae_continuous] with ω hω s _
    have h1 : |a θ (X (τ s) ω)| ≤ |a θ 0| + L_a * |X (τ s) ω| := hcoeff.abs_a_le θ _
    have h2 : |X (τ s) ω| ≤ |X 0 ω| + |X (τ s) ω - X 0 ω| := by
      linarith [abs_sub_abs_le_abs_sub (X (τ s) ω) (X 0 ω)]
    have h3 : |X (τ s) ω - X 0 ω| ≤ sSup ((fun u ↦ |X u ω - X 0 ω|) '' Set.Icc 0 s) :=
      le_csSup (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
        ⟨τ s, ⟨bot_le, hτ_le s⟩, rfl⟩
    have h4 : L_a * |X (τ s) ω| ≤
        L_a * |X 0 ω| + L_a * sSup ((fun u ↦ |X u ω - X 0 ω|) '' Set.Icc 0 s) := by
      have := mul_le_mul_of_nonneg_left (by linarith : |X (τ s) ω| ≤
        |X 0 ω| + sSup ((fun u ↦ |X u ω - X 0 ω|) '' Set.Icc 0 s)) hcoeff.L_a_nonneg
      linarith
    dsimp only [A₀]; linarith
  have hσ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |b θ (X (τ s) ω)| ≤ B₀ ω + L_b * sSup ((fun u ↦ |X u ω - X 0 ω|) '' Set.Icc 0 s) := by
    filter_upwards [hX.ae_continuous] with ω hω s _
    have h1 : |b θ (X (τ s) ω)| ≤ |b θ 0| + L_b * |X (τ s) ω| := hcoeff.abs_b_le θ _
    have h2 : |X (τ s) ω| ≤ |X 0 ω| + |X (τ s) ω - X 0 ω| := by
      linarith [abs_sub_abs_le_abs_sub (X (τ s) ω) (X 0 ω)]
    have h3 : |X (τ s) ω - X 0 ω| ≤ sSup ((fun u ↦ |X u ω - X 0 ω|) '' Set.Icc 0 s) :=
      le_csSup (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
        ⟨τ s, ⟨bot_le, hτ_le s⟩, rfl⟩
    have h4 : L_b * |X (τ s) ω| ≤
        L_b * |X 0 ω| + L_b * sSup ((fun u ↦ |X u ω - X 0 ω|) '' Set.Icc 0 s) := by
      have := mul_le_mul_of_nonneg_left (by linarith : |X (τ s) ω| ≤
        |X 0 ω| + sSup ((fun u ↦ |X u ω - X 0 ω|) '' Set.Icc 0 s)) hcoeff.L_b_nonneg
      linarith
    dsimp only [B₀]; linarith
  obtain ⟨hdiff_mem, hdiff_bound⟩ := localized_linearItoProcess_rpow_sSup_sub_const_le hW hc hX
    (zero_le : (0 : ℝ≥0) ≤ T) hp hcoeff.L_a_nonneg hcoeff.L_b_nonneg hB₀_pred hA₀_lp hB₀_lp
    hμ_bound hσ_bound
  let M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |X t ω|) '' Set.Icc 0 T)
  let D : Ω → ℝ := fun ω ↦ sSup ((fun s ↦ |X s ω - X 0 ω|) '' Set.Icc 0 T)
  have hM_aem : AEStronglyMeasurable M P :=
    aestronglyMeasurable_sSup_Icc bot_le
      (fun s _ ↦ (hX.stronglyAdapted s).norm) (hX.ae_continuous.mono fun _ hω ↦ hω.abs)
  have hM_le_dom : ∀ᵐ ω ∂P, ‖M ω‖ ≤ |X 0 ω| + D ω := by
    filter_upwards [hX.ae_continuous] with ω hω
    have hM_nn : 0 ≤ M ω := sSup_abs_Icc_nonneg bot_le hω
    rw [Real.norm_of_nonneg hM_nn]
    refine csSup_le ⟨|X 0 ω|, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have htri : |X t ω| ≤ |X 0 ω| + |X t ω - X 0 ω| := by
      linarith [abs_sub_abs_le_abs_sub (X t ω) (X 0 ω)]
    have hsup : |X t ω - X 0 ω| ≤ D ω :=
      le_csSup (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove ⟨t, ht, rfl⟩
    linarith
  have hM_mem : MemLp M (ENNReal.ofReal p) P :=
    (hX0_lp.norm.add hdiff_mem).mono' hM_aem hM_le_dom
  refine ⟨hM_mem, ?_⟩
  have hX0_int : Integrable (fun ω ↦ |X 0 ω| ^ p) P := by
    refine (hX0_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs]
  have hD_int : Integrable (fun ω ↦ (D ω) ^ p) P := by
    refine (hdiff_mem.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr
      (hX.ae_continuous.mono fun ω hω ↦ ?_)
    rw [ENNReal.toReal_ofReal hp0.le]
    have hnn : 0 ≤ D ω := by
      simpa [D] using sSup_abs_Icc_nonneg (zero_le : (0 : ℝ≥0) ≤ T) (hω.sub continuous_const)
    change ‖D ω‖ ^ p = D ω ^ p
    rw [Real.norm_of_nonneg hnn]
  have hM_pw : ∀ᵐ ω ∂P, (M ω) ^ p ≤ (2 : ℝ) ^ (p - 1) * (|X 0 ω| ^ p + (D ω) ^ p) := by
    filter_upwards [hX.ae_continuous, hM_le_dom] with ω hω hdom
    have hM_nn : 0 ≤ M ω := sSup_abs_Icc_nonneg bot_le hω
    have hD_nn : 0 ≤ D ω := sSup_abs_Icc_nonneg bot_le (hω.sub continuous_const)
    rw [Real.norm_of_nonneg hM_nn] at hdom
    exact (Real.rpow_le_rpow hM_nn hdom hp0.le).trans
      (rpow_add2_le (abs_nonneg _) hD_nn (by linarith))
  have hA₀_eq : (∫ ω, |A₀ ω| ^ p ∂P) = ∫ ω, (|a θ 0| + L_a * |S₀ ω|) ^ p ∂P := by
    have := hcoeff.L_a_nonneg
    refine integral_congr_ae (hX0_ae.mono fun ω hω ↦ ?_)
    dsimp only [A₀]
    rw [hω, abs_of_nonneg (by positivity)]
  have hB₀_eq : (∫ ω, |B₀ ω| ^ p ∂P) = ∫ ω, (|b θ 0| + L_b * |S₀ ω|) ^ p ∂P := by
    have := hcoeff.L_b_nonneg
    refine integral_congr_ae (hX0_ae.mono fun ω hω ↦ ?_)
    dsimp only [B₀]
    rw [hω, abs_of_nonneg (by positivity)]
  have hX0_S0_eq : (∫ ω, |X 0 ω| ^ p ∂P) = ∫ ω, |S₀ ω| ^ p ∂P :=
    integral_congr_ae (hX0_ae.mono fun ω hω ↦ by simp [hω])
  have hT_bound := hdiff_bound T ⟨bot_le, le_rfl⟩
  simp only [NNReal.coe_zero, sub_zero] at hT_bound
  rw [hA₀_eq, hB₀_eq] at hT_bound
  calc ∫ ω, (M ω) ^ p ∂P
      ≤ ∫ ω, (2 : ℝ) ^ (p - 1) * (|X 0 ω| ^ p + (D ω) ^ p) ∂P :=
        integral_mono_ae
          ((hM_mem.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr
            (hX.ae_continuous.mono fun ω hω ↦ by
              dsimp only [M]
              rw [ENNReal.toReal_ofReal hp0.le,
                Real.norm_of_nonneg (sSup_abs_Icc_nonneg zero_le hω)]))
          ((hX0_int.add hD_int).const_mul _) hM_pw
    _ = (2 : ℝ) ^ (p - 1) * ((∫ ω, |X 0 ω| ^ p ∂P) + ∫ ω, (D ω) ^ p ∂P) := by
        rw [integral_const_mul, integral_add hX0_int hD_int]
    _ ≤ _ := by
        rw [hX0_S0_eq]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Helpers

/-! ### Four standard $L^p$ state SDE and Euler–Maruyama bounds
(`SDE_analysis.tex:116-128, 175-183`) -/

section StateAndEulerBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **State SDE $L^p$ running-supremum bound** (`SDE_analysis.tex:179`): under
`SensitivityCoeffBounds`, for any $p \ge 2$, $T \ge 0$, and initial datum $S_0 \in L^p(P)$, the
running supremum $\sup_{t \in [0, T]} |S_t|$ belongs to $L^p(P)$ and satisfies
$$\mathbb{E}\!\left[\sup_{t \in [0, T]} |S_t|^p\right] \le c_p^{(1)}.$$ -/
theorem stateSDE_memLp_and_rpow_sSup_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) {S₀ : Ω → ℝ} {S : ℝ≥0 → Ω → ℝ}
    (hS : IsStateSDE hW a b θ S₀ S)
    {p : ℝ} (hp : 2 ≤ p) (hS₀_lp : MemLp S₀ (ENNReal.ofReal p) P) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |S t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∃ c₁ : ℝ, 0 ≤ c₁ ∧
        ∫ ω, (sSup ((fun t ↦ |S t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤ c₁ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hS_proc : IsBrownianItoProcess hW S₀ (fun t ω ↦ a θ (S t ω)) (fun t ω ↦ b θ (S t ω)) S :=
    (isStateSDE_iff hW a b θ S₀ S).mp hS
  obtain ⟨hmem, hbound⟩ := piecewise_itoProcess_memLp_and_rpow_sSup_le hW hc hcoeff θ hp hS₀_lp T
    id (fun _ ↦ le_rfl) hS_proc
  refine ⟨hmem, _, ?_, hbound⟩
  have hnn : 0 ≤ᵐ[P] fun ω ↦ (sSup ((fun t ↦ |S t ω|) '' Set.Icc 0 T)) ^ p :=
    hS_proc.ae_continuous.mono fun _ hω ↦
      Real.rpow_nonneg (sSup_abs_Icc_nonneg zero_le hω) p
  exact (integral_nonneg_of_ae hnn).trans hbound

/-- **State SDE short-time $L^p$ running-increment bound** (`SDE_analysis.tex:180`): under
`SensitivityCoeffBounds`, for any $p \ge 2$, $T \ge 0$, and $S_0 \in L^p(P)$, there exists a
constant $c_p^{(2)} \ge 0$ such that for all $0 \le t_0 \le t \le T$,
$$\mathbb{E}\!\left[\sup_{s \in [t_0, t]} |S_s - S_{t_0}|^p\right]
  \le c_p^{(2)} (t - t_0)^{p/2}.$$ -/
theorem stateSDE_rpow_sSup_sub_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) {S₀ : Ω → ℝ} {S : ℝ≥0 → Ω → ℝ}
    (hS : IsStateSDE hW a b θ S₀ S)
    {p : ℝ} (hp : 2 ≤ p) (hS₀_lp : MemLp S₀ (ENNReal.ofReal p) P) (T : ℝ≥0) :
    ∃ c₂ : ℝ, 0 ≤ c₂ ∧
      ∀ t₀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
        ∫ ω, (sSup ((fun s ↦ |S s ω - S t₀ ω|) '' Set.Icc t₀ t)) ^ p ∂P ≤
          c₂ * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hS_proc : IsBrownianItoProcess hW S₀ (fun t ω ↦ a θ (S t ω)) (fun t ω ↦ b θ (S t ω)) S :=
    (isStateSDE_iff hW a b θ S₀ S).mp hS
  obtain ⟨hMS_mem, c₁, hc₁_nn, hMS_bound⟩ :=
    stateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hS hp hS₀_lp T
  let M_S : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |S u ω|) '' Set.Icc 0 T)
  have hMS_int : Integrable (fun ω ↦ (M_S ω) ^ p) P := by
    refine (hMS_mem.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr
      (hS_proc.ae_continuous.mono fun ω hω ↦ ?_)
    dsimp only [M_S]
    rw [ENNReal.toReal_ofReal hp0.le,
      Real.norm_of_nonneg (sSup_abs_Icc_nonneg zero_le hω)]
  let C_A : ℝ := (2 : ℝ) ^ (p - 1) * (|a θ 0| ^ p + L_a ^ p * c₁)
  let C_B : ℝ := (2 : ℝ) ^ (p - 1) * (|b θ 0| ^ p + L_b ^ p * c₁)
  let E_max : ℝ := Real.exp ((5 : ℝ) ^ (p - 1) *
    ((T : ℝ) ^ (p - 1) * L_a ^ p + brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p) *
    (T : ℝ))
  let c₂ : ℝ := (5 : ℝ) ^ (p - 1) * ((T : ℝ) ^ (p / 2) * C_A + brownianBdgConst p * C_B) * E_max
  have hL_a_nn : 0 ≤ L_a := hcoeff.L_a_nonneg
  have hL_b_nn : 0 ≤ L_b := hcoeff.L_b_nonneg
  have hbdg_nn : 0 ≤ brownianBdgConst p :=
    (brownianBdgConst_pos (by linarith : (1 : ℝ) < p)).le
  have hCA_nn : 0 ≤ C_A := by dsimp [C_A]; positivity
  have hCB_nn : 0 ≤ C_B := by dsimp [C_B]; positivity
  refine ⟨c₂, by dsimp [c₂]; positivity, fun t₀ t ht₀t htT ↦ ?_⟩
  have ht₀T : t₀ ≤ T := ht₀t.trans htT
  have hSt₀_dom : ∀ᵐ ω ∂P, ‖S t₀ ω‖ ≤ M_S ω :=
    hS_proc.ae_continuous.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs]
      exact le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨t₀, ⟨zero_le, ht₀T⟩, rfl⟩
  have hSt₀_lp : MemLp (S t₀) (ENNReal.ofReal p) P :=
    hMS_mem.mono' ((hS_proc.stronglyAdapted t₀).mono (ℱ.le t₀)).aestronglyMeasurable hSt₀_dom
  have hSt₀_int : Integrable (fun ω ↦ |S t₀ ω| ^ p) P := by
    refine (hSt₀_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs]
  have hSt₀_pow_le : ∫ ω, |S t₀ ω| ^ p ∂P ≤ c₁ := by
    refine (integral_mono_ae hSt₀_int hMS_int ?_).trans hMS_bound
    filter_upwards [hSt₀_dom] with ω hω
    rw [Real.norm_eq_abs] at hω
    exact Real.rpow_le_rpow (abs_nonneg _) hω hp0.le
  let A₀ : Ω → ℝ := fun ω ↦ |a θ 0| + L_a * |S t₀ ω|
  let B₀ : Ω → ℝ := fun ω ↦ |b θ 0| + L_b * |S t₀ ω|
  have hA₀_lp : MemLp A₀ (ENNReal.ofReal p) P :=
    (memLp_const |a θ 0|).add (hSt₀_lp.norm.const_mul L_a)
  have hB₀_lp : MemLp B₀ (ENNReal.ofReal p) P :=
    (memLp_const |b θ 0|).add (hSt₀_lp.norm.const_mul L_b)
  have hB₀_meas : StronglyMeasurable[ℱ t₀] B₀ :=
    stronglyMeasurable_const.add ((hS_proc.stronglyAdapted t₀).norm.const_mul L_b)
  have hμ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |a θ (S s ω)| ≤ A₀ ω + L_a * sSup ((fun u ↦ |S u ω - S t₀ ω|) '' Set.Icc t₀ s) := by
    filter_upwards [hS_proc.ae_continuous] with ω hω s hs
    have h1 : |a θ (S s ω)| ≤ |a θ 0| + L_a * |S s ω| := hcoeff.abs_a_le θ _
    have h2 : |S s ω| ≤ |S t₀ ω| + |S s ω - S t₀ ω| := by
      linarith [abs_sub_abs_le_abs_sub (S s ω) (S t₀ ω)]
    have h3 : |S s ω - S t₀ ω| ≤ sSup ((fun u ↦ |S u ω - S t₀ ω|) '' Set.Icc t₀ s) :=
      le_csSup (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
        ⟨s, ⟨hs.1.le, le_rfl⟩, rfl⟩
    have h4 : L_a * |S s ω| ≤
        L_a * |S t₀ ω| + L_a * sSup ((fun u ↦ |S u ω - S t₀ ω|) '' Set.Icc t₀ s) := by
      have := mul_le_mul_of_nonneg_left (by linarith : |S s ω| ≤
        |S t₀ ω| + sSup ((fun u ↦ |S u ω - S t₀ ω|) '' Set.Icc t₀ s)) hL_a_nn
      linarith
    dsimp only [A₀]; linarith
  have hσ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |b θ (S s ω)| ≤ B₀ ω + L_b * sSup ((fun u ↦ |S u ω - S t₀ ω|) '' Set.Icc t₀ s) := by
    filter_upwards [hS_proc.ae_continuous] with ω hω s hs
    have h1 : |b θ (S s ω)| ≤ |b θ 0| + L_b * |S s ω| := hcoeff.abs_b_le θ _
    have h2 : |S s ω| ≤ |S t₀ ω| + |S s ω - S t₀ ω| := by
      linarith [abs_sub_abs_le_abs_sub (S s ω) (S t₀ ω)]
    have h3 : |S s ω - S t₀ ω| ≤ sSup ((fun u ↦ |S u ω - S t₀ ω|) '' Set.Icc t₀ s) :=
      le_csSup (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
        ⟨s, ⟨hs.1.le, le_rfl⟩, rfl⟩
    have h4 : L_b * |S s ω| ≤
        L_b * |S t₀ ω| + L_b * sSup ((fun u ↦ |S u ω - S t₀ ω|) '' Set.Icc t₀ s) := by
      have := mul_le_mul_of_nonneg_left (by linarith : |S s ω| ≤
        |S t₀ ω| + sSup ((fun u ↦ |S u ω - S t₀ ω|) '' Set.Icc t₀ s)) hL_b_nn
      linarith
    dsimp only [B₀]; linarith
  have hEA_le : ∫ ω, |A₀ ω| ^ p ∂P ≤ C_A := by
    have hA₀_int : Integrable (fun ω ↦ |A₀ ω| ^ p) P := by
      refine (hA₀_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs]
    have hdom_int : Integrable
        (fun ω ↦ (2 : ℝ) ^ (p - 1) * (|a θ 0| ^ p + L_a ^ p * |S t₀ ω| ^ p)) P :=
      ((integrable_const _).add (hSt₀_int.const_mul _)).const_mul _
    calc ∫ ω, |A₀ ω| ^ p ∂P
        ≤ ∫ ω, (2 : ℝ) ^ (p - 1) * (|a θ 0| ^ p + L_a ^ p * |S t₀ ω| ^ p) ∂P := by
          refine integral_mono hA₀_int hdom_int fun ω ↦ ?_
          dsimp only [A₀]
          rw [abs_of_nonneg (by positivity)]
          refine (rpow_add2_le (abs_nonneg _) (by positivity) (by linarith)).trans_eq ?_
          rw [Real.mul_rpow hL_a_nn (abs_nonneg _)]
      _ = (2 : ℝ) ^ (p - 1) * (|a θ 0| ^ p + L_a ^ p * ∫ ω, |S t₀ ω| ^ p ∂P) := by
          rw [integral_const_mul, integral_add (integrable_const _) (hSt₀_int.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ C_A := by
          dsimp only [C_A]
          have hmul : L_a ^ p * ∫ ω, |S t₀ ω| ^ p ∂P ≤ L_a ^ p * c₁ :=
            mul_le_mul_of_nonneg_left hSt₀_pow_le (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hEB_le : ∫ ω, |B₀ ω| ^ p ∂P ≤ C_B := by
    have hB₀_int : Integrable (fun ω ↦ |B₀ ω| ^ p) P := by
      refine (hB₀_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs]
    have hdom_int : Integrable
        (fun ω ↦ (2 : ℝ) ^ (p - 1) * (|b θ 0| ^ p + L_b ^ p * |S t₀ ω| ^ p)) P :=
      ((integrable_const _).add (hSt₀_int.const_mul _)).const_mul _
    calc ∫ ω, |B₀ ω| ^ p ∂P
        ≤ ∫ ω, (2 : ℝ) ^ (p - 1) * (|b θ 0| ^ p + L_b ^ p * |S t₀ ω| ^ p) ∂P := by
          refine integral_mono hB₀_int hdom_int fun ω ↦ ?_
          dsimp only [B₀]
          rw [abs_of_nonneg (by positivity)]
          refine (rpow_add2_le (abs_nonneg _) (by positivity) (by linarith)).trans_eq ?_
          rw [Real.mul_rpow hL_b_nn (abs_nonneg _)]
      _ = (2 : ℝ) ^ (p - 1) * (|b θ 0| ^ p + L_b ^ p * ∫ ω, |S t₀ ω| ^ p ∂P) := by
          rw [integral_const_mul, integral_add (integrable_const _) (hSt₀_int.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ C_B := by
          dsimp only [C_B]
          have hmul : L_b ^ p * ∫ ω, |S t₀ ω| ^ p ∂P ≤ L_b ^ p * c₁ :=
            mul_le_mul_of_nonneg_left hSt₀_pow_le (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hbound := (localized_linearItoProcess_rpow_sSup_sub_const_adapted_le hW hc hS_proc ht₀T hp
    hL_a_nn hL_b_nn hB₀_meas hA₀_lp hB₀_lp hμ_bound hσ_bound).2 t ⟨ht₀t, htT⟩
  have hdt_nn : 0 ≤ (t : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀t)
  have hdt_le_T : (t : ℝ) - (t₀ : ℝ) ≤ (T : ℝ) := by
    have : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
    linarith [NNReal.coe_nonneg t₀]
  have hdT_nn : 0 ≤ (T : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀T)
  have hdT_le_T : (T : ℝ) - (t₀ : ℝ) ≤ (T : ℝ) := by linarith [NNReal.coe_nonneg t₀]
  have hdt_pow : ((t : ℝ) - (t₀ : ℝ)) ^ p ≤
      (T : ℝ) ^ (p / 2) * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) :=
    rpow_le_rpow_half_mul_top hdt_nn hdt_le_T hp
  have hexp_le : Real.exp ((5 : ℝ) ^ (p - 1) *
        (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * L_a ^ p +
          brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * L_b ^ p) *
        ((t : ℝ) - (t₀ : ℝ))) ≤ E_max := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : ((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) ≤ (T : ℝ) ^ (p - 1) :=
      Real.rpow_le_rpow hdT_nn hdT_le_T (by linarith)
    have h2 : ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) ≤ (T : ℝ) ^ (p / 2 - 1) :=
      Real.rpow_le_rpow hdT_nn hdT_le_T (by linarith)
    have hsum : ((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * L_a ^ p +
          brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * L_b ^ p ≤
        (T : ℝ) ^ (p - 1) * L_a ^ p +
          brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p :=
      add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hbdg_nn) (by positivity))
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hsum (by positivity)) hdt_le_T hdt_nn (by positivity)
  have hfront : (5 : ℝ) ^ (p - 1) *
        (((t : ℝ) - (t₀ : ℝ)) ^ p * (∫ ω, |A₀ ω| ^ p ∂P) +
          brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) * (∫ ω, |B₀ ω| ^ p ∂P)) ≤
      (5 : ℝ) ^ (p - 1) * ((T : ℝ) ^ (p / 2) * C_A + brownianBdgConst p * C_B) *
        ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
    have hEA_nn : 0 ≤ ∫ ω, |A₀ ω| ^ p ∂P :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hterm1 : ((t : ℝ) - (t₀ : ℝ)) ^ p * (∫ ω, |A₀ ω| ^ p ∂P) ≤
        ((T : ℝ) ^ (p / 2) * C_A) * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
      calc ((t : ℝ) - (t₀ : ℝ)) ^ p * (∫ ω, |A₀ ω| ^ p ∂P)
          ≤ ((T : ℝ) ^ (p / 2) * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2)) * C_A :=
            mul_le_mul hdt_pow hEA_le hEA_nn (by positivity)
        _ = ((T : ℝ) ^ (p / 2) * C_A) * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by ring
    have hterm2 : brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) * (∫ ω, |B₀ ω| ^ p ∂P) ≤
        (brownianBdgConst p * C_B) * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
      calc brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) * (∫ ω, |B₀ ω| ^ p ∂P)
          ≤ brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) * C_B :=
            mul_le_mul_of_nonneg_left hEB_le (by positivity)
        _ = (brownianBdgConst p * C_B) * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by ring
    calc (5 : ℝ) ^ (p - 1) *
          (((t : ℝ) - (t₀ : ℝ)) ^ p * (∫ ω, |A₀ ω| ^ p ∂P) +
            brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) * (∫ ω, |B₀ ω| ^ p ∂P))
        ≤ (5 : ℝ) ^ (p - 1) *
            (((T : ℝ) ^ (p / 2) * C_A) * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) +
              (brownianBdgConst p * C_B) * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
      _ = (5 : ℝ) ^ (p - 1) * ((T : ℝ) ^ (p / 2) * C_A + brownianBdgConst p * C_B) *
            ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by ring
  refine hbound.trans ?_
  calc (5 : ℝ) ^ (p - 1) *
        (((t : ℝ) - (t₀ : ℝ)) ^ p * (∫ ω, |A₀ ω| ^ p ∂P) +
          brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) * (∫ ω, |B₀ ω| ^ p ∂P)) *
        Real.exp _
      ≤ ((5 : ℝ) ^ (p - 1) * ((T : ℝ) ^ (p / 2) * C_A + brownianBdgConst p * C_B) *
          ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2)) * E_max :=
        mul_le_mul hfront hexp_le (Real.exp_nonneg _) (by positivity)
    _ = c₂ * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by dsimp only [c₂]; ring

/-- **State SDE short-time $L^p$ increment bound** (`SDE_analysis.tex:180`): pointwise corollary of
`stateSDE_rpow_sSup_sub_le`, proving $\mathbb{E}[|S_t - S_{t_0}|^p] \le c_p^{(2)} (t - t_0)^{p/2}$
for all $0 \le t_0 \le t \le T$. -/
theorem stateSDE_rpow_sub_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) {S₀ : Ω → ℝ} {S : ℝ≥0 → Ω → ℝ}
    (hS : IsStateSDE hW a b θ S₀ S)
    {p : ℝ} (hp : 2 ≤ p) (hS₀_lp : MemLp S₀ (ENNReal.ofReal p) P) (T : ℝ≥0) :
    ∃ c₂ : ℝ, 0 ≤ c₂ ∧
      ∀ t₀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
        ∫ ω, |S t ω - S t₀ ω| ^ p ∂P ≤ c₂ * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hS_proc : IsBrownianItoProcess hW S₀ (fun t ω ↦ a θ (S t ω)) (fun t ω ↦ b θ (S t ω)) S :=
    (isStateSDE_iff hW a b θ S₀ S).mp hS
  obtain ⟨hMS_mem, _, _, _⟩ := stateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hS hp hS₀_lp T
  obtain ⟨c₂, hc₂_nn, hsup_le⟩ := stateSDE_rpow_sSup_sub_le hW hc hcoeff θ hS hp hS₀_lp T
  refine ⟨c₂, hc₂_nn, fun t₀ t ht₀t htT ↦ ?_⟩
  let M_S : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |S u ω|) '' Set.Icc 0 T)
  have hSt_lp : MemLp (S t) (ENNReal.ofReal p) P :=
    hMS_mem.mono' ((hS_proc.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
      (hS_proc.ae_continuous.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs]
        exact le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨t, ⟨zero_le, htT⟩, rfl⟩)
  have hSt₀_lp : MemLp (S t₀) (ENNReal.ofReal p) P :=
    hMS_mem.mono' ((hS_proc.stronglyAdapted t₀).mono (ℱ.le t₀)).aestronglyMeasurable
      (hS_proc.ae_continuous.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs]
        exact le_csSup (isCompact_Icc.image hω.abs).bddAbove
          ⟨t₀, ⟨zero_le, ht₀t.trans htT⟩, rfl⟩)
  have hdiff_int : Integrable (fun ω ↦ |S t ω - S t₀ ω| ^ p) P := by
    refine ((hSt_lp.sub hSt₀_lp).integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr
      (.of_forall fun ω ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs]
  let D_sub : Ω → ℝ := fun ω ↦ sSup ((fun s ↦ |S s ω - S t₀ ω|) '' Set.Icc t₀ t)
  have hD_aem : AEStronglyMeasurable D_sub P :=
    aestronglyMeasurable_sSup_Icc ht₀t
      (fun s hs ↦ ((hS_proc.stronglyAdapted s).sub
        ((hS_proc.stronglyAdapted t₀).mono (ℱ.mono hs.1))).norm)
      (hS_proc.ae_continuous.mono fun _ hω ↦ (hω.sub continuous_const).abs)
  have hD_dom : ∀ᵐ ω ∂P, ‖D_sub ω‖ ≤ 2 * M_S ω := by
    filter_upwards [hS_proc.ae_continuous] with ω hω
    have hD_nn : 0 ≤ D_sub ω := sSup_abs_Icc_nonneg ht₀t (hω.sub continuous_const)
    rw [Real.norm_of_nonneg hD_nn]
    refine csSup_le ⟨|S t₀ ω - S t₀ ω|, ⟨t₀, ⟨le_rfl, ht₀t⟩, rfl⟩⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hsT : s ≤ T := hs.2.trans htT
    have ht₀T : t₀ ≤ T := ht₀t.trans htT
    have h1 : |S s ω| ≤ M_S ω :=
      le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨s, ⟨zero_le, hsT⟩, rfl⟩
    have h2 : |S t₀ ω| ≤ M_S ω :=
      le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨t₀, ⟨zero_le, ht₀T⟩, rfl⟩
    have htri : |S s ω - S t₀ ω| ≤ |S s ω| + |S t₀ ω| := by
      simpa using abs_sub_le (S s ω) 0 (S t₀ ω)
    linarith
  have hD_lp : MemLp D_sub (ENNReal.ofReal p) P :=
    (hMS_mem.const_mul 2).mono' hD_aem hD_dom
  have hD_int : Integrable (fun ω ↦ (D_sub ω) ^ p) P := by
    refine (hD_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr
      (hS_proc.ae_continuous.mono fun ω hω ↦ ?_)
    rw [ENNReal.toReal_ofReal hp0.le]
    have hnn : 0 ≤ D_sub ω := by
      simpa [D_sub] using sSup_abs_Icc_nonneg ht₀t (hω.sub continuous_const)
    change ‖D_sub ω‖ ^ p = D_sub ω ^ p
    rw [Real.norm_of_nonneg hnn]
  refine (integral_mono_ae hdiff_int hD_int ?_).trans (hsup_le t₀ t ht₀t htT)
  filter_upwards [hS_proc.ae_continuous] with ω hω
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
  exact le_csSup (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
    ⟨t, ⟨ht₀t, le_rfl⟩, rfl⟩

/-- **Euler–Maruyama state interpolation $L^p$ running-supremum bound**
(`SDE_analysis.tex:126, 179`): under `SensitivityCoeffBounds`, for any $p \ge 2$, $T \ge 0$, and
$S_0 \in L^p(P)$, the continuous Euler–Maruyama interpolation $\widehat{S}_t$ satisfies
$\sup_{t \in [0, T]} |\widehat{S}_t| \in L^p(P)$ and
$\mathbb{E}[\sup_{t \in [0, T]} |\widehat{S}_t|^p] \le \hat{c}_p^{(1)}$ with a constant
$\hat{c}_p^{(1)}$ independent of the timestep $h$. -/
theorem eulerStateSDE_memLp_and_rpow_sSup_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) {S₀ : Ω → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hS₀_lp : MemLp S₀ (ENNReal.ofReal p) P) (T : ℝ≥0)
    {h : ℝ≥0} {Shat : ℝ≥0 → Ω → ℝ} (hShat : IsEulerStateSDE hW a b θ h S₀ Shat) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |Shat t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∃ c₁_hat : ℝ, 0 ≤ c₁_hat ∧
        ∀ (h' : ℝ≥0) (Shat' : ℝ≥0 → Ω → ℝ), IsEulerStateSDE hW a b θ h' S₀ Shat' →
          ∫ ω, (sSup ((fun t ↦ |Shat' t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤ c₁_hat := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hShat_proc := (isEulerStateSDE_iff hW a b θ h S₀ Shat).mp hShat
  obtain ⟨hmem, hbound⟩ := piecewise_itoProcess_memLp_and_rpow_sSup_le hW hc hcoeff θ hp hS₀_lp T
    (floorStep h) (floorStep_le h) hShat_proc
  let c₁_hat : ℝ := (2 : ℝ) ^ (p - 1) * ((∫ ω, |S₀ ω| ^ p ∂P) +
    (5 : ℝ) ^ (p - 1) *
      ((T : ℝ) ^ p * (∫ ω, (|a θ 0| + L_a * |S₀ ω|) ^ p ∂P) +
        brownianBdgConst p * (T : ℝ) ^ (p / 2) *
          (∫ ω, (|b θ 0| + L_b * |S₀ ω|) ^ p ∂P)) *
      Real.exp ((5 : ℝ) ^ (p - 1) *
        ((T : ℝ) ^ (p - 1) * L_a ^ p +
          brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p) * (T : ℝ)))
  refine ⟨hmem, c₁_hat, ?_, fun h' Shat' hShat' ↦ ?_⟩
  · have hnn : 0 ≤ᵐ[P] fun ω ↦ (sSup ((fun t ↦ |Shat t ω|) '' Set.Icc 0 T)) ^ p :=
      hShat_proc.ae_continuous.mono fun _ hω ↦
        Real.rpow_nonneg (sSup_abs_Icc_nonneg zero_le hω) p
    exact (integral_nonneg_of_ae hnn).trans hbound
  · exact (piecewise_itoProcess_memLp_and_rpow_sSup_le hW hc hcoeff θ hp hS₀_lp T
      (floorStep h') (floorStep_le h')
      ((isEulerStateSDE_iff hW a b θ h' S₀ Shat').mp hShat')).2

private lemma isStronglyPredictable_gridPiecewise
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (h : ℝ≥0) (N : ℕ) {S : ℝ≥0 → Ω → ℝ} (hS_adap : StronglyAdapted ℱ S)
    {S_pred : ℝ≥0 → Ω → ℝ} (hS_pred : IsStronglyPredictable ℱ S_pred) :
    IsStronglyPredictable ℱ (fun s ω ↦
      ∑ k ∈ Finset.range (N + 1),
        (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |S (k • h) ω - S_pred s ω|) s) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hτ : MonotoneOn (fun j : ℕ ↦ j • h) (Set.Iic (N + 1)) := fun _ _ _ _ hij ↦
    nsmul_le_nsmul_left (zero_le : (0 : ℝ≥0) ≤ h) hij
  have hterm : ∀ k ∈ Finset.range (N + 1), IsStronglyPredictable ℱ (fun s ω ↦
      (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |S (k • h) ω - S_pred s ω|) s) := by
    intro k hk
    have hk_le : k + 1 ≤ N + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    let U : ℝ≥0 → Ω → ℝ := simpleHolding (fun j ↦ j • h) (k + 1)
      (fun j ↦ if j = k then S (k • h) else 0)
    have hU_pred : IsStronglyPredictable ℱ U :=
      isStronglyPredictable_simpleHolding fun j _ ↦ by
        split_ifs with hjk
        · rw [hjk]; exact hS_adap (k • h)
        · exact stronglyMeasurable_const
    have hdiff_meas : Measurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ |U z.1 z.2 - S_pred z.1 z.2|) :=
      (hU_pred.sub hS_pred).norm.measurable
    have hite : StronglyMeasurable[ℱ.predictable] (Function.uncurry fun s ω ↦
        if s ∈ Set.Ioo (k • h) ((k + 1) • h) then |U s ω - S_pred s ω| else 0) :=
      hdiff_meas.isStronglyPredictable_ite_zero
        (P := fun s : ℝ≥0 ↦ s ∈ Set.Ioo (k • h) ((k + 1) • h)) measurableSet_Ioo
    have heq_k : (Function.uncurry fun s ω ↦
        if s ∈ Set.Ioo (k • h) ((k + 1) • h) then |U s ω - S_pred s ω| else 0) =
      Function.uncurry fun s ω ↦
        (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |S (k • h) ω - S_pred s ω|) s := by
      ext ⟨s, ω⟩
      dsimp only [Function.uncurry]
      by_cases hs : s ∈ Set.Ioo (k • h) ((k + 1) • h)
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot, Set.indicator_of_mem hs]
        have hU_eq : U s ω = S (k • h) ω := by
          dsimp only [U]
          rw [simpleHolding_of_mem_Ioc (hτ.mono (Set.Iic_subset_Iic.mpr hk_le))
            (Nat.lt_succ_self k) (Set.Ioo_subset_Ioc_self hs)]
          simp
        rw [hU_eq]
      · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hs, Set.indicator_of_notMem hs]
    change StronglyMeasurable[ℱ.predictable] _
    rw [← heq_k]
    exact hite
  have hsum : StronglyMeasurable[ℱ.predictable]
      (∑ k ∈ Finset.range (N + 1), Function.uncurry fun s ω ↦
        (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |S (k • h) ω - S_pred s ω|) s) :=
    Finset.stronglyMeasurable_sum (Finset.range (N + 1)) hterm
  have heq_sum :
      (∑ k ∈ Finset.range (N + 1), Function.uncurry fun s ω ↦
        (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |S (k • h) ω - S_pred s ω|) s) =
      Function.uncurry fun s ω ↦
        ∑ k ∈ Finset.range (N + 1),
          (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |S (k • h) ω - S_pred s ω|) s := by
    ext ⟨s, ω⟩; simp
  change StronglyMeasurable[ℱ.predictable] _
  rw [← heq_sum]
  exact hsum

private lemma gridPiecewise_eq_abs_sub_floorStep {h : ℝ≥0} (hh : 0 < h) (N : ℕ) {T : ℝ≥0}
    (hTN : T ≤ (N + 1) • h) {S S_pred : ℝ≥0 → ℝ} (hS_eq : ∀ t : ℝ≥0, S_pred t = S t)
    {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 T) :
    (∑ k ∈ Finset.range (N + 1),
      (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |S (k • h) - S_pred s|) s) =
      |S (floorStep h s) - S s| := by
  by_cases hgrid : ∃ k : ℕ, s = (k + 1) • h
  · obtain ⟨k, rfl⟩ := hgrid
    rw [floorStep_natMul hh (k + 1), sub_self, abs_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
    have hmem' : (k + 1) • h ∈ Set.Ioo (j • h) ((j + 1) • h) := hmem
    have h1 : j < k + 1 := by
      have : (j : ℝ≥0) * h < ((k + 1 : ℕ) : ℝ≥0) * h := by
        simpa [nsmul_eq_mul] using hmem'.1
      exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right this (zero_le : (0 : ℝ≥0) ≤ h))
    have h2 : k + 1 < j + 1 := by
      have : ((k + 1 : ℕ) : ℝ≥0) * h < ((j + 1 : ℕ) : ℝ≥0) * h := by
        simpa [nsmul_eq_mul] using hmem'.2
      exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right this (zero_le : (0 : ℝ≥0) ≤ h))
    omega
  · push Not at hgrid
    let k : ℕ := Nat.floor (s / h)
    have hk_lt_N : k < N + 1 := by
      refine (Nat.floor_lt (zero_le : (0 : ℝ≥0) ≤ s / h)).mpr ?_
      rw [div_lt_iff₀ hh, ← nsmul_eq_mul]
      exact lt_of_le_of_ne (hs.2.trans hTN) (hgrid N)
    have hk_le_s : k • h ≤ s := floorStep_le h s
    have hk_lt_s : k • h < s := by
      refine lt_of_le_of_ne hk_le_s fun heq ↦ ?_
      rcases k with _ | m
      · rw [zero_smul] at heq
        exact hs.1.ne heq
      · exact hgrid m heq.symm
    have hs_lt_succ : s < (k + 1) • h := by
      rw [succ_nsmul, nsmul_eq_mul, ← add_one_mul, ← div_lt_iff₀ hh]
      exact Nat.lt_floor_add_one (s / h)
    have hmem_k : s ∈ Set.Ioo (k • h) ((k + 1) • h) := ⟨hk_lt_s, hs_lt_succ⟩
    rw [Finset.sum_eq_single k]
    · rw [Set.indicator_of_mem hmem_k, hS_eq s]
      rfl
    · intro j _ hjk
      refine Set.indicator_of_notMem (fun hmem_j ↦ ?_) _
      have hmem_j' : s ∈ Set.Ioo (j • h) ((j + 1) • h) := hmem_j
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hj_le : (j + 1) • h ≤ k • h := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt) (zero_le : (0 : ℝ≥0) ≤ h)
        exact not_lt_of_ge (hj_le.trans hk_lt_s.le) hmem_j'.2
      · have hk_le : (k + 1) • h ≤ j • h := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgt) (zero_le : (0 : ℝ≥0) ≤ h)
        exact not_lt_of_ge (hk_le.trans hmem_j'.1.le) hs_lt_succ
    · intro hk_not
      exact absurd (Finset.mem_range.mpr hk_lt_N) hk_not

private lemma eulerStateSDE_sub_memLp_and_rpow_sSup_le_aux
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) {S₀ : Ω → ℝ} {S : ℝ≥0 → Ω → ℝ}
    (hS : IsStateSDE hW a b θ S₀ S)
    {p : ℝ} (hp : 2 ≤ p) (hS₀_lp : MemLp S₀ (ENNReal.ofReal p) P) (T : ℝ≥0)
    {c₂ : ℝ} (hc₂_nn : 0 ≤ c₂)
    (hS_inc : ∀ t₀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
      ∫ ω, |S t ω - S t₀ ω| ^ p ∂P ≤ c₂ * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2))
    {h : ℝ≥0} (hh : 0 < h) {Shat : ℝ≥0 → Ω → ℝ}
    (hShat : IsEulerStateSDE hW a b θ h S₀ Shat) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |Shat t ω - S t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∫ ω, (sSup ((fun t ↦ |Shat t ω - S t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
        (5 : ℝ) ^ (p - 1) *
          ((T : ℝ) ^ p * L_a ^ p * c₂ +
            brownianBdgConst p * (T : ℝ) ^ (p / 2) * L_b ^ p * c₂) *
          Real.exp ((5 : ℝ) ^ (p - 1) *
            ((T : ℝ) ^ (p - 1) * L_a ^ p +
              brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p) * (T : ℝ)) *
          (h : ℝ) ^ (p / 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure' T
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hS_proc := (isStateSDE_iff hW a b θ S₀ S).mp hS
  have hShat_proc := (isEulerStateSDE_iff hW a b θ h S₀ Shat).mp hShat
  have hdiff_proc := hShat_proc.sub hc hS_proc
  have hdiff_zero : ∀ᵐ ω ∂P, (Shat - S) 0 ω = 0 := by
    filter_upwards [hShat_proc.zero_ae_eq hc, hS_proc.zero_ae_eq hc] with ω h1 h2
    simp only [Pi.sub_apply, h1, h2, sub_self]
  obtain ⟨N, hN⟩ := exists_nat_gt (T / h)
  have hTN : T ≤ (N + 1) • h := by
    rw [nsmul_eq_mul, ← div_le_iff₀ hh]
    exact hN.le.trans (by norm_cast; omega)
  let T' : ℝ≥0 := max T ((N + 1) • h)
  obtain ⟨hMT'_mem, _, _, _⟩ := stateSDE_memLp_and_rpow_sSup_le hW hc hcoeff θ hS hp hS₀_lp T'
  let M' : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |S u ω|) '' Set.Icc 0 T')
  have hM'_int : Integrable (fun ω ↦ (M' ω) ^ p) P := by
    refine (hMT'_mem.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr
      (hS_proc.ae_continuous.mono fun ω hω ↦ ?_)
    dsimp only [M']
    rw [ENNReal.toReal_ofReal hp0.le,
      Real.norm_of_nonneg (sSup_abs_Icc_nonneg zero_le hω)]
  obtain ⟨S_pred, hS_pred, hS_indist⟩ :=
    hS_proc.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (hS_proc.ae_continuous.mono fun _ hω ↦ hω.isLeftContinuous)
  let D : ℝ≥0 → Ω → ℝ := fun s ω ↦
    ∑ k ∈ Finset.range (N + 1),
      (Set.Ioo (k • h) ((k + 1) • h)).indicator (fun _ ↦ |S (k • h) ω - S_pred s ω|) s
  have hD_pred : IsStronglyPredictable ℱ D :=
    isStronglyPredictable_gridPiecewise h N hS_proc.stronglyAdapted hS_pred
  have hD_ae_eq : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T, D s ω = |S (floorStep h s) ω - S s ω| :=
    hS_indist.mono fun ω hω s hs ↦ gridPiecewise_eq_abs_sub_floorStep hh N hTN hω hs
  let A : ℝ≥0 → Ω → ℝ := fun s ω ↦ L_a * D s ω
  let B : ℝ≥0 → Ω → ℝ := fun s ω ↦ L_b * D s ω
  have hB_pred : IsStronglyPredictable ℱ B := hD_pred.const_mul L_b
  have hD_prod_int : Integrable (fun z : ℝ≥0 × Ω ↦ |D z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    have hdom_int : Integrable (fun z : ℝ≥0 × Ω ↦ (2 : ℝ) ^ p * (M' z.2) ^ p)
        ((timeMeasure T).prod P) := by
      simpa using (integrable_const ((2 : ℝ) ^ p) (μ := timeMeasure T)).mul_prod hM'_int
    refine hdom_int.mono'
      (((hD_pred.mono (ℱ.predictable_le_prod)).measurable.norm.pow_const p).aestronglyMeasurable)
      ?_
    have htime_ae : ∀ᵐ s ∂(timeMeasure T), s ∈ Set.Ioc 0 T := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae htime_ae,
      Measure.quasiMeasurePreserving_snd.ae (hS_proc.ae_continuous.and hD_ae_eq)] with
      ⟨s, ω⟩ hs ⟨hcont, hDeq⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have hD_nn : 0 ≤ D s ω := by
      rw [hDeq s hs]; exact abs_nonneg _
    have hM'_nn : 0 ≤ M' ω := sSup_abs_Icc_nonneg zero_le hcont
    rw [abs_of_nonneg hD_nn, hDeq s hs]
    have h1 : |S (floorStep h s) ω| ≤ M' ω :=
      le_csSup (isCompact_Icc.image hcont.abs).bddAbove
        ⟨floorStep h s, ⟨zero_le, (floorStep_le h s).trans (hs.2.trans (le_max_left _ _))⟩, rfl⟩
    have h2 : |S s ω| ≤ M' ω :=
      le_csSup (isCompact_Icc.image hcont.abs).bddAbove
        ⟨s, ⟨zero_le, hs.2.trans (le_max_left _ _)⟩, rfl⟩
    have htri : |S (floorStep h s) ω - S s ω| ≤ |S (floorStep h s) ω| + |S s ω| := by
      simpa using abs_sub_le (S (floorStep h s) ω) 0 (S s ω)
    have hle : |S (floorStep h s) ω - S s ω| ≤ 2 * M' ω := by linarith
    calc |S (floorStep h s) ω - S s ω| ^ p
        ≤ (2 * M' ω) ^ p := Real.rpow_le_rpow (abs_nonneg _) hle hp0.le
      _ = (2 : ℝ) ^ p * (M' ω) ^ p := Real.mul_rpow zero_le_two hM'_nn
  have hA_int : Integrable (fun z : ℝ≥0 × Ω ↦ |A z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    have heq : (fun z : ℝ≥0 × Ω ↦ |A z.1 z.2| ^ p) =
        fun z : ℝ≥0 × Ω ↦ L_a ^ p * |D z.1 z.2| ^ p := by
      ext z; dsimp only [A]
      rw [abs_mul, abs_of_nonneg hcoeff.L_a_nonneg,
        Real.mul_rpow hcoeff.L_a_nonneg (abs_nonneg _)]
    rw [heq]; exact hD_prod_int.const_mul _
  have hB_int : Integrable (fun z : ℝ≥0 × Ω ↦ |B z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    have heq : (fun z : ℝ≥0 × Ω ↦ |B z.1 z.2| ^ p) =
        fun z : ℝ≥0 × Ω ↦ L_b ^ p * |D z.1 z.2| ^ p := by
      ext z; dsimp only [B]
      rw [abs_mul, abs_of_nonneg hcoeff.L_b_nonneg,
        Real.mul_rpow hcoeff.L_b_nonneg (abs_nonneg _)]
    rw [heq]; exact hD_prod_int.const_mul _
  have hμ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |((fun t ω' ↦ a θ (Shat (floorStep h t) ω')) - (fun t ω' ↦ a θ (S t ω'))) s ω| ≤
        A s ω + L_a * sSup ((fun u ↦ |(Shat - S) u ω - (Shat - S) 0 ω|) '' Set.Icc 0 s) := by
    filter_upwards [hdiff_proc.ae_continuous, hdiff_zero, hD_ae_eq] with ω hcont h0 hDeq s hs
    simp only [Pi.sub_apply]
    have h1 : |a θ (Shat (floorStep h s) ω) - a θ (S s ω)| ≤
        |a θ (Shat (floorStep h s) ω) - a θ (S (floorStep h s) ω)| +
          |a θ (S (floorStep h s) ω) - a θ (S s ω)| :=
      abs_sub_le _ _ _
    have h2 : |a θ (Shat (floorStep h s) ω) - a θ (S (floorStep h s) ω)| ≤
        L_a * |(Shat - S) (floorStep h s) ω - (Shat - S) 0 ω| := by
      rw [Pi.sub_apply, h0, sub_zero]
      exact hcoeff.abs_a_sub_le θ _ _
    have h3 : |a θ (S (floorStep h s) ω) - a θ (S s ω)| ≤ A s ω := by
      dsimp only [A]
      rw [hDeq s hs]
      exact hcoeff.abs_a_sub_le θ _ _
    have h4 : |(Shat - S) (floorStep h s) ω - (Shat - S) 0 ω| ≤
        sSup ((fun u ↦ |(Shat - S) u ω - (Shat - S) 0 ω|) '' Set.Icc 0 s) :=
      le_csSup (isCompact_Icc.image (hcont.sub continuous_const).abs).bddAbove
        ⟨floorStep h s, ⟨zero_le, floorStep_le h s⟩, rfl⟩
    simp only [Pi.sub_apply] at h2 h4
    linarith [mul_le_mul_of_nonneg_left h4 hcoeff.L_a_nonneg]
  have hσ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |((fun t ω' ↦ b θ (Shat (floorStep h t) ω')) - (fun t ω' ↦ b θ (S t ω'))) s ω| ≤
        B s ω + L_b * sSup ((fun u ↦ |(Shat - S) u ω - (Shat - S) 0 ω|) '' Set.Icc 0 s) := by
    filter_upwards [hdiff_proc.ae_continuous, hdiff_zero, hD_ae_eq] with ω hcont h0 hDeq s hs
    simp only [Pi.sub_apply]
    have h1 : |b θ (Shat (floorStep h s) ω) - b θ (S s ω)| ≤
        |b θ (Shat (floorStep h s) ω) - b θ (S (floorStep h s) ω)| +
          |b θ (S (floorStep h s) ω) - b θ (S s ω)| :=
      abs_sub_le _ _ _
    have h2 : |b θ (Shat (floorStep h s) ω) - b θ (S (floorStep h s) ω)| ≤
        L_b * |(Shat - S) (floorStep h s) ω - (Shat - S) 0 ω| := by
      rw [Pi.sub_apply, h0, sub_zero]
      exact hcoeff.abs_b_sub_le θ _ _
    have h3 : |b θ (S (floorStep h s) ω) - b θ (S s ω)| ≤ B s ω := by
      dsimp only [B]
      rw [hDeq s hs]
      exact hcoeff.abs_b_sub_le θ _ _
    have h4 : |(Shat - S) (floorStep h s) ω - (Shat - S) 0 ω| ≤
        sSup ((fun u ↦ |(Shat - S) u ω - (Shat - S) 0 ω|) '' Set.Icc 0 s) :=
      le_csSup (isCompact_Icc.image (hcont.sub continuous_const).abs).bddAbove
        ⟨floorStep h s, ⟨zero_le, floorStep_le h s⟩, rfl⟩
    simp only [Pi.sub_apply] at h2 h4
    linarith [mul_le_mul_of_nonneg_left h4 hcoeff.L_b_nonneg]
  have hD_time_bound : ∀ t ∈ Set.Icc 0 T,
      ∫ ω, (∫ s in Set.Ioc 0 t, |D s ω| ^ p ∂nnvolume) ∂P ≤
        c₂ * (h : ℝ) ^ (p / 2) * (t : ℝ) := by
    intro t ht
    have hD_eq_t : ∀ᵐ ω ∂P,
        (∫ s in Set.Ioc 0 t, |D s ω| ^ p ∂nnvolume) =
          ∫ s in Set.Ioc 0 t, |S (floorStep h s) ω - S s ω| ^ p ∂nnvolume :=
      hD_ae_eq.mono fun ω hω ↦
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          rw [hω s ⟨hs.1, hs.2.trans ht.2⟩, abs_abs]
    rw [integral_congr_ae hD_eq_t]
    have hprod_int : Integrable
        (Function.uncurry fun s ω ↦ |S (floorStep h s) ω - S s ω| ^ p)
        ((nnvolume.restrict (Set.Ioc 0 t)).prod P) := by
      have hrestrict_eq : nnvolume.restrict (Set.Ioc 0 t) =
          (timeMeasure T).restrict (Set.Ioc 0 t) := by
        rw [timeMeasure_def, ← nnvolume_def,
          Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc le_rfl ht.2)]
      rw [hrestrict_eq]
      have hD_sub : Integrable (fun z : ℝ≥0 × Ω ↦ |D z.1 z.2| ^ p)
          (((timeMeasure T).restrict (Set.Ioc 0 t)).prod P) :=
        hD_prod_int.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
      refine hD_sub.congr ?_
      have hae_sub : ∀ᵐ s ∂((timeMeasure T).restrict (Set.Ioc 0 t)), s ∈ Set.Ioc 0 t :=
        ae_restrict_mem measurableSet_Ioc
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_sub,
        Measure.quasiMeasurePreserving_snd.ae hD_ae_eq] with ⟨s, ω⟩ hs hω
      dsimp only [Function.uncurry]
      rw [hω s ⟨hs.1, hs.2.trans ht.2⟩, abs_abs]
    rw [← integral_integral_swap hprod_int]
    have hslice_le : ∀ s ∈ Set.Ioc 0 t,
        (∫ ω, |S (floorStep h s) ω - S s ω| ^ p ∂P) ≤ c₂ * (h : ℝ) ^ (p / 2) := by
      intro s hs
      have hcomm : (∫ ω, |S (floorStep h s) ω - S s ω| ^ p ∂P) =
          ∫ ω, |S s ω - S (floorStep h s) ω| ^ p ∂P := by
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only; rw [abs_sub_comm]
      rw [hcomm]
      refine (hS_inc (floorStep h s) s (floorStep_le h s) (hs.2.trans ht.2)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hc₂_nn
      exact Real.rpow_le_rpow
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (floorStep_le h s)))
        (sub_floorStep_le hh s) (half_pos hp0).le
    calc ∫ s in Set.Ioc 0 t, (∫ ω, |S (floorStep h s) ω - S s ω| ^ p ∂P) ∂nnvolume
        ≤ ∫ _ in Set.Ioc 0 t, c₂ * (h : ℝ) ^ (p / 2) ∂nnvolume :=
          setIntegral_mono_on (hprod_int.integral_prod_left)
            (integrableOn_const (by
              rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
              exact ((measure_mono (by
                rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
                exact ⟨NNReal.coe_lt_coe.mpr hu1, NNReal.coe_le_coe.mpr hu2⟩)).trans_lt
                measure_Ioc_lt_top).ne))
            measurableSet_Ioc hslice_le
      _ = c₂ * (h : ℝ) ^ (p / 2) * (t : ℝ) := by
          rw [integral_const, smul_eq_mul, nnvolume_Ioc_real' zero_le,
            NNReal.coe_zero, sub_zero, mul_comm]
  let C_μ : ℝ≥0 → ℝ := fun t ↦ L_a ^ p * c₂ * (h : ℝ) ^ (p / 2) * (t : ℝ)
  let C_σ : ℝ≥0 → ℝ := fun t ↦ L_b ^ p * c₂ * (h : ℝ) ^ (p / 2) * (t : ℝ)
  have hC_μ_mono : MonotoneOn C_μ (Set.Icc 0 T) := fun t₁ _ t₂ _ h12 ↦
    mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h12)
      (by have := hcoeff.L_a_nonneg; positivity)
  have hC_σ_mono : MonotoneOn C_σ (Set.Icc 0 T) := fun t₁ _ t₂ _ h12 ↦
    mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h12)
      (by have := hcoeff.L_b_nonneg; positivity)
  have hC_μ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ C_μ t := fun t _ ↦ by
    have := hcoeff.L_a_nonneg; dsimp [C_μ]; positivity
  have hC_σ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ C_σ t := fun t _ ↦ by
    have := hcoeff.L_b_nonneg; dsimp [C_σ]; positivity
  have hC_μ_bound : ∀ t ∈ Set.Icc 0 T,
      ∫ ω, (∫ s in Set.Ioc 0 t, |A s ω| ^ p ∂nnvolume) ∂P ≤ C_μ t := by
    intro t ht
    have hrewrite : (∫ ω, (∫ s in Set.Ioc 0 t, |A s ω| ^ p ∂nnvolume) ∂P) =
        L_a ^ p * ∫ ω, (∫ s in Set.Ioc 0 t, |D s ω| ^ p ∂nnvolume) ∂P := by
      have hinner (ω : Ω) : (∫ s in Set.Ioc 0 t, |A s ω| ^ p ∂nnvolume) =
          L_a ^ p * ∫ s in Set.Ioc 0 t, |D s ω| ^ p ∂nnvolume := by
        have heq : (fun s ↦ |A s ω| ^ p) = fun s ↦ L_a ^ p * |D s ω| ^ p := by
          ext s; dsimp only [A]
          rw [abs_mul, abs_of_nonneg hcoeff.L_a_nonneg,
            Real.mul_rpow hcoeff.L_a_nonneg (abs_nonneg _)]
        rw [heq, integral_const_mul]
      simp_rw [hinner, integral_const_mul]
    rw [hrewrite]
    calc L_a ^ p * ∫ ω, (∫ s in Set.Ioc 0 t, |D s ω| ^ p ∂nnvolume) ∂P
        ≤ L_a ^ p * (c₂ * (h : ℝ) ^ (p / 2) * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left (hD_time_bound t ht)
            (Real.rpow_nonneg hcoeff.L_a_nonneg p)
      _ = C_μ t := by dsimp only [C_μ]; ring
  have hC_σ_bound : ∀ t ∈ Set.Icc 0 T,
      ∫ ω, (∫ s in Set.Ioc 0 t, |B s ω| ^ p ∂nnvolume) ∂P ≤ C_σ t := by
    intro t ht
    have hrewrite : (∫ ω, (∫ s in Set.Ioc 0 t, |B s ω| ^ p ∂nnvolume) ∂P) =
        L_b ^ p * ∫ ω, (∫ s in Set.Ioc 0 t, |D s ω| ^ p ∂nnvolume) ∂P := by
      have hinner (ω : Ω) : (∫ s in Set.Ioc 0 t, |B s ω| ^ p ∂nnvolume) =
          L_b ^ p * ∫ s in Set.Ioc 0 t, |D s ω| ^ p ∂nnvolume := by
        have heq : (fun s ↦ |B s ω| ^ p) = fun s ↦ L_b ^ p * |D s ω| ^ p := by
          ext s; dsimp only [B]
          rw [abs_mul, abs_of_nonneg hcoeff.L_b_nonneg,
            Real.mul_rpow hcoeff.L_b_nonneg (abs_nonneg _)]
        rw [heq, integral_const_mul]
      simp_rw [hinner, integral_const_mul]
    rw [hrewrite]
    calc L_b ^ p * ∫ ω, (∫ s in Set.Ioc 0 t, |D s ω| ^ p ∂nnvolume) ∂P
        ≤ L_b ^ p * (c₂ * (h : ℝ) ^ (p / 2) * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left (hD_time_bound t ht)
            (Real.rpow_nonneg hcoeff.L_b_nonneg p)
      _ = C_σ t := by dsimp only [C_σ]; ring
  obtain ⟨hmem_sub, hbound_sub⟩ := localized_linearItoProcess_memLp_and_rpow_sSup_sub_le hW hc
    hdiff_proc zero_le hp hcoeff.L_a_nonneg hcoeff.L_b_nonneg hB_pred
    hA_int hB_int hμ_bound hσ_bound hC_μ_mono hC_σ_mono hC_μ_nn hC_σ_nn hC_μ_bound hC_σ_bound
  have hae_sup : (fun ω ↦ sSup ((fun u ↦ |(Shat - S) u ω - (Shat - S) 0 ω|) '' Set.Icc 0 T)) =ᵐ[P]
      fun ω ↦ sSup ((fun t ↦ |Shat t ω - S t ω|) '' Set.Icc 0 T) :=
    hdiff_zero.mono fun ω h0 ↦ by
      simp only [Pi.sub_apply, h0, sub_zero]
  refine ⟨hmem_sub.ae_eq hae_sup, ?_⟩
  have hT := hbound_sub T ⟨zero_le, le_rfl⟩
  rw [integral_congr_ae (hae_sup.mono fun ω hω ↦ congrArg (· ^ p) hω)] at hT
  refine hT.trans_eq ?_
  dsimp only [C_μ, C_σ]
  simp only [NNReal.coe_zero, sub_zero]
  have hT_nn : 0 ≤ (T : ℝ) := NNReal.coe_nonneg T
  have hp1 : (T : ℝ) ^ (p - 1) * (L_a ^ p * c₂ * (h : ℝ) ^ (p / 2) * (T : ℝ)) =
      (T : ℝ) ^ p * L_a ^ p * c₂ * (h : ℝ) ^ (p / 2) := by
    rcases hT_nn.eq_or_lt with hT0 | hT_pos
    · rw [← hT0, mul_zero, mul_zero, Real.zero_rpow hp0.ne', zero_mul, zero_mul, zero_mul]
    · have hr1 : (T : ℝ) ^ (p - 1) * (T : ℝ) = (T : ℝ) ^ p := by
        calc (T : ℝ) ^ (p - 1) * (T : ℝ)
            = (T : ℝ) ^ (p - 1) * (T : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (T : ℝ) ^ (p - 1 + 1) := (Real.rpow_add hT_pos _ _).symm
          _ = (T : ℝ) ^ p := by rw [sub_add_cancel]
      calc (T : ℝ) ^ (p - 1) * (L_a ^ p * c₂ * (h : ℝ) ^ (p / 2) * (T : ℝ))
          = ((T : ℝ) ^ (p - 1) * (T : ℝ)) * (L_a ^ p * c₂ * (h : ℝ) ^ (p / 2)) := by ring
        _ = (T : ℝ) ^ p * L_a ^ p * c₂ * (h : ℝ) ^ (p / 2) := by rw [hr1]; ring
  have hp2 : brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) *
        (L_b ^ p * c₂ * (h : ℝ) ^ (p / 2) * (T : ℝ)) =
      brownianBdgConst p * (T : ℝ) ^ (p / 2) * L_b ^ p * c₂ * (h : ℝ) ^ (p / 2) := by
    have hp2_pos : 0 < p / 2 := half_pos hp0
    rcases hT_nn.eq_or_lt with hT0 | hT_pos
    · rw [← hT0, mul_zero, mul_zero, Real.zero_rpow hp2_pos.ne', mul_zero, zero_mul, zero_mul,
        zero_mul]
    · have hr1 : (T : ℝ) ^ (p / 2 - 1) * (T : ℝ) = (T : ℝ) ^ (p / 2) := by
        calc (T : ℝ) ^ (p / 2 - 1) * (T : ℝ)
            = (T : ℝ) ^ (p / 2 - 1) * (T : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (T : ℝ) ^ (p / 2 - 1 + 1) := (Real.rpow_add hT_pos _ _).symm
          _ = (T : ℝ) ^ (p / 2) := by rw [sub_add_cancel]
      calc brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) *
            (L_b ^ p * c₂ * (h : ℝ) ^ (p / 2) * (T : ℝ))
          = brownianBdgConst p * ((T : ℝ) ^ (p / 2 - 1) * (T : ℝ)) *
              (L_b ^ p * c₂ * (h : ℝ) ^ (p / 2)) := by ring
        _ = brownianBdgConst p * (T : ℝ) ^ (p / 2) * L_b ^ p * c₂ * (h : ℝ) ^ (p / 2) := by
            rw [hr1]; ring
  rw [hp1, hp2]
  ring

/-- **Euler–Maruyama $O(h^{1/2})$ strong convergence** (`SDE_analysis.tex:121, 182`): under
`SensitivityCoeffBounds`, for any $p \ge 2$, $T \ge 0$, and $S_0 \in L^p(P)$, there exists a
constant $c_p^{(3)} \ge 0$ independent of $h > 0$ such that for every timestep $h > 0$ and every
continuous Euler–Maruyama interpolation $\widehat{S}_t$,
$\sup_{t \in [0, T]} |\widehat{S}_t - S_t| \in L^p(P)$ and
$$\mathbb{E}\!\left[\sup_{t \in [0, T]} |\widehat{S}_t - S_t|^p\right] \le c_p^{(3)} h^{p/2}.$$ -/
theorem eulerStateSDE_memLp_and_rpow_sSup_sub_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hcoeff : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) {S₀ : Ω → ℝ} {S : ℝ≥0 → Ω → ℝ}
    (hS : IsStateSDE hW a b θ S₀ S)
    {p : ℝ} (hp : 2 ≤ p) (hS₀_lp : MemLp S₀ (ENNReal.ofReal p) P) (T : ℝ≥0)
    {h : ℝ≥0} (hh : 0 < h) {Shat : ℝ≥0 → Ω → ℝ}
    (hShat : IsEulerStateSDE hW a b θ h S₀ Shat) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |Shat t ω - S t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ∧
      ∃ c₃ : ℝ, 0 ≤ c₃ ∧
        ∀ (h' : ℝ≥0) (_ : 0 < h') (Shat' : ℝ≥0 → Ω → ℝ),
          IsEulerStateSDE hW a b θ h' S₀ Shat' →
            ∫ ω, (sSup ((fun t ↦ |Shat' t ω - S t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
              c₃ * (h' : ℝ) ^ (p / 2) := by
  obtain ⟨c₂, hc₂_nn, hS_inc⟩ := stateSDE_rpow_sub_le hW hc hcoeff θ hS hp hS₀_lp T
  have hL_a_nn : 0 ≤ L_a := hcoeff.L_a_nonneg
  have hL_b_nn : 0 ≤ L_b := hcoeff.L_b_nonneg
  have hbdg_nn : 0 ≤ brownianBdgConst p :=
    (brownianBdgConst_pos (by linarith : (1 : ℝ) < p)).le
  let c₃ : ℝ := (5 : ℝ) ^ (p - 1) *
    ((T : ℝ) ^ p * L_a ^ p * c₂ +
      brownianBdgConst p * (T : ℝ) ^ (p / 2) * L_b ^ p * c₂) *
    Real.exp ((5 : ℝ) ^ (p - 1) *
      ((T : ℝ) ^ (p - 1) * L_a ^ p +
        brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) * L_b ^ p) * (T : ℝ))
  refine ⟨(eulerStateSDE_sub_memLp_and_rpow_sSup_le_aux hW hc hcoeff θ hS hp hS₀_lp T
      hc₂_nn hS_inc hh hShat).1,
    c₃, by dsimp [c₃]; positivity, fun h' hh' Shat' hShat' ↦
    (eulerStateSDE_sub_memLp_and_rpow_sSup_le_aux hW hc hcoeff θ hS hp hS₀_lp T
      hc₂_nn hS_inc hh' hShat').2⟩

end StateAndEulerBounds

end Papers.arxiv_2411_15930
