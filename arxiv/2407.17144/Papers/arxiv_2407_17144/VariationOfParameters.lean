module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Benson, Justin T. Webster, "Resonance
   and Periodic Solutions for Harmonic Oscillators with General Forcing", arXiv:2407.17144 (v1),
   https://arxiv.org/abs/2407.17144v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17144.PeriodicCalculus
public import Papers.arxiv_2407_17144.Sinusoidal

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Variation of Parameters, Piecewise-Continuous Forcing, Energy Estimates, and Resonance

Duhamel and variation-of-parameters theory on `[0, ∞)` for `x'' + ω₀^2 x = f(t)` supporting
`arXiv:2407.17144 (v1)`, proved under standard Lean axioms:
1. **Piecewise continuity and right-limit regularization on `[0, ∞)`**: boundedness, local
   $L^1$/$L^2$ integrability, minimal periods, and `rightLimitOnIci`.
2. **Sturm–Liouville modes and Duhamel formulas**: periodic harmonic modes on `[0, T]`,
   `duhamelParticular`, `duhamelOscillator`, velocity formulas, and convolutions.
3. **$C^1([0, ∞))$, right-$C^2$, and mild ODE uniqueness**: global $C^1$ regularity, right-$C^2$ at
   right-continuity points, classical $C^2$ on continuity intervals, and $C^1$ mild uniqueness.
4. **Energy identity and Grönwall bound**: exact inhomogeneous energy balance, exponential Grönwall
   estimate, and $C^1([0, T])$ continuous dependence on `(x₀, x₁, f)`.
5. **Resonance and cycle growth**: `IsResonantOnIci`, non-periodicity, initial-data invariance, and
   multi-cycle harmonic integral accumulation.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_17144`:

* `IsPiecewiseContinuousOnIci`, `IsPiecewiseRightContinuousOnIci`,
  `isPiecewiseRightContinuousOnIci_of_continuousOn`,
  `isPiecewiseRightContinuousOnIci_of_continuous`,
  `IsPiecewiseRightContinuousOnIci.isPiecewiseContinuousOnIci`,
  `IsPiecewiseContinuousOnIci.exists_bound_on_Icc`,
  `IsPiecewiseContinuousOnIci.bounded_on_Ici_of_isPeriodicOnIci`,
  `IsPiecewiseContinuousOnIci.aestronglyMeasurable_Ici`,
  `IsPiecewiseContinuousOnIci.integrableOn_Icc`,
  `IsPiecewiseContinuousOnIci.intervalIntegrable`,
  `IsPiecewiseContinuousOnIci.sq_intervalIntegrable`,
  `existsUnique_hasMinimalPeriodOnIci_of_rightContinuous`, `rightLimitOnIci`,
  `IsPiecewiseContinuousOnIci.exists_hasAeMinimalPeriodOnIci_rightLimitOnIci`
* `sturmLiouville_harmonic_ode`, `sturmLiouville_harmonic_bvp`, `duhamelParticular`,
  `duhamelParticular_eq_convolution`, `duhamelParticular_congr_ae`, `duhamelOscillator`,
  `duhamelOscillator_congr_ae`, `duhamelParticularVelocity`,
  `duhamelParticularVelocity_eq_convolution`, `duhamelVelocity`
* `hasDerivWithinAt_duhamelParticular_Ici`, `hasDerivWithinAt_duhamelOscillator_Ici`,
  `derivWithin_duhamelParticular_Ici`, `derivWithin_duhamelOscillator_Ici`,
  `hasDerivAt_duhamelParticular_of_pos`, `hasDerivAt_duhamelOscillator_of_pos`,
  `contDiffOn_one_duhamelParticular_Ici`, `contDiffOn_one_duhamelOscillator_Ici`,
  `hasDerivWithinAt_derivWithin_duhamelParticular_Ici`,
  `hasDerivWithinAt_derivWithin_duhamelOscillator_Ici`,
  `duhamelParticular_ode_of_continuousAt`, `duhamelOscillator_ode_of_continuousAt`,
  `contDiffOn_two_duhamelParticular_Ioo`, `contDiffOn_two_duhamelOscillator_Ioo`,
  `duhamelOscillator_mild_ode`, `eq_duhamelOscillator_of_mild_ode`
* `duhamelOscillator_energy_eq`, `duhamelOscillator_energy_gronwall_le`,
  `duhamelOscillator_exists_gronwall_const`, `duhamelOscillator_energy_sub_le`
* `IsResonantOnIci`, `isResonantOnIci_iff_not_bdd`, `IsResonantOnIci.not_isPosPeriodicOnIci`,
  `isResonantOnIci_duhamelOscillator_iff`, `cycle_growth_cos_integral`, `cycle_growth_sin_integral`

## Source correspondence

Correspondence with Isaac Benson and Justin T. Webster, *Resonance and Periodic Solutions for
Harmonic Oscillators with General Forcing*, `arXiv:2407.17144 (v1)`:

* Section 1.3: `duhamelParticular_eq_convolution`,
  `duhamelOscillator`.
* Section 3.1 (Sturm–Liouville modes, Remark 3.1): `sturmLiouville_harmonic_bvp`,
  `IsPiecewiseContinuousOnIci`, `duhamelParticular`, `duhamelOscillator`,
  `contDiffOn_one_duhamelOscillator_Ici`, `hasDerivWithinAt_derivWithin_duhamelOscillator_Ici`,
  `duhamelOscillator_mild_ode`, `eq_duhamelOscillator_of_mild_ode`, `duhamelOscillator_energy_eq`,
  `duhamelOscillator_energy_gronwall_le`, `duhamelOscillator_exists_gronwall_const`,
  `duhamelOscillator_energy_sub_le`.
* Section 3.3 (resonance and cycle growth): `IsResonantOnIci`,
  `isResonantOnIci_duhamelOscillator_iff`, `cycle_growth_cos_integral`, `cycle_growth_sin_integral`.
* Section 5.1 (minimal periods): `existsUnique_hasMinimalPeriodOnIci_of_rightContinuous`,
  `IsPiecewiseContinuousOnIci.exists_hasAeMinimalPeriodOnIci_rightLimitOnIci`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_17144
public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 1: Piecewise continuity and right-limit regularization on `[0, ∞)` -/

/-- A function `f : ℝ → ℝ` is piecewise continuous on `[0, ∞)` if on every `(0, T)` it is
continuous outside finitely many jump points, has finite right-hand limits on `[0, ∞)` and
left-hand limits on `(0, ∞)`, is right-continuous at `0`, and is left- or right-continuous at every
`t > 0`. -/
@[nolint defsWithUnderscore]
def IsPiecewiseContinuousOnIci (f : ℝ → ℝ) : Prop :=
  (∀ T : ℝ, 0 < T → ∃ B : Finset ℝ, (↑B : Set ℝ) ⊆ Ioo 0 T ∧
    ∀ t ∈ Ioo 0 T, t ∉ B → ContinuousAt f t) ∧
  (∀ t : ℝ, 0 ≤ t → ∃ R : ℝ, Tendsto f (𝓝[>] t) (𝓝 R)) ∧
  (∀ t : ℝ, 0 < t → ∃ L : ℝ, Tendsto f (𝓝[<] t) (𝓝 L)) ∧
  ContinuousWithinAt f (Ici 0) 0 ∧
  (∀ t : ℝ, 0 < t → ContinuousWithinAt f (Iic t) t ∨ ContinuousWithinAt f (Ici t) t)

lemma isPiecewiseContinuousOnIci_def (f : ℝ → ℝ) : IsPiecewiseContinuousOnIci f =
    ((∀ T : ℝ, 0 < T → ∃ B : Finset ℝ, (↑B : Set ℝ) ⊆ Ioo 0 T ∧
      ∀ t ∈ Ioo 0 T, t ∉ B → ContinuousAt f t) ∧
    (∀ t : ℝ, 0 ≤ t → ∃ R : ℝ, Tendsto f (𝓝[>] t) (𝓝 R)) ∧
    (∀ t : ℝ, 0 < t → ∃ L : ℝ, Tendsto f (𝓝[<] t) (𝓝 L)) ∧ ContinuousWithinAt f (Ici 0) 0 ∧
    (∀ t : ℝ, 0 < t → ContinuousWithinAt f (Iic t) t ∨ ContinuousWithinAt f (Ici t) t)) := by
  unfold IsPiecewiseContinuousOnIci; rfl

@[grind =] lemma isPiecewiseContinuousOnIci_iff {f : ℝ → ℝ} : IsPiecewiseContinuousOnIci f ↔
    (∀ T : ℝ, 0 < T → ∃ B : Finset ℝ, (↑B : Set ℝ) ⊆ Ioo 0 T ∧
      ∀ t ∈ Ioo 0 T, t ∉ B → ContinuousAt f t) ∧
    (∀ t : ℝ, 0 ≤ t → ∃ R : ℝ, Tendsto f (𝓝[>] t) (𝓝 R)) ∧
    (∀ t : ℝ, 0 < t → ∃ L : ℝ, Tendsto f (𝓝[<] t) (𝓝 L)) ∧ ContinuousWithinAt f (Ici 0) 0 ∧
    (∀ t : ℝ, 0 < t → ContinuousWithinAt f (Iic t) t ∨ ContinuousWithinAt f (Ici t) t) := Iff.rfl

/-- A function `f : ℝ → ℝ` is piecewise right-continuous on `[0, ∞)` if on every `(0, T)` it is
continuous outside finitely many jump points, is right-continuous at every `t ≥ 0`, and admits a
finite left-hand limit at every `t > 0`. -/
@[nolint defsWithUnderscore]
def IsPiecewiseRightContinuousOnIci (f : ℝ → ℝ) : Prop :=
  (∀ T : ℝ, 0 < T → ∃ B : Finset ℝ, (↑B : Set ℝ) ⊆ Ioo 0 T ∧
    ∀ t ∈ Ioo 0 T, t ∉ B → ContinuousAt f t) ∧
  (∀ t : ℝ, 0 ≤ t → ContinuousWithinAt f (Ici t) t) ∧
  (∀ t : ℝ, 0 < t → ∃ L : ℝ, Tendsto f (𝓝[<] t) (𝓝 L))

lemma isPiecewiseRightContinuousOnIci_def (f : ℝ → ℝ) : IsPiecewiseRightContinuousOnIci f =
    ((∀ T : ℝ, 0 < T → ∃ B : Finset ℝ, (↑B : Set ℝ) ⊆ Ioo 0 T ∧
      ∀ t ∈ Ioo 0 T, t ∉ B → ContinuousAt f t) ∧
    (∀ t : ℝ, 0 ≤ t → ContinuousWithinAt f (Ici t) t) ∧
    (∀ t : ℝ, 0 < t → ∃ L : ℝ, Tendsto f (𝓝[<] t) (𝓝 L))) := by
  unfold IsPiecewiseRightContinuousOnIci; rfl

@[grind =] lemma isPiecewiseRightContinuousOnIci_iff {f : ℝ → ℝ} :
    IsPiecewiseRightContinuousOnIci f ↔
      (∀ T : ℝ, 0 < T → ∃ B : Finset ℝ, (↑B : Set ℝ) ⊆ Ioo 0 T ∧
        ∀ t ∈ Ioo 0 T, t ∉ B → ContinuousAt f t) ∧
      (∀ t : ℝ, 0 ≤ t → ContinuousWithinAt f (Ici t) t) ∧
      (∀ t : ℝ, 0 < t → ∃ L : ℝ, Tendsto f (𝓝[<] t) (𝓝 L)) := Iff.rfl

/-- Every function continuous on `[0, ∞)` is piecewise right-continuous on `[0, ∞)`. -/
theorem isPiecewiseRightContinuousOnIci_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) : IsPiecewiseRightContinuousOnIci f :=
  ⟨fun _ _ ↦ ⟨∅, by simp, fun t ht _ ↦ (hf t ht.1.le).continuousAt (Ici_mem_nhds ht.1)⟩,
    fun t ht ↦ (hf t ht).mono (Ici_subset_Ici.mpr ht),
    fun t ht ↦ ⟨f t, ((hf t ht.le).continuousAt (Ici_mem_nhds ht)).continuousWithinAt.tendsto⟩⟩

/-- Every globally continuous real function is piecewise right-continuous on `[0, ∞)`. -/
theorem isPiecewiseRightContinuousOnIci_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    IsPiecewiseRightContinuousOnIci f :=
  isPiecewiseRightContinuousOnIci_of_continuousOn hf.continuousOn

/-- Piecewise right-continuity on `[0, ∞)` implies piecewise continuity on `[0, ∞)`. -/
theorem IsPiecewiseRightContinuousOnIci.isPiecewiseContinuousOnIci {f : ℝ → ℝ}
    (hf : IsPiecewiseRightContinuousOnIci f) : IsPiecewiseContinuousOnIci f :=
  ⟨hf.1, fun t ht ↦ ⟨f t, (hf.2.1 t ht).tendsto.mono_left (nhdsWithin_mono t Ioi_subset_Ici_self)⟩,
    hf.2.2, hf.2.1 0 le_rfl, fun t ht ↦ Or.inr (hf.2.1 t ht.le)⟩

private lemma iUnion_Ioo_nat_succ : (⋃ n : ℕ, Ioo (0 : ℝ) ((n : ℝ) + 1)) = Ioi (0 : ℝ) := by
  ext x; simp only [mem_iUnion, mem_Ioo, mem_Ioi]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ let ⟨n, hn⟩ := exists_nat_gt x; ⟨n, hx, by linarith⟩⟩

/-- Every function piecewise continuous on `[0, ∞)` is bounded on `[0, T]` for every `T ≥ 0`. -/
theorem IsPiecewiseContinuousOnIci.exists_bound_on_Icc {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOnIci f) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, |f t| ≤ M := by
  have hloc : ∀ x : ℝ, ∃ U : Set ℝ, ∃ C : ℝ,
      x ∈ Icc (0 : ℝ) T → U ∈ 𝓝 x ∧ ∀ y ∈ U, 0 ≤ y → |f y| ≤ C := fun x ↦ by
    by_cases hx : x ∈ Icc (0 : ℝ) T
    · obtain ⟨R, hR⟩ := hf.2.1 x hx.1
      obtain ⟨δ₁, hδ₁, hR_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hR 1 zero_lt_one
      have hleft : ∃ L δ₂ : ℝ, 0 < δ₂ ∧
          ∀ y : ℝ, y < x → x - δ₂ < y → 0 ≤ y → |f y - L| < 1 := by
        rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
        · exact ⟨0, 1, zero_lt_one, fun y hy _ hy0 ↦ by linarith⟩
        · obtain ⟨L, hL⟩ := hf.2.2.1 x hx_pos
          obtain ⟨δ₂, hδ₂, hL_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL 1 zero_lt_one
          refine ⟨L, δ₂, hδ₂, fun y hy₁ hy₂ _ ↦ ?_⟩
          have hd := hL_bd hy₁ (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy₁)]; linarith)
          rwa [Real.dist_eq] at hd
      obtain ⟨L, δ₂, hδ₂, hL_bd⟩ := hleft
      let δ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      refine ⟨Ioo (x - δ) (x + δ), max |f x| (max (|L| + 1) (|R| + 1)),
        fun _ ↦ ⟨Ioo_mem_nhds (by linarith) (by linarith), fun y hy hy0 ↦ ?_⟩⟩
      rcases lt_trichotomy y x with hlt | rfl | hgt
      · have hd := hL_bd y hlt (by linarith [hy.1, min_le_right δ₁ δ₂]) hy0
        exact ((by linarith [abs_sub_abs_le_abs_sub (f y) L] : |f y| ≤ |L| + 1).trans
          (le_max_left _ _)).trans (le_max_right _ _)
      · exact le_max_left _ _
      · have hd := hR_bd hgt (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]; linarith [hy.2, min_le_left δ₁ δ₂])
        rw [Real.dist_eq] at hd
        exact ((by linarith [abs_sub_abs_le_abs_sub (f y) R] : |f y| ≤ |R| + 1).trans
          (le_max_right _ _)).trans (le_max_right _ _)
    · exact ⟨univ, 0, fun hx' ↦ False.elim (hx hx')⟩
  classical
  choose U C hUC using hloc
  obtain ⟨s, hs_sub, hs_cov⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := T)).elim_nhds_subcover U fun x hx ↦ (hUC x hx).1
  obtain ⟨x₀, hx₀_s, -⟩ := mem_iUnion₂.mp (hs_cov ⟨le_rfl, hT⟩)
  refine ⟨max 0 (s.sup' ⟨x₀, hx₀_s⟩ C), le_max_left _ _, fun t ht ↦ ?_⟩
  obtain ⟨x, hx_s, htx⟩ := mem_iUnion₂.mp (hs_cov ht)
  exact ((hUC x (hs_sub x hx_s)).2 t htx ht.1).trans
    ((Finset.le_sup' C hx_s).trans (le_max_right _ _))

/-- A piecewise-continuous function on `[0, ∞)` with period `T > 0` is bounded on `[0, ∞)`. -/
theorem IsPiecewiseContinuousOnIci.bounded_on_Ici_of_isPeriodicOnIci {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOnIci f) {T : ℝ} (hT : 0 < T) (hper : IsPeriodicOnIci f T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → |f t| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := hf.exists_bound_on_Icc hT.le
  refine ⟨M, hM0, fun t ht ↦ ?_⟩
  let k : ℕ := ⌊t / T⌋₊
  let r : ℝ := t - (k : ℝ) * T
  have hr0 : 0 ≤ r := by
    have := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le)); dsimp [r]; linarith
  have hrT : r ≤ T := by
    have := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T)); dsimp [r]; linarith
  rw [show t = r + (k : ℝ) * T by dsimp [r]; ring,
    isPeriodicOnIci_iff.mp (hper.nat_mul hT.le k) r hr0]
  exact hM r ⟨hr0, hrT⟩

/-- Every piecewise-continuous function on `[0, ∞)` is a.e. strongly measurable on `[0, ∞)`. -/
theorem IsPiecewiseContinuousOnIci.aestronglyMeasurable_Ici {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOnIci f) :
    AEStronglyMeasurable f (volume.restrict (Ici 0)) := by
  have h_seg : ∀ n : ℕ, AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) ((n : ℝ) + 1))) := by
    intro n
    obtain ⟨B, _, hB_cont⟩ := hf.1 ((n : ℝ) + 1) (by positivity)
    have hcont : ContinuousOn f (Ioo (0 : ℝ) ((n : ℝ) + 1) \ (B : Set ℝ)) :=
      fun t ht ↦ (hB_cont t ht.1 ht.2).continuousWithinAt
    have hae : (Ioo (0 : ℝ) ((n : ℝ) + 1) \ (B : Set ℝ) : Set ℝ) =ᵐ[volume]
        Ioo (0 : ℝ) ((n : ℝ) + 1) := ae_eq_set.mpr
      ⟨measure_mono_null (fun _ hx ↦ False.elim (hx.2 hx.1.1)) measure_empty,
        measure_mono_null (fun _ hx ↦ by by_contra hxB; exact hx.2 ⟨hx.1, hxB⟩)
          (B.measure_zero volume)⟩
    have hm : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) ((n : ℝ) + 1) \ (B : Set ℝ))) :=
      hcont.aestronglyMeasurable (measurableSet_Ioo.diff B.measurableSet)
    rwa [Measure.restrict_congr_set hae] at hm
  have h_ioi : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
    rw [← iUnion_Ioo_nat_succ]; exact aestronglyMeasurable_iUnion_iff.mpr h_seg
  rwa [Measure.restrict_congr_set Ioi_ae_eq_Ici] at h_ioi

/-- Every function piecewise continuous on `[0, ∞)` is Lebesgue integrable on `[0, T]` (`T ≥ 0`). -/
theorem IsPiecewiseContinuousOnIci.integrableOn_Icc {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOnIci f) {T : ℝ} (hT : 0 ≤ T) : IntegrableOn f (Icc 0 T) volume := by
  obtain ⟨M, _, hM⟩ := hf.exists_bound_on_Icc hT
  refine (integrableOn_const (C := M) measure_Icc_lt_top.ne).mono'
    (hf.aestronglyMeasurable_Ici.mono_set Icc_subset_Ici_self)
    ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun t ht ↦ Real.norm_eq_abs (f t) ▸ hM t ht))

/-- Every function piecewise continuous on `[0, ∞)` is interval-integrable on `0..t` (`t ≥ 0`). -/
theorem IsPiecewiseContinuousOnIci.intervalIntegrable {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOnIci f) (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable f volume 0 t :=
  (show IntegrableOn f (uIcc 0 t) volume by rw [uIcc_of_le ht]; exact hf.integrableOn_Icc ht
    ).intervalIntegrable

/-- The square of a piecewise-continuous function on `[0, ∞)` is interval-integrable on `0..t`. -/
theorem IsPiecewiseContinuousOnIci.sq_intervalIntegrable {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOnIci f) (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun τ ↦ (f τ) ^ 2) volume 0 t := by
  obtain ⟨M, _, hM⟩ := hf.exists_bound_on_Icc ht
  refine (show IntegrableOn (fun τ ↦ (f τ) ^ 2) (uIcc 0 t) volume from ?_).intervalIntegrable
  rw [uIcc_of_le ht]
  refine (integrableOn_const (C := M ^ 2) measure_Icc_lt_top.ne).mono'
    ((hf.aestronglyMeasurable_Ici.mono_set Icc_subset_Ici_self).pow 2)
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM τ hτ) 2))

/-- **Existence and uniqueness of minimal positive half-line period under right-continuity**:
every non-constant positively periodic function `g : ℝ → ℝ` on `[0, ∞)` that is right-continuous
at every `t ≥ 0` admits a unique minimal positive period on `[0, ∞)`. -/
theorem existsUnique_hasMinimalPeriodOnIci_of_rightContinuous {g : ℝ → ℝ}
    (hrc : ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt g (Ici t) t)
    (hper : IsPosPeriodicOnIci g) (hnc : ∃ x ≥ 0, ∃ y ≥ 0, g x ≠ g y) :
    ∃! T : ℝ, HasMinimalPeriodOnIci g T := by
  let S : Set ℝ := {P : ℝ | 0 < P ∧ IsPeriodicOnIci g P}
  have hne : S.Nonempty := by rwa [isPosPeriodicOnIci_iff] at hper
  have hbdd : BddBelow S := ⟨0, fun P hP ↦ hP.1.le⟩
  let T : ℝ := sInf S
  have hT_nonneg : 0 ≤ T := Real.sInf_nonneg fun P hP ↦ hP.1.le
  classical
  choose P hP_mem hP_lt using fun k : ℕ ↦
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right T (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
  have hP_ge : ∀ k : ℕ, T ≤ P k := fun k ↦ csInf_le hbdd (hP_mem k)
  have hP_lim : Tendsto P atTop (𝓝 T) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      hP_ge (fun k ↦ (hP_lt k).le)
  have hT_per : IsPeriodicOnIci g T := isPeriodicOnIci_iff.mpr fun t ht ↦ by
    have htP_Ici : Tendsto (fun k ↦ t + P k) atTop (𝓝[Ici (t + T)] (t + T)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_const_nhds.add hP_lim)
        (Eventually.of_forall fun k ↦ add_le_add_right (hP_ge k) t)
    exact tendsto_nhds_unique ((hrc (t + T) (add_nonneg ht hT_nonneg)).tendsto.comp htP_Ici)
      (tendsto_const_nhds.congr fun k ↦ (isPeriodicOnIci_iff.mp (hP_mem k).2 t ht).symm)
  have hT_pos : 0 < T := lt_of_le_of_ne hT_nonneg fun h0 ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := hnc
    have hconst : ∀ z : ℝ, 0 ≤ z → g z = g 0 := fun z hz ↦ by
      let r : ℕ → ℝ := fun k ↦ z - (⌊z / P k⌋₊ : ℝ) * P k
      have hr_nn : ∀ k : ℕ, 0 ≤ r k := fun k ↦ by
        have := (le_div_iff₀ (hP_mem k).1).mp (Nat.floor_le (div_nonneg hz (hP_mem k).1.le))
        dsimp [r]; linarith
      have hr_le : ∀ k : ℕ, r k ≤ P k := fun k ↦ by
        have := (div_lt_iff₀ (hP_mem k).1).mp (Nat.lt_floor_add_one (z / P k)); dsimp [r]; linarith
      have hr_Ici : Tendsto r atTop (𝓝[Ici 0] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r
          (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h0 ▸ hP_lim) hr_nn hr_le)
          (Eventually.of_forall hr_nn)
      have hgz : ∀ k : ℕ, g z = g (r k) := fun k ↦
        (congrArg g (by dsimp [r]; ring : z = r k + (⌊z / P k⌋₊ : ℝ) * P k)).trans
          (isPeriodicOnIci_iff.mp ((hP_mem k).2.nat_mul (hP_mem k).1.le ⌊z / P k⌋₊) (r k) (hr_nn k))
      exact tendsto_nhds_unique (tendsto_const_nhds.congr hgz) ((hrc 0 le_rfl).tendsto.comp hr_Ici)
    exact hxy ((hconst x hx).trans (hconst y hy).symm)
  have hmin := hasMinimalPeriodOnIci_iff.mpr
    ⟨hT_pos, hT_per, fun Q hQ₀ hQT hQ_per ↦ not_le_of_gt hQT (csInf_le hbdd ⟨hQ₀, hQ_per⟩)⟩
  exact ⟨T, hmin, fun _ hT' ↦ hT'.unique hmin⟩

/-- Right-hand limit regularization `t ↦ lim_{s → t⁺} f(s)` of a real function `f : ℝ → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def rightLimitOnIci (f : ℝ → ℝ) (t : ℝ) : ℝ := limUnder (𝓝[>] t) f

lemma rightLimitOnIci_def (f : ℝ → ℝ) (t : ℝ) : rightLimitOnIci f t = limUnder (𝓝[>] t) f := by
  unfold rightLimitOnIci; rfl

/-- For piecewise-continuous `f` on `[0, ∞)`, `f(s) → rightLimitOnIci f t` as `s → t⁺` (`t ≥ 0`). -/
theorem IsPiecewiseContinuousOnIci.tendsto_rightLimitOnIci {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOnIci f) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto f (𝓝[>] t) (𝓝 (rightLimitOnIci f t)) := by
  obtain ⟨R, hR⟩ := hf.2.1 t ht
  have : (𝓝[>] t).NeBot := nhdsGT_neBot t
  rwa [rightLimitOnIci_def, hR.limUnder_eq]

/-- `rightLimitOnIci f` is right-continuous at every `t ≥ 0` when `f` is piecewise continuous. -/
theorem IsPiecewiseContinuousOnIci.rightContinuous_rightLimitOnIci {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOnIci f) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousWithinAt (rightLimitOnIci f) (Ici t) t := by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ, hδ, h_close⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hf.tendsto_rightLimitOnIci t ht) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  rcases eq_or_lt_of_le hs with rfl | hts
  · simp [hε]
  · have hs_lt : s < t + δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)] at hdist; linarith
    have h_ev : ∀ᶠ u in 𝓝[>] s, |f u - rightLimitOnIci f t| ≤ ε / 2 := by
      filter_upwards [Ioo_mem_nhdsGT hs_lt] with u hu
      have hut : t < u := hts.trans hu.1
      have hud : dist u t < δ := by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hut)]; linarith [hu.2]
      exact (Real.dist_eq (f u) (rightLimitOnIci f t) ▸ h_close hut hud).le
    have : (𝓝[>] s).NeBot := nhdsGT_neBot s
    have hle := le_of_tendsto
      (((hf.tendsto_rightLimitOnIci s (ht.trans hts.le)).sub_const _).abs) h_ev
    rw [Real.dist_eq]; linarith

/-- `rightLimitOnIci f` agrees with `f` almost everywhere on `[0, ∞)`. -/
theorem IsPiecewiseContinuousOnIci.rightLimitOnIci_ae_eq {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOnIci f) : rightLimitOnIci f =ᵐ[volume.restrict (Ici 0)] f := by
  have h_seg : ∀ n : ℕ, rightLimitOnIci f =ᵐ[volume.restrict (Ioo (0 : ℝ) ((n : ℝ) + 1))] f := by
    intro n; obtain ⟨B, _, hB_cont⟩ := hf.1 ((n : ℝ) + 1) (by positivity)
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [compl_mem_ae_iff.mpr (by simpa using B.measure_zero volume)] with t htB ht_mem
    have : (𝓝[>] t).NeBot := nhdsGT_neBot t
    exact tendsto_nhds_unique (hf.tendsto_rightLimitOnIci t ht_mem.1.le)
      (hB_cont t ht_mem htB).continuousWithinAt.tendsto
  have h_ioi : rightLimitOnIci f =ᵐ[volume.restrict (Ioi 0)] f := by
    rw [Filter.EventuallyEq, ← iUnion_Ioo_nat_succ, ae_restrict_iUnion_iff]; exact h_seg
  rwa [Filter.EventuallyEq, Measure.restrict_congr_set Ioi_ae_eq_Ici] at h_ioi

/-- Periodicity of `f` on `[0, ∞)` with period `T ≥ 0` transfers to `rightLimitOnIci f`. -/
theorem IsPiecewiseContinuousOnIci.isPeriodicOnIci_rightLimitOnIci {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOnIci f) {T : ℝ} (hT : 0 ≤ T) (hper : IsPeriodicOnIci f T) :
    IsPeriodicOnIci (rightLimitOnIci f) T := isPeriodicOnIci_iff.mpr fun t ht ↦ by
  have hshift : Tendsto (fun u ↦ u + T) (𝓝[>] t) (𝓝[>] (t + T)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.add_const T))
      (by filter_upwards [self_mem_nhdsWithin] with u (hu : t < u) using
        show u + T ∈ Ioi (t + T) from add_lt_add_left hu T)
  have : (𝓝[>] t).NeBot := nhdsGT_neBot t
  exact tendsto_nhds_unique ((hf.tendsto_rightLimitOnIci (t + T) (add_nonneg ht hT)).comp hshift)
    ((hf.tendsto_rightLimitOnIci t ht).congr'
      (by filter_upwards [self_mem_nhdsWithin] with u (hu : t < u) using
        (isPeriodicOnIci_iff.mp hper u (ht.trans hu.le)).symm))

/-- **Minimal-period regularization for piecewise-continuous forcing**: if `f` is piecewise
continuous on `[0, ∞)` with minimal positive period `T₂`, then `rightLimitOnIci f` admits an a.e.
minimal positive period `S₀` on `[0, ∞)` dividing `T₂`. -/
theorem IsPiecewiseContinuousOnIci.exists_hasAeMinimalPeriodOnIci_rightLimitOnIci {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOnIci f) {T₂ : ℝ} (hT₂ : HasMinimalPeriodOnIci f T₂) :
    ∃ S₀ : ℝ, HasAeMinimalPeriodOnIci (rightLimitOnIci f) S₀ ∧
      ∃ k : ℕ, 0 < k ∧ T₂ = (k : ℝ) * S₀ := by
  have hper_g := hf.isPeriodicOnIci_rightLimitOnIci hT₂.pos.le hT₂.isPeriodicOnIci
  have hnc_g : ∃ x ≥ 0, ∃ y ≥ 0, rightLimitOnIci f x ≠ rightLimitOnIci f y := by
    by_contra hconst; push Not at hconst; let c := rightLimitOnIci f 0
    have hgc : ∀ s ≥ 0, rightLimitOnIci f s = c := fun s hs ↦ hconst s hs 0 le_rfl
    have hfc : ∀ t ≥ 0, f t = c := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
        exact tendsto_nhds_unique
          (hf.2.2.2.1.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
          (hgc 0 le_rfl ▸ hf.tendsto_rightLimitOnIci 0 le_rfl)
      · obtain ⟨B, _, hB_cont⟩ := hf.1 (t + 1) (by linarith)
        have h_avoid : ((B.erase t : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 t :=
          (B.erase t).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
        have h_ioo : Ioo (0 : ℝ) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds ht_pos (by linarith : t < t + 1)
        have h_eq_c : f =ᶠ[𝓝[≠] t] fun _ ↦ c := by
          filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem h_ioo h_avoid),
            self_mem_nhdsWithin] with u hu hut
          have huB : u ∉ B := fun hB ↦ hu.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hut, hB⟩))
          have : (𝓝[>] u).NeBot := nhdsGT_neBot u
          exact tendsto_nhds_unique (hB_cont u hu.1 huB).continuousWithinAt.tendsto
            (hgc u hu.1.1.le ▸ hf.tendsto_rightLimitOnIci u hu.1.1.le)
        rcases hf.2.2.2.2 t ht_pos with h_left | h_right
        · have : (𝓝[<] t).NeBot := nhdsLT_neBot t
          exact tendsto_nhds_unique
            (h_left.tendsto.mono_left (nhdsWithin_mono t Iio_subset_Iic_self))
            (tendsto_const_nhds.congr' (h_eq_c.filter_mono (nhdsLT_le_nhdsNE t)).symm)
        · have : (𝓝[>] t).NeBot := nhdsGT_neBot t
          exact tendsto_nhds_unique
            (h_right.tendsto.mono_left (nhdsWithin_mono t Ioi_subset_Ici_self))
            (tendsto_const_nhds.congr' (h_eq_c.filter_mono (nhdsGT_le_nhdsNE t)).symm)
    obtain ⟨x, hx, y, hy, hxy⟩ := hT₂.exists_ne_on_Ici
    exact hxy ((hfc x hx).trans (hfc y hy).symm)
  obtain ⟨S₀, hS₀, -⟩ := existsUnique_hasMinimalPeriodOnIci_of_rightContinuous
    hf.rightContinuous_rightLimitOnIci (hper_g.isPosPeriodicOnIci hT₂.pos) hnc_g
  exact ⟨S₀, hS₀.hasAeMinimalPeriodOnIci_of_rightContinuous hf.rightContinuous_rightLimitOnIci,
    hS₀.exists_pos_nat_mul_eq hT₂.pos hper_g⟩

/-! ### Section 2: Sturm–Liouville periodic modes and Duhamel / variation-of-parameters formulas -/

private lemma hasDerivAt_linear_sin (c ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Real.sin (ω * s)) (c * ω * Real.cos (ω * t)) t := by
  convert ((hasDerivAt_const_mul ω (x := t)).sin).const_mul c using 1; ring

private lemma hasDerivAt_linear_cos (c ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Real.cos (ω * s)) (-c * ω * Real.sin (ω * t)) t := by
  convert ((hasDerivAt_const_mul ω (x := t)).cos).const_mul c using 1; ring

private lemma cos_mul_int (ω₀ : ℝ) {f : ℝ → ℝ} {t : ℝ} (hf : IntervalIntegrable f volume 0 t) :
    IntervalIntegrable (fun τ ↦ Real.cos (ω₀ * τ) * f τ) volume 0 t :=
  hf.continuousOn_mul (by fun_prop : Continuous fun τ ↦ Real.cos (ω₀ * τ)).continuousOn

private lemma sin_mul_int (ω₀ : ℝ) {f : ℝ → ℝ} {t : ℝ} (hf : IntervalIntegrable f volume 0 t) :
    IntervalIntegrable (fun τ ↦ Real.sin (ω₀ * τ) * f τ) volume 0 t :=
  hf.continuousOn_mul (by fun_prop : Continuous fun τ ↦ Real.sin (ω₀ * τ)).continuousOn

/-- **Periodic Sturm–Liouville harmonic eigenmode ODE**: `s(t) = a sin(2π/T · n t) +
b cos(2π/T · n t)` satisfies `-s''(t) = (2π n / T)^2 s(t)` at every `t : ℝ`. -/
theorem sturmLiouville_harmonic_ode (T : ℝ) (n : ℕ) (a b t : ℝ) :
    -deriv (deriv (fun τ : ℝ ↦ a * Real.sin (2 * Real.pi / T * (n : ℝ) * τ) +
        b * Real.cos (2 * Real.pi / T * (n : ℝ) * τ))) t =
      (2 * Real.pi * (n : ℝ) / T) ^ 2 * (a * Real.sin (2 * Real.pi / T * (n : ℝ) * t) +
        b * Real.cos (2 * Real.pi / T * (n : ℝ) * t)) := by
  let ω : ℝ := 2 * Real.pi / T * (n : ℝ)
  have hd1 : deriv (fun τ : ℝ ↦ a * Real.sin (ω * τ) + b * Real.cos (ω * τ)) =
      fun τ : ℝ ↦ a * ω * Real.cos (ω * τ) + -b * ω * Real.sin (ω * τ) :=
    funext fun τ ↦ ((hasDerivAt_linear_sin a ω τ).fun_add (hasDerivAt_linear_cos b ω τ)).deriv
  have hd2 := (hasDerivAt_linear_cos (a * ω) ω t).fun_add (hasDerivAt_linear_sin (-b * ω) ω t)
  change -deriv (deriv (fun τ : ℝ ↦ a * Real.sin (ω * τ) + b * Real.cos (ω * τ))) t = _
  rw [hd1, hd2.deriv]; dsimp [ω]; ring

/-- **Periodic Sturm–Liouville boundary value problem on `[0, T]`** (`T > 0`): each harmonic mode
`s(t) = a sin(2π/T · n t) + b cos(2π/T · n t)` solves `-s'' = (2π n / T)^2 s` with `s(0) = s(T)`
and `s'(0) = s'(T)`. -/
theorem sturmLiouville_harmonic_bvp {T : ℝ} (hT : 0 < T) (n : ℕ) (a b : ℝ) :
    let s : ℝ → ℝ := fun t ↦ a * Real.sin (2 * Real.pi / T * (n : ℝ) * t) +
      b * Real.cos (2 * Real.pi / T * (n : ℝ) * t)
    (∀ t : ℝ, -deriv (deriv s) t = (2 * Real.pi * (n : ℝ) / T) ^ 2 * s t) ∧
      s 0 = s T ∧ deriv s 0 = deriv s T := by
  dsimp only; let ω : ℝ := 2 * Real.pi / T * (n : ℝ)
  have hωT : ω * T = 0 + (n : ℕ) * (2 * Real.pi) := by dsimp [ω]; field_simp [hT.ne']; ring
  have hd : ∀ t : ℝ, deriv (fun τ : ℝ ↦ a * Real.sin (ω * τ) + b * Real.cos (ω * τ)) t =
      a * ω * Real.cos (ω * t) - b * ω * Real.sin (ω * t) := fun t ↦ by
    rw [((hasDerivAt_linear_sin a ω t).fun_add (hasDerivAt_linear_cos b ω t)).deriv]; ring
  refine ⟨fun t ↦ sturmLiouville_harmonic_ode T n a b t, ?_, ?_⟩
  · change a * Real.sin (ω * 0) + b * Real.cos (ω * 0) = a * Real.sin (ω * T) + b * Real.cos (ω * T)
    rw [mul_zero, hωT, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]
  · change deriv (fun τ ↦ a * Real.sin (ω * τ) + b * Real.cos (ω * τ)) 0 =
      deriv (fun τ : ℝ ↦ a * Real.sin (ω * τ) + b * Real.cos (ω * τ)) T
    rw [hd 0, hd T, mul_zero, hωT, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

/-- Variation-of-parameters particular solution with zero initial data for `x'' + ω₀^2 x = f(t)`. -/
@[nolint defsWithUnderscore]
noncomputable def duhamelParticular (ω₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.sin (ω₀ * t) / ω₀) * (∫ τ in (0 : ℝ)..t, Real.cos (ω₀ * τ) * f τ) -
    (Real.cos (ω₀ * t) / ω₀) * (∫ τ in (0 : ℝ)..t, Real.sin (ω₀ * τ) * f τ)

lemma duhamelParticular_def (ω₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : duhamelParticular ω₀ f t =
    (Real.sin (ω₀ * t) / ω₀) * (∫ τ in (0 : ℝ)..t, Real.cos (ω₀ * τ) * f τ) -
      (Real.cos (ω₀ * t) / ω₀) * (∫ τ in (0 : ℝ)..t, Real.sin (ω₀ * τ) * f τ) := by
  unfold duhamelParticular; rfl

@[simp] lemma duhamelParticular_zero (ω₀ : ℝ) (f : ℝ → ℝ) : duhamelParticular ω₀ f 0 = 0 := by
  simp [duhamelParticular_def]

/-- **Duhamel sine-convolution identity**: if `f` is interval-integrable on `0..t`, then
`duhamelParticular ω₀ f t = (1 / ω₀) * ∫ τ in 0..t, f τ * sin (ω₀ * (t - τ))`. -/
theorem duhamelParticular_eq_convolution (ω₀ : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hf : IntervalIntegrable f volume 0 t) :
    duhamelParticular ω₀ f t = (1 / ω₀) * ∫ τ in (0 : ℝ)..t, f τ * Real.sin (ω₀ * (t - τ)) := by
  rw [duhamelParticular_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((cos_mul_int ω₀ hf).const_mul _)
      ((sin_mul_int ω₀ hf).const_mul _), ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [mul_sub, Real.sin_sub]; ring

/-- Almost-everywhere congruence on `[0, ∞)` preserves `duhamelParticular ω₀ f t` for `t ≥ 0`. -/
theorem duhamelParticular_congr_ae (ω₀ : ℝ) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Ici 0)] g) {t : ℝ} (ht : 0 ≤ t) :
    duhamelParticular ω₀ f t = duhamelParticular ω₀ g t := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ici] at hfg
  have hcongr (h : ℝ → ℝ) : (∫ τ in (0 : ℝ)..t, h τ * f τ) = ∫ τ in (0 : ℝ)..t, h τ * g τ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hfg] with τ hτ hmem
    rw [uIoc_of_le ht] at hmem; rw [hτ hmem.1.le]
  rw [duhamelParticular_def, duhamelParticular_def, hcongr (fun τ ↦ Real.cos (ω₀ * τ)),
    hcongr (fun τ ↦ Real.sin (ω₀ * τ))]

/-- Full Duhamel solution to `x'' + ω₀^2 x = f(t)` with initial data `x(0) = x₀`, `x'(0) = x₁`. -/
@[nolint defsWithUnderscore]
noncomputable def duhamelOscillator (ω₀ x₀ x₁ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  homogeneousOscillator ω₀ x₀ x₁ t + duhamelParticular ω₀ f t

lemma duhamelOscillator_def (ω₀ x₀ x₁ : ℝ) (f : ℝ → ℝ) (t : ℝ) : duhamelOscillator ω₀ x₀ x₁ f t =
    homogeneousOscillator ω₀ x₀ x₁ t + duhamelParticular ω₀ f t := by unfold duhamelOscillator; rfl

@[simp] lemma duhamelOscillator_zero (ω₀ x₀ x₁ : ℝ) (f : ℝ → ℝ) :
    duhamelOscillator ω₀ x₀ x₁ f 0 = x₀ := by simp [duhamelOscillator_def]

@[simp] lemma duhamelOscillator_zero_ic (ω₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    duhamelOscillator ω₀ 0 0 f t = duhamelParticular ω₀ f t := by
  rw [duhamelOscillator_def, homogeneousOscillator_def]; simp

/-- Almost-everywhere congruence on `[0, ∞)` preserves `duhamelOscillator` for `t ≥ 0`. -/
theorem duhamelOscillator_congr_ae (ω₀ x₀ x₁ : ℝ) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Ici 0)] g) {t : ℝ} (ht : 0 ≤ t) :
    duhamelOscillator ω₀ x₀ x₁ f t = duhamelOscillator ω₀ x₀ x₁ g t := by
  rw [duhamelOscillator_def, duhamelOscillator_def, duhamelParticular_congr_ae ω₀ hfg ht]

/-- Velocity expression associated to `duhamelParticular ω₀ f`. -/
@[nolint defsWithUnderscore]
noncomputable def duhamelParticularVelocity (ω₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.cos (ω₀ * t) * (∫ τ in (0 : ℝ)..t, Real.cos (ω₀ * τ) * f τ) +
    Real.sin (ω₀ * t) * (∫ τ in (0 : ℝ)..t, Real.sin (ω₀ * τ) * f τ)

lemma duhamelParticularVelocity_def (ω₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    duhamelParticularVelocity ω₀ f t =
      Real.cos (ω₀ * t) * (∫ τ in (0 : ℝ)..t, Real.cos (ω₀ * τ) * f τ) +
        Real.sin (ω₀ * t) * (∫ τ in (0 : ℝ)..t, Real.sin (ω₀ * τ) * f τ) := by
  unfold duhamelParticularVelocity; rfl

@[simp] lemma duhamelParticularVelocity_zero (ω₀ : ℝ) (f : ℝ → ℝ) :
    duhamelParticularVelocity ω₀ f 0 = 0 := by simp [duhamelParticularVelocity_def]

/-- **Duhamel velocity cosine-convolution identity**: if `f` is interval-integrable on `0..t`, then
`duhamelParticularVelocity ω₀ f t = ∫ τ in 0..t, f τ * cos (ω₀ * (t - τ))`. -/
theorem duhamelParticularVelocity_eq_convolution (ω₀ : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hf : IntervalIntegrable f volume 0 t) :
    duhamelParticularVelocity ω₀ f t = ∫ τ in (0 : ℝ)..t, f τ * Real.cos (ω₀ * (t - τ)) := by
  rw [duhamelParticularVelocity_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((cos_mul_int ω₀ hf).const_mul _)
      ((sin_mul_int ω₀ hf).const_mul _)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [mul_sub, Real.cos_sub]; ring

/-- Velocity expression associated to `duhamelOscillator ω₀ x₀ x₁ f`. -/
@[nolint defsWithUnderscore]
noncomputable def duhamelVelocity (ω₀ x₀ x₁ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -x₀ * ω₀ * Real.sin (ω₀ * t) + x₁ * Real.cos (ω₀ * t) + duhamelParticularVelocity ω₀ f t

lemma duhamelVelocity_def (ω₀ x₀ x₁ : ℝ) (f : ℝ → ℝ) (t : ℝ) : duhamelVelocity ω₀ x₀ x₁ f t =
    -x₀ * ω₀ * Real.sin (ω₀ * t) + x₁ * Real.cos (ω₀ * t) + duhamelParticularVelocity ω₀ f t := by
  unfold duhamelVelocity; rfl

@[simp] lemma duhamelVelocity_zero (ω₀ x₀ x₁ : ℝ) (f : ℝ → ℝ) :
    duhamelVelocity ω₀ x₀ x₁ f 0 = x₁ := by simp [duhamelVelocity_def]

/-! ### Section 3: Global $C^1([0, ∞))$, right-$C^2$, and mild ODE uniqueness -/

private lemma intervalIntegrable_sub_nonneg {h : ℝ → ℝ}
    (hh : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable h volume 0 t) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable h volume a b :=
  (hh a ha).symm.trans (hh b hb)

private lemma ac_of_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (a b : ℝ) :
    AbsolutelyContinuousOnInterval g a b :=
  hg.contDiffOn.absolutelyContinuousOnInterval

private lemma contOn_int_Ici {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable g volume 0 s :=
  (hg.mono (by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self)).intervalIntegrable

private lemma continuousOn_primitive_Ici {h : ℝ → ℝ}
    (hh : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable h volume 0 t) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, h τ) (Ici 0) := fun t ht ↦ by
  have ht0 : 0 ≤ t := ht
  have ht1 : 0 ≤ t + 1 := by linarith
  have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht1).mp (hh (t + 1) ht1)
  have hcont := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (by rwa [uIcc_of_le ht1] : IntegrableOn h (uIcc 0 (t + 1)) volume)
  rw [uIcc_of_le ht1] at hcont
  refine (hcont t ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iic_mem_nhds (by linarith : t < t + 1))] with u hu₁ hu₂ using ⟨hu₁, hu₂⟩

private lemma continuousOn_duhamelParticularVelocity_Ici (ω₀ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) :
    ContinuousOn (duhamelParticularVelocity ω₀ f) (Ici 0) :=
  (((by fun_prop : Continuous fun t ↦ Real.cos (ω₀ * t)).continuousOn.mul
    (continuousOn_primitive_Ici fun s hs ↦ cos_mul_int ω₀ (hf s hs))).add
    ((by fun_prop : Continuous fun t ↦ Real.sin (ω₀ * t)).continuousOn.mul
      (continuousOn_primitive_Ici fun s hs ↦ sin_mul_int ω₀ (hf s hs)))).congr
    fun t _ ↦ duhamelParticularVelocity_def ω₀ f t

private lemma hasDerivWithinAt_primitive_Ici {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable g volume 0 t) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hcont : ContinuousWithinAt g (Ici t₀) t₀) :
    HasDerivWithinAt (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (g t₀) (Ici t₀) t₀ :=
  intervalIntegral.integral_hasDerivWithinAt_right (hg t₀ ht₀)
    ⟨Ioc 0 (t₀ + 1), Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith : t₀ < t₀ + 1))
      fun _ hu ↦ ⟨ht₀.trans_lt hu.1, hu.2.le⟩,
      (hg (t₀ + 1) (by linarith)).1.aestronglyMeasurable⟩
    (hcont.mono Ioi_subset_Ici_self)

private lemma hasDerivAt_primitive_of_pos {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable g volume 0 t) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hcont : ContinuousAt g t₀) :
    HasDerivAt (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (g t₀) t₀ :=
  intervalIntegral.integral_hasDerivAt_right (hg t₀ ht₀.le)
    ⟨Ioc 0 (t₀ + 1), Filter.mem_of_superset (Ioo_mem_nhds ht₀ (by linarith : t₀ < t₀ + 1))
      Ioo_subset_Ioc_self, (hg (t₀ + 1) (by linarith)).1.aestronglyMeasurable⟩ hcont

private lemma duhamelParticular_eq_integral_velocity {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) {u : ℝ} (hu : 0 ≤ u) :
    duhamelParticular ω₀ f u = ∫ τ in (0 : ℝ)..u, duhamelParticularVelocity ω₀ f τ := by
  have hp_ac : AbsolutelyContinuousOnInterval (duhamelParticular ω₀ f) 0 u :=
    (((ac_of_contDiff (by fun_prop) 0 u).mul
      ((cos_mul_int ω₀ (hf u hu)).absolutelyContinuousOnInterval_intervalIntegral
        left_mem_uIcc)).sub
      ((ac_of_contDiff (by fun_prop) 0 u).mul
        ((sin_mul_int ω₀ (hf u hu)).absolutelyContinuousOnInterval_intervalIntegral
          left_mem_uIcc))).congr fun τ _ ↦ duhamelParticular_def ω₀ f τ
  have hae : ∀ᵐ τ, τ ∈ uIoc 0 u →
      HasDerivAt (duhamelParticular ω₀ f) (duhamelParticularVelocity ω₀ f τ) τ := by
    filter_upwards [(cos_mul_int ω₀ (hf u hu)).ae_hasDerivAt_integral,
      (sin_mul_int ω₀ (hf u hu)).ae_hasDerivAt_integral] with τ hdC hdS hmem
    have hcc := uIoc_subset_uIcc hmem
    have hds : HasDerivAt (fun s ↦ Real.sin (ω₀ * s) / ω₀) (Real.cos (ω₀ * τ)) τ := by
      convert hasDerivAt_linear_sin (1 / ω₀) ω₀ τ using 1
      · ext s; ring
      · rw [one_div, inv_mul_cancel₀ hω₀, one_mul]
    have hdc : HasDerivAt (fun s ↦ Real.cos (ω₀ * s) / ω₀) (-Real.sin (ω₀ * τ)) τ := by
      convert hasDerivAt_linear_cos (1 / ω₀) ω₀ τ using 1
      · ext s; ring
      · rw [one_div, neg_mul, inv_mul_cancel₀ hω₀, neg_one_mul]
    refine ((hds.fun_mul (hdC hcc 0 left_mem_uIcc)).fun_sub
      (hdc.fun_mul (hdS hcc 0 left_mem_uIcc))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ duhamelParticular_def ω₀ f s) |>.congr_deriv ?_
    rw [duhamelParticularVelocity_def]; field_simp [hω₀]; ring
  have hsub := hp_ac.integral_eq_sub_of_ae_hasDerivAt hae
  rwa [duhamelParticular_zero, sub_zero, eq_comm] at hsub

/-- For locally integrable `f` on `[0, ∞)` and `ω₀ ≠ 0`, `duhamelParticular ω₀ f` has within-
derivative `duhamelParticularVelocity ω₀ f t` on `[0, ∞)` at every `t ≥ 0`. -/
theorem hasDerivWithinAt_duhamelParticular_Ici {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (duhamelParticular ω₀ f) (duhamelParticularVelocity ω₀ f t) (Ici 0) t := by
  have hv_cont := continuousOn_duhamelParticularVelocity_Ici ω₀ hf
  have hv_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable (duhamelParticularVelocity ω₀ f) volume 0 s :=
    fun _ hs ↦ contOn_int_Ici hv_cont hs
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact (hasDerivWithinAt_primitive_Ici hv_int le_rfl (hv_cont 0 le_rfl)).congr
      (fun _ hu ↦ duhamelParticular_eq_integral_velocity hω₀ hf hu)
      (duhamelParticular_eq_integral_velocity hω₀ hf le_rfl)
  · exact ((hasDerivAt_primitive_of_pos hv_int ht_pos
      ((hv_cont t ht).continuousAt (Ici_mem_nhds ht_pos))).hasDerivWithinAt (s := Ici 0)).congr
      (fun _ hu ↦ duhamelParticular_eq_integral_velocity hω₀ hf hu)
      (duhamelParticular_eq_integral_velocity hω₀ hf ht)

private lemma hasDerivAt_homogeneous_eq {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x₀ x₁ t : ℝ) :
    HasDerivAt (homogeneousOscillator ω₀ x₀ x₁)
      (-x₀ * ω₀ * Real.sin (ω₀ * t) + x₁ * Real.cos (ω₀ * t)) t := by
  have hd := ((contDiff_homogeneousOscillator 1 ω₀ x₀ x₁).differentiable one_ne_zero t).hasDerivAt
  rwa [deriv_homogeneousOscillator hω₀] at hd

private lemma hasDerivAt_homogeneousVelocity (ω₀ x₀ x₁ t : ℝ) :
    HasDerivAt (fun s ↦ -x₀ * ω₀ * Real.sin (ω₀ * s) + x₁ * Real.cos (ω₀ * s))
      (-ω₀ ^ 2 * homogeneousOscillator ω₀ x₀ x₁ t) t := by
  refine ((hasDerivAt_linear_sin (-x₀ * ω₀) ω₀ t).fun_add
    (hasDerivAt_linear_cos x₁ ω₀ t)).congr_deriv ?_
  rcases eq_or_ne ω₀ 0 with rfl | hω₀
  · simp
  · rw [homogeneousOscillator_def]; field_simp; ring

/-- For locally integrable `f` on `[0, ∞)` and `ω₀ ≠ 0`, `duhamelOscillator ω₀ x₀ x₁ f` has
within-derivative `duhamelVelocity ω₀ x₀ x₁ f t` on `[0, ∞)` at every `t ≥ 0`. -/
theorem hasDerivWithinAt_duhamelOscillator_Ici {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x₀ x₁ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (duhamelOscillator ω₀ x₀ x₁ f) (duhamelVelocity ω₀ x₀ x₁ f t) (Ici 0) t := by
  rw [duhamelVelocity_def]
  exact ((hasDerivAt_homogeneous_eq hω₀ x₀ x₁ t).hasDerivWithinAt.fun_add
    (hasDerivWithinAt_duhamelParticular_Ici hω₀ hf ht)).congr
    (fun u _ ↦ duhamelOscillator_def ω₀ x₀ x₁ f u) (duhamelOscillator_def ω₀ x₀ x₁ f t)

/-- Evaluation formula for `derivWithin (duhamelParticular ω₀ f) (Ici 0)` at `t ≥ 0`. -/
theorem derivWithin_duhamelParticular_Ici {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (duhamelParticular ω₀ f) (Ici 0) t = duhamelParticularVelocity ω₀ f t :=
  (hasDerivWithinAt_duhamelParticular_Ici hω₀ hf ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Evaluation formula for `derivWithin (duhamelOscillator ω₀ x₀ x₁ f) (Ici 0)` at `t ≥ 0`. -/
theorem derivWithin_duhamelOscillator_Ici {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x₀ x₁ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (duhamelOscillator ω₀ x₀ x₁ f) (Ici 0) t = duhamelVelocity ω₀ x₀ x₁ f t :=
  (hasDerivWithinAt_duhamelOscillator_Ici hω₀ x₀ x₁ hf ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- At every `t > 0`, `duhamelParticular ω₀ f` has derivative `duhamelParticularVelocity ω₀ f t`. -/
theorem hasDerivAt_duhamelParticular_of_pos {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (duhamelParticular ω₀ f) (duhamelParticularVelocity ω₀ f t) t :=
  (hasDerivWithinAt_duhamelParticular_Ici hω₀ hf ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- At every `t > 0`, `duhamelOscillator ω₀ x₀ x₁ f` has derivative
`duhamelVelocity ω₀ x₀ x₁ f t`. -/
theorem hasDerivAt_duhamelOscillator_of_pos {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x₀ x₁ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (duhamelOscillator ω₀ x₀ x₁ f) (duhamelVelocity ω₀ x₀ x₁ f t) t :=
  (hasDerivWithinAt_duhamelOscillator_Ici hω₀ x₀ x₁ hf ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- **Global $C^1([0, ∞))$ regularity of `duhamelParticular`** (`ω₀ ≠ 0`). -/
theorem contDiffOn_one_duhamelParticular_Ici {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) :
    ContDiffOn ℝ 1 (duhamelParticular ω₀ f) (Ici 0) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mpr
    ⟨fun _ ht ↦ (hasDerivWithinAt_duhamelParticular_Ici hω₀ hf ht).differentiableWithinAt,
      (continuousOn_duhamelParticularVelocity_Ici ω₀ hf).congr fun _ ht ↦
        derivWithin_duhamelParticular_Ici hω₀ hf ht⟩

/-- **Global $C^1([0, ∞))$ regularity of `duhamelOscillator`** (`ω₀ ≠ 0`). -/
theorem contDiffOn_one_duhamelOscillator_Ici {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x₀ x₁ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) :
    ContDiffOn ℝ 1 (duhamelOscillator ω₀ x₀ x₁ f) (Ici 0) :=
  ((contDiff_homogeneousOscillator 1 ω₀ x₀ x₁).contDiffOn.add
    (contDiffOn_one_duhamelParticular_Ici hω₀ hf)).congr
    fun t _ ↦ duhamelOscillator_def ω₀ x₀ x₁ f t

private lemma duhamel_accel_algebra (ω₀ : ℝ) (f : ℝ → ℝ) (t₀ : ℝ) :
    (-ω₀ * Real.sin (ω₀ * t₀)) * (∫ τ in (0 : ℝ)..t₀, Real.cos (ω₀ * τ) * f τ) +
      Real.cos (ω₀ * t₀) * (Real.cos (ω₀ * t₀) * f t₀) +
      ((ω₀ * Real.cos (ω₀ * t₀)) * (∫ τ in (0 : ℝ)..t₀, Real.sin (ω₀ * τ) * f τ) +
        Real.sin (ω₀ * t₀) * (Real.sin (ω₀ * t₀) * f t₀)) =
      f t₀ - ω₀ ^ 2 * duhamelParticular ω₀ f t₀ := by
  rcases eq_or_ne ω₀ 0 with rfl | hω₀
  · simp
  · rw [duhamelParticular_def]
    have htrig := Real.sin_sq_add_cos_sq (ω₀ * t₀); field_simp; linear_combination f t₀ * htrig

/-- **Right-$C^2$ regularity (`C^2_r`) of `duhamelParticular`** at right-continuity `t₀ ≥ 0`. -/
theorem hasDerivWithinAt_derivWithin_duhamelParticular_Ici {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hcont : ContinuousWithinAt f (Ici t₀) t₀) :
    HasDerivWithinAt (derivWithin (duhamelParticular ω₀ f) (Ici 0))
      (f t₀ - ω₀ ^ 2 * duhamelParticular ω₀ f t₀) (Ici t₀) t₀ := by
  have hdC := hasDerivWithinAt_primitive_Ici (fun s hs ↦ cos_mul_int ω₀ (hf s hs)) ht₀
    (((by fun_prop : Continuous fun τ ↦ Real.cos (ω₀ * τ)).continuousAt.continuousWithinAt).mul
      hcont)
  have hdS := hasDerivWithinAt_primitive_Ici (fun s hs ↦ sin_mul_int ω₀ (hf s hs)) ht₀
    (((by fun_prop : Continuous fun τ ↦ Real.sin (ω₀ * τ)).continuousAt.continuousWithinAt).mul
      hcont)
  have hd_cos : HasDerivWithinAt (fun t ↦ Real.cos (ω₀ * t)) (-ω₀ * Real.sin (ω₀ * t₀))
      (Ici t₀) t₀ := by simpa using (hasDerivAt_linear_cos 1 ω₀ t₀).hasDerivWithinAt
  have hd_sin : HasDerivWithinAt (fun t ↦ Real.sin (ω₀ * t)) (ω₀ * Real.cos (ω₀ * t₀))
      (Ici t₀) t₀ := by simpa using (hasDerivAt_linear_sin 1 ω₀ t₀).hasDerivWithinAt
  rw [← duhamel_accel_algebra ω₀ f t₀]
  exact ((hd_cos.fun_mul hdC).fun_add (hd_sin.fun_mul hdS)).congr
    (fun t ht ↦ (derivWithin_duhamelParticular_Ici hω₀ hf (ht₀.trans ht)).trans
      (duhamelParticularVelocity_def ω₀ f t))
    ((derivWithin_duhamelParticular_Ici hω₀ hf ht₀).trans (duhamelParticularVelocity_def ω₀ f t₀))

/-- **Right-$C^2$ regularity (`C^2_r`) of `duhamelOscillator`** at right-continuity `t₀ ≥ 0`. -/
theorem hasDerivWithinAt_derivWithin_duhamelOscillator_Ici {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x₀ x₁ : ℝ)
    {f : ℝ → ℝ} (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hcont : ContinuousWithinAt f (Ici t₀) t₀) :
    HasDerivWithinAt (derivWithin (duhamelOscillator ω₀ x₀ x₁ f) (Ici 0))
      (f t₀ - ω₀ ^ 2 * duhamelOscillator ω₀ x₀ x₁ f t₀) (Ici t₀) t₀ := by
  refine (((hasDerivAt_homogeneousVelocity ω₀ x₀ x₁ t₀).hasDerivWithinAt).fun_add
    (hasDerivWithinAt_derivWithin_duhamelParticular_Ici hω₀ hf ht₀ hcont)).congr
    (fun t ht ↦ ?_) ?_ |>.congr_deriv ?_
  · rw [derivWithin_duhamelOscillator_Ici hω₀ x₀ x₁ hf (ht₀.trans ht),
      derivWithin_duhamelParticular_Ici hω₀ hf (ht₀.trans ht), duhamelVelocity_def]
  · rw [derivWithin_duhamelOscillator_Ici hω₀ x₀ x₁ hf ht₀,
      derivWithin_duhamelParticular_Ici hω₀ hf ht₀, duhamelVelocity_def]
  · rw [duhamelOscillator_def]; ring

private lemma hasDerivAt_duhamelParticularVelocity_of_continuousAt (ω₀ : ℝ)
    {f : ℝ → ℝ} (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hcont : ContinuousAt f t₀) :
    HasDerivAt (duhamelParticularVelocity ω₀ f)
      (f t₀ - ω₀ ^ 2 * duhamelParticular ω₀ f t₀) t₀ := by
  have hdC := hasDerivAt_primitive_of_pos (fun s hs ↦ cos_mul_int ω₀ (hf s hs)) ht₀
    (((by fun_prop : Continuous fun τ ↦ Real.cos (ω₀ * τ)).continuousAt).mul hcont)
  have hdS := hasDerivAt_primitive_of_pos (fun s hs ↦ sin_mul_int ω₀ (hf s hs)) ht₀
    (((by fun_prop : Continuous fun τ ↦ Real.sin (ω₀ * τ)).continuousAt).mul hcont)
  have hd_cos : HasDerivAt (fun t ↦ Real.cos (ω₀ * t)) (-ω₀ * Real.sin (ω₀ * t₀)) t₀ := by
    simpa using hasDerivAt_linear_cos 1 ω₀ t₀
  have hd_sin : HasDerivAt (fun t ↦ Real.sin (ω₀ * t)) (ω₀ * Real.cos (ω₀ * t₀)) t₀ := by
    simpa using hasDerivAt_linear_sin 1 ω₀ t₀
  rw [← duhamel_accel_algebra ω₀ f t₀]
  exact ((hd_cos.fun_mul hdC).fun_add (hd_sin.fun_mul hdS)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ duhamelParticularVelocity_def ω₀ f t)

/-- **Pointwise classical ODE for `duhamelParticular`** at continuity points `t₀ > 0` of `f`. -/
theorem duhamelParticular_ode_of_continuousAt {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hcont : ContinuousAt f t₀) :
    deriv (deriv (duhamelParticular ω₀ f)) t₀ + ω₀ ^ 2 * duhamelParticular ω₀ f t₀ = f t₀ := by
  have hev : deriv (duhamelParticular ω₀ f) =ᶠ[𝓝 t₀] duhamelParticularVelocity ω₀ f := by
    filter_upwards [Ioi_mem_nhds ht₀] with t ht using
      (hasDerivAt_duhamelParticular_of_pos hω₀ hf ht).deriv
  rw [((hasDerivAt_duhamelParticularVelocity_of_continuousAt ω₀ hf ht₀
    hcont).congr_of_eventuallyEq hev).deriv]; ring

/-- **Pointwise classical ODE for `duhamelOscillator`** at continuity points `t₀ > 0` of `f`. -/
theorem duhamelOscillator_ode_of_continuousAt {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x₀ x₁ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) {t : ℝ} (ht₀ : 0 < t)
    (hcont : ContinuousAt f t) :
    deriv (deriv (duhamelOscillator ω₀ x₀ x₁ f)) t +
      ω₀ ^ 2 * duhamelOscillator ω₀ x₀ x₁ f t = f t := by
  have hev : deriv (duhamelOscillator ω₀ x₀ x₁ f) =ᶠ[𝓝 t] duhamelVelocity ω₀ x₀ x₁ f := by
    filter_upwards [Ioi_mem_nhds ht₀] with s hs using
      (hasDerivAt_duhamelOscillator_of_pos hω₀ x₀ x₁ hf hs).deriv
  rw [((((hasDerivAt_homogeneousVelocity ω₀ x₀ x₁ t).fun_add
    (hasDerivAt_duhamelParticularVelocity_of_continuousAt ω₀ hf ht₀ hcont)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ duhamelVelocity_def ω₀ x₀ x₁ f s)).congr_of_eventuallyEq
    hev).deriv, duhamelOscillator_def]; ring

/-- **$C^2$ regularity of `duhamelParticular` on open continuity intervals** `Ioo a b` (`a ≥ 0`). -/
theorem contDiffOn_two_duhamelParticular_Ioo {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) {a b : ℝ} (ha : 0 ≤ a)
    (hf_cont : ContinuousOn f (Ioo a b)) : ContDiffOn ℝ 2 (duhamelParticular ω₀ f) (Ioo a b) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht ↦ (hasDerivAt_duhamelParticular_of_pos hω₀ hf
    (ha.trans_lt ht.1)).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  refine ContDiffOn.congr ((contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr ⟨fun t ht ↦
    (hasDerivAt_duhamelParticularVelocity_of_continuousAt ω₀ hf (ha.trans_lt ht.1)
      ((hf_cont t ht).continuousAt (Ioo_mem_nhds ht.1 ht.2))).differentiableAt
      |>.differentiableWithinAt, ?_⟩)
    (fun t ht ↦ (hasDerivAt_duhamelParticular_of_pos hω₀ hf (ha.trans_lt ht.1)).deriv)
  exact (hf_cont.sub ((continuousOn_const (c := ω₀ ^ 2)).mul
    ((contDiffOn_one_duhamelParticular_Ici hω₀ hf).continuousOn.mono
      fun _ ht ↦ (ha.trans_lt ht.1).le))).congr fun t ht ↦
    (derivWithin_of_isOpen isOpen_Ioo ht).trans
      (hasDerivAt_duhamelParticularVelocity_of_continuousAt ω₀ hf (ha.trans_lt ht.1)
        ((hf_cont t ht).continuousAt (Ioo_mem_nhds ht.1 ht.2))).deriv

/-- **$C^2$ regularity of `duhamelOscillator` on open continuity intervals** `Ioo a b` (`a ≥ 0`). -/
theorem contDiffOn_two_duhamelOscillator_Ioo {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x₀ x₁ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) {a b : ℝ} (ha : 0 ≤ a)
    (hf_cont : ContinuousOn f (Ioo a b)) :
    ContDiffOn ℝ 2 (duhamelOscillator ω₀ x₀ x₁ f) (Ioo a b) :=
  ((contDiff_homogeneousOscillator 2 ω₀ x₀ x₁).contDiffOn.add
    (contDiffOn_two_duhamelParticular_Ioo hω₀ hf ha hf_cont)).congr
    fun t _ ↦ duhamelOscillator_def ω₀ x₀ x₁ f t

private lemma ac_duhamelVelocity {ω₀ : ℝ} (x₀ x₁ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) {t : ℝ} (ht : 0 ≤ t) :
    AbsolutelyContinuousOnInterval (duhamelVelocity ω₀ x₀ x₁ f) 0 t :=
  ((ac_of_contDiff (by fun_prop) 0 t).add
    (((ac_of_contDiff (by fun_prop) 0 t).mul
      ((cos_mul_int ω₀ (hf t ht)).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
      ).add ((ac_of_contDiff (by fun_prop) 0 t).mul
        ((sin_mul_int ω₀ (hf t ht)).absolutelyContinuousOnInterval_intervalIntegral
          left_mem_uIcc)))).congr
    fun τ _ ↦ (duhamelVelocity_def ω₀ x₀ x₁ f τ).trans
      (congrArg _ (duhamelParticularVelocity_def ω₀ f τ))

/-- **Mild (time-integrated) ODE identity** on `[0, ∞)` for `duhamelOscillator` (`ω₀ ≠ 0`). -/
theorem duhamelOscillator_mild_ode {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x₀ x₁ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (duhamelOscillator ω₀ x₀ x₁ f) (Ici 0) t =
      x₁ + ∫ τ in (0 : ℝ)..t, (f τ - ω₀ ^ 2 * duhamelOscillator ω₀ x₀ x₁ f τ) := by
  have hae : ∀ᵐ τ, τ ∈ uIoc 0 t → HasDerivAt (duhamelVelocity ω₀ x₀ x₁ f)
      (f τ - ω₀ ^ 2 * duhamelOscillator ω₀ x₀ x₁ f τ) τ := by
    filter_upwards [(cos_mul_int ω₀ (hf t ht)).ae_hasDerivAt_integral,
      (sin_mul_int ω₀ (hf t ht)).ae_hasDerivAt_integral] with τ hdC hdS hmem
    have hcc := uIoc_subset_uIcc hmem
    have hd_cos : HasDerivAt (fun s ↦ Real.cos (ω₀ * s)) (-ω₀ * Real.sin (ω₀ * τ)) τ := by
      simpa using hasDerivAt_linear_cos 1 ω₀ τ
    have hd_sin : HasDerivAt (fun s ↦ Real.sin (ω₀ * s)) (ω₀ * Real.cos (ω₀ * τ)) τ := by
      simpa using hasDerivAt_linear_sin 1 ω₀ τ
    refine ((hasDerivAt_homogeneousVelocity ω₀ x₀ x₁ τ).fun_add
      ((hd_cos.fun_mul (hdC hcc 0 left_mem_uIcc)).fun_add
        (hd_sin.fun_mul (hdS hcc 0 left_mem_uIcc)))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by rw [duhamelVelocity_def, duhamelParticularVelocity_def])
      |>.congr_deriv ?_
    rw [duhamel_accel_algebra ω₀ f τ, duhamelOscillator_def]; ring
  rw [derivWithin_duhamelOscillator_Ici hω₀ x₀ x₁ hf ht,
    ← sub_add_cancel (duhamelVelocity ω₀ x₀ x₁ f t) (duhamelVelocity ω₀ x₀ x₁ f 0),
    ← (ac_duhamelVelocity x₀ x₁ hf ht).integral_eq_sub_of_ae_hasDerivAt hae,
    duhamelVelocity_zero, add_comm]

/-- **Uniqueness of $C^1([0, ∞))$ mild solutions**: any `y ∈ C^1([0, ∞))` with `y 0 = x₀` and
`derivWithin y (Ici 0) t = x₁ + ∫ τ in 0..t, (f τ - ω₀^2 * y τ)` equals
`duhamelOscillator ω₀ x₀ x₁ f` on `[0, ∞)`. -/
theorem eq_duhamelOscillator_of_mild_ode {ω₀ x₀ x₁ : ℝ} (hω₀ : ω₀ ≠ 0) {f y : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) (hy : ContDiffOn ℝ 1 y (Ici 0))
    (hy0 : y 0 = x₀) (hy_ode : ∀ t : ℝ, 0 ≤ t → derivWithin y (Ici 0) t =
      x₁ + ∫ τ in (0 : ℝ)..t, (f τ - ω₀ ^ 2 * y τ)) {t : ℝ} (ht : 0 ≤ t) :
    y t = duhamelOscillator ω₀ x₀ x₁ f t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [hy0, duhamelOscillator_zero]
  · let x := duhamelOscillator ω₀ x₀ x₁ f
    let z : ℝ → ℝ := fun s ↦ y s - x s
    let w : ℝ → ℝ := fun s ↦ derivWithin y (Ici 0) s - derivWithin x (Ici 0) s
    have hx_c1 := contDiffOn_one_duhamelOscillator_Ici hω₀ x₀ x₁ hf
    have hz_cont : ContinuousOn z (Ici 0) := hy.continuousOn.sub hx_c1.continuousOn
    have hw_cont : ContinuousOn w (Ici 0) :=
      (hy.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).sub
        (hx_c1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl)
    have hw_eq : ∀ s : ℝ, 0 ≤ s → w s = ∫ τ in (0 : ℝ)..s, (-ω₀ ^ 2 * z τ) := fun s hs ↦ by
      have hy_int : IntervalIntegrable (fun τ ↦ f τ - ω₀ ^ 2 * y τ) volume 0 s :=
        (hf s hs).sub (contOn_int_Ici ((continuousOn_const (c := ω₀ ^ 2)).mul hy.continuousOn) hs)
      have hx_int : IntervalIntegrable (fun τ ↦ f τ - ω₀ ^ 2 * x τ) volume 0 s :=
        (hf s hs).sub
          (contOn_int_Ici ((continuousOn_const (c := ω₀ ^ 2)).mul hx_c1.continuousOn) hs)
      dsimp only [w]
      rw [hy_ode s hs, duhamelOscillator_mild_ode hω₀ x₀ x₁ hf hs,
        add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hy_int hx_int]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [z]; ring
    let E : ℝ → ℝ := fun s ↦ ω₀ ^ 2 * (z s) ^ 2 + (w s) ^ 2
    have hE_cont : ContinuousOn E (Icc 0 t) :=
      (((continuousOn_const (c := ω₀ ^ 2)).mul (hz_cont.pow 2)).add (hw_cont.pow 2)).mono
        Icc_subset_Ici_self
    have hE_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt E 0 s := fun s hs ↦ by
      have hs_nhds : Ici (0 : ℝ) ∈ 𝓝 s := Ici_mem_nhds hs.1
      have hdz : HasDerivAt z (w s) s :=
        (((hy.differentiableOn one_ne_zero s hs.1.le).hasDerivWithinAt).hasDerivAt hs_nhds).fun_sub
          (((hx_c1.differentiableOn one_ne_zero s hs.1.le).hasDerivWithinAt).hasDerivAt hs_nhds)
      have hdw : HasDerivAt w (-ω₀ ^ 2 * z s) s :=
        (hasDerivAt_primitive_of_pos (fun _ hu ↦ contOn_int_Ici
          ((continuousOn_const (c := -ω₀ ^ 2)).mul hz_cont) hu) hs.1
          (((continuousOn_const (c := -ω₀ ^ 2)).mul hz_cont s hs.1.le).continuousAt
            hs_nhds)).congr_of_eventuallyEq
          (by filter_upwards [Ioi_mem_nhds hs.1] with u hu using hw_eq u hu.le)
      convert ((hdz.fun_pow 2).const_mul (ω₀ ^ 2)).fun_add (hdw.fun_pow 2) using 1; ring
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ 0) ht_pos hE_cont hE_deriv
    have hE_eq : E t = E 0 := by
      linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne')]
    have hw0 : w 0 = 0 := by rw [hw_eq 0 le_rfl]; simp
    have hE0 : E 0 = 0 := by simp [E, z, x, hy0, hw0]
    rw [hE0] at hE_eq
    have hz_sq : ω₀ ^ 2 * (z t) ^ 2 = 0 := by
      dsimp [E] at hE_eq; linarith [mul_nonneg (sq_nonneg ω₀) (sq_nonneg (z t)), sq_nonneg (w t)]
    exact sub_eq_zero.mp
      (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz_sq).resolve_left (pow_ne_zero 2 hω₀)))

/-! ### Section 4: Inhomogeneous energy identity and Grönwall estimate -/

/-- **Inhomogeneous harmonic oscillator energy identity** on `[0, ∞)` (`ω₀ ≠ 0`). -/
theorem duhamelOscillator_energy_eq {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x₀ x₁ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) {t : ℝ} (ht : 0 ≤ t) :
    ω₀ ^ 2 * (duhamelOscillator ω₀ x₀ x₁ f t) ^ 2 +
      (derivWithin (duhamelOscillator ω₀ x₀ x₁ f) (Ici 0) t) ^ 2 =
      ω₀ ^ 2 * x₀ ^ 2 + x₁ ^ 2 +
        2 * ∫ τ in (0 : ℝ)..t, f τ * derivWithin (duhamelOscillator ω₀ x₀ x₁ f) (Ici 0) τ := by
  have hc := cos_mul_int ω₀ (hf t ht); have hs := sin_mul_int ω₀ (hf t ht)
  let C : ℝ → ℝ := fun u ↦ ∫ τ in (0 : ℝ)..u, Real.cos (ω₀ * τ) * f τ
  let S : ℝ → ℝ := fun u ↦ ∫ τ in (0 : ℝ)..u, Real.sin (ω₀ * τ) * f τ
  let A : ℝ → ℝ := fun u ↦ ω₀ * x₀ - S u; let B : ℝ → ℝ := fun u ↦ x₁ + C u
  let F : ℝ → ℝ := fun u ↦ (A u) ^ 2 + (B u) ^ 2
  have hA_ac : AbsolutelyContinuousOnInterval A 0 t := (ac_of_contDiff contDiff_const 0 t).sub
    (hs.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hB_ac : AbsolutelyContinuousOnInterval B 0 t := (ac_of_contDiff contDiff_const 0 t).add
    (hc.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hF_ac : AbsolutelyContinuousOnInterval F 0 t :=
    ((hA_ac.mul hA_ac).add (hB_ac.mul hB_ac)).congr fun u _ ↦ by dsimp [F]; ring
  have hF_ae : ∀ᵐ τ, τ ∈ uIoc 0 t → HasDerivAt F (2 * (f τ * duhamelVelocity ω₀ x₀ x₁ f τ)) τ := by
    filter_upwards [hc.ae_hasDerivAt_integral, hs.ae_hasDerivAt_integral] with τ hdC hdS hmem
    have hcc := uIoc_subset_uIcc hmem
    have hdA : HasDerivAt A (-(Real.sin (ω₀ * τ) * f τ)) τ := by
      simpa only [zero_sub] using (hasDerivAt_const τ (ω₀ * x₀)).fun_sub (hdS hcc 0 left_mem_uIcc)
    have hdB : HasDerivAt B (Real.cos (ω₀ * τ) * f τ) τ := by
      simpa only [zero_add] using (hasDerivAt_const τ x₁).fun_add (hdC hcc 0 left_mem_uIcc)
    refine ((hdA.fun_pow 2).fun_add (hdB.fun_pow 2)).congr_deriv ?_
    rw [duhamelVelocity_def, duhamelParticularVelocity_def]; dsimp only [A, B, C, S]; ring
  have hsub := hF_ac.integral_eq_sub_of_ae_hasDerivAt hF_ae
  rw [intervalIntegral.integral_const_mul] at hsub
  have hint_congr : (∫ τ in (0 : ℝ)..t, f τ * duhamelVelocity ω₀ x₀ x₁ f τ) =
      ∫ τ in (0 : ℝ)..t, f τ * derivWithin (duhamelOscillator ω₀ x₀ x₁ f) (Ici 0) τ :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le ht] at hτ; rw [derivWithin_duhamelOscillator_Ici hω₀ x₀ x₁ hf hτ.1.le])
  have hF0 : F 0 = ω₀ ^ 2 * x₀ ^ 2 + x₁ ^ 2 := by simp [F, A, B, C, S]; ring
  have halg : ω₀ ^ 2 * (duhamelOscillator ω₀ x₀ x₁ f t) ^ 2 +
      (derivWithin (duhamelOscillator ω₀ x₀ x₁ f) (Ici 0) t) ^ 2 = F t := by
    rw [derivWithin_duhamelOscillator_Ici hω₀ x₀ x₁ hf ht, duhamelOscillator_def,
      homogeneousOscillator_def, duhamelParticular_def, duhamelVelocity_def,
      duhamelParticularVelocity_def]
    have htrig := Real.sin_sq_add_cos_sq (ω₀ * t)
    dsimp only [F, A, B, C, S]; field_simp
    linear_combination ((ω₀ * x₀ - S t) ^ 2 + (x₁ + C t) ^ 2) * htrig
  linarith

/-- **Grönwall energy estimate** on `[0, T]` (`ω₀ ≠ 0`, `T ≥ 0`) in terms of `(x₀, x₁)` and the
$L^2(0, T)$ forcing norm. -/
theorem duhamelOscillator_energy_gronwall_le {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x₀ x₁ : ℝ) {f : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t)
    (hf2 : IntervalIntegrable (fun τ ↦ (f τ) ^ 2) volume 0 T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ω₀ ^ 2 * (duhamelOscillator ω₀ x₀ x₁ f t) ^ 2 +
      (derivWithin (duhamelOscillator ω₀ x₀ x₁ f) (Ici 0) t) ^ 2 ≤
      Real.exp T * (ω₀ ^ 2 * x₀ ^ 2 + x₁ ^ 2 + ∫ τ in (0 : ℝ)..T, (f τ) ^ 2) := by
  let x := duhamelOscillator ω₀ x₀ x₁ f; let v := fun s ↦ derivWithin x (Ici 0) s
  let φ : ℝ → ℝ := fun s ↦ ω₀ ^ 2 * (x s) ^ 2 + (v s) ^ 2
  let c : ℝ := ω₀ ^ 2 * x₀ ^ 2 + x₁ ^ 2 + ∫ τ in (0 : ℝ)..T, (f τ) ^ 2
  have hx_c1 := contDiffOn_one_duhamelOscillator_Ici hω₀ x₀ x₁ hf
  have hv_cont := hx_c1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (((continuousOn_const (c := ω₀ ^ 2)).mul (hx_c1.continuousOn.pow 2)).add (hv_cont.pow 2)).mono
      Icc_subset_Ici_self
  have hgron : ∀ s ∈ Icc 0 T, φ s ≤ c + 1 * ∫ τ in (0 : ℝ)..s, φ τ := fun s hs ↦ by
    have hE := duhamelOscillator_energy_eq hω₀ x₀ x₁ hf hs.1
    change φ s = ω₀ ^ 2 * x₀ ^ 2 + x₁ ^ 2 + 2 * ∫ τ in (0 : ℝ)..s, f τ * v τ at hE
    have hfv_int := ((hf s hs.1).mul_continuousOn
      (hv_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Ici_self))).const_mul 2
    have hf2_s := hf2.mono_set
      (by rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hs.2)
    have hφ_int : IntervalIntegrable φ volume 0 s :=
      (hφ_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
    have h_int_le : 2 * (∫ τ in (0 : ℝ)..s, f τ * v τ) ≤
        (∫ τ in (0 : ℝ)..s, (f τ) ^ 2) + ∫ τ in (0 : ℝ)..s, φ τ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hf2_s hφ_int]
      exact intervalIntegral.integral_mono_on hs.1 hfv_int (hf2_s.add hφ_int) fun τ _ ↦ by
        dsimp only [φ]
        nlinarith [sq_nonneg (f τ - v τ), mul_nonneg (sq_nonneg ω₀) (sq_nonneg (x τ))]
    have hf2_mono := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hf2
    dsimp only [c]; linarith
  have hle := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont zero_le_one hgron t ht
  have hc_nn : 0 ≤ c := by
    have hf2_nn : 0 ≤ ∫ τ in (0 : ℝ)..T, (f τ) ^ 2 :=
      intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
    dsimp only [c]; positivity
  calc φ t ≤ c * Real.exp (1 * (t - 0)) := hle
    _ = Real.exp t * c := by rw [one_mul, sub_zero, mul_comm]
    _ ≤ Real.exp T * c := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) hc_nn

/-- Existential constant formulation of the Grönwall energy estimate. -/
theorem duhamelOscillator_exists_gronwall_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {ω₀ : ℝ}, ω₀ ≠ 0 → ∀ (x₀ x₁ : ℝ) {f : ℝ → ℝ} {T : ℝ}, 0 ≤ T →
      (∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) →
      IntervalIntegrable (fun τ ↦ (f τ) ^ 2) volume 0 T → ∀ t ∈ Icc 0 T,
        ω₀ ^ 2 * (duhamelOscillator ω₀ x₀ x₁ f t) ^ 2 +
          (derivWithin (duhamelOscillator ω₀ x₀ x₁ f) (Ici 0) t) ^ 2 ≤
          C * Real.exp T * (ω₀ ^ 2 * x₀ ^ 2 + x₁ ^ 2 + ∫ τ in (0 : ℝ)..T, (f τ) ^ 2) := by
  refine ⟨1, zero_lt_one, ?_⟩; intro ω₀ hω₀ x₀ x₁ f T hT hf hf2 t ht
  rw [one_mul]; exact duhamelOscillator_energy_gronwall_le hω₀ x₀ x₁ hT hf hf2 ht

/-- **Continuous dependence on `(x₀, x₁, f)`** on `[0, T]` in $C^1([0, T])$ energy norm. -/
theorem duhamelOscillator_energy_sub_le {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x₀ y₀ x₁ y₁ : ℝ) {f g : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t)
    (hg : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable g volume 0 t)
    (hfg2 : IntervalIntegrable (fun τ ↦ (f τ - g τ) ^ 2) volume 0 T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ω₀ ^ 2 * (duhamelOscillator ω₀ x₀ x₁ f t - duhamelOscillator ω₀ y₀ y₁ g t) ^ 2 +
      (derivWithin (duhamelOscillator ω₀ x₀ x₁ f) (Ici 0) t -
        derivWithin (duhamelOscillator ω₀ y₀ y₁ g) (Ici 0) t) ^ 2 ≤
      Real.exp T * (ω₀ ^ 2 * (x₀ - y₀) ^ 2 + (x₁ - y₁) ^ 2 +
        ∫ τ in (0 : ℝ)..T, (f τ - g τ) ^ 2) := by
  have hsub_int (h : ℝ → ℝ) (hh : Continuous h) (s : ℝ) (hs : 0 ≤ s) :
      (∫ τ in (0 : ℝ)..s, h τ * (f τ - g τ)) =
        (∫ τ in (0 : ℝ)..s, h τ * f τ) - ∫ τ in (0 : ℝ)..s, h τ * g τ := by
    rw [← intervalIntegral.integral_sub ((hf s hs).continuousOn_mul hh.continuousOn)
      ((hg s hs).continuousOn_mul hh.continuousOn)]
    exact intervalIntegral.integral_congr fun _ _ ↦ mul_sub _ _ _
  have hsub_eq : ∀ s : ℝ, 0 ≤ s → duhamelOscillator ω₀ x₀ x₁ f s - duhamelOscillator ω₀ y₀ y₁ g s =
      duhamelOscillator ω₀ (x₀ - y₀) (x₁ - y₁) (fun τ ↦ f τ - g τ) s := fun s hs ↦ by
    rw [duhamelOscillator_def, duhamelOscillator_def, duhamelOscillator_def,
      homogeneousOscillator_def, homogeneousOscillator_def, homogeneousOscillator_def,
      duhamelParticular_def, duhamelParticular_def, duhamelParticular_def,
      hsub_int (fun τ ↦ Real.cos (ω₀ * τ)) (by fun_prop) s hs,
      hsub_int (fun τ ↦ Real.sin (ω₀ * τ)) (by fun_prop) s hs]; ring
  have hdf := hasDerivWithinAt_duhamelOscillator_Ici hω₀ x₀ x₁ hf ht.1
  have hdg := hasDerivWithinAt_duhamelOscillator_Ici hω₀ y₀ y₁ hg ht.1
  have hd_sub : derivWithin (duhamelOscillator ω₀ x₀ x₁ f) (Ici 0) t -
      derivWithin (duhamelOscillator ω₀ y₀ y₁ g) (Ici 0) t =
      derivWithin (duhamelOscillator ω₀ (x₀ - y₀) (x₁ - y₁) (fun τ ↦ f τ - g τ)) (Ici 0) t := by
    rw [hdf.derivWithin (uniqueDiffOn_Ici 0 t ht.1), hdg.derivWithin (uniqueDiffOn_Ici 0 t ht.1)]
    exact (((hdf.fun_sub hdg).congr (fun s hs ↦ (hsub_eq s hs).symm)
      (hsub_eq t ht.1).symm).derivWithin (uniqueDiffOn_Ici 0 t ht.1)).symm
  rw [hsub_eq t ht.1, hd_sub]
  exact duhamelOscillator_energy_gronwall_le hω₀ (x₀ - y₀) (x₁ - y₁) hT
    (fun s hs ↦ (hf s hs).sub (hg s hs)) hfg2 ht

/-! ### Section 5: Resonance on `[0, ∞)` and cycle-growth identities -/

/-- A trajectory `x : ℝ → ℝ` is resonant on `[0, ∞)` if it is unbounded on `[0, ∞)`. -/
@[nolint defsWithUnderscore]
def IsResonantOnIci (x : ℝ → ℝ) : Prop := ∀ L : ℝ, ∃ t : ℝ, 0 ≤ t ∧ L < |x t|

lemma isResonantOnIci_def (x : ℝ → ℝ) : IsResonantOnIci x = ∀ L : ℝ, ∃ t : ℝ, 0 ≤ t ∧ L < |x t| :=
  by unfold IsResonantOnIci; rfl

@[grind =] lemma isResonantOnIci_iff {x : ℝ → ℝ} :
    IsResonantOnIci x ↔ ∀ L : ℝ, ∃ t : ℝ, 0 ≤ t ∧ L < |x t| := Iff.rfl

/-- `IsResonantOnIci x` holds if and only if `x` admits no uniform bound on `[0, ∞)`. -/
theorem isResonantOnIci_iff_not_bdd {x : ℝ → ℝ} :
    IsResonantOnIci x ↔ ¬ ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |x t| ≤ M := by
  rw [isResonantOnIci_iff]; push Not; rfl

/-- A resonant trajectory continuous on `[0, ∞)` cannot be positively periodic on `[0, ∞)`. -/
theorem IsResonantOnIci.not_isPosPeriodicOnIci {x : ℝ → ℝ} (hres : IsResonantOnIci x)
    (hx : ContinuousOn x (Ici 0)) : ¬ IsPosPeriodicOnIci x := by
  rw [isPosPeriodicOnIci_iff]; rintro ⟨T, hT, hper⟩
  obtain ⟨M, _, hM⟩ :=
    (isPiecewiseRightContinuousOnIci_of_continuousOn hx).isPiecewiseContinuousOnIci
      |>.bounded_on_Ici_of_isPeriodicOnIci hT hper
  exact isResonantOnIci_iff_not_bdd.mp hres ⟨M, hM⟩

/-- Resonance of `duhamelOscillator ω₀ x₀ x₁ f` (`ω₀ ≠ 0`) is independent of `(x₀, x₁)`. -/
theorem isResonantOnIci_duhamelOscillator_iff {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x₀ x₁ : ℝ) (f : ℝ → ℝ) :
    IsResonantOnIci (duhamelOscillator ω₀ x₀ x₁ f) ↔ IsResonantOnIci (duhamelParticular ω₀ f) := by
  rw [isResonantOnIci_iff_not_bdd, isResonantOnIci_iff_not_bdd]
  let B : ℝ := Real.sqrt (x₀ ^ 2 + (x₁ / ω₀) ^ 2)
  have hhom_bd : ∀ t : ℝ, |homogeneousOscillator ω₀ x₀ x₁ t| ≤ B := fun t ↦ by
    have hE := homogeneous_oscillator_energy_eq
      (contDiff_homogeneousOscillator 2 ω₀ x₀ x₁) (homogeneousOscillator_ode hω₀ x₀ x₁) t
    rw [homogeneousOscillator_zero, deriv_homogeneousOscillator_zero hω₀] at hE
    have hle : ω₀ ^ 2 * (homogeneousOscillator ω₀ x₀ x₁ t) ^ 2 ≤ ω₀ ^ 2 * x₀ ^ 2 + x₁ ^ 2 := by
      linarith [sq_nonneg (deriv (homogeneousOscillator ω₀ x₀ x₁) t)]
    have hdiv := div_le_div_of_nonneg_right hle (sq_nonneg ω₀)
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hω₀), add_div,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hω₀), ← div_pow] at hdiv
    exact Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_le_sqrt hdiv
  refine not_congr ⟨fun ⟨M, hM⟩ ↦ ⟨M + B, fun t ht ↦ ?_⟩, fun ⟨M, hM⟩ ↦ ⟨B + M, fun t ht ↦ ?_⟩⟩
  · rw [show duhamelParticular ω₀ f t =
      duhamelOscillator ω₀ x₀ x₁ f t + -homogeneousOscillator ω₀ x₀ x₁ t by
      rw [duhamelOscillator_def]; ring]
    exact (abs_add_le _ _).trans (add_le_add (hM t ht) (by rw [abs_neg]; exact hhom_bd t))
  · rw [duhamelOscillator_def]
    exact (abs_add_le _ _).trans (add_le_add (hhom_bd t) (hM t ht))

private lemma cycle_growth_periodic_mul_integral {g f : ℝ → ℝ} {T₃ : ℝ} (hT₃ : 0 ≤ T₃)
    (hf_per : IsPeriodicOnIci f T₃) (hg_per : IsPeriodicOnIci g T₃)
    (hg_cont : Continuous g) (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t)
    (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ τ in (0 : ℝ)..((n : ℝ) * T₃ + r), f τ * g τ) =
      (n : ℝ) * (∫ τ in (0 : ℝ)..T₃, f τ * g τ) + ∫ τ in (0 : ℝ)..r, f τ * g τ := by
  have hfg_per : IsPeriodicOnIci (fun τ ↦ f τ * g τ) T₃ := hf_per.mul hg_per
  have hfg_int : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun τ ↦ f τ * g τ) volume 0 t :=
    fun t ht ↦ (hf t ht).mul_continuousOn hg_cont.continuousOn
  have hnT : 0 ≤ (n : ℝ) * T₃ := mul_nonneg (Nat.cast_nonneg n) hT₃
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfg_int _ hnT)
    (intervalIntegrable_sub_nonneg hfg_int hnT (add_nonneg hnT hr)),
    hfg_per.intervalIntegral_nat_mul_eq hT₃ hfg_int n]
  congr 1
  rw [add_comm ((n : ℝ) * T₃) r, show (∫ τ in ((n : ℝ) * T₃)..(r + (n : ℝ) * T₃), f τ * g τ) =
    ∫ u in (0 : ℝ)..r, f (u + (n : ℝ) * T₃) * g (u + (n : ℝ) * T₃) by
      nth_rw 1 [← zero_add ((n : ℝ) * T₃)]
      rw [← intervalIntegral.integral_comp_add_right (fun τ ↦ f τ * g τ) ((n : ℝ) * T₃)]]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
  rw [uIoc_of_le hr] at hu
  exact isPeriodicOnIci_iff.mp (hfg_per.nat_mul hT₃ n) u hu.1.le

/-- **Cosine cycle-growth integral identity** for `T₃ = m * (2π / ω₀)` (`ω₀ > 0`, `r ≥ 0`). -/
theorem cycle_growth_cos_integral {ω₀ T₃ : ℝ} (hω₀ : 0 < ω₀) {m : ℕ}
    (hT₃ : T₃ = (m : ℝ) * (2 * Real.pi / ω₀)) {f : ℝ → ℝ} (hf_per : IsPeriodicOnIci f T₃)
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ τ in (0 : ℝ)..((n : ℝ) * T₃ + r), f τ * Real.cos (ω₀ * τ)) =
      (n : ℝ) * (∫ τ in (0 : ℝ)..T₃, f τ * Real.cos (ω₀ * τ)) +
        ∫ τ in (0 : ℝ)..r, f τ * Real.cos (ω₀ * τ) :=
  cycle_growth_periodic_mul_integral (by rw [hT₃]; positivity) hf_per
    (isPeriodicOnIci_iff.mpr fun t _ ↦ by
      rw [show ω₀ * (t + T₃) = ω₀ * t + (m : ℕ) * (2 * Real.pi) by rw [hT₃]; field_simp [hω₀.ne'],
        Real.cos_add_nat_mul_two_pi]) (by fun_prop) hf n hr

/-- **Sine cycle-growth integral identity** for `T₃ = m * (2π / ω₀)` (`ω₀ > 0`, `r ≥ 0`). -/
theorem cycle_growth_sin_integral {ω₀ T₃ : ℝ} (hω₀ : 0 < ω₀) {m : ℕ}
    (hT₃ : T₃ = (m : ℝ) * (2 * Real.pi / ω₀)) {f : ℝ → ℝ} (hf_per : IsPeriodicOnIci f T₃)
    (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ τ in (0 : ℝ)..((n : ℝ) * T₃ + r), f τ * Real.sin (ω₀ * τ)) =
      (n : ℝ) * (∫ τ in (0 : ℝ)..T₃, f τ * Real.sin (ω₀ * τ)) +
        ∫ τ in (0 : ℝ)..r, f τ * Real.sin (ω₀ * τ) :=
  cycle_growth_periodic_mul_integral (by rw [hT₃]; positivity) hf_per
    (isPeriodicOnIci_iff.mpr fun t _ ↦ by
      rw [show ω₀ * (t + T₃) = ω₀ * t + (m : ℕ) * (2 * Real.pi) by rw [hT₃]; field_simp [hω₀.ne'],
        Real.sin_add_nat_mul_two_pi]) (by fun_prop) hf n hr

end
end Papers.arxiv_2407_17144
