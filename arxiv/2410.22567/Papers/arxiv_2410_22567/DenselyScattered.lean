module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shucheng Li, Mattia Magnabosco, Timo Schultz, "Metric conditions that guarantee existence and
uniqueness of Optimal Transport maps", arXiv:2410.22567 (2024),
https://arxiv.org/abs/2410.22567v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_22567.Basic
public import Papers.arxiv_2410_22567.NonBranching

import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic

/-!
# Densely Scattered Measures (`def:denselyscattered`, `prop:doublingtoDS`)

This module formalizes the quadratic distance cost, densely scattered probability measures, and
Proposition `prop:doublingtoDS` from Section 3 of Shucheng Li, Mattia Magnabosco, and Timo Schultz,
*Metric conditions that guarantee existence and uniqueness of Optimal Transport maps*
(`arXiv:2410.22567`, 2024):

- The quadratic distance cost `sqDistCost` (`c(x, y) = ENNReal.ofReal (dist x y ^ 2)`).
- Densely scattered probability measures (`IsDenselyScattered`, Definition `def:denselyscattered`,
  and the literal support-doubling form `IsDenselyScatteredOnSupport`): an atomless,
  asymptotically doubling probability measure that asymptotically gives positive lower density to
  every geodesic cone `C_{γ, k}` starting at `μ`-almost every point.
- Proposition `prop:doublingtoDS`: every probability measure `μ ≪ m` with `m` locally finite,
  locally doubling, and atomless (`NullSingletonClass m`) is asymptotically doubling and densely
  scattered (`isAsymptoticallyDoubling_of_ac_locallyDoubling`,
  `isDenselyScattered_of_ac_locallyDoubling`).

## Main declarations

In namespace `Papers.arxiv_2410_22567`:

- `sqDistCost`
- `IsDenselyScattered`, `IsDenselyScatteredOnSupport`
- `IsDenselyScatteredOnSupport.isDenselyScattered`
- `isAsymptoticallyDoubling_of_ac_locallyDoubling`
- `isDenselyScattered_of_ac_locallyDoubling`
- `IsLocallyDoublingMeasure.nullSingletonClass_of_isGeodesicSpace`

## Source correspondence

- `main.tex` (`arXiv:2410.22567`):
  - Section 3 (Definition 3.2, `def:denselyscattered`, lines 647–652): `IsDenselyScattered`,
    `IsDenselyScatteredOnSupport`.
  - Section 3 (Proposition 3.3, `prop:doublingtoDS`, lines 656–687):
    `isAsymptoticallyDoubling_of_ac_locallyDoubling`, `isDenselyScattered_of_ac_locallyDoubling`,
    `IsLocallyDoublingMeasure.nullSingletonClass_of_isGeodesicSpace`.

## Formalization Notes

See `README.md#formalization-notes` for:
- the atomlessness condition (`NullSingletonClass μ` / `NullSingletonClass m`) needed in Definition
  `def:denselyscattered` and Proposition `prop:doublingtoDS`;
- the relaxation of global doubling on `supp(μ)` to `IsAsymptoticallyDoubling` in Definition
  `def:denselyscattered` and Proposition `prop:doublingtoDS`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2410_22567

/-! ### 1. Quadratic Distance Cost and Densely Scattered Measures (`def:denselyscattered`) -/

section DenselyScatteredDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- The quadratic distance cost `c(x, y) = ENNReal.ofReal (dist x y ^ 2)` on `X × X`. -/
@[expose]
def sqDistCost (p : X × X) : ℝ≥0∞ :=
  ENNReal.ofReal (dist p.1 p.2 ^ 2)

/-- Definitional unfolding of `sqDistCost`. -/
theorem sqDistCost_def (p : X × X) : sqDistCost p = ENNReal.ofReal (dist p.1 p.2 ^ 2) := rfl

@[simp]
theorem sqDistCost_apply (x y : X) : sqDistCost (x, y) = ENNReal.ofReal (dist x y ^ 2) := rfl

theorem sqDistCost_eq_edist_rpow (p : X × X) :
    sqDistCost p = edist p.1 p.2 ^ (2 : ℝ) := by
  rw [sqDistCost_def, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]
  norm_cast

theorem continuous_sqDistCost : Continuous (sqDistCost (X := X)) :=
  ENNReal.continuous_ofReal.comp
    ((continuous_dist.comp (continuous_fst.prodMk continuous_snd)).pow 2)

theorem lowerSemicontinuous_sqDistCost : LowerSemicontinuous (sqDistCost (X := X)) :=
  continuous_sqDistCost.lowerSemicontinuous

theorem measurable_sqDistCost [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] :
    Measurable (sqDistCost (X := X)) :=
  continuous_sqDistCost.measurable

/-- **Definition `def:denselyscattered` (sharp atomless asymptotically doubling form)**: a
probability measure `μ` on `(X, d)` is *densely scattered* if it is atomless
(`NullSingletonClass μ`), asymptotically doubling (`MeasureTheory.IsAsymptoticallyDoubling μ`),
and asymptotically gives positive lower density to every geodesic cone: for `μ`-almost every
`x : X`, every constant-speed geodesic `γ ∈ geodesicPaths X` with `γ 0 = x`, and every `k > 0`,
`0 < liminf_{r → 0⁺} μ (geodesicCone γ k ∩ ball x r) / μ (ball x r)`. -/
@[expose]
def IsDenselyScattered [MeasurableSpace X] (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧
  NullSingletonClass μ ∧
  IsAsymptoticallyDoubling μ ∧
  ∀ᵐ x ∂μ, ∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ k > (0 : ℝ),
    (0 : ℝ≥0∞) <
      liminf (fun r : ℝ ↦ μ (geodesicCone γ k ∩ ball x r) / μ (ball x r)) (𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `IsDenselyScattered`. -/
theorem isDenselyScattered_def [MeasurableSpace X] (μ : Measure X) :
    IsDenselyScattered μ =
      (IsProbabilityMeasure μ ∧
      NullSingletonClass μ ∧
      IsAsymptoticallyDoubling μ ∧
      ∀ᵐ x ∂μ, ∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ k > (0 : ℝ),
        (0 : ℝ≥0∞) <
          liminf (fun r : ℝ ↦ μ (geodesicCone γ k ∩ ball x r) / μ (ball x r))
            (𝓝[>] (0 : ℝ))) := rfl

/-- **Definition `def:denselyscattered` (literal support-doubling form)**: a probability measure
`μ` that satisfies global doubling on its topological support `μ.support` and asymptotically gives
positive lower density to every geodesic cone at `μ`-a.e. point. (Note: this literal form omits
`NullSingletonClass μ` and requires global doubling on `μ.support`; see
`README.md#formalization-notes`.) -/
@[expose]
def IsDenselyScatteredOnSupport [MeasurableSpace X] (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧
  (∃ C > (0 : ℝ), ∀ x ∈ μ.support, ∀ r > (0 : ℝ),
    μ (ball x (2 * r)) ≤ ENNReal.ofReal C * μ (ball x r)) ∧
  ∀ᵐ x ∂μ, ∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ k > (0 : ℝ),
    (0 : ℝ≥0∞) <
      liminf (fun r : ℝ ↦ μ (geodesicCone γ k ∩ ball x r) / μ (ball x r)) (𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `IsDenselyScatteredOnSupport`. -/
theorem isDenselyScatteredOnSupport_def [MeasurableSpace X] (μ : Measure X) :
    IsDenselyScatteredOnSupport μ =
      (IsProbabilityMeasure μ ∧
      (∃ C > (0 : ℝ), ∀ x ∈ μ.support, ∀ r > (0 : ℝ),
        μ (ball x (2 * r)) ≤ ENNReal.ofReal C * μ (ball x r)) ∧
      ∀ᵐ x ∂μ, ∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ k > (0 : ℝ),
        (0 : ℝ≥0∞) <
          liminf (fun r : ℝ ↦ μ (geodesicCone γ k ∩ ball x r) / μ (ball x r))
            (𝓝[>] (0 : ℝ))) := rfl

/-- On a separable Borel space, every atomless support-doubling densely scattered probability
measure is densely scattered in the sharp `IsDenselyScattered` sense. -/
theorem IsDenselyScatteredOnSupport.isDenselyScattered [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] {μ : Measure X} [NullSingletonClass μ]
    (h : IsDenselyScatteredOnSupport μ) :
    IsDenselyScattered μ := by
  obtain ⟨hprob, ⟨C, hC, hdoub⟩, hcone⟩ := h
  refine ⟨hprob, inferInstance, ?_, hcone⟩
  rw [isAsymptoticallyDoubling_iff_ae_exists]
  filter_upwards [μ.support_mem_ae] with x hx
  let C2 : ℝ≥0 := ⟨C * C, by positivity⟩
  refine ⟨?_, C2, 1, zero_lt_one, fun r ⟨hr0, _⟩ ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine ⟨lt_of_lt_of_le
      ((Measure.mem_support_iff_forall x).mp hx _ (ball_mem_nhds x hr))
      (measure_mono ball_subset_closedBall), measure_lt_top μ _⟩
  · have h1 := hdoub x hx (2 * r) (by linarith)
    have h2 := hdoub x hx r hr0
    have hCC : ENNReal.ofReal C * ENNReal.ofReal C = (C2 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_coe_nnreal]; rfl
    calc μ (closedBall x (2 * r))
        ≤ μ (ball x (2 * (2 * r))) := measure_mono (closedBall_subset_ball (by linarith))
      _ ≤ ENNReal.ofReal C * μ (ball x (2 * r)) := h1
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal C * μ (ball x r)) := mul_le_mul_right h2 _
      _ = (C2 : ℝ≥0∞) * μ (ball x r) := by rw [← mul_assoc, hCC]
      _ ≤ (C2 : ℝ≥0∞) * μ (closedBall x r) :=
          mul_le_mul_right (measure_mono ball_subset_closedBall) _

end DenselyScatteredDefs

/-! ### 2. Absolutely Continuous Measures w.r.t. Locally Doubling Reference Measures
(`prop:doublingtoDS`) -/

section DoublingToDS

variable {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Helper: given a locally finite locally doubling Borel measure `m` and a finite measure
`μ ≪ m`, for `μ`-a.e. `x` there exist `0 < a < b < ∞` such that `x` is an `m`-open-ball density
point of `S = {y | a < dμ/dm(y) < b}` and `μ (ball x r) ≤ (2 * b) * m (ball x r)` eventually as
`r → 0⁺`. -/
private lemma ae_eventually_ball_bounds_of_ac_locallyDoubling
    {m : Measure X} [IsLocallyFiniteMeasure m] (hm : IsLocallyDoublingMeasure m)
    {μ : Measure X} [IsFiniteMeasure μ] (hμm : μ ≪ m) :
    ∀ᵐ x ∂μ, ∃ (a b : ℝ≥0∞), 0 < a ∧ a < b ∧ b < ∞ ∧
      let f := μ.rnDeriv m
      let S := {y : X | a < f y ∧ f y < b}
      x ∈ S ∧
      Tendsto (fun r : ℝ ↦ m (S ∩ ball x r) / m (ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      (∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), μ (ball x r) ≤ (2 * b) * m (ball x r)) := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : SigmaFinite m := inferInstance
  set f : X → ℝ≥0∞ := μ.rnDeriv m
  have hf_meas : Measurable f := Measure.measurable_rnDeriv μ m
  have hwd : m.withDensity f = μ := Measure.withDensity_rnDeriv_eq μ m hμm
  -- Vitali differentiation helper: if `ρ` is finite and `ρ T = 0`, then for `m`-a.e. `x ∈ T`,
  -- `ρ (ball x r) / m (ball x r) → 0`.
  have h_zero_ratio : ∀ (ρ : Measure X) [IsFiniteMeasure ρ] {T : Set X},
      MeasurableSet T → ρ T = 0 →
      ∀ᵐ x ∂m, x ∈ T →
        Tendsto (fun r : ℝ ↦ ρ (ball x r) / m (ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro ρ _ T hT hρT
    let cov := m.finiteSpanningSetsInOpen'
    suffices hpiece : ∀ n : ℕ, ∀ᵐ x ∂m, x ∈ cov.set n → x ∈ T →
        Tendsto (fun r : ℝ ↦ ρ (ball x r) / m (ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 0) by
      have hall : ∀ᵐ x ∂m, ∀ n, x ∈ cov.set n → x ∈ T →
          Tendsto (fun r : ℝ ↦ ρ (ball x r) / m (ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        ae_all_iff.mpr hpiece
      filter_upwards [hall] with x hx hxT
      obtain ⟨n, hn⟩ := mem_iUnion.mp (cov.spanning ▸ mem_univ x)
      exact hx n hn hxT
    intro n
    have hUn_open : IsOpen (cov.set n) := cov.set_mem n
    let Tₙ : Set X := T ∩ cov.set n
    have hρTₙ : ρ Tₙ = 0 := measure_mono_null inter_subset_left hρT
    let D : ℕ → Set X := fun M ↦
      {x ∈ Tₙ | ∀ r ∈ Ioo (0 : ℝ) (((M : ℝ) + 1)⁻¹),
        m (closedBall x (3 * r)) ≤ ((M + 1 : ℕ) : ℝ≥0∞) * m (closedBall x r)}
    let E : ℕ → ℕ → Set X := fun M k ↦
      {x ∈ D M | ∃ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * m (closedBall x r) ≤ ρ (closedBall x r)}
    have hE_null : ∀ M k : ℕ, m (E M k) = 0 := fun M k ↦ by
      have hk0 : ENNReal.ofReal ((k : ℝ) + 1)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hmul0 : ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * m (E M k) = 0 := by
        refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
        rw [zero_add]
        obtain ⟨U, hTₙU, hU_open, hρU⟩ :=
          Tₙ.exists_isOpen_lt_add (μ := ρ) (by rw [hρTₙ]; exact ENNReal.zero_ne_top)
            (ENNReal.coe_ne_zero.mpr hε.ne')
        rw [hρTₙ, zero_add] at hρU
        let t : Set (X × ℝ) := {p : X × ℝ | 0 < p.2 ∧ closedBall p.1 p.2 ⊆ U ∧
          m (closedBall p.1 (3 * p.2)) ≤ ((M + 1 : ℕ) : ℝ≥0∞) * m (closedBall p.1 p.2) ∧
          ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * m (closedBall p.1 p.2) ≤ ρ (closedBall p.1 p.2)}
        have hf : ∀ x ∈ E M k, ∀ δ₀ > (0 : ℝ), ∃ p ∈ t, p.2 ≤ δ₀ ∧ p.1 = x := by
          intro x hx δ₀ hδ₀
          obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.mp hU_open x (hTₙU hx.1.1)
          let r₀ : ℝ := min δ₀ (min (η / 2) (((M : ℝ) + 1)⁻¹))
          have hr₀ : 0 < r₀ := lt_min hδ₀ (lt_min (half_pos hη) (by positivity))
          obtain ⟨r, hfreq, hrIoo⟩ := (hx.2.and_eventually (Ioo_mem_nhdsGT hr₀)).exists
          have hr_lt_M : r < ((M : ℝ) + 1)⁻¹ :=
            lt_of_lt_of_le hrIoo.2 ((min_le_right _ _).trans (min_le_right _ _))
          have hr_lt_η : r < η :=
            lt_of_le_of_lt (hrIoo.2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
              (half_lt_self hη)
          exact ⟨(x, r), ⟨hrIoo.1, (closedBall_subset_ball hr_lt_η).trans hηU,
            hx.1.2 r ⟨hrIoo.1, hr_lt_M⟩, hfreq⟩,
            hrIoo.2.le.trans (min_le_left _ _), rfl⟩
        obtain ⟨u, hut, hu_cnt, hu_disj, hu_cov⟩ :=
          Vitali.exists_disjoint_covering_ae m (E M k) t (M + 1 : ℕ) Prod.snd Prod.fst
            (fun p ↦ closedBall p.1 p.2) (fun _ _ ↦ Subset.rfl) (fun p hp ↦ hp.2.2.1)
            (fun p hp ↦ ⟨p.1, ball_subset_interior_closedBall (mem_ball_self hp.1)⟩)
            (fun _ _ ↦ isClosed_closedBall) hf
        have : Countable u := hu_cnt.to_subtype
        calc ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * m (E M k)
            ≤ ENNReal.ofReal ((k : ℝ) + 1)⁻¹ *
                (m (E M k \ ⋃ p ∈ u, closedBall p.1 p.2) + m (⋃ p ∈ u, closedBall p.1 p.2)) := by
              gcongr
              exact (measure_mono (subset_sdiff_union _ _)).trans (measure_union_le _ _)
          _ ≤ ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * ∑' p : u, m (closedBall p.1.1 p.1.2) := by
              rw [hu_cov, zero_add]; gcongr; exact measure_biUnion_le m hu_cnt _
          _ = ∑' p : u, ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * m (closedBall p.1.1 p.1.2) :=
              ENNReal.tsum_mul_left.symm
          _ ≤ ∑' p : u, ρ (closedBall p.1.1 p.1.2) :=
              tsum_le_tsum fun p ↦ (hut p.2).2.2.2
          _ = ρ (⋃ p ∈ u, closedBall p.1 p.2) :=
              (measure_biUnion hu_cnt hu_disj fun _ _ ↦ isClosed_closedBall.measurableSet).symm
          _ ≤ ρ U := measure_mono (iUnion₂_subset fun p hp ↦ (hut hp).2.1)
          _ ≤ ε := hρU.le
      exact (mul_eq_zero.mp hmul0).resolve_left hk0
    have hae_notE : ∀ᵐ x ∂m, x ∉ ⋃ p : ℕ × ℕ, E p.1 p.2 := by
      rw [ae_iff]
      convert measure_iUnion_null (fun p : ℕ × ℕ ↦ hE_null p.1 p.2) using 2
      ext x; simp
    filter_upwards [hae_notE, m.support_mem_ae] with x hx_notE hx_supp hxU hxT
    have hxTₙ : x ∈ Tₙ := ⟨hxT, hxU⟩
    obtain ⟨C, R, hR, hdoub_cb⟩ := hm.closedBall_two_mul_le x
    obtain ⟨M₁, hM₁⟩ := exists_nat_ge ((C : ℝ) * (C : ℝ))
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (2 / R)
    let M : ℕ := max M₁ M₂
    have hxD : x ∈ D M := by
      refine ⟨hxTₙ, fun r ⟨hr0, hrM⟩ ↦ ?_⟩
      have hM_inv_le : ((M : ℝ) + 1)⁻¹ ≤ R / 2 := by
        have hM2_le : (M₂ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right M₁ M₂
        have hposM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        rw [inv_le_iff_one_le_mul₀ hposM]
        have := (div_lt_iff₀ hR).mp (lt_of_lt_of_le hM₂ hM2_le)
        linarith
      have h1 := hdoub_cb (2 * r) ⟨by linarith, by linarith⟩
      have h2 := hdoub_cb r ⟨hr0, by linarith⟩
      have hC2_le : (C : ℝ≥0∞) * (C : ℝ≥0∞) ≤ ((M + 1 : ℕ) : ℝ≥0∞) := by
        have hreal : (C : ℝ) * (C : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
          have : (M₁ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left M₁ M₂
          push_cast; linarith
        have := ENNReal.ofReal_le_ofReal hreal
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_natCast] at this
        exact this
      calc m (closedBall x (3 * r))
          ≤ m (closedBall x (2 * (2 * r))) :=
            measure_mono (closedBall_subset_closedBall (by linarith))
        _ ≤ (C : ℝ≥0∞) * m (closedBall x (2 * r)) := h1
        _ ≤ (C : ℝ≥0∞) * ((C : ℝ≥0∞) * m (closedBall x r)) := mul_le_mul_right h2 _
        _ = ((C : ℝ≥0∞) * (C : ℝ≥0∞)) * m (closedBall x r) := (mul_assoc _ _ _).symm
        _ ≤ ((M + 1 : ℕ) : ℝ≥0∞) * m (closedBall x r) := mul_le_mul_left hC2_le _
    have hcb_zero : Tendsto (fun r : ℝ ↦ ρ (closedBall x r) / m (closedBall x r))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hε.ne'
      have hnot : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
          ρ (closedBall x r) < ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * m (closedBall x r) := by
        have h : x ∉ E M k := fun hE ↦ hx_notE (mem_iUnion.mpr ⟨(M, k), hE⟩)
        simpa only [E, mem_ofPred_eq, hxD, true_and, Filter.not_frequently, not_le] using h
      filter_upwards [hnot] with r hr
      have hk1 : ENNReal.ofReal ((k : ℝ) + 1)⁻¹ = ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]; push_cast; rfl
      have hkle : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ((k : ℕ) : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ k)
      exact (ENNReal.div_le_of_le_mul hr.le).trans ((hk1 ▸ hkle).trans hk.le)
    have hupper : Tendsto (fun r : ℝ ↦ (C : ℝ≥0∞) * (ρ (closedBall x r) / m (closedBall x r)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hcb_zero (Or.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    obtain ⟨V, hxV, hV_open, hV_fin⟩ := m.exists_isOpen_measure_lt_top x
    obtain ⟨rV, hrV, hballV⟩ := Metric.isOpen_iff.mp hV_open x hxV
    filter_upwards [Ioo_mem_nhdsGT (lt_min (mul_pos zero_lt_two hR) hrV)] with r ⟨hr0, hrmin⟩
    have hr2R : r < 2 * R := lt_of_lt_of_le hrmin (min_le_left _ _)
    have hrrV : r < rV := lt_of_lt_of_le hrmin (min_le_right _ _)
    have hball_pos : 0 < m (ball x r) :=
      (Measure.mem_support_iff_forall x).mp hx_supp _ (ball_mem_nhds x hr0)
    have hcb_pos : 0 < m (closedBall x r) :=
      lt_of_lt_of_le hball_pos (measure_mono ball_subset_closedBall)
    have hcb_fin : m (closedBall x r) ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono ((closedBall_subset_ball hrrV).trans hballV)) hV_fin).ne
    have hball_fin : m (ball x r) ≠ ∞ :=
      ne_top_of_le_ne_top hcb_fin (measure_mono ball_subset_closedBall)
    have hdoub_b : m (closedBall x r) ≤ (C : ℝ≥0∞) * m (ball x r) := by
      have h2 := hdoub_cb (r / 2) ⟨half_pos hr0, by linarith⟩
      rw [show (2 : ℝ) * (r / 2) = r by ring] at h2
      exact h2.trans (mul_le_mul_right (measure_mono (closedBall_subset_ball (by linarith))) _)
    rw [ENNReal.div_le_iff hball_pos.ne' hball_fin, div_eq_mul_inv, mul_right_comm, ← mul_assoc,
      ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hcb_pos.ne') (Or.inl hcb_fin)]
    calc ρ (ball x r) * m (closedBall x r)
        ≤ ρ (closedBall x r) * ((C : ℝ≥0∞) * m (ball x r)) :=
          mul_le_mul' (measure_mono ball_subset_closedBall) hdoub_b
      _ = (C : ℝ≥0∞) * m (ball x r) * ρ (closedBall x r) := by ring
  have h_all_tail : ∀ᵐ x ∂μ, ∀ N : ℕ, f x < ((N + 2 : ℕ) : ℝ≥0∞) →
      Tendsto (fun r : ℝ ↦ (μ.restrict {y : X | ((N + 2 : ℕ) : ℝ≥0∞) ≤ f y}) (ball x r) /
        m (ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [ae_all_iff]
    intro N
    have hT_meas : MeasurableSet {y : X | f y < ((N + 2 : ℕ) : ℝ≥0∞)} :=
      measurableSet_lt hf_meas measurable_const
    have hρT : (μ.restrict {y : X | ((N + 2 : ℕ) : ℝ≥0∞) ≤ f y})
        {y : X | f y < ((N + 2 : ℕ) : ℝ≥0∞)} = 0 := by
      rw [Measure.restrict_apply hT_meas]
      have hemp : {y : X | f y < ((N + 2 : ℕ) : ℝ≥0∞)} ∩
          {y : X | ((N + 2 : ℕ) : ℝ≥0∞) ≤ f y} = ∅ := by
        ext y
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
        exact fun h ↦ h
      rw [hemp, measure_empty]
    exact hμm.ae_le (h_zero_ratio _ hT_meas hρT)
  have hf_pos : ∀ᵐ x ∂μ, 0 < f x := by
    have h0_meas : MeasurableSet {x : X | f x = 0} := hf_meas (measurableSet_singleton 0)
    have h0 : μ {x | f x = 0} = 0 := by
      rw [← hwd, withDensity_apply _ h0_meas]
      exact setLIntegral_eq_zero h0_meas fun x hx ↦ hx
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ nonpos_iff_eq_zero.mp (not_lt.mp hx)) h0
  have hf_lt_top : ∀ᵐ x ∂μ, f x < ∞ := hμm.ae_le (Measure.rnDeriv_lt_top μ m)
  let aSeq : ℕ → ℝ≥0∞ := fun n ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  let bSeq : ℕ → ℝ≥0∞ := fun n ↦ ((n + 2 : ℕ) : ℝ≥0∞)
  let S : ℕ → Set X := fun n ↦ {y : X | aSeq n < f y ∧ f y < bSeq n}
  have h_all_dens : ∀ᵐ x ∂μ, ∀ n : ℕ, x ∈ S n →
      Tendsto (fun r : ℝ ↦ m (S n ∩ ball x r) / m (ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [ae_all_iff]; intro n; exact hμm.ae_le (ae_tendsto_openBall_density hm (S n))
  filter_upwards [hf_pos, hf_lt_top, h_all_dens, h_all_tail, hμm.ae_le m.support_mem_ae]
    with x hfx0 hfxtop hxdens hxtail hxsupp
  obtain ⟨n₁, hn₁⟩ := ENNReal.exists_inv_nat_lt hfx0.ne'
  obtain ⟨n₂, hn₂⟩ := ENNReal.exists_nat_gt hfxtop.ne
  let n : ℕ := max n₁ n₂
  have ha_lt : aSeq n < f x := by
    dsimp only [aSeq]
    refine lt_of_le_of_lt ?_ hn₁
    gcongr; have := le_max_left n₁ n₂; omega
  have hb_gt : f x < bSeq n := by
    dsimp only [bSeq]
    refine lt_of_lt_of_le hn₂ ?_
    exact_mod_cast (show n₂ ≤ n + 2 by have := le_max_right n₁ n₂; omega)
  have ha_pos : 0 < aSeq n := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hb_top : bSeq n < ∞ := ENNReal.natCast_lt_top _
  have hb_pos : 0 < bSeq n := by dsimp only [bSeq]; positivity
  refine ⟨aSeq n, bSeq n, ha_pos, ha_lt.trans hb_gt, hb_top, ⟨ha_lt, hb_gt⟩,
    hxdens n ⟨ha_lt, hb_gt⟩, ?_⟩
  have htail_ev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      (μ.restrict {y : X | bSeq n ≤ f y}) (ball x r) / m (ball x r) < bSeq n :=
    (hxtail n hb_gt).eventually (Iio_mem_nhds hb_pos)
  obtain ⟨V, hxV, hV_open, hV_fin⟩ := m.exists_isOpen_measure_lt_top x
  obtain ⟨rV, hrV, hballV⟩ := Metric.isOpen_iff.mp hV_open x hxV
  filter_upwards [htail_ev, Ioo_mem_nhdsGT hrV] with r htail ⟨hr0, hrrV⟩
  have hm_pos : 0 < m (ball x r) :=
    (Measure.mem_support_iff_forall x).mp hxsupp _ (ball_mem_nhds x hr0)
  have hm_fin : m (ball x r) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono ((ball_subset_ball hrrV.le).trans hballV)) hV_fin).ne
  have htail_le : (μ.restrict {y : X | bSeq n ≤ f y}) (ball x r) ≤ bSeq n * m (ball x r) :=
    ((ENNReal.div_lt_iff (Or.inl hm_pos.ne') (Or.inl hm_fin)).mp htail).le
  have hlt_meas : MeasurableSet {y : X | f y < bSeq n} := measurableSet_lt hf_meas measurable_const
  have hcompl_eq : {y : X | f y < bSeq n}ᶜ = {y : X | bSeq n ≤ f y} := by
    ext y; simp [not_lt]
  have hsplit : μ (ball x r) =
      μ (ball x r ∩ {y : X | f y < bSeq n}) + μ (ball x r ∩ {y : X | bSeq n ≤ f y}) := by
    have h := measure_inter_add_sdiff (μ := μ) (ball x r) hlt_meas
    rw [Set.sdiff_eq, hcompl_eq] at h
    exact h.symm
  have hpart1 : μ (ball x r ∩ {y : X | f y < bSeq n}) ≤ bSeq n * m (ball x r) := by
    rw [← hwd, withDensity_apply _ (isOpen_ball.measurableSet.inter hlt_meas)]
    calc ∫⁻ y in ball x r ∩ {y : X | f y < bSeq n}, f y ∂m
        ≤ ∫⁻ _ in ball x r ∩ {y : X | f y < bSeq n}, bSeq n ∂m :=
          setLIntegral_mono' (isOpen_ball.measurableSet.inter hlt_meas) fun y hy ↦ hy.2.le
      _ = bSeq n * m (ball x r ∩ {y : X | f y < bSeq n}) := by rw [setLIntegral_const]
      _ ≤ bSeq n * m (ball x r) := mul_le_mul_right (measure_mono inter_subset_left) _
  have hpart2 : μ (ball x r ∩ {y : X | bSeq n ≤ f y}) ≤ bSeq n * m (ball x r) := by
    rwa [Measure.restrict_apply isOpen_ball.measurableSet] at htail_le
  rw [hsplit]
  calc μ (ball x r ∩ {y : X | f y < bSeq n}) + μ (ball x r ∩ {y : X | bSeq n ≤ f y})
      ≤ bSeq n * m (ball x r) + bSeq n * m (ball x r) := add_le_add hpart1 hpart2
    _ = (2 * bSeq n) * m (ball x r) := by ring

/-- **Absolutely continuous measures w.r.t. locally doubling measures are asymptotically doubling**:
if `m` is a locally finite locally doubling Borel measure on a separable pseudometric space and
`μ ≪ m` is a finite measure, then `IsAsymptoticallyDoubling μ`. -/
theorem isAsymptoticallyDoubling_of_ac_locallyDoubling
    {m : Measure X} [IsLocallyFiniteMeasure m] (hm : IsLocallyDoublingMeasure m)
    {μ : Measure X} [IsFiniteMeasure μ] (hμm : μ ≪ m) :
    IsAsymptoticallyDoubling μ := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : SigmaFinite m := inferInstance
  set f : X → ℝ≥0∞ := μ.rnDeriv m
  have hwd : m.withDensity f = μ := Measure.withDensity_rnDeriv_eq μ m hμm
  rw [isAsymptoticallyDoubling_iff_ae_exists]
  filter_upwards [ae_eventually_ball_bounds_of_ac_locallyDoubling hm hμm,
    hμm.ae_le m.support_mem_ae] with x ⟨a, b, ha0, hab, hbtop, hxS, hxdens, hμ_upper⟩ hxsupp
  set S : Set X := {y : X | a < f y ∧ f y < b}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const (Measure.measurable_rnDeriv μ m)).inter
      (measurableSet_lt (Measure.measurable_rnDeriv μ m) measurable_const)
  have hμ_lower : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), (a / 2) * m (ball x r) ≤ μ (ball x r) := by
    have hhalf_lt : (2⁻¹ : ℝ≥0∞) < 1 := by
      rw [ENNReal.inv_lt_one]; exact ENNReal.one_lt_two
    have hev_dens := hxdens.eventually (Ioi_mem_nhds hhalf_lt)
    obtain ⟨V, hxV, hV_open, hV_fin⟩ := m.exists_isOpen_measure_lt_top x
    obtain ⟨rV, hrV, hballV⟩ := Metric.isOpen_iff.mp hV_open x hxV
    filter_upwards [hev_dens, Ioo_mem_nhdsGT hrV] with r hdens ⟨hr0, hrrV⟩
    have hm_pos : 0 < m (ball x r) :=
      (Measure.mem_support_iff_forall x).mp hxsupp _ (ball_mem_nhds x hr0)
    have hm_fin : m (ball x r) ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono ((ball_subset_ball hrrV.le).trans hballV)) hV_fin).ne
    have hS_ge : (2⁻¹ : ℝ≥0∞) * m (ball x r) ≤ m (S ∩ ball x r) :=
      ((ENNReal.lt_div_iff_mul_lt (Or.inl hm_pos.ne') (Or.inl hm_fin)).mp hdens).le
    calc (a / 2) * m (ball x r)
        = a * ((2⁻¹ : ℝ≥0∞) * m (ball x r)) := by rw [div_eq_mul_inv, mul_assoc]
      _ ≤ a * m (S ∩ ball x r) := mul_le_mul_right hS_ge _
      _ = ∫⁻ _ in S ∩ ball x r, a ∂m := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in S ∩ ball x r, f y ∂m :=
          setLIntegral_mono' (hS_meas.inter isOpen_ball.measurableSet) fun y hy ↦ hy.1.1.le
      _ = μ (S ∩ ball x r) := by
          rw [← hwd, withDensity_apply _ (hS_meas.inter isOpen_ball.measurableSet)]
      _ ≤ μ (ball x r) := measure_mono inter_subset_right
  have hev_both : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      (a / 2) * m (ball x r) ≤ μ (ball x r) ∧ μ (ball x r) ≤ (2 * b) * m (ball x r) :=
    hμ_lower.and hμ_upper
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev_both
  obtain ⟨R, hR, C, hC, hdoub⟩ := hm x
  let r₀ : ℝ := min (r₁ / 4) (R / 5)
  have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
  have ha_ne : a ≠ 0 := ha0.ne'
  have ha_top : a ≠ ∞ := (hab.trans hbtop).ne
  let K_enn : ℝ≥0∞ := (2 * b) * (ENNReal.ofReal C * ENNReal.ofReal C) * (a / 2)⁻¹
  have hK_ne_top : K_enn ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hbtop.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) ?_
    exact ENNReal.inv_ne_top.mpr (ENNReal.div_pos ha_ne (by norm_num)).ne'
  let K : ℝ≥0 := K_enn.toNNReal
  have hK_eq : (K : ℝ≥0∞) = K_enn := ENNReal.coe_toNNReal hK_ne_top
  refine ⟨?_, K, r₀, hr₀, fun r ⟨hr_pos, hr_lt⟩ ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hr₁] with r ⟨hr0, hrr1⟩
    have hlow := (hr₁_sub ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hrr1,
      hr0⟩).1
    have hm_pos : 0 < m (ball x r) :=
      (Measure.mem_support_iff_forall x).mp hxsupp _ (ball_mem_nhds x hr0)
    have ha2_pos : (0 : ℝ≥0∞) < a / 2 := ENNReal.div_pos ha_ne (by norm_num)
    refine ⟨lt_of_lt_of_le (ENNReal.mul_pos ha2_pos.ne' hm_pos.ne')
      (hlow.trans (measure_mono ball_subset_closedBall)), measure_lt_top μ _⟩
  · have h3r_lt : 3 * r < r₁ := by
      have : r < r₁ / 4 := lt_of_lt_of_le hr_lt (min_le_left _ _)
      linarith
    have hr_lt_r1 : r < r₁ := by linarith
    have h4r_lt_R : 4 * r < R := by
      have : r < R / 5 := lt_of_lt_of_le hr_lt (min_le_right _ _)
      linarith
    have hup : μ (ball x (3 * r)) ≤ (2 * b) * m (ball x (3 * r)) :=
      (hr₁_sub (a := 3 * r) ⟨by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; exact h3r_lt,
        mem_Ioi.mpr (by linarith)⟩).2
    have hlo : (a / 2) * m (ball x r) ≤ μ (ball x r) :=
      (hr₁_sub (a := r) ⟨by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_lt_r1,
        hr_pos⟩).1
    have hd1 : m (ball x (2 * (2 * r))) ≤ ENNReal.ofReal C * m (ball x (2 * r)) :=
      hdoub x (2 * r) (by linarith) (ball_subset_ball (by linarith))
    have hd2 : m (ball x (2 * r)) ≤ ENNReal.ofReal C * m (ball x r) :=
      hdoub x r hr_pos (ball_subset_ball (by linarith))
    have hm_3r : m (ball x (3 * r)) ≤ (ENNReal.ofReal C * ENNReal.ofReal C) * m (ball x r) := by
      calc m (ball x (3 * r))
          ≤ m (ball x (2 * (2 * r))) := measure_mono (ball_subset_ball (by linarith))
        _ ≤ ENNReal.ofReal C * m (ball x (2 * r)) := hd1
        _ ≤ ENNReal.ofReal C * (ENNReal.ofReal C * m (ball x r)) := mul_le_mul_right hd2 _
        _ = (ENNReal.ofReal C * ENNReal.ofReal C) * m (ball x r) := (mul_assoc _ _ _).symm
    have hm_le_μ : m (ball x r) ≤ (a / 2)⁻¹ * μ (ball x r) := by
      have ha2_ne : a / 2 ≠ 0 := (ENNReal.div_pos ha_ne (by norm_num)).ne'
      have ha2_top : a / 2 ≠ ∞ := ENNReal.div_ne_top ha_top (by norm_num)
      calc m (ball x r) = (a / 2)⁻¹ * ((a / 2) * m (ball x r)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel ha2_ne ha2_top, one_mul]
        _ ≤ (a / 2)⁻¹ * μ (ball x r) := mul_le_mul_right hlo _
    rw [hK_eq]
    calc μ (closedBall x (2 * r))
        ≤ μ (ball x (3 * r)) := measure_mono (closedBall_subset_ball (by linarith))
      _ ≤ (2 * b) * m (ball x (3 * r)) := hup
      _ ≤ (2 * b) * ((ENNReal.ofReal C * ENNReal.ofReal C) * m (ball x r)) :=
          mul_le_mul_right hm_3r _
      _ ≤ (2 * b) * ((ENNReal.ofReal C * ENNReal.ofReal C) * ((a / 2)⁻¹ * μ (ball x r))) :=
          mul_le_mul_right (mul_le_mul_right hm_le_μ _) _
      _ = K_enn * μ (ball x r) := by dsimp only [K_enn]; ring
      _ ≤ K_enn * μ (closedBall x r) := mul_le_mul_right (measure_mono ball_subset_closedBall) _

/-- **Proposition `prop:doublingtoDS`**: If `m` is a locally finite, locally doubling, atomless
Borel measure on a separable pseudometric space `(X, d)`, then every probability measure `μ ≪ m`
is densely scattered (`IsDenselyScattered μ`). -/
theorem isDenselyScattered_of_ac_locallyDoubling
    {m : Measure X} [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hm : IsLocallyDoublingMeasure m) {μ : Measure X} [IsProbabilityMeasure μ] (hμm : μ ≪ m) :
    IsDenselyScattered μ := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : SigmaFinite m := inferInstance
  have hμ_noAtoms : NullSingletonClass μ := ⟨fun x ↦ hμm (measure_singleton x)⟩
  set f : X → ℝ≥0∞ := μ.rnDeriv m
  have hwd : m.withDensity f = μ := Measure.withDensity_rnDeriv_eq μ m hμm
  refine ⟨inferInstance, hμ_noAtoms, isAsymptoticallyDoubling_of_ac_locallyDoubling hm hμm, ?_⟩
  filter_upwards [ae_eventually_ball_bounds_of_ac_locallyDoubling hm hμm,
    hμm.ae_le m.support_mem_ae] with x ⟨a, b, ha0, hab, hbtop, hxS, hxdens, hμ_upper⟩ hxsupp
  set S : Set X := {y : X | a < f y ∧ f y < b}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const (Measure.measurable_rnDeriv μ m)).inter
      (measurableSet_lt (Measure.measurable_rnDeriv μ m) measurable_const)
  intro γ hγ hγ0 k hk
  have hγ' := mem_geodesicPaths_iff.mp hγ
  obtain ⟨R, hR, C, hC, hdoub⟩ := hm x
  have hC_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    obtain ⟨V, hxV, hV_open, hV_fin⟩ := m.exists_isOpen_measure_lt_top x
    obtain ⟨rV, hrV, hballV⟩ := Metric.isOpen_iff.mp hV_open x hxV
    let r' : ℝ := min (R / 4) (rV / 2)
    have hr'_pos : 0 < r' := lt_min (by positivity) (by positivity)
    have hr'_lt_rV : r' < rV := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrV)
    have hm_pos : 0 < m (ball x r') :=
      (Measure.mem_support_iff_forall x).mp hxsupp _ (ball_mem_nhds x hr'_pos)
    have hm_fin : m (ball x r') ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono ((ball_subset_ball hr'_lt_rV.le).trans hballV)) hV_fin).ne
    have hd : m (ball x (2 * r')) ≤ ENNReal.ofReal C * m (ball x r') :=
      hdoub x r' hr'_pos (ball_subset_ball (by have := min_le_left (R / 4) (rV / 2); linarith))
    have hle : 1 * m (ball x r') ≤ ENNReal.ofReal C * m (ball x r') := by
      rw [one_mul]; exact (measure_mono (ball_subset_ball (by linarith))).trans hd
    exact (ENNReal.mul_le_mul_iff_left hm_pos.ne' hm_fin).mp hle
  let d : ℝ := dist (γ 0) (γ 1)
  have hd_nn : 0 ≤ d := dist_nonneg
  have hdk_pos : 0 < d + k := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * d + k) / k)
  have hpow_ge : 2 * d + k ≤ ((2 : ℝ) ^ M) * k := by
    have h1 : (2 * d + k) / k < (M : ℝ) := hM
    have h2 : (M : ℝ) ≤ (2 : ℝ) ^ M := by
      have : M < 2 ^ M := Nat.lt_two_pow_self
      exact_mod_cast this.le
    have := (div_le_iff₀ hk).mp (h1.le.trans h2)
    linarith
  have hiter_doub : ∀ (j : ℕ) (y : X) (ρ : ℝ), 0 < ρ →
      ball y (((2 : ℝ) ^ j) * ρ) ⊆ ball x R →
      m (ball y (((2 : ℝ) ^ j) * ρ)) ≤ (ENNReal.ofReal C) ^ j * m (ball y ρ) := by
    intro j
    induction j with
    | zero => intro y ρ _ _; simp
    | succ j ih =>
      intro y ρ hρ hsub
      have hpow_eq : (2 : ℝ) ^ (j + 1) * ρ = 2 * ((2 : ℝ) ^ j * ρ) := by rw [pow_succ']; ring
      rw [hpow_eq] at hsub ⊢
      have h1 := hdoub y ((2 : ℝ) ^ j * ρ) (mul_pos (by positivity) hρ) hsub
      have hsub' : ball y ((2 : ℝ) ^ j * ρ) ⊆ ball x R :=
        (ball_subset_ball (by
          have : 0 < (2 : ℝ) ^ j * ρ := mul_pos (by positivity) hρ; linarith)).trans hsub
      have h2 := ih y ρ hρ hsub'
      calc m (ball y (2 * ((2 : ℝ) ^ j * ρ)))
          ≤ ENNReal.ofReal C * m (ball y ((2 : ℝ) ^ j * ρ)) := h1
        _ ≤ ENNReal.ofReal C * ((ENNReal.ofReal C) ^ j * m (ball y ρ)) := mul_le_mul_right h2 _
        _ = (ENNReal.ofReal C) ^ (j + 1) * m (ball y ρ) := by rw [← mul_assoc, pow_succ']
  set CM : ℝ≥0∞ := (ENNReal.ofReal C) ^ M
  have hCM_pos : 0 < CM := ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hC) M
  have hCM_ne_top : CM ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hc₀_pos : 0 < (CM⁻¹ / 2 : ℝ≥0∞) :=
    ENNReal.div_pos (ENNReal.inv_ne_zero.mpr hCM_ne_top) (by norm_num)
  have h_one_sub_lt : 1 - CM⁻¹ / 2 < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc₀_pos.ne'
  have h_dens_ev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 1 - CM⁻¹ / 2 < m (S ∩ ball x r) / m (ball x r) :=
    hxdens.eventually (Ioi_mem_nhds h_one_sub_lt)
  obtain ⟨V, hxV, hV_open, hV_fin⟩ := m.exists_isOpen_measure_lt_top x
  obtain ⟨rV, hrV, hballV⟩ := Metric.isOpen_iff.mp hV_open x hxV
  let r_max : ℝ := min (d + k) (min rV (R * (d + k) / (d + ((2 : ℝ) ^ M) * k + 1)))
  have hr_max_pos : 0 < r_max := lt_min hdk_pos (lt_min hrV (by positivity))
  have h_const_pos : (0 : ℝ≥0∞) < a * (CM⁻¹ / 2) / (2 * b) := by
    have hnum_ne : a * (CM⁻¹ / 2) ≠ 0 := mul_ne_zero ha0.ne' hc₀_pos.ne'
    have hden_top : 2 * b ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hbtop.ne
    exact ENNReal.div_pos hnum_ne hden_top
  refine lt_of_lt_of_le h_const_pos (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [h_dens_ev, hμ_upper, Ioo_mem_nhdsGT hr_max_pos] with r hr_dens hr_μup ⟨hr0, hr_lt⟩
  have hr_lt_dk : r < d + k := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr_lt_rV : r < rV := lt_of_lt_of_le hr_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hr_lt_R : r < R * (d + k) / (d + ((2 : ℝ) ^ M) * k + 1) :=
    lt_of_lt_of_le hr_lt ((min_le_right _ _).trans (min_le_right _ _))
  let tval : ℝ := r / (d + k)
  have ht_pos : 0 < tval := div_pos hr0 hdk_pos
  have ht_le1 : tval ≤ 1 := (div_le_one hdk_pos).mpr hr_lt_dk.le
  let t : I := ⟨tval, ⟨ht_pos.le, ht_le1⟩⟩
  have hdist_γt_x : dist (γ t) x = tval * d := by
    rw [← hγ0, hγ' t 0]
    simp only [Set.Icc.coe_zero, sub_zero, abs_of_nonneg ht_pos.le, d, t]
  have htk_sum : tval * d + tval * k = r := by
    dsimp only [tval]; field_simp [hdk_pos.ne']
  have hball_sub_cone : ball (γ t) (tval * k) ⊆ geodesicCone γ k ∩ ball x r := by
    intro y hy
    refine ⟨ball_subset_geodesicCone γ k t hy, ?_⟩
    rw [mem_ball] at hy ⊢
    calc dist y x ≤ dist y (γ t) + dist (γ t) x := dist_triangle _ _ _
      _ < tval * k + tval * d := by rw [hdist_γt_x]; linarith
      _ = r := by linarith
  have hball_x_sub : ball x r ⊆ ball (γ t) (((2 : ℝ) ^ M) * (tval * k)) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    calc dist y (γ t) ≤ dist y x + dist x (γ t) := dist_triangle _ _ _
      _ = dist y x + dist (γ t) x := by rw [dist_comm x (γ t)]
      _ < r + tval * d := by rw [hdist_γt_x]; linarith
      _ = tval * (2 * d + k) := by linarith
      _ ≤ tval * (((2 : ℝ) ^ M) * k) := mul_le_mul_of_nonneg_left hpow_ge ht_pos.le
      _ = ((2 : ℝ) ^ M) * (tval * k) := by ring
  have hbig_sub_R : ball (γ t) (((2 : ℝ) ^ M) * (tval * k)) ⊆ ball x R := by
    intro y hy
    rw [mem_ball] at hy ⊢
    have hdenom_pos : 0 < d + ((2 : ℝ) ^ M) * k + 1 := by positivity
    have hr_bound : r * (d + ((2 : ℝ) ^ M) * k + 1) < R * (d + k) :=
      (lt_div_iff₀ hdenom_pos).mp hr_lt_R
    have hsum_lt_R : tval * d + ((2 : ℝ) ^ M) * (tval * k) < R := by
      have hrew : tval * d + ((2 : ℝ) ^ M) * (tval * k) =
          r * (d + ((2 : ℝ) ^ M) * k) / (d + k) := by
        dsimp only [tval]; field_simp [hdk_pos.ne']
      rw [hrew, div_lt_iff₀ hdk_pos]
      nlinarith
    calc dist y x ≤ dist y (γ t) + dist (γ t) x := dist_triangle _ _ _
      _ < ((2 : ℝ) ^ M) * (tval * k) + tval * d := by rw [hdist_γt_x]; linarith
      _ < R := by linarith
  have hm_pos : 0 < m (ball x r) :=
    (Measure.mem_support_iff_forall x).mp hxsupp _ (ball_mem_nhds x hr0)
  have hm_fin : m (ball x r) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono ((ball_subset_ball hr_lt_rV.le).trans hballV)) hV_fin).ne
  have hm_small_ge : CM⁻¹ * m (ball x r) ≤ m (ball (γ t) (tval * k)) := by
    have hdM := hiter_doub M (γ t) (tval * k) (mul_pos ht_pos hk) hbig_sub_R
    have hle : m (ball x r) ≤ CM * m (ball (γ t) (tval * k)) :=
      (measure_mono hball_x_sub).trans hdM
    calc CM⁻¹ * m (ball x r)
        ≤ CM⁻¹ * (CM * m (ball (γ t) (tval * k))) := mul_le_mul_right hle _
      _ = m (ball (γ t) (tval * k)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hCM_pos.ne' hCM_ne_top, one_mul]
  have hm_Sc_le : m (Sᶜ ∩ ball x r) ≤ (CM⁻¹ / 2) * m (ball x r) := by
    have hpart := measure_inter_add_sdiff (μ := m) (ball x r) hS_meas
    rw [inter_comm (ball x r) S, Set.sdiff_eq, inter_comm (ball x r) Sᶜ] at hpart
    have hS_gt : (1 - CM⁻¹ / 2) * m (ball x r) < m (S ∩ ball x r) :=
      (ENNReal.lt_div_iff_mul_lt (Or.inl hm_pos.ne') (Or.inl hm_fin)).mp hr_dens
    have hadd_eq : (1 - CM⁻¹ / 2) * m (ball x r) + (CM⁻¹ / 2) * m (ball x r) = m (ball x r) := by
      have hle1 : CM⁻¹ / 2 ≤ 1 := by
        have hCM1 : 1 ≤ CM := one_le_pow₀ hC_ge1
        calc CM⁻¹ / 2 ≤ CM⁻¹ := ENNReal.div_le_of_le_mul (by
              calc CM⁻¹ = CM⁻¹ * 1 := (mul_one _).symm
                _ ≤ CM⁻¹ * 2 := mul_le_mul_right (by norm_num) _)
          _ ≤ 1 := ENNReal.inv_le_one.mpr hCM1
      rw [← add_mul, tsub_add_cancel_of_le hle1, one_mul]
    by_contra hgt
    push Not at hgt
    have hsum_gt : m (ball x r) < m (S ∩ ball x r) + m (Sᶜ ∩ ball x r) := by
      rw [← hadd_eq]
      exact ENNReal.add_lt_add hS_gt hgt
    exact hsum_gt.ne hpart.symm
  have hm_S_small : (CM⁻¹ / 2) * m (ball x r) ≤ m (S ∩ ball (γ t) (tval * k)) := by
    have hpart_sm := measure_inter_add_sdiff (μ := m) (ball (γ t) (tval * k)) hS_meas
    rw [inter_comm _ S, Set.sdiff_eq, inter_comm _ Sᶜ] at hpart_sm
    have hsub_Sc : m (Sᶜ ∩ ball (γ t) (tval * k)) ≤ m (Sᶜ ∩ ball x r) :=
      measure_mono (inter_subset_inter_right Sᶜ (hball_sub_cone.trans inter_subset_right))
    have hhalf_add : (CM⁻¹ / 2) * m (ball x r) + (CM⁻¹ / 2) * m (ball x r) =
        CM⁻¹ * m (ball x r) := by
      rw [← add_mul, ENNReal.add_halves]
    have hle_sum : (CM⁻¹ / 2) * m (ball x r) + (CM⁻¹ / 2) * m (ball x r) ≤
        m (S ∩ ball (γ t) (tval * k)) + (CM⁻¹ / 2) * m (ball x r) := by
      rw [hhalf_add]
      calc CM⁻¹ * m (ball x r)
          ≤ m (ball (γ t) (tval * k)) := hm_small_ge
        _ = m (S ∩ ball (γ t) (tval * k)) + m (Sᶜ ∩ ball (γ t) (tval * k)) := hpart_sm.symm
        _ ≤ m (S ∩ ball (γ t) (tval * k)) + m (Sᶜ ∩ ball x r) := add_le_add_right hsub_Sc _
        _ ≤ m (S ∩ ball (γ t) (tval * k)) + (CM⁻¹ / 2) * m (ball x r) := add_le_add_right hm_Sc_le _
    have hfin_half : (CM⁻¹ / 2) * m (ball x r) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.div_ne_top (ENNReal.inv_ne_top.mpr hCM_pos.ne') (by norm_num))
        hm_fin
    exact (ENNReal.add_le_add_iff_right hfin_half).mp hle_sum
  have hμ_cone_ge : (a * (CM⁻¹ / 2)) * m (ball x r) ≤ μ (geodesicCone γ k ∩ ball x r) := by
    calc (a * (CM⁻¹ / 2)) * m (ball x r)
        = a * ((CM⁻¹ / 2) * m (ball x r)) := mul_assoc _ _ _
      _ ≤ a * m (S ∩ ball (γ t) (tval * k)) := mul_le_mul_right hm_S_small _
      _ = ∫⁻ _ in S ∩ ball (γ t) (tval * k), a ∂m := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in S ∩ ball (γ t) (tval * k), f y ∂m :=
          setLIntegral_mono' (hS_meas.inter isOpen_ball.measurableSet) fun y hy ↦ hy.1.1.le
      _ = μ (S ∩ ball (γ t) (tval * k)) := by
          rw [← hwd, withDensity_apply _ (hS_meas.inter isOpen_ball.measurableSet)]
      _ ≤ μ (ball (γ t) (tval * k)) := measure_mono inter_subset_right
      _ ≤ μ (geodesicCone γ k ∩ ball x r) := measure_mono hball_sub_cone
  have hμ_pos : 0 < μ (ball x r) :=
    lt_of_lt_of_le (ENNReal.mul_pos (mul_ne_zero ha0.ne' hc₀_pos.ne') hm_pos.ne')
      (hμ_cone_ge.trans (measure_mono inter_subset_right))
  have hμ_fin : μ (ball x r) ≠ ∞ := measure_ne_top μ _
  rw [ENNReal.le_div_iff_mul_le (Or.inl hμ_pos.ne') (Or.inl hμ_fin)]
  have h2b_pos : (2 * b) ≠ 0 := mul_ne_zero two_ne_zero (ha0.trans hab).ne'
  have h2b_top : (2 * b) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hbtop.ne
  calc a * (CM⁻¹ / 2) / (2 * b) * μ (ball x r)
      ≤ a * (CM⁻¹ / 2) / (2 * b) * ((2 * b) * m (ball x r)) := mul_le_mul_right hr_μup _
    _ = (a * (CM⁻¹ / 2)) * m (ball x r) := by
        rw [div_eq_mul_inv, mul_assoc (a * (CM⁻¹ / 2)), ← mul_assoc (2 * b)⁻¹,
          ENNReal.inv_mul_cancel h2b_pos h2b_top, one_mul]
    _ ≤ μ (geodesicCone γ k ∩ ball x r) := hμ_cone_ge

end DoublingToDS

/-- **Automatic atomlessness of locally doubling measures on nontrivial geodesic spaces**:
if `(X, d)` is a nontrivial geodesic metric space and `m` is a locally finite, locally doubling
Borel measure, then `m` has no atoms (`NullSingletonClass m`). -/
theorem IsLocallyDoublingMeasure.nullSingletonClass_of_isGeodesicSpace
    {X : Type*} [MetricSpace X] [IsGeodesicSpace X] [Nontrivial X]
    [MeasurableSpace X] [BorelSpace X]
    {m : Measure X} [IsLocallyFiniteMeasure m] (hm : IsLocallyDoublingMeasure m) :
    NullSingletonClass m := by
  refine ⟨fun x₀ ↦ ?_⟩
  obtain ⟨y, hy⟩ := exists_ne x₀
  let L : ℝ := dist x₀ y
  have hL_pos : 0 < L := dist_pos.mpr hy.symm
  obtain ⟨V, hxV, hV_open, hV_fin⟩ := m.exists_isOpen_measure_lt_top x₀
  obtain ⟨rV, hrV, hballV⟩ := Metric.isOpen_iff.mp hV_open x₀ hxV
  obtain ⟨R₁, hR₁, C, hC, hdoub⟩ := hm x₀
  let R : ℝ := min R₁ (min rV L)
  have hR_pos : 0 < R := lt_min hR₁ (lt_min hrV hL_pos)
  have hR_le_R₁ : R ≤ R₁ := min_le_left _ _
  have hR_le_rV : R ≤ rV := (min_le_right _ _).trans (min_le_left _ _)
  have hR_le_L : R ≤ L := (min_le_right _ _).trans (min_le_right _ _)
  have hm_ballR_lt : m (ball x₀ R) < ∞ :=
    lt_of_le_of_lt (measure_mono ((ball_subset_ball hR_le_rV).trans hballV)) hV_fin
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := IsGeodesicSpace.exists_mem_geodesicPaths x₀ y
  have hγ' := mem_geodesicPaths_iff.mp hγ
  let s : ℕ → ℝ := fun n ↦ R / (5 : ℝ) ^ (n + 2)
  have hs_pos : ∀ n, 0 < s n := fun n ↦ div_pos hR_pos (by positivity)
  have hs_lt_L : ∀ n, s n < L := fun n ↦ by
    have hpow : (25 : ℝ) ≤ (5 : ℝ) ^ (n + 2) := by
      have : (5 : ℝ) ^ 2 ≤ (5 : ℝ) ^ (n + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hle : s n ≤ R / 25 := div_le_div_of_nonneg_left hR_pos.le (by norm_num) hpow
    linarith
  let t : ℕ → I := fun n ↦
    ⟨s n / L, ⟨(div_pos (hs_pos n) hL_pos).le, (div_le_one hL_pos).mpr (hs_lt_L n).le⟩⟩
  let x : ℕ → X := fun n ↦ γ (t n)
  let r : ℕ → ℝ := fun n ↦ (2 / 3 : ℝ) * s n
  have hr_pos : ∀ n, 0 < r n := fun n ↦ mul_pos (by norm_num) (hs_pos n)
  have hdist_x : ∀ n, dist (x n) x₀ = s n := fun n ↦ by
    dsimp only [x]
    rw [← hγ0, hγ' (t n) 0, hγ0, hγ1]
    simp only [Set.Icc.coe_zero, sub_zero, abs_of_nonneg (t n).2.1, L, t]
    exact div_mul_cancel₀ _ hL_pos.ne'
  have hx₀_mem : ∀ n, x₀ ∈ ball (x n) (2 * r n) := fun n ↦ by
    rw [mem_ball, dist_comm, hdist_x n]
    dsimp only [r]; linarith [hs_pos n]
  have hsub_R : ∀ n, ball (x n) (2 * r n) ⊆ ball x₀ R := fun n z hz ↦ by
    rw [mem_ball] at hz ⊢
    have hs25 : s n ≤ R / 25 := by
      have hpow : (25 : ℝ) ≤ (5 : ℝ) ^ (n + 2) := by
        have : (5 : ℝ) ^ 2 ≤ (5 : ℝ) ^ (n + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      exact div_le_div_of_nonneg_left hR_pos.le (by norm_num) hpow
    have htri : dist z x₀ ≤ dist z (x n) + dist (x n) x₀ := dist_triangle _ _ _
    rw [hdist_x n] at htri
    dsimp only [r] at hz
    linarith
  have hdoub_n : ∀ n, m {x₀} ≤ ENNReal.ofReal C * m (ball (x n) (r n)) := fun n ↦
    (measure_mono (singleton_subset_iff.mpr (hx₀_mem n))).trans
      (hdoub (x n) (r n) (hr_pos n) ((hsub_R n).trans (ball_subset_ball hR_le_R₁)))
  have hpair_disj : Pairwise fun i j ↦ Disjoint (ball (x i) (r i)) (ball (x j) (r j)) := by
    have hdisj : ∀ {a b : ℕ}, a < b → Disjoint (ball (x a) (r a)) (ball (x b) (r b)) := by
      intro i j hlt
      rw [Set.disjoint_left]
      intro z hzi hzj
      rw [mem_ball] at hzi hzj
      have h1 : s i / 3 < dist z x₀ := by
        have htri : dist (x i) x₀ ≤ dist (x i) z + dist z x₀ := dist_triangle _ _ _
        rw [hdist_x i, dist_comm (x i) z] at htri
        dsimp only [r] at hzi
        linarith
      have h2 : dist z x₀ < (5 / 3 : ℝ) * s j := by
        have htri : dist z x₀ ≤ dist z (x j) + dist (x j) x₀ := dist_triangle _ _ _
        rw [hdist_x j] at htri
        dsimp only [r] at hzj
        linarith
      have h5s : (5 / 3 : ℝ) * s j ≤ s i / 3 := by
        have hpow : (5 : ℝ) ^ (i + 3) ≤ (5 : ℝ) ^ (j + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hsj : s j ≤ s i / 5 := by
          dsimp only [s]
          calc R / (5 : ℝ) ^ (j + 2) ≤ R / (5 : ℝ) ^ (i + 3) :=
                div_le_div_of_nonneg_left hR_pos.le (by positivity) hpow
            _ = (R / (5 : ℝ) ^ (i + 2)) / 5 := by rw [pow_succ]; ring
        linarith
      linarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hdisj hlt
    · exact (hdisj hlt).symm
  have hsum_lt : (∑' n : ℕ, m (ball (x n) (r n))) < ∞ := by
    have hsub_small : ∀ n, ball (x n) (r n) ⊆ ball x₀ R := fun n ↦
      (ball_subset_ball (by linarith [hr_pos n])).trans (hsub_R n)
    have heq : (∑' n : ℕ, m (ball (x n) (r n))) = m (⋃ n : ℕ, ball (x n) (r n)) :=
      (measure_iUnion hpair_disj (fun _ ↦ measurableSet_ball)).symm
    rw [heq]
    exact lt_of_le_of_lt (measure_mono (iUnion_subset hsub_small)) hm_ballR_lt
  have h_tend : Tendsto (fun n ↦ m (ball (x n) (r n))) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum_lt.ne
  have h_tend_mul : Tendsto (fun n ↦ ENNReal.ofReal C * m (ball (x n) (r n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h_tend (Or.inr ENNReal.ofReal_ne_top)
  have hm0 : m {x₀} ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds h_tend_mul
    (Eventually.of_forall hdoub_n)
  exact le_antisymm hm0 bot_le

end Papers.arxiv_2410_22567
