module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolei Cui, Yuebao Wang, "A Breiman's
   theorem for conditional dependent random vector and its applications to risk theory",
   arXiv:2404.17404, https://arxiv.org/abs/2404.17404. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.TailEquivalence
public import PaperLib.Probability.Kernel.RightIntervalDifferentiation
public import Papers.arxiv_2404_17404.SarmanovExamples

/-!
# Conditional Dependence Definitions, Boundedness, and Sarmanov Criterion

This module formalizes Definition 2.1 (`condTailRatio`, `condTailLim`, `HasCondTailLim`,
`IsCondDepWith`, `IsCondDep`), Remark 2.1(i) (`extendSupport`, `rem2_1_extend_off_support`),
Proposition 2.4 (`prop2_4_bddAbove`), and Proposition 2.1 (`prop2_1_sarmanov_isCondDepWith`) of
Zhaolei Cui and Yuebao Wang (`arXiv:2404.17404`).

## Main declarations

- `condTailRatio`, `condTailLim`, `HasCondTailLim`, `IsCondDepWith`, `IsCondDep`: right-interval
  conditional tail ratio, survival limit, and uniform conditional dependence (CD).
- `rightPosSupport_nonempty_of_ae_pos`, `isCondDepWith_iff_sSup`,
  `IsCondDepWith.congr_rightPosSupport`: support nonemptiness, supremum characterization, and
  support congruence.
- `extendSupport`, `rem2_1_extend_off_support`: Remark 2.1(i) measurable extension outside
  `rightPosSupport` by `1`.
- `prop2_4_bddAbove`: Proposition 2.4 boundedness of `s` on `rightPosSupport`.
- `prop2_1_sarmanov_isCondDepWith`, `prop2_1_sarmanov_isCondDepWith_of_eventuallyEq`,
  `prop2_1_unamended_counterexample`: repaired Proposition 2.1 (with uniform positive lower bound
  on `s`), eventually-constant-`φ₁` specialization (without uniform lower bound on `s`), and
  explicit Pareto–Exponential Sarmanov counterexample refuting unamended Proposition 2.1 when
  `inf_{y > 0} s(y) = 0`.

## Source correspondence

- `main.tex` (`arXiv:2404.17404`), lines 305–384 (Definition 2.1,
  Remark 2.1(i), Proposition 2.1) and lines 544–564 (Proposition 2.4).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2404_17404

/-! ### 1. Conditional Tail Ratios, Uniform CD, Remark 2.1(i), and Proposition 2.4 -/

section ConditionalDependenceDefs

/-- The empirical right-interval conditional tail ratio
`P(x < X, Y ∈ [y, y + t)) / P(Y ∈ [y, y + t))`. -/
def condTailRatio {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (x y t : ℝ) : ℝ :=
  P.real {ω | x < X ω ∧ Y ω ∈ Set.Ico y (y + t)} / P.real {ω | Y ω ∈ Set.Ico y (y + t)}

/-- Definitional unfolding of `condTailRatio`. -/
theorem condTailRatio_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (x y t : ℝ) :
    condTailRatio P X Y x y t =
      P.real {ω | x < X ω ∧ Y ω ∈ Set.Ico y (y + t)} /
        P.real {ω | Y ω ∈ Set.Ico y (y + t)} := (rfl)

/-- The conditional tail ratio is always nonnegative. -/
theorem condTailRatio_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (x y t : ℝ) : 0 ≤ condTailRatio P X Y x y t :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- On a finite measure space, the conditional tail ratio is at most `1`. -/
theorem condTailRatio_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X Y : Ω → ℝ) (x y t : ℝ) :
    condTailRatio P X Y x y t ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono (fun _ h ↦ h.2) (measure_ne_top P _)) measureReal_nonneg

/-- The right-interval conditional tail survival probability
`lim_{t ↓ 0} P(x < X, Y ∈ [y, y + t)) / P(Y ∈ [y, y + t))`. -/
def condTailLim {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (x y : ℝ) : ℝ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) (condTailRatio P X Y x y)

/-- Definitional unfolding of `condTailLim`. -/
theorem condTailLim_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (x y : ℝ) :
    condTailLim P X Y x y = Filter.limUnder (𝓝[>] (0 : ℝ)) (condTailRatio P X Y x y) := (rfl)

/-- Existence of the right-interval conditional tail limit as `t ↓ 0`. -/
def HasCondTailLim {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (x y : ℝ) : Prop :=
  ∃ L : ℝ, Tendsto (condTailRatio P X Y x y) (𝓝[>] (0 : ℝ)) (𝓝 L)

/-- Definitional unfolding of `HasCondTailLim`. -/
theorem hasCondTailLim_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (x y : ℝ) :
    HasCondTailLim P X Y x y ↔
      ∃ L : ℝ, Tendsto (condTailRatio P X Y x y) (𝓝[>] (0 : ℝ)) (𝓝 L) := Iff.rfl

/-- Characterization of `HasCondTailLim`. -/
@[simp, grind =]
theorem hasCondTailLim_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (x y : ℝ) :
    HasCondTailLim P X Y x y ↔
      ∃ L : ℝ, Tendsto (condTailRatio P X Y x y) (𝓝[>] (0 : ℝ)) (𝓝 L) := Iff.rfl

/-- When `HasCondTailLim P X Y x y` holds, `condTailRatio P X Y x y` converges to
`condTailLim P X Y x y` along `𝓝[>] 0`. -/
theorem HasCondTailLim.tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    {x y : ℝ} (h : HasCondTailLim P X Y x y) :
    Tendsto (condTailRatio P X Y x y) (𝓝[>] (0 : ℝ)) (𝓝 (condTailLim P X Y x y)) :=
  tendsto_nhds_limUnder h

lemma hasCondTailLim_and_eq_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {x y L : ℝ} (ht : Tendsto (condTailRatio P X Y x y) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    HasCondTailLim P X Y x y ∧ condTailLim P X Y x y = L :=
  ⟨⟨L, ht⟩, tendsto_nhds_unique (HasCondTailLim.tendsto ⟨L, ht⟩) ht⟩

/-- When `HasCondTailLim` holds, `condTailLim` is nonnegative. -/
theorem condTailLim_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    {x y : ℝ} (h : HasCondTailLim P X Y x y) : 0 ≤ condTailLim P X Y x y :=
  ge_of_tendsto h.tendsto (Eventually.of_forall fun t ↦ condTailRatio_nonneg P X Y x y t)

/-- On a finite measure space, when `HasCondTailLim` holds, `condTailLim` is at most `1`. -/
theorem condTailLim_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℝ} {x y : ℝ} (h : HasCondTailLim P X Y x y) : condTailLim P X Y x y ≤ 1 :=
  le_of_tendsto h.tendsto (Eventually.of_forall fun t ↦ condTailRatio_le_one P X Y x y t)

/-- **Uniform conditional dependence (CD)** of `(X, Y)` with modulating function `s : ℝ → ℝ`:
`s` is measurable and positive on `(0, ∞)`, `X` has an infinite right endpoint, all conditional
tail limits exist on `rightPosSupport (P.map Y)`, and
`condTailLim P X Y x y / ((1 - cdf (P.map X) x) * s y) → 1` as `x → +∞` uniformly over
`y ∈ rightPosSupport (P.map Y)`. -/
def IsCondDepWith {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (s : ℝ → ℝ) : Prop :=
  Measurable s ∧ (∀ y > 0, 0 < s y) ∧ HasInfiniteRightEndpoint (cdf (P.map X)) ∧
    (∀ x : ℝ, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y), HasCondTailLim P X Y x y) ∧
    ∀ ε > 0, ∀ᶠ x in atTop, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y),
      |condTailLim P X Y x y / ((1 - cdf (P.map X) x) * s y) - 1| ≤ ε

/-- Definitional unfolding of `IsCondDepWith`. -/
theorem isCondDepWith_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (s : ℝ → ℝ) :
    IsCondDepWith P X Y s ↔
      Measurable s ∧ (∀ y > 0, 0 < s y) ∧ HasInfiniteRightEndpoint (cdf (P.map X)) ∧
        (∀ x : ℝ, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y), HasCondTailLim P X Y x y) ∧
        ∀ ε > 0, ∀ᶠ x in atTop, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y),
          |condTailLim P X Y x y / ((1 - cdf (P.map X) x) * s y) - 1| ≤ ε := Iff.rfl

/-- Characterization of `IsCondDepWith`. -/
@[simp, grind =]
theorem isCondDepWith_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (s : ℝ → ℝ) :
    IsCondDepWith P X Y s ↔
      Measurable s ∧ (∀ y > 0, 0 < s y) ∧ HasInfiniteRightEndpoint (cdf (P.map X)) ∧
        (∀ x : ℝ, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y), HasCondTailLim P X Y x y) ∧
        ∀ ε > 0, ∀ᶠ x in atTop, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y),
          |condTailLim P X Y x y / ((1 - cdf (P.map X) x) * s y) - 1| ≤ ε := Iff.rfl

/-- Existence of a conditional dependence modulating function `s`. -/
def IsCondDep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  ∃ s : ℝ → ℝ, IsCondDepWith P X Y s

/-- Definitional unfolding of `IsCondDep`. -/
theorem isCondDep_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) :
    IsCondDep P X Y ↔ ∃ s : ℝ → ℝ, IsCondDepWith P X Y s := Iff.rfl

/-- Characterization of `IsCondDep`. -/
@[simp, grind =]
theorem isCondDep_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) :
    IsCondDep P X Y ↔ ∃ s : ℝ → ℝ, IsCondDepWith P X Y s := Iff.rfl

/-- For any probability law on `Ω` and a.e. positive random variable `Y`, the positive
right-interval support `rightPosSupport (P.map Y)` is nonempty. -/
theorem rightPosSupport_nonempty_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) :
    (ProbabilityTheory.rightPosSupport (P.map Y)).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h1 : (P.map Y) (Set.Ioi (0 : ℝ)) = 1 := by
    rw [Measure.map_apply_of_aemeasurable hY measurableSet_Ioi]
    exact (ae_mem_iff_measure_eq (hY.nullMeasurable measurableSet_Ioi)).mp hYpos |>.trans
      measure_univ
  have h0 : (P.map Y) (Set.Ioi (0 : ℝ)) = 0 := by
    have hdiff := ProbabilityTheory.measure_Ioi_diff_rightPosSupport_eq_zero (P.map Y)
    rwa [hne, Set.sdiff_empty] at hdiff
  exact one_ne_zero (h1.symm.trans h0)

/-- Supremum characterization of `IsCondDepWith`, including explicit boundedness above of the
supremum image so the totalized default `sSup = 0` on unbounded sets is guarded against. -/
theorem isCondDepWith_iff_sSup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (s : ℝ → ℝ) :
    IsCondDepWith P X Y s ↔
      Measurable s ∧ (∀ y > 0, 0 < s y) ∧ HasInfiniteRightEndpoint (cdf (P.map X)) ∧
        (∀ x : ℝ, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y), HasCondTailLim P X Y x y) ∧
        (∀ᶠ x in atTop, BddAbove
          ((fun y ↦ |condTailLim P X Y x y / ((1 - cdf (P.map X) x) * s y) - 1|) ''
            ProbabilityTheory.rightPosSupport (P.map Y))) ∧
        Tendsto (fun x ↦ sSup
          ((fun y ↦ |condTailLim P X Y x y / ((1 - cdf (P.map X) x) * s y) - 1|) ''
            ProbabilityTheory.rightPosSupport (P.map Y))) atTop (𝓝 0) := by
  let D := ProbabilityTheory.rightPosSupport (P.map Y)
  let err : ℝ → ℝ → ℝ := fun x y ↦
    |condTailLim P X Y x y / ((1 - cdf (P.map X) x) * s y) - 1|
  suffices h : (∀ ε > 0, ∀ᶠ x in atTop, ∀ y ∈ D, err x y ≤ ε) ↔
      (∀ᶠ x in atTop, BddAbove (err x '' D)) ∧
        Tendsto (fun x ↦ sSup (err x '' D)) atTop (𝓝 0) by
    simp only [isCondDepWith_iff, D, err] at h ⊢
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ h
  constructor
  · intro hunif
    refine ⟨(hunif 1 zero_lt_one).mono fun x hx ↦ ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact hx y hy⟩,
      Metric.tendsto_nhds.mpr fun ε hε ↦ (hunif (ε / 2) (half_pos hε)).mono fun x hx ↦ ?_⟩
    by_cases hD : D.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hD
      have hbdd : BddAbove (err x '' D) := ⟨ε / 2, by rintro _ ⟨y, hy, rfl⟩; exact hx y hy⟩
      have hnn : 0 ≤ sSup (err x '' D) := (abs_nonneg _).trans (le_csSup hbdd ⟨y₀, hy₀, rfl⟩)
      have hle : sSup (err x '' D) ≤ ε / 2 :=
        csSup_le ⟨err x y₀, y₀, hy₀, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hx y hy)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hD, Set.image_empty, Real.sSup_empty]
      simpa [Real.dist_eq] using hε
  · rintro ⟨hbdd, htend⟩ ε hε
    filter_upwards [hbdd, htend.eventually (Metric.ball_mem_nhds 0 hε)] with x hx_bdd hx_ball y hy
    rw [Real.dist_eq, sub_zero] at hx_ball
    exact (le_csSup hx_bdd ⟨y, hy, rfl⟩).trans ((le_abs_self _).trans_lt hx_ball).le

/-- Replacing `s` by a measurable function that is positive on `(0, ∞)` and agrees with `s` on
`rightPosSupport (P.map Y)` preserves `IsCondDepWith`. -/
theorem IsCondDepWith.congr_rightPosSupport {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {s₁ s₂ : ℝ → ℝ} (h : IsCondDepWith P X Y s₁) (hm : Measurable s₂)
    (hpos : ∀ y > 0, 0 < s₂ y)
    (heq : ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y), s₁ y = s₂ y) :
    IsCondDepWith P X Y s₂ :=
  ⟨hm, hpos, h.2.2.1, h.2.2.2.1, fun ε hε ↦ (h.2.2.2.2 ε hε).mono fun _ hx y hy ↦ by
    rw [← heq y hy]; exact hx y hy⟩

/-- Extending a function `s : ℝ → ℝ` outside a measurable set `D` by the constant `1`. -/
def extendSupport (D : Set ℝ) (s : ℝ → ℝ) (y : ℝ) : ℝ :=
  D.indicator s y + Dᶜ.indicator (fun _ ↦ 1) y

/-- Definitional unfolding of `extendSupport`. -/
theorem extendSupport_def (D : Set ℝ) (s : ℝ → ℝ) (y : ℝ) :
    extendSupport D s y = D.indicator s y + Dᶜ.indicator (fun _ ↦ 1) y := (rfl)

/-- On `D`, `extendSupport D s` agrees with `s`. -/
@[simp]
theorem extendSupport_of_mem {D : Set ℝ} {s : ℝ → ℝ} {y : ℝ} (hy : y ∈ D) :
    extendSupport D s y = s y := by
  rw [extendSupport_def, Set.indicator_of_mem hy, Set.indicator_of_notMem (not_not.mpr hy),
    add_zero]

/-- Outside `D`, `extendSupport D s` equals `1`. -/
@[simp]
theorem extendSupport_of_notMem {D : Set ℝ} {s : ℝ → ℝ} {y : ℝ} (hy : y ∉ D) :
    extendSupport D s y = 1 := by
  rw [extendSupport_def, Set.indicator_of_notMem hy, Set.indicator_of_mem hy, zero_add]

/-- Measurability of `extendSupport D s` when `D` is measurable and `s` is measurable. -/
theorem measurable_extendSupport {D : Set ℝ} (hD : MeasurableSet D) {s : ℝ → ℝ}
    (hs : Measurable s) : Measurable (extendSupport D s) := by
  rw [show extendSupport D s = fun y ↦ D.indicator s y + Dᶜ.indicator (fun _ ↦ 1) y from
    funext (extendSupport_def D s)]
  exact (hs.indicator hD).add (measurable_const.indicator hD.compl)

/-- Extending a measurable function `s` that is positive on `rightPosSupport (P.map Y)` and
satisfies the uniform conditional dependence limit on `rightPosSupport (P.map Y)` by `1` outside
`rightPosSupport (P.map Y)` yields `IsCondDepWith`. -/
theorem rem2_1_extend_off_support {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {s : ℝ → ℝ} (hs_meas : Measurable s)
    (hs_pos : ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y), 0 < s y)
    (hinf : HasInfiniteRightEndpoint (cdf (P.map X)))
    (hlim : ∀ x : ℝ, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y),
      HasCondTailLim P X Y x y)
    (hunif : ∀ ε > 0, ∀ᶠ x in atTop, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y),
      |condTailLim P X Y x y / ((1 - cdf (P.map X) x) * s y) - 1| ≤ ε) :
    IsCondDepWith P X Y (extendSupport (ProbabilityTheory.rightPosSupport (P.map Y)) s) := by
  refine ⟨measurable_extendSupport (ProbabilityTheory.measurableSet_rightPosSupport (P.map Y))
    hs_meas, fun y _ ↦ ?_, hinf, hlim, fun ε hε ↦ (hunif ε hε).mono fun _ hx y hy ↦ by
      rw [extendSupport_of_mem hy]; exact hx y hy⟩
  by_cases hy : y ∈ ProbabilityTheory.rightPosSupport (P.map Y)
  · rw [extendSupport_of_mem hy]; exact hs_pos y hy
  · rw [extendSupport_of_notMem hy]; exact zero_lt_one

/-- Any conditional dependence modulating function `s` is bounded above on
`rightPosSupport (P.map Y)`. -/
theorem prop2_4_bddAbove {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℝ} {s : ℝ → ℝ} (h : IsCondDepWith P X Y s) :
    ∃ C > 0, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y), s y ≤ C := by
  obtain ⟨_, hs_pos, hinf, hlim, hunif⟩ := h
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (hunif (1 / 2) (by norm_num))
  have h1F_pos : 0 < 1 - cdf (P.map X) x₀ := hinf.one_sub_pos x₀
  refine ⟨2 / (1 - cdf (P.map X) x₀), by positivity, fun y hy ↦ ?_⟩
  have hsy_pos : 0 < s y := hs_pos y hy.1
  have hle1 : condTailLim P X Y x₀ y ≤ 1 := condTailLim_le_one (hlim x₀ y hy)
  have hratio : 1 / 2 ≤ condTailLim P X Y x₀ y / ((1 - cdf (P.map X) x₀) * s y) :=
    by linarith [(abs_le.mp (hx₀ x₀ le_rfl y hy)).1]
  have hmul : (1 / 2) * ((1 - cdf (P.map X) x₀) * s y) ≤ 1 :=
    ((le_div_iff₀ (mul_pos h1F_pos hsy_pos)).mp hratio).trans hle1
  rw [le_div_iff₀ h1F_pos]; linarith

end ConditionalDependenceDefs

/-! ### 2. Proposition 2.1 (Sarmanov Vectors Are Conditionally Dependent) -/

section Proposition21

/-- **Repaired Proposition 2.1**: if `(X, Y)` follows a bivariate Sarmanov distribution with
`0 < Y` a.s., `HasInfiniteRightEndpoint (cdf (P.map X))`, `φ₁(x) → d₁` as `x → ∞`, `φ₂`
continuous on `(0, ∞)`, and `s(y) = 1 + θ * d₁ * φ₂(y)` uniformly bounded below by `c > 0` on
`rightPosSupport (P.map Y)`, then `(X, Y)` is uniformly conditionally dependent with modulating
function `extendSupport (rightPosSupport (P.map Y)) (fun y ↦ 1 + θ * d₁ * φ₂ y)`. -/
theorem prop2_1_sarmanov_isCondDepWith {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ d₁ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hS : IsBivariateSarmanov P X Y θ φ₁ φ₂) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hinf : HasInfiniteRightEndpoint (cdf (P.map X)))
    (hφ₁ : Tendsto φ₁ atTop (𝓝 d₁)) (hφ₂_cont : ContinuousOn φ₂ (Set.Ioi 0))
    (hs_lb : ∃ c > 0, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y),
      c ≤ 1 + θ * d₁ * φ₂ y) :
    IsCondDepWith P X Y
      (extendSupport (ProbabilityTheory.rightPosSupport (P.map Y))
        (fun y ↦ 1 + θ * d₁ * φ₂ y)) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable_fst).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable_snd).mpr inferInstance
  let D := ProbabilityTheory.rightPosSupport (P.map Y)
  let s₀ : ℝ → ℝ := fun y ↦ 1 + θ * d₁ * φ₂ y
  obtain ⟨c, hc_pos, hc_lb⟩ := hs_lb
  have hs₀_meas : Measurable s₀ :=
    measurable_const.add (measurable_const.mul hS.measurable_snd)
  have hlim_eq : ∀ x : ℝ, ∀ y ∈ D,
      HasCondTailLim P X Y x y ∧
        condTailLim P X Y x y = ∫ u in Set.Ioi x, (1 + θ * φ₁ u * φ₂ y) ∂(P.map X) := by
    intro x y hy
    have hca : ContinuousAt φ₂ y := (hφ₂_cont y hy.1).continuousAt (Ioi_mem_nhds hy.1)
    exact hasCondTailLim_and_eq_of_tendsto
      (sarmanov_condTailRatio_tendsto_of_continuousAt hS hYpos hy hca x)
  have h_unif : ∀ ε > 0, ∀ᶠ x in atTop, ∀ y ∈ D,
      |condTailLim P X Y x y / ((1 - cdf (P.map X) x) * s₀ y) - 1| ≤ ε := by
    intro ε hε
    have hdiff_id : ∀ x : ℝ, ∀ y ∈ D,
        condTailLim P X Y x y / ((1 - cdf (P.map X) x) * s₀ y) - 1 =
          (θ * φ₂ y * ∫ u in Set.Ioi x, (φ₁ u - d₁) ∂(P.map X)) /
            ((1 - cdf (P.map X) x) * s₀ y) := by
      intro x y hy
      have hFx_pos : 0 < 1 - cdf (P.map X) x := hinf.one_sub_pos x
      have hsy_pos : 0 < s₀ y := hc_pos.trans_le (hc_lb y hy)
      have hi_φ : IntegrableOn (fun u ↦ (θ * φ₂ y) * (φ₁ u - d₁)) (Set.Ioi x) (P.map X) :=
        ((hS.integrable_fst.sub (integrable_const d₁)).integrableOn).const_mul (θ * φ₂ y)
      have hi_1 : IntegrableOn (fun u ↦ 1 + θ * φ₁ u * φ₂ y) (Set.Ioi x) (P.map X) :=
        (integrableOn_const (measure_ne_top _ _)).add
          (((hS.integrable_fst.integrableOn).const_mul (θ * φ₂ y)).congr
            (Eventually.of_forall fun u ↦ by ring))
      have hs_int : ∫ u in Set.Ioi x, s₀ y ∂(P.map X) = s₀ y * (1 - cdf (P.map X) x) := by
        rw [setIntegral_const, smul_eq_mul, Measure.measureReal_Ioi_eq_one_sub_cdf, mul_comm]
      have hsplit : condTailLim P X Y x y - s₀ y * (1 - cdf (P.map X) x) =
          θ * φ₂ y * ∫ u in Set.Ioi x, (φ₁ u - d₁) ∂(P.map X) := by
        rw [(hlim_eq x y hy).2, ← hs_int,
          ← integral_sub hi_1 (integrableOn_const (measure_ne_top _ _)), ← integral_const_mul]
        congr 1; ext u; dsimp [s₀]; ring
      calc condTailLim P X Y x y / ((1 - cdf (P.map X) x) * s₀ y) - 1
          = (condTailLim P X Y x y - s₀ y * (1 - cdf (P.map X) x)) /
              ((1 - cdf (P.map X) x) * s₀ y) := by
            field_simp [hFx_pos.ne', hsy_pos.ne']
        _ = _ := by rw [hsplit]
    by_cases hdeg : θ = 0 ∨ (φ₁ =ᵐ[P.map X] 0) ∨ (φ₂ =ᵐ[P.map Y] 0)
    · refine Eventually.of_forall fun x y hy ↦ ?_
      rw [hdiff_id x y hy]
      rcases hdeg with rfl | h1 | h2
      · simp [hε.le]
      · have hd1 : d₁ = 0 := by
          by_contra hd
          obtain ⟨M, hM⟩ := eventually_atTop.mp (hφ₁.eventually (Metric.ball_mem_nhds d₁
            (half_pos (abs_pos.mpr hd))))
          have hsub : Set.Ioi M ⊆ {u : ℝ | φ₁ u ≠ 0} := fun u hu h0 ↦ by
            have hlt := hM u (le_of_lt hu)
            rw [Real.dist_eq, h0, zero_sub, abs_neg] at hlt
            linarith [abs_nonneg d₁]
          have hpos := measure_pos_of_measureReal_pos (μ := P.map X)
            (by rw [Measure.measureReal_Ioi_eq_one_sub_cdf]; exact hinf.one_sub_pos M)
          exact hpos.ne' (measure_mono_null hsub (ae_iff.mp h1))
        have hzero : ∫ u in Set.Ioi x, (φ₁ u - d₁) ∂(P.map X) = 0 := by
          rw [setIntegral_congr_ae measurableSet_Ioi (g := fun _ : ℝ ↦ (0 : ℝ))
            (h1.mono fun u hu _ ↦ by simp only [Pi.zero_apply] at hu; simp [hu, hd1]),
            integral_zero]
        simp [hzero, hε.le]
      · have hφ₂y : φ₂ y = 0 := by
          by_contra hne
          have hca : ContinuousAt φ₂ y := (hφ₂_cont y hy.1).continuousAt (Ioi_mem_nhds hy.1)
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hca (|φ₂ y| / 2)
            (half_pos (abs_pos.mpr hne))
          let r := min δ y
          have hr_pos : 0 < r := lt_min hδ_pos hy.1
          have hsub : Set.Ico y (y + r) ⊆ {v : ℝ | φ₂ v ≠ 0} := fun v hv hv0 ↦ by
            have hdist : dist v y < δ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv.1)]
              exact (sub_lt_iff_lt_add'.mpr hv.2).trans_le (min_le_left _ _)
            have hball := hδ hdist
            rw [Real.dist_eq, hv0, zero_sub, abs_neg] at hball
            linarith [abs_nonneg (φ₂ y)]
          have hpos_ico := ProbabilityTheory.measureReal_Ico_pos_of_mem_rightPosSupport
            (P.map Y) hy hr_pos
          exact (measure_pos_of_measureReal_pos hpos_ico).ne'
            (measure_mono_null hsub (ae_iff.mp h2))
        simp [hφ₂y, hε.le]
    · push Not at hdeg
      obtain ⟨_, ⟨b₂, hb₂_pos, hb₂⟩⟩ :=
        prop1_C_bounded ⟨hS, hdeg.1, hdeg.2.1, hdeg.2.2⟩ hYpos
      let δ := (ε * c) / (|θ| * b₂ + 1)
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hφ₁.eventually (Metric.ball_mem_nhds d₁
        (by positivity : 0 < δ)))
      filter_upwards [eventually_ge_atTop M] with x hxM y hy
      rw [hdiff_id x y hy]
      have hFx_pos : 0 < 1 - cdf (P.map X) x := hinf.one_sub_pos x
      have hsy_pos : 0 < s₀ y := hc_pos.trans_le (hc_lb y hy)
      have hy_posSupp : y ∈ ProbabilityTheory.posSupport (P.map Y) :=
        ⟨hy.1, fun r hr ↦ (hy.2 r hr).trans_le
          (measure_mono (s := Set.Ico y (y + r)) (t := Set.Ioo (y - r) (y + r))
            fun z hz ↦ ⟨by linarith [hz.1], hz.2⟩)⟩
      have hint_bd : |∫ u in Set.Ioi x, (φ₁ u - d₁) ∂(P.map X)| ≤
          δ * (1 - cdf (P.map X) x) := by
        calc |∫ u in Set.Ioi x, (φ₁ u - d₁) ∂(P.map X)|
            ≤ ∫ u in Set.Ioi x, |φ₁ u - d₁| ∂(P.map X) := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun u ↦ φ₁ u - d₁)
          _ ≤ ∫ _ in Set.Ioi x, δ ∂(P.map X) := by
              refine setIntegral_mono_on
                ((hS.integrable_fst.sub (integrable_const d₁)).integrableOn).abs
                (integrableOn_const (measure_ne_top _ _)) measurableSet_Ioi fun u hu ↦ ?_
              have hball := hM u (hxM.trans (le_of_lt hu))
              rw [Real.dist_eq] at hball
              exact hball.le
          _ = δ * (1 - cdf (P.map X) x) := by
              rw [setIntegral_const, smul_eq_mul, Measure.measureReal_Ioi_eq_one_sub_cdf,
                mul_comm]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (mul_pos hFx_pos hsy_pos),
        div_le_iff₀ (mul_pos hFx_pos hsy_pos)]
      have hnum : |θ| * |φ₂ y| * |∫ u in Set.Ioi x, (φ₁ u - d₁) ∂(P.map X)| ≤
          (|θ| * b₂ * δ) * (1 - cdf (P.map X) x) := by
        calc |θ| * |φ₂ y| * |∫ u in Set.Ioi x, (φ₁ u - d₁) ∂(P.map X)|
            ≤ (|θ| * b₂) * (δ * (1 - cdf (P.map X) x)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hb₂ y hy_posSupp) (abs_nonneg θ))
                hint_bd (abs_nonneg _) (mul_nonneg (abs_nonneg θ) hb₂_pos.le)
          _ = (|θ| * b₂ * δ) * (1 - cdf (P.map X) x) := by ring
      have hδ_le : |θ| * b₂ * δ ≤ ε * c := by
        have h1 : |θ| * b₂ * δ = (ε * c) * ((|θ| * b₂) / (|θ| * b₂ + 1)) := by
          dsimp [δ]; ring
        rw [h1]
        exact mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).mpr (by linarith))
      calc |θ| * |φ₂ y| * |∫ u in Set.Ioi x, (φ₁ u - d₁) ∂(P.map X)|
          ≤ (|θ| * b₂ * δ) * (1 - cdf (P.map X) x) := hnum
        _ ≤ (ε * c) * (1 - cdf (P.map X) x) :=
            mul_le_mul_of_nonneg_right hδ_le hFx_pos.le
        _ ≤ (ε * s₀ y) * (1 - cdf (P.map X) x) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hc_lb y hy) hε.le) hFx_pos.le
        _ = ε * ((1 - cdf (P.map X) x) * s₀ y) := by ring
  exact rem2_1_extend_off_support hs₀_meas (fun y hy ↦ hc_pos.trans_le (hc_lb y hy))
    hinf (fun x y hy ↦ (hlim_eq x y hy).1) h_unif

/-- **Proposition 2.1 for eventually constant `φ₁` (no positive infimum bound needed)**: if
`φ₁(x) = d₁` for all sufficiently large `x`, `φ₂` is continuous on `(0, ∞)`, and
`s(y) = 1 + θ * d₁ * φ₂(y) > 0` pointwise on `rightPosSupport (P.map Y)`, then `(X, Y)` is
uniformly conditionally dependent even when `inf_{y ∈ D_Y^+} s(y) = 0`. -/
theorem prop2_1_sarmanov_isCondDepWith_of_eventuallyEq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ d₁ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hS : IsBivariateSarmanov P X Y θ φ₁ φ₂) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hinf : HasInfiniteRightEndpoint (cdf (P.map X)))
    (hφ₁_ev : φ₁ =ᶠ[atTop] fun _ ↦ d₁) (hφ₂_cont : ContinuousOn φ₂ (Set.Ioi 0))
    (hs_pos : ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y), 0 < 1 + θ * d₁ * φ₂ y) :
    IsCondDepWith P X Y
      (extendSupport (ProbabilityTheory.rightPosSupport (P.map Y))
        (fun y ↦ 1 + θ * d₁ * φ₂ y)) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable_fst).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable_snd).mpr inferInstance
  let D := ProbabilityTheory.rightPosSupport (P.map Y)
  let s₀ : ℝ → ℝ := fun y ↦ 1 + θ * d₁ * φ₂ y
  have hs₀_meas : Measurable s₀ :=
    measurable_const.add (measurable_const.mul hS.measurable_snd)
  have hlim_eq : ∀ x : ℝ, ∀ y ∈ D,
      HasCondTailLim P X Y x y ∧
        condTailLim P X Y x y = ∫ u in Set.Ioi x, (1 + θ * φ₁ u * φ₂ y) ∂(P.map X) := by
    intro x y hy
    have hca : ContinuousAt φ₂ y := (hφ₂_cont y hy.1).continuousAt (Ioi_mem_nhds hy.1)
    exact hasCondTailLim_and_eq_of_tendsto
      (sarmanov_condTailRatio_tendsto_of_continuousAt hS hYpos hy hca x)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hφ₁_ev
  refine rem2_1_extend_off_support hs₀_meas hs_pos hinf
    (fun x y hy ↦ (hlim_eq x y hy).1) fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop M] with x hxM y hy
  have hFx_pos : 0 < 1 - cdf (P.map X) x := hinf.one_sub_pos x
  have hsy_pos : 0 < s₀ y := hs_pos y hy
  have hint_eq : (∫ u in Set.Ioi x, (1 + θ * φ₁ u * φ₂ y) ∂(P.map X)) =
      (1 - cdf (P.map X) x) * s₀ y := by
    have hcongr : ∫ u in Set.Ioi x, (1 + θ * φ₁ u * φ₂ y) ∂(P.map X) =
        ∫ _ in Set.Ioi x, s₀ y ∂(P.map X) :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        have hφu : φ₁ u = d₁ := hM u (hxM.trans (le_of_lt hu))
        simp [s₀, hφu]
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.measureReal_Ioi_eq_one_sub_cdf]
  rw [(hlim_eq x y hy).2, hint_eq, div_self (mul_pos hFx_pos hsy_pos).ne', sub_self, abs_zero]
  exact hε.le

/-- **Counterexample to unamended Proposition 2.1 (`main.tex`, lines 349–358)**: there exists a
proper bivariate Sarmanov vector `(X, Y)` (`X ~ Pareto(1, 2)`, `Y = exp(Z) - 1` with `Z ~ Exp(1)`,
`θ = 2`, `φ₁(x) = 1 - 2 F(x) → -1`, `φ₂(y) = 1/2 - 1/(1 + y)`) satisfying every hypothesis of the
unamended Proposition 2.1—including `s(y) = 1 + θ d₁ φ₂(y) = 2 / (1 + y) > 0` for all `y > 0` and
continuity of `φ₂` on `(0, ∞)`—such that `¬ IsCondDep P X Y` (because `inf_{y > 0} s(y) = 0`). -/
theorem prop2_1_unamended_counterexample :
    ∃ (P : Measure (ℝ × ℝ)) (θ d₁ : ℝ) (φ₁ φ₂ : ℝ → ℝ),
      IsProbabilityMeasure P ∧
      IsProperBivariateSarmanov P Prod.fst Prod.snd θ φ₁ φ₂ ∧
      (∀ᵐ p ∂P, (0 : ℝ) < p.2) ∧
      HasInfiniteRightEndpoint (cdf (P.map Prod.fst)) ∧
      Tendsto φ₁ atTop (𝓝 d₁) ∧
      ContinuousOn φ₂ (Set.Ioi 0) ∧
      (∀ y > 0, 0 < 1 + θ * d₁ * φ₂ y) ∧
      ¬ IsCondDep P Prod.fst Prod.snd := by
  let μ : Measure ℝ := paretoMeasure 1 2
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_two
  let ψ : ℝ → ℝ := fun z ↦ if 0 < z then Real.exp z - 1 else 1
  have hψ_meas : Measurable ψ :=
    Measurable.ite measurableSet_Ioi (Real.measurable_exp.sub measurable_const) measurable_const
  have hψ_pos : ∀ z : ℝ, 0 < ψ z := fun z ↦ by
    dsimp only [ψ]
    split_ifs with hz
    · exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)
    · exact zero_lt_one
  have hexp_prob : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let ν : Measure ℝ := (expMeasure 1).map ψ
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hψ_meas.aemeasurable).mpr inferInstance
  have hν_pos : ∀ᵐ y ∂ν, 0 < y :=
    (ae_map_iff hψ_meas.aemeasurable measurableSet_Ioi).mpr (Eventually.of_forall hψ_pos)
  let φ₁ : ℝ → ℝ := fun x ↦ 1 - 2 * cdf μ x
  let φ₂ : ℝ → ℝ := fun y ↦ 1 / 2 - 1 / (1 + y)
  have hφ₁_meas : Measurable φ₁ :=
    measurable_const.sub (measurable_const.mul (monotone_cdf μ).measurable)
  have hφ₂_meas : Measurable φ₂ :=
    measurable_const.sub (measurable_const.div (measurable_const.add measurable_id))
  have hφ₁_abs : ∀ x : ℝ, |φ₁ x| ≤ 1 := fun x ↦ by
    dsimp only [φ₁]
    rw [abs_le]
    exact ⟨by linarith [cdf_le_one μ x], by linarith [cdf_nonneg μ x]⟩
  have hφ₂_abs : ∀ {y : ℝ}, 0 < y → |φ₂ y| ≤ 1 / 2 := fun {y} hy ↦ by
    have h1 : 0 < 1 / (1 + y) := one_div_pos.mpr (by linarith)
    have h2 : 1 / (1 + y) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    dsimp only [φ₂]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hφ₁_int : Integrable φ₁ μ :=
    Integrable.of_bound hφ₁_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hφ₁_abs x)
  have hφ₂_int : Integrable φ₂ ν :=
    Integrable.of_bound hφ₂_meas.aestronglyMeasurable (1 / 2)
      (hν_pos.mono fun y hy ↦ by rw [Real.norm_eq_abs]; exact hφ₂_abs hy)
  have hφ₁_tail : ∀ {x : ℝ}, 1 ≤ x →
      ∫ u in Set.Ioi x, φ₁ u ∂μ = x ^ (-4 : ℝ) - x ^ (-2 : ℝ) := by
    intro x hx1
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    have hsurv : ∀ {u : ℝ}, 1 ≤ u → cdf μ u = 1 - u ^ (-2 : ℝ) := fun {u} hu1 ↦ by
      dsimp only [μ]
      rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_two u,
        ite_eq_right (not_lt.mpr hu1), one_div, Real.inv_rpow (zero_lt_one.trans_le hu1).le,
        ← Real.rpow_neg (zero_lt_one.trans_le hu1).le]
    have hcongr : ∫ u in Set.Ioi x, φ₁ u ∂μ =
        ∫ u in Set.Ioi x, (2 * u ^ (-2 : ℝ) - 1) ∂μ :=
      setIntegral_congr_fun measurableSet_Ioi fun u (hu : x < u) ↦ by
        dsimp only [φ₁]; rw [hsurv (hx1.trans hu.le)]; ring
    have hrpow_int : IntegrableOn (fun u : ℝ ↦ 2 * u ^ (-2 : ℝ)) (Set.Ioi x) μ := by
      have hi : Integrable (fun u : ℝ ↦ u ^ (-2 : ℝ)) μ :=
        (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one zero_lt_two
          (-2 : ℝ)).mpr (by norm_num)
      exact (hi.const_mul 2).integrableOn
    have hrpow_val : ∫ u in Set.Ioi x, (2 * u ^ (-2 : ℝ)) ∂μ = x ^ (-4 : ℝ) := by
      rw [← integral_indicator measurableSet_Ioi]
      dsimp only [μ]
      rw [TauCeti.Probability.integral_paretoMeasure_eq zero_le_one zero_le_two]
      have hpdf_eq : (fun u : ℝ ↦
          paretoPDFReal 1 2 u •
            (Set.Ioi x).indicator (fun u ↦ 2 * u ^ (-2 : ℝ)) u) =
          (Set.Ioi x).indicator (fun u ↦ (4 : ℝ) * u ^ (-5 : ℝ)) := by
        ext u
        by_cases hu : u ∈ Set.Ioi x
        · have hu_gt : x < u := hu
          have hu1 : 1 ≤ u := hx1.trans hu_gt.le
          have hu0 : 0 < u := zero_lt_one.trans_le hu1
          rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
          simp only [paretoPDFReal, hu1, ite_true, Real.one_rpow, mul_one,
            smul_eq_mul]
          calc (2 : ℝ) * u ^ (-(2 + 1 : ℝ)) * (2 * u ^ (-2 : ℝ))
              = 4 * (u ^ (-3 : ℝ) * u ^ (-2 : ℝ)) := by norm_num; ring
            _ = 4 * u ^ (-5 : ℝ) := by rw [← Real.rpow_add hu0]; norm_num
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, smul_zero]
      rw [hpdf_eq, integral_indicator measurableSet_Ioi, integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num) hx_pos]
      norm_num; ring
    have hconst_val : ∫ _ in Set.Ioi x, (1 : ℝ) ∂μ = x ^ (-2 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.measureReal_Ioi_eq_one_sub_cdf,
        hsurv hx1, sub_sub_cancel]
    rw [hcongr, integral_sub hrpow_int (integrableOn_const (measure_ne_top _ _)),
      hrpow_val, hconst_val]
  have hφ₁_zero : ∫ u, φ₁ u ∂μ = 0 := by
    have hcompl : μ (Set.Ioi (1 : ℝ))ᶜ = 0 := by
      rw [Set.compl_Ioi]
      have hr : μ.real (Set.Iic 1) = 0 := by
        have h1 : 1 - μ.real (Set.Ioi 1) = 1 - (1 - cdf μ 1) := by
          rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
        have h2 : μ.real (Set.Iic 1) + μ.real (Set.Ioi 1) = 1 := by
          have hd : Disjoint (Set.Iic (1 : ℝ)) (Set.Ioi 1) :=
            Set.disjoint_left.mpr fun _ ha hb ↦ not_lt_of_ge ha hb
          have hu : Set.Iic (1 : ℝ) ∪ Set.Ioi 1 = Set.univ := Set.Iic_union_Ioi
          have hm := measureReal_union (μ := μ) hd measurableSet_Ioi
            (measure_ne_top μ _) (measure_ne_top μ _)
          rw [hu, probReal_univ] at hm
          exact hm.symm
        have hcdf1 : cdf μ 1 = 0 := by
          dsimp only [μ]
          rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_two 1]
          norm_num
        linarith
      by_contra hne
      exact (ENNReal.toReal_pos hne (measure_ne_top μ _)).ne' hr
    have hset : ∫ u, φ₁ u ∂μ = ∫ u in Set.Ioi (1 : ℝ), φ₁ u ∂μ := by
      rw [← setIntegral_univ]
      exact (setIntegral_congr_set (Filter.eventuallyEqSet_univ.mpr (ae_iff.mpr hcompl))).symm
    rw [hset, hφ₁_tail le_rfl]
    norm_num
  have hφ₂_zero : ∫ y, φ₂ y ∂ν = 0 := by
    rw [integral_map hψ_meas.aemeasurable hφ₂_meas.aestronglyMeasurable]
    have hae : (fun z : ℝ ↦ φ₂ (ψ z)) =ᵐ[expMeasure 1]
        fun z : ℝ ↦ 1 / 2 - Real.exp (-z) := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with z hz
      dsimp only [φ₂, ψ]
      rw [ite_eq_left hz, add_sub_cancel, Real.exp_neg]; ring
    have hexp_int : Integrable (fun z : ℝ ↦ Real.exp (-z)) (expMeasure 1) := by
      have hi : Integrable (fun z : ℝ ↦ Real.exp ((-1 : ℝ) * z)) (expMeasure 1) :=
        (TauCeti.Probability.integrable_exp_mul_expMeasure_iff zero_lt_one).mpr (by norm_num)
      exact hi.congr (Eventually.of_forall fun z ↦ by simp)
    have hexp_val : ∫ z, Real.exp (-z) ∂(expMeasure 1) = 1 / 2 := by
      have hmgf := TauCeti.Probability.mgf_id_expMeasure zero_lt_one (by norm_num : (-1 : ℝ) < 1)
      simp only [ProbabilityTheory.mgf, id_eq] at hmgf
      norm_num at hmgf
      exact hmgf
    rw [integral_congr_ae hae, integral_sub (integrable_const _) hexp_int, integral_const,
      probReal_univ, smul_eq_mul, one_mul, hexp_val, sub_self]
  have hsupp_nn : ∀ x ∈ realSupport μ, ∀ y ∈ ProbabilityTheory.posSupport ν,
      0 ≤ 1 + (2 : ℝ) * φ₁ x * φ₂ y := fun x _ y hy ↦ by
    have hbd : |(2 : ℝ) * φ₁ x * φ₂ y| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      calc 2 * |φ₁ x| * |φ₂ y|
          ≤ (2 * 1) * (1 / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hφ₁_abs x) two_pos.le)
              (hφ₂_abs hy.1) (abs_nonneg _) (by positivity)
        _ = 1 := by norm_num
    linarith [(abs_le.mp hbd).1]
  have hne₁ : ¬ (φ₁ =ᵐ[μ] 0) := fun hae ↦ by
    have hsub : Set.Ioi (2 : ℝ) ⊆ {x : ℝ | φ₁ x ≠ 0} := fun x (hx : 2 < x) ↦ by
      have hx1 : ¬ (x < 1) := by linarith
      have hlt : (1 / x) ^ (2 : ℝ) < 1 / 4 := by
        rw [Real.rpow_two, div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      dsimp only [Set.mem_ofPred_eq, φ₁, μ]
      rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_two x, ite_eq_right hx1]
      linarith
    have hpos : 0 < μ (Set.Ioi (2 : ℝ)) := by
      refine measure_pos_of_measureReal_pos ?_
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
      dsimp only [μ]
      rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_two 2]
      norm_num
    exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae))
  have hIoi_rightSupp : ∀ y > (0 : ℝ), y ∈ ProbabilityTheory.rightPosSupport ν := by
    intro y hy
    refine ⟨hy, fun t ht ↦ ?_⟩
    let a := Real.log (1 + y)
    let b := Real.log (1 + y + t)
    have ha_pos : 0 < a := Real.log_pos (by linarith)
    have hab : a < b := Real.log_lt_log (by linarith) (by linarith)
    let m := (a + b) / 2
    have ham : a < m := by dsimp [m]; linarith
    have hmb : m < b := by dsimp [m]; linarith
    have hsub : Set.Ioc a m ⊆ ψ ⁻¹' Set.Ico y (y + t) := fun z hz ↦ by
      have hz_pos : 0 < z := ha_pos.trans hz.1
      simp only [Set.mem_preimage, Set.mem_Ico, ψ, ite_eq_left hz_pos]
      have h1 : 1 + y < Real.exp z := by
        rw [← Real.exp_log (by linarith : 0 < 1 + y)]; exact Real.exp_lt_exp.mpr hz.1
      have h2 : Real.exp z < 1 + y + t := by
        rw [← Real.exp_log (by linarith : 0 < 1 + y + t)]
        exact Real.exp_lt_exp.mpr (hz.2.trans_lt hmb)
      exact ⟨by linarith, by linarith⟩
    have hpos_Ioc : 0 < (expMeasure 1) (Set.Ioc a m) := by
      refine measure_pos_of_measureReal_pos ?_
      have hu : Set.Ioc a m ∪ Set.Ioi m = Set.Ioi a := Set.Ioc_union_Ioi_eq_Ioi ham.le
      have hd : Disjoint (Set.Ioc a m) (Set.Ioi m) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
      have hm := measureReal_union (μ := expMeasure 1) hd measurableSet_Ioi
        (measure_ne_top _ _) (measure_ne_top _ _)
      rw [hu, TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one a,
        TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one m,
        ite_eq_left ha_pos.le, ite_eq_left (ha_pos.trans ham).le, one_mul, one_mul] at hm
      have hlt : Real.exp (-m) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
      linarith
    rw [Measure.map_apply hψ_meas measurableSet_Ico]
    exact hpos_Ioc.trans_le (measure_mono hsub)
  have hne₂ : ¬ (φ₂ =ᵐ[ν] 0) := fun hae ↦ by
    have hsub : Set.Ico (2 : ℝ) 3 ⊆ {y : ℝ | φ₂ y ≠ 0} := fun y hy ↦ by
      dsimp only [Set.mem_ofPred_eq, φ₂]
      have : 1 / (1 + y) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by linarith [hy.1]) (by norm_num)]; linarith [hy.1]
      linarith
    have hpos := (hIoi_rightSupp 2 two_pos).2 1 zero_lt_one
    rw [show (2 : ℝ) + 1 = 3 by norm_num] at hpos
    exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae))
  let P := sarmanovMeasure μ ν 2 φ₁ φ₂
  let _ : IsProbabilityMeasure P :=
    sarmanovMeasure_isProbabilityMeasure μ ν 2 hφ₁_int hφ₂_int hφ₁_zero hν_pos hsupp_nn
  have hPropS : IsProperBivariateSarmanov P Prod.fst Prod.snd 2 φ₁ φ₂ :=
    isProperBivariateSarmanov_sarmanovMeasure μ ν 2 hφ₁_meas hφ₂_meas hφ₁_int hφ₂_int
      hφ₁_zero hφ₂_zero hν_pos hsupp_nn two_ne_zero hne₁ hne₂
  have hfst : P.map Prod.fst = μ :=
    sarmanovMeasure_fst μ ν 2 hφ₁_int hφ₂_int hφ₂_zero hν_pos hsupp_nn
  have hsnd : P.map Prod.snd = ν :=
    sarmanovMeasure_snd μ ν 2 hφ₁_int hφ₂_int hφ₁_zero hν_pos hsupp_nn
  have hPpos : ∀ᵐ p ∂P, (0 : ℝ) < p.2 :=
    (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioi).mp (hsnd ▸ hν_pos)
  have hinfF : HasInfiniteRightEndpoint (cdf (P.map Prod.fst)) := by
    rw [hfst, hasInfiniteRightEndpoint_iff]
    intro x
    dsimp only [μ]
    rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_two x]
    split_ifs with hx
    · exact zero_lt_one
    · have hx_pos : 0 < x := zero_lt_one.trans_le (not_lt.mp hx)
      have : 0 < (1 / x) ^ (2 : ℝ) := Real.rpow_pos_of_pos (one_div_pos.mpr hx_pos) 2
      linarith
  have hφ₁_lim : Tendsto φ₁ atTop (𝓝 (-1)) := by
    have hlim : Tendsto (fun x ↦ 1 - 2 * cdf μ x) atTop (𝓝 (1 - 2 * 1)) :=
      tendsto_const_nhds.sub ((tendsto_cdf_atTop μ).const_mul 2)
    rw [show (1 : ℝ) - 2 * 1 = -1 by norm_num] at hlim
    exact hlim
  have hφ₂_cont : ContinuousOn φ₂ (Set.Ioi 0) := fun y hy ↦ by
    have hy' : (0 : ℝ) < y := hy
    exact (continuousAt_const.sub (continuousAt_const.div
      (continuousAt_const.add continuousAt_id) (by simp; linarith))).continuousWithinAt
  have hs₀_pos : ∀ y > 0, 0 < 1 + (2 : ℝ) * (-1) * φ₂ y := fun y hy ↦ by
    have heq : 1 + (2 : ℝ) * (-1) * φ₂ y = 2 / (1 + y) := by
      dsimp only [φ₂]; field_simp [(by linarith : (0 : ℝ) < 1 + y).ne']; ring
    rw [heq]; positivity
  refine ⟨P, 2, -1, φ₁, φ₂, inferInstance, hPropS, hPpos, hinfF, hφ₁_lim, hφ₂_cont, hs₀_pos, ?_⟩
  rintro ⟨s, hCD⟩
  obtain ⟨_, hs_pos, _, _, hunif⟩ := (isCondDepWith_iff P Prod.fst Prod.snd s).mp hCD
  have h1F_eq : ∀ {x : ℝ}, 1 ≤ x → 1 - cdf (P.map Prod.fst) x = x ^ (-2 : ℝ) := by
    intro x hx1
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    rw [hfst]
    dsimp only [μ]
    rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_two x,
      ite_eq_right (not_lt.mpr hx1), sub_sub_cancel, one_div, Real.inv_rpow hx_pos.le,
      ← Real.rpow_neg hx_pos.le]
  have hcondLim_eq : ∀ {x y : ℝ}, 1 ≤ x → 0 < y →
      condTailLim P Prod.fst Prod.snd x y =
        x ^ (-2 : ℝ) * (2 / (1 + y) + x ^ (-2 : ℝ) * (1 - 2 / (1 + y))) := by
    intro x y hx1 hy
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    have hy_supp : y ∈ ProbabilityTheory.rightPosSupport (P.map Prod.snd) := by
      rw [hsnd]; exact hIoi_rightSupp y hy
    have hca : ContinuousAt φ₂ y := (hφ₂_cont y hy).continuousAt (Ioi_mem_nhds hy)
    have hlim := (hasCondTailLim_and_eq_of_tendsto
      (sarmanov_condTailRatio_tendsto_of_continuousAt hPropS.1 hPpos hy_supp hca x)).2
    rw [hlim, hfst]
    have hmul_int : IntegrableOn (fun u ↦ (2 : ℝ) * φ₁ u * φ₂ y) (Set.Ioi x) μ :=
      ((hφ₁_int.integrableOn).const_mul (2 * φ₂ y)).congr (Eventually.of_forall fun _ ↦ by ring)
    have h1_val : ∫ _ in Set.Ioi x, (1 : ℝ) ∂μ = x ^ (-2 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.measureReal_Ioi_eq_one_sub_cdf,
        ← hfst, h1F_eq hx1]
    have h2_val : ∫ u in Set.Ioi x, (2 : ℝ) * φ₁ u * φ₂ y ∂μ =
        (2 * φ₂ y) * (x ^ (-4 : ℝ) - x ^ (-2 : ℝ)) := by
      rw [show (fun u ↦ (2 : ℝ) * φ₁ u * φ₂ y) = fun u ↦ (2 * φ₂ y) * φ₁ u by ext u; ring,
        integral_const_mul, hφ₁_tail hx1]
    rw [integral_add (integrableOn_const (measure_ne_top _ _)) hmul_int, h1_val, h2_val]
    have hpow4 : x ^ (-4 : ℝ) = x ^ (-2 : ℝ) * x ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    rw [hpow4]
    dsimp only [φ₂]
    field_simp [(by linarith : (0 : ℝ) < 1 + y).ne']
    ring
  have hs_val : ∀ {y : ℝ}, 0 < y → s y = 2 / (1 + y) := by
    intro y hy
    have hy_supp : y ∈ ProbabilityTheory.rightPosSupport (P.map Prod.snd) := by
      rw [hsnd]; exact hIoi_rightSupp y hy
    have hsy_pos : 0 < s y := hs_pos y hy
    have hrat_lim : Tendsto (fun x : ℝ ↦
        condTailLim P Prod.fst Prod.snd x y / ((1 - cdf (P.map Prod.fst) x) * s y))
        atTop (𝓝 ((2 / (1 + y)) / s y)) := by
      have hx_inv2 : Tendsto (fun x : ℝ ↦ x ^ (-2 : ℝ)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop zero_lt_two
      have hinner : Tendsto
          (fun x : ℝ ↦ (2 / (1 + y) + x ^ (-2 : ℝ) * (1 - 2 / (1 + y))) / s y)
          atTop (𝓝 ((2 / (1 + y) + 0 * (1 - 2 / (1 + y))) / s y)) :=
        (tendsto_const_nhds.add (hx_inv2.mul_const _)).div_const (s y)
      rw [zero_mul, add_zero] at hinner
      refine hinner.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx1 ↦ ?_)
      have hx_pos : 0 < x := zero_lt_one.trans_le hx1
      dsimp only
      rw [hcondLim_eq hx1 hy, h1F_eq hx1]
      have hx2_ne : x ^ (-2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
      field_simp [hx2_ne, hsy_pos.ne']
    have hrat_one : Tendsto (fun x : ℝ ↦
        condTailLim P Prod.fst Prod.snd x y / ((1 - cdf (P.map Prod.fst) x) * s y))
        atTop (𝓝 1) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ (hunif (ε / 2) (half_pos hε)).mono fun x hx ↦ ?_
      rw [Real.dist_eq]
      exact (hx y hy_supp).trans_lt (half_lt_self hε)
    have heq := tendsto_nhds_unique hrat_lim hrat_one
    exact ((div_eq_one_iff_eq hsy_pos.ne').mp heq).symm
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hunif (1 / 2) (by norm_num))
  let x₀ : ℝ := max M 1
  have hx₀_M : M ≤ x₀ := le_max_left _ _
  have hx₀_1 : 1 ≤ x₀ := le_max_right _ _
  have hx₀_pos : 0 < x₀ := zero_lt_one.trans_le hx₀_1
  let y₀ : ℝ := 2 * x₀ ^ (2 : ℝ) + 1
  have hy₀_pos : 0 < y₀ := by dsimp [y₀]; positivity
  have hy₀_supp : y₀ ∈ ProbabilityTheory.rightPosSupport (P.map Prod.snd) := by
    rw [hsnd]; exact hIoi_rightSupp y₀ hy₀_pos
  have hbd := hM x₀ hx₀_M y₀ hy₀_supp
  have hval : condTailLim P Prod.fst Prod.snd x₀ y₀ /
      ((1 - cdf (P.map Prod.fst) x₀) * s y₀) - 1 = 1 := by
    rw [hcondLim_eq hx₀_1 hy₀_pos, h1F_eq hx₀_1, hs_val hy₀_pos]
    have hx2_pos : 0 < x₀ ^ (2 : ℝ) := Real.rpow_pos_of_pos hx₀_pos 2
    have hx_neg2 : x₀ ^ (-2 : ℝ) = (x₀ ^ (2 : ℝ))⁻¹ := Real.rpow_neg hx₀_pos.le 2
    rw [hx_neg2]
    dsimp only [y₀]
    field_simp [hx2_pos.ne', (by positivity : (0 : ℝ) < 1 + (2 * x₀ ^ (2 : ℝ) + 1)).ne']
    ring
  rw [hval, abs_one] at hbd
  norm_num at hbd

end Proposition21

end Papers.arxiv_2404_17404

end

end
