module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hristina Topalova and Nadia Zlateva, "Generic continuity of the perturbed minima of certain
parametric optimization problems", arXiv:2410.09526 (v1), https://arxiv.org/abs/2410.09526v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2410_09526.Foundations

/-!
# Uniform Epi-Continuity and Stability of Parametric Minima (`arXiv:2410.09526`)

Epi-continuity diameter control, $G_\delta$ structure of the strong-minimum attainment locus,
continuity of the parametric value function, sequential characterization of uniform epi-continuity,
and stability of uniform epi-continuity under bounded uniformly continuous perturbations following
Hristina Topalova and Nadia Zlateva, *Generic continuity of the perturbed minima of certain
parametric optimization problems* (`arXiv:2410.09526v1`):

- Closed-ball localization and factor-of-five extended-diameter and metric-diameter stability of
  `ε`-argmin sets `Ω_{h_q}(δ)` for uniformly epi-continuous proper bounded-below families.
- The strong-minimum parameter locus `Papers.arxiv_2410_09526.strongMinParamSet`, its
  $G_\delta$ regularity on complete metric domains, local closed-ball localization around strong
  minimizers, and continuity of strong-minimum selections.
- Continuity of the real-valued parametric value function
  `Papers.arxiv_2410_09526.valueFun` and of the extended-real infimum map
  `p ↦ ⨅ x, f p x`.
- Equivalence between the neighborhood (`δ`-ball) and sequential (Heine–Cauchy) formulations of
  `Papers.arxiv_2410_09526.IsUniformlyEpiContinuous`.
- Joint local uniform equicontinuity of `BUC(X)`-continuous real families, subadditivity of
  closed-ball infimal regularizations under locally controlled real perturbations, and preservation
  of `Papers.arxiv_2410_09526.IsUniformlyEpiContinuous` under addition.

## Main declarations

- `Papers.arxiv_2410_09526.exists_epsArgmin_subset_closedBall_of_ediam_lt`,
  `Papers.arxiv_2410_09526.exists_ediam_epsArgmin_lt_mul_five`,
  `Papers.arxiv_2410_09526.exists_diam_epsArgmin_lt_mul_five`
- `Papers.arxiv_2410_09526.strongMinParamSet`,
  `Papers.arxiv_2410_09526.strongMinParamSet_def`,
  `Papers.arxiv_2410_09526.mem_strongMinParamSet_iff`,
  `Papers.arxiv_2410_09526.isGδ_strongMinParamSet`,
  `Papers.arxiv_2410_09526.IsStrongMin.exists_epsArgmin_subset_closedBall`,
  `Papers.arxiv_2410_09526.isGδ_strongMinParamSet_and_subset_closedBall`,
  `Papers.arxiv_2410_09526.continuousOn_of_forall_isStrongMin`
- `Papers.arxiv_2410_09526.valueFun`,
  `Papers.arxiv_2410_09526.valueFun_def`,
  `Papers.arxiv_2410_09526.coe_valueFun`,
  `Papers.arxiv_2410_09526.IsUniformlyEpiContinuous.continuous_valueFun`,
  `Papers.arxiv_2410_09526.IsUniformlyEpiContinuous.continuous_iInf`
- `Papers.arxiv_2410_09526.isUniformlyEpiContinuous_iff_tendsto_nat`
- `Papers.arxiv_2410_09526.exists_abs_sub_lt_of_buc`,
  `Papers.arxiv_2410_09526.continuousOn_apply_of_buc`,
  `Papers.arxiv_2410_09526.Continuous.continuousOn_bucMap_apply`,
  `Papers.arxiv_2410_09526.ballInfReg_add_coe_le`,
  `Papers.arxiv_2410_09526.IsUniformlyEpiContinuous.add_of_buc`,
  `Papers.arxiv_2410_09526.IsUniformlyEpiContinuous.add_bucMap`

## Source correspondence

- `epic.tex`: Section 3, $G_\delta$ attainment
  locus and `δ`-argmin localization, and
  five-fold diameter stability of `δ`-argmin sets.
- `mpr.tex` (lines 1–66): continuity of the parametric value
  function, Heine–Cauchy sequential characterization of uniform
  epi-continuity (line 28), joint continuity of `BUC(X)` families,
  closed-ball regularization bound, and preservation of uniform
  epi-continuity under `BUC(X)` addition.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2410_09526

/-! ### Helper Lemmas on `EReal` Coercion Arithmetic -/

private lemma ereal_add_coe_add_coe (a : EReal) (r s : ℝ) :
    a + (r : EReal) + (s : EReal) = a + ((r + s : ℝ) : EReal) := by
  cases a <;> simp [← EReal.coe_add, add_assoc]

private lemma ereal_sub_coe_eq_add_neg (a : EReal) (r : ℝ) :
    a - (r : EReal) = a + ((-r : ℝ) : EReal) := by
  rw [sub_eq_add_neg, EReal.coe_neg]

/-! ### 1. Diameter Stability of `ε`-Argmin Sets Under Uniform Epi-Continuity -/

section DiameterStability

variable {P X : Type*} [PseudoMetricSpace P] [PseudoMetricSpace X]

/-- If `epsArgmin (h p) ε` has extended diameter strictly below `r > 0` and `x` belongs to
`epsArgmin (h p) (min r (ε / 4))`, then for sufficiently small `δ > 0` every parameter
`q ∈ Metric.closedBall p δ` has `epsArgmin (h q) δ ⊆ Metric.closedBall x (2 * r)`. -/
theorem exists_epsArgmin_subset_closedBall_of_ediam_lt {h : P → X → EReal}
    (hh_proper : ∀ q, IsProperBddBelow (h q)) (hh_epi : IsUniformlyEpiContinuous h)
    {p : P} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hdiam : Metric.ediam (epsArgmin (h p) ε) < ENNReal.ofReal r)
    {x : X} (hx : x ∈ epsArgmin (h p) (min r (ε / 4))) :
    ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ,
      epsArgmin (h q) δ ⊆ Metric.closedBall x (2 * r) := by
  let μ : ℝ := min r (ε / 4)
  have hμ : 0 < μ := lt_min hr (by positivity)
  have hμr : μ ≤ r := min_le_left _ _
  have h4μ : 4 * μ ≤ ε := by
    have hle : μ ≤ ε / 4 := min_le_right _ _
    linarith
  have hx_eps : x ∈ epsArgmin (h p) ε := epsArgmin_mono (by linarith) hx
  let vp : ℝ := (⨅ z, h p z).toReal
  have hvp : ((vp : ℝ) : EReal) = ⨅ z, h p z := (hh_proper p).coe_toReal_iInf
  have hx_le : h p x ≤ ((vp + μ : ℝ) : EReal) := by
    have hmem := mem_epsArgmin_iff.mp hx
    rwa [← hvp, ← EReal.coe_add] at hmem
  have hx_ne_top : h p x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hx_le
  have hx_ne_bot : h p x ≠ ⊥ := (hh_proper p).ne_bot x
  let rx : ℝ := (h p x).toReal
  have hrx : ((rx : ℝ) : EReal) = h p x := EReal.coe_toReal hx_ne_top hx_ne_bot
  have hrx_le : rx ≤ vp + μ := EReal.coe_le_coe_iff.mp (hrx.symm ▸ hx_le)
  obtain ⟨δ₁, hδ₁, hcond1⟩ := hh_epi.cond1 p x hμ
  obtain ⟨δ₂, hδ₂, hcond2⟩ := hh_epi.cond2 p hμ
  let δ : ℝ := min (μ / 2) (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min (half_pos hμ) (lt_min hδ₁ hδ₂)
  have hδ_lt_μ : δ < μ := (min_le_left _ _).trans_lt (half_lt_self hμ)
  have hδ_le₁ : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le₂ : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, fun q hq y hy ↦ ?_⟩
  rw [Metric.mem_closedBall]
  by_contra! hdist
  have hball_r : ((vp + ε : ℝ) : EReal) ≤ ballInfReg (h p) r y := by
    rw [le_ballInfReg_iff]
    intro z hz
    have hzx : r < dist z x := by
      have hzy : dist z y ≤ r := Metric.mem_closedBall.mp hz
      have htri : dist y x ≤ dist z y + dist z x := by
        rw [dist_comm z y]
        exact dist_triangle y z x
      linarith
    have hz_not : z ∉ epsArgmin (h p) ε := by
      intro hz_mem
      have hed : edist z x < ENNReal.ofReal r :=
        (Metric.edist_le_ediam_of_mem hz_mem hx_eps).trans_lt hdiam
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hed
      exact lt_irrefl _ (hzx.trans hed)
    rw [mem_epsArgmin_iff, not_le, ← hvp, ← EReal.coe_add] at hz_not
    exact hz_not.le
  have hball_μ : ((rx + 3 * μ : ℝ) : EReal) ≤ ballInfReg (h p) μ y := by
    have hle : ((rx + 3 * μ : ℝ) : EReal) ≤ ((vp + ε : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (by linarith)
    exact hle.trans (hball_r.trans (ballInfReg_anti hμr y))
  have hqy_low : ((rx + 2 * μ : ℝ) : EReal) ≤ h q y := by
    have hq₂ : q ∈ Metric.closedBall p δ₂ := Metric.closedBall_subset_closedBall hδ_le₂ hq
    have hc2 := hcond2 y q hq₂
    rw [ereal_sub_coe_eq_add_neg] at hc2
    have hsub : ((rx + 2 * μ : ℝ) : EReal) ≤ ballInfReg (h p) μ y + ((-μ : ℝ) : EReal) := by
      calc
        ((rx + 2 * μ : ℝ) : EReal) = ((rx + 3 * μ + -μ : ℝ) : EReal) := by
          congr 1
          ring
        _ = ((rx + 3 * μ : ℝ) : EReal) + ((-μ : ℝ) : EReal) := EReal.coe_add _ _
        _ ≤ ballInfReg (h p) μ y + ((-μ : ℝ) : EReal) := add_le_add hball_μ le_rfl
    exact hsub.trans hc2
  have hq₁ : q ∈ Metric.closedBall p δ₁ := Metric.closedBall_subset_closedBall hδ_le₁ hq
  obtain ⟨xq, _, hxq⟩ := hcond1 q hq₁
  let vq : ℝ := (⨅ z, h q z).toReal
  have hvq : ((vq : ℝ) : EReal) = ⨅ z, h q z := (hh_proper q).coe_toReal_iInf
  have hvq_le : vq ≤ rx + μ := by
    have hinf_le : ((vq : ℝ) : EReal) ≤ ((rx + μ : ℝ) : EReal) := by
      rw [hvq, EReal.coe_add, hrx]
      exact (iInf_le (h q) xq).trans hxq
    exact EReal.coe_le_coe_iff.mp hinf_le
  have hqy_high : h q y ≤ ((rx + μ + δ : ℝ) : EReal) := by
    have hy_mem := mem_epsArgmin_iff.mp hy
    rw [← hvq, ← EReal.coe_add] at hy_mem
    exact hy_mem.trans (EReal.coe_le_coe_iff.mpr (by linarith))
  have hcontra : rx + 2 * μ ≤ rx + μ + δ :=
    EReal.coe_le_coe_iff.mp (hqy_low.trans hqy_high)
  linarith

/-- Uniform epi-continuity propagates extended diameter bounds on `ε`-argmin sets to nearby
parameters up to a factor of five: if `Metric.ediam (epsArgmin (h p) ε) < ENNReal.ofReal r` with
`ε > 0` and `r > 0`, then there exists `δ > 0` such that
`Metric.ediam (epsArgmin (h q) δ) < ENNReal.ofReal (5 * r)` for all `q ∈ Metric.closedBall p δ`. -/
theorem exists_ediam_epsArgmin_lt_mul_five {h : P → X → EReal}
    (hh_proper : ∀ q, IsProperBddBelow (h q)) (hh_epi : IsUniformlyEpiContinuous h)
    {p : P} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hdiam : Metric.ediam (epsArgmin (h p) ε) < ENNReal.ofReal r) :
    ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ,
      Metric.ediam (epsArgmin (h q) δ) < ENNReal.ofReal (5 * r) := by
  have hμ : 0 < min r (ε / 4) := lt_min hr (by positivity)
  obtain ⟨x, hx⟩ := epsArgmin_nonempty (hh_proper p) hμ
  obtain ⟨δ, hδ, hsub⟩ :=
    exists_epsArgmin_subset_closedBall_of_ediam_lt hh_proper hh_epi hε hr hdiam hx
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  have hed : Metric.ediam (epsArgmin (h q) δ) ≤ ENNReal.ofReal (2 * (2 * r)) :=
    ediam_le_of_subset_closedBall (hsub q hq) (by positivity)
  have hlt : ENNReal.ofReal (2 * (2 * r)) < ENNReal.ofReal (5 * r) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  exact hed.trans_lt hlt

/-- Real metric-diameter counterpart of `exists_ediam_epsArgmin_lt_mul_five`, guarded by
boundedness of `epsArgmin (h p) ε`. -/
theorem exists_diam_epsArgmin_lt_mul_five {h : P → X → EReal}
    (hh_proper : ∀ q, IsProperBddBelow (h q)) (hh_epi : IsUniformlyEpiContinuous h)
    {p : P} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hbdd : Bornology.IsBounded (epsArgmin (h p) ε))
    (hdiam : Metric.diam (epsArgmin (h p) ε) < r) :
    ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ,
      Bornology.IsBounded (epsArgmin (h q) δ) ∧ Metric.diam (epsArgmin (h q) δ) < 5 * r := by
  have hed_lt : Metric.ediam (epsArgmin (h p) ε) < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hbdd.ediam_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hdiam
  obtain ⟨δ, hδ, hq_ediam⟩ :=
    exists_ediam_epsArgmin_lt_mul_five hh_proper hh_epi hε hr hed_lt
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  have hed : Metric.ediam (epsArgmin (h q) δ) < ENNReal.ofReal (5 * r) := hq_ediam q hq
  have hq_bdd : Bornology.IsBounded (epsArgmin (h q) δ) :=
    Metric.isBounded_iff_ediam_ne_top.mpr hed.ne_top
  refine ⟨hq_bdd, ?_⟩
  have h5r : 0 < 5 * r := by positivity
  calc
    Metric.diam (epsArgmin (h q) δ) = (Metric.ediam (epsArgmin (h q) δ)).toReal := rfl
    _ < (ENNReal.ofReal (5 * r)).toReal := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hed
    _ = 5 * r := ENNReal.toReal_ofReal h5r.le

end DiameterStability

/-! ### 2. $G_\delta$ Structure of the Strong-Minimum Parameter Locus -/

section StrongMinParamSet

/-- The set of parameters `p : P` at which `h p : X → EReal` attains a strong minimum. -/
def strongMinParamSet {P X : Type*} [TopologicalSpace X] (h : P → X → EReal) : Set P :=
  {p | ∃ x₀ : X, IsStrongMin (h p) x₀}

/-- Unfolding characterization of `strongMinParamSet`. -/
theorem strongMinParamSet_def {P X : Type*} [TopologicalSpace X] (h : P → X → EReal) :
    strongMinParamSet h = {p | ∃ x₀ : X, IsStrongMin (h p) x₀} := by
  rfl

@[simp, grind =]
theorem mem_strongMinParamSet_iff {P X : Type*} [TopologicalSpace X]
    {h : P → X → EReal} {p : P} :
    p ∈ strongMinParamSet h ↔ ∃ x₀ : X, IsStrongMin (h p) x₀ := by
  rfl

/-- For a uniformly epi-continuous family of proper bounded-below objectives on a complete metric
space `X`, the set of parameters at which `h p` attains a strong minimum is a $G_\delta$ set. -/
theorem isGδ_strongMinParamSet {P X : Type*} [MetricSpace P] [MetricSpace X] [CompleteSpace X]
    {h : P → X → EReal} (hh_proper : ∀ p, IsProperBddBelow (h p))
    (hh_epi : IsUniformlyEpiContinuous h) :
    IsGδ (strongMinParamSet h) := by
  let A : ℕ → Set P := fun n ↦
    {p : P | ∃ δ > 0, Metric.ediam (epsArgmin (h p) δ) < ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n)}
  have hQ_eq_A : strongMinParamSet h = ⋂ n : ℕ, A n := by
    ext p
    rw [mem_strongMinParamSet_iff, exists_isStrongMin_iff_forall_ediam_lt (hh_proper p), mem_iInter]
    constructor
    · intro hall n
      exact hall ((5 : ℝ)⁻¹ ^ n) (by positivity)
    · intro hmem r hr
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (5 : ℝ)⁻¹ < 1)
      obtain ⟨δ, hδ, hdiam⟩ := hmem n
      exact ⟨δ, hδ, hdiam.trans (ENNReal.ofReal_lt_ofReal_iff hr |>.mpr hn)⟩
  have hA_step : ∀ n : ℕ, A (n + 1) ⊆ interior (A n) := by
    intro n p ⟨ε, hε, hdiam⟩
    have hr : (0 : ℝ) < (5 : ℝ)⁻¹ ^ (n + 1) := by positivity
    obtain ⟨δ, hδ, hq⟩ :=
      exists_ediam_epsArgmin_lt_mul_five hh_proper hh_epi hε hr hdiam
    rw [mem_interior]
    refine ⟨Metric.ball p δ, fun q hq_ball ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
    refine ⟨δ, hδ, ?_⟩
    have hed := hq q (Metric.ball_subset_closedBall hq_ball)
    have hpow : 5 * (5 : ℝ)⁻¹ ^ (n + 1) = (5 : ℝ)⁻¹ ^ n := by
      rw [pow_succ', ← mul_assoc]
      norm_num
    rwa [hpow] at hed
  have hQ_eq_int : strongMinParamSet h = ⋂ n : ℕ, interior (A n) := by
    rw [hQ_eq_A]
    ext p
    simp only [mem_iInter]
    exact ⟨fun hp n ↦ hA_step n (hp (n + 1)), fun hp n ↦ interior_subset (hp n)⟩
  rw [hQ_eq_int]
  exact .iInter_of_isOpen fun n ↦ isOpen_interior

/-- If `x₀` is a strong minimum of a lower semicontinuous member `h p` in a uniformly
epi-continuous family of proper bounded-below objectives on a complete metric space `X`, then for
every `ε > 0` there exists `δ > 0` such that `epsArgmin (h q) δ ⊆ Metric.closedBall x₀ ε` for all
`q ∈ Metric.closedBall p δ`. -/
theorem IsStrongMin.exists_epsArgmin_subset_closedBall {P X : Type*}
    [PseudoMetricSpace P] [MetricSpace X] [CompleteSpace X] {h : P → X → EReal}
    (hh_proper : ∀ q, IsProperBddBelow (h q)) (hh_epi : IsUniformlyEpiContinuous h)
    {p : P} {x₀ : X} (hx₀ : IsStrongMin (h p) x₀) (hh_lsc : LowerSemicontinuous (h p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ,
      epsArgmin (h q) δ ⊆ Metric.closedBall x₀ ε := by
  have hr : 0 < ε / 2 := half_pos hε
  obtain ⟨ε', hε', hdiam⟩ :=
    (exists_isStrongMin_iff_forall_ediam_lt (hh_proper p)).mp ⟨x₀, hx₀⟩ (ε / 2) hr
  have hμ_nonneg : 0 ≤ min (ε / 2) (ε' / 4) := le_min hr.le (by positivity)
  have hx₀_mem : x₀ ∈ epsArgmin (h p) (min (ε / 2) (ε' / 4)) :=
    hx₀.mem_epsArgmin hh_lsc hμ_nonneg
  obtain ⟨δ, hδ, hsub⟩ :=
    exists_epsArgmin_subset_closedBall_of_ediam_lt hh_proper hh_epi hε' hr hdiam hx₀_mem
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  simpa [mul_div_cancel₀ ε (two_ne_zero' ℝ)] using hsub q hq

/-- Combined $G_\delta$ regularity of `strongMinParamSet h` and local closed-ball localization of
`δ`-argmin sets around strong minimizers for a uniformly epi-continuous family of proper,
lower semicontinuous, bounded-below objectives. -/
theorem isGδ_strongMinParamSet_and_subset_closedBall {P X : Type*}
    [MetricSpace P] [MetricSpace X] [CompleteSpace X] {h : P → X → EReal}
    (hh_proper : ∀ p, IsProperBddBelow (h p)) (hh_lsc : ∀ p, LowerSemicontinuous (h p))
    (hh_epi : IsUniformlyEpiContinuous h) :
    IsGδ (strongMinParamSet h) ∧
      ∀ p : P, ∀ x₀ : X, IsStrongMin (h p) x₀ → ∀ ε > 0,
        ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ,
          epsArgmin (h q) δ ⊆ Metric.closedBall x₀ ε :=
  ⟨isGδ_strongMinParamSet hh_proper hh_epi,
    fun p _ hx₀ _ hε ↦ hx₀.exists_epsArgmin_subset_closedBall hh_proper hh_epi (hh_lsc p) hε⟩

/-- Any selection `x : P → X` assigning to each `p ∈ S` a strong minimum of `h p` is continuous on
`S` whenever `h` is a uniformly epi-continuous family of proper, lower semicontinuous,
bounded-below objectives on a complete metric space `X`. -/
theorem continuousOn_of_forall_isStrongMin {P X : Type*}
    [PseudoMetricSpace P] [MetricSpace X] [CompleteSpace X] {h : P → X → EReal}
    (hh_proper : ∀ p, IsProperBddBelow (h p)) (hh_lsc : ∀ p, LowerSemicontinuous (h p))
    (hh_epi : IsUniformlyEpiContinuous h) {S : Set P} {x : P → X}
    (hx : ∀ p ∈ S, IsStrongMin (h p) (x p)) :
    ContinuousOn x S := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  have hr : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδ, hsub⟩ :=
    (hx p hp).exists_epsArgmin_subset_closedBall hh_proper hh_epi (hh_lsc p) hr
  refine ⟨δ, hδ, fun q hqS hqp ↦ ?_⟩
  have hq_mem : q ∈ Metric.closedBall p δ := Metric.mem_closedBall.mpr hqp.le
  have hxq_mem : x q ∈ epsArgmin (h q) δ := (hx q hqS).mem_epsArgmin (hh_lsc q) hδ.le
  have hxq_ball : x q ∈ Metric.closedBall (x p) (ε / 2) := hsub q hq_mem hxq_mem
  exact (Metric.mem_closedBall.mp hxq_ball).trans_lt (half_lt_self hε)

end StrongMinParamSet

/-! ### 3. Continuity of the Parametric Value Function -/

section ValueFun

/-- The real-valued parametric value function `V(p) = (⨅ x, f p x).toReal`. -/
noncomputable def valueFun {P X : Type*} (f : P → X → EReal) (p : P) : ℝ :=
  (⨅ x, f p x).toReal

/-- Unfolding characterization of `valueFun`. -/
theorem valueFun_def {P X : Type*} (f : P → X → EReal) (p : P) :
    valueFun f p = (⨅ x, f p x).toReal := by
  rfl

/-- For a proper bounded-below member `f p`, coercing `valueFun f p` back to `EReal` recovers the
global infimum `⨅ x, f p x`. -/
theorem coe_valueFun {P X : Type*} {f : P → X → EReal} {p : P}
    (hf : IsProperBddBelow (f p)) :
    ((valueFun f p : ℝ) : EReal) = ⨅ x, f p x :=
  hf.coe_toReal_iInf

/-- If `f : P → X → EReal` is proper and bounded below at every parameter and uniformly
epi-continuous, then its real-valued value function `valueFun f` is continuous on `P`. -/
theorem IsUniformlyEpiContinuous.continuous_valueFun {P X : Type*}
    [PseudoMetricSpace P] [PseudoMetricSpace X] {f : P → X → EReal}
    (hf_proper : ∀ p, IsProperBddBelow (f p)) (hf_epi : IsUniformlyEpiContinuous f) :
    Continuous (valueFun f) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  let η : ℝ := ε / 3
  have hη : 0 < η := by positivity
  obtain ⟨xp, hxp⟩ := (hf_proper p).exists_lt_iInf_add hη
  obtain ⟨δ₁, hδ₁, hcond1⟩ := hf_epi.cond1 p xp hη
  obtain ⟨δ₂, hδ₂, hcond2⟩ := hf_epi.cond2 p hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hqp ↦ ?_⟩
  have hq₁ : q ∈ Metric.closedBall p δ₁ :=
    Metric.mem_closedBall.mpr (hqp.le.trans (min_le_left _ _))
  have hq₂ : q ∈ Metric.closedBall p δ₂ :=
    Metric.mem_closedBall.mpr (hqp.le.trans (min_le_right _ _))
  have hup : valueFun f q ≤ valueFun f p + 2 * η := by
    obtain ⟨xq, _, hxq⟩ := hcond1 q hq₁
    have hxp_le : f p xp ≤ ((valueFun f p + η : ℝ) : EReal) := by
      rw [EReal.coe_add, coe_valueFun (hf_proper p)]
      exact hxp.le
    have hfq_le : ((valueFun f q : ℝ) : EReal) ≤ ((valueFun f p + 2 * η : ℝ) : EReal) := by
      calc
        ((valueFun f q : ℝ) : EReal) = ⨅ x, f q x := coe_valueFun (hf_proper q)
        _ ≤ f q xq := iInf_le (f q) xq
        _ ≤ f p xp + (η : EReal) := hxq
        _ ≤ ((valueFun f p + η : ℝ) : EReal) + (η : EReal) := add_le_add hxp_le le_rfl
        _ = ((valueFun f p + 2 * η : ℝ) : EReal) := by
          rw [← EReal.coe_add]
          congr 1
          ring
    exact EReal.coe_le_coe_iff.mp hfq_le
  have hlow : valueFun f p - η ≤ valueFun f q := by
    have hall : ∀ x : X, ((valueFun f p - η : ℝ) : EReal) ≤ f q x := by
      intro x
      have hreg : ((valueFun f p : ℝ) : EReal) ≤ ballInfReg (f p) η x := by
        rw [coe_valueFun (hf_proper p)]
        exact iInf_le_ballInfReg (f p) η x
      have hc2 := hcond2 x q hq₂
      rw [ereal_sub_coe_eq_add_neg] at hc2
      have hsub : ((valueFun f p - η : ℝ) : EReal) ≤ ballInfReg (f p) η x + ((-η : ℝ) : EReal) := by
        rw [sub_eq_add_neg, EReal.coe_add]
        exact add_le_add hreg le_rfl
      exact hsub.trans hc2
    have hinf : ((valueFun f p - η : ℝ) : EReal) ≤ ((valueFun f q : ℝ) : EReal) := by
      rw [coe_valueFun (hf_proper q)]
      exact le_iInf hall
    exact EReal.coe_le_coe_iff.mp hinf
  dsimp only [η] at hup hlow
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- If `f : P → X → EReal` is proper and bounded below at every parameter and uniformly
epi-continuous, then the extended-real infimum map `p ↦ ⨅ x, f p x` is continuous on `P`. -/
theorem IsUniformlyEpiContinuous.continuous_iInf {P X : Type*}
    [PseudoMetricSpace P] [PseudoMetricSpace X] {f : P → X → EReal}
    (hf_proper : ∀ p, IsProperBddBelow (f p)) (hf_epi : IsUniformlyEpiContinuous f) :
    Continuous (fun p ↦ ⨅ x, f p x) :=
  (continuous_coe_real_ereal.comp (hf_epi.continuous_valueFun hf_proper)).congr
    fun p ↦ coe_valueFun (hf_proper p)

end ValueFun

/-! ### 4. Heine–Cauchy Sequential Characterization of Uniform Epi-Continuity -/

section Sequential

private lemma tendsto_of_mem_closedBall_one_div {P : Type*} [PseudoMetricSpace P]
    {p : P} {u : ℕ → P} (hu : ∀ n : ℕ, u n ∈ Metric.closedBall p (1 / ((n : ℝ) + 1))) :
    Tendsto u atTop (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun n ↦ dist_nonneg)
    (fun n ↦ Metric.mem_closedBall.mp (hu n))
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Sequential (Heine–Cauchy) characterization of `IsUniformlyEpiContinuous`: a family
`f : P → X → EReal` is uniformly epi-continuous if and only if along every sequence `u n → p` in
`P`, the pointwise approximate recovery and uniform regularized lower-bound conditions hold
eventually in `n`. -/
theorem isUniformlyEpiContinuous_iff_tendsto_nat {P X : Type*}
    [PseudoMetricSpace P] [PseudoMetricSpace X] (f : P → X → EReal) :
    IsUniformlyEpiContinuous f ↔
      ∀ p : P, ∀ u : ℕ → P, Tendsto u atTop (𝓝 p) →
        (∀ x : X, ∀ ε > 0, ∀ᶠ n in atTop,
          ∃ xn ∈ Metric.closedBall x ε, f (u n) xn ≤ f p x + (ε : EReal)) ∧
        (∀ ε > 0, ∀ᶠ n in atTop, ∀ x : X,
          ballInfReg (f p) ε x - (ε : EReal) ≤ f (u n) x) := by
  rw [isUniformlyEpiContinuous_iff]
  constructor
  · rintro ⟨hc1, hc2⟩ p u hu
    refine ⟨fun x ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · obtain ⟨δ, hδ, hq⟩ := hc1 p x ε hε
      filter_upwards [hu.eventually (Metric.closedBall_mem_nhds p hδ)] with n hn
      exact hq (u n) hn
    · obtain ⟨δ, hδ, hq⟩ := hc2 p ε hε
      filter_upwards [hu.eventually (Metric.closedBall_mem_nhds p hδ)] with n hn x
      exact hq x (u n) hn
  · intro hseq
    refine ⟨fun p x ε hε ↦ ?_, fun p ε hε ↦ ?_⟩
    · by_contra! hnot
      have hex : ∀ n : ℕ, ∃ q ∈ Metric.closedBall p (1 / ((n : ℝ) + 1)),
          ∀ xq ∈ Metric.closedBall x ε, ¬ (f q xq ≤ f p x + (ε : EReal)) := by
        intro n
        obtain ⟨q, hq, hfail⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
        exact ⟨q, hq, fun xq hxq hle ↦ not_le_of_gt (hfail xq hxq) hle⟩
      choose u hu_ball hu_fail using hex
      have hu : Tendsto u atTop (𝓝 p) := tendsto_of_mem_closedBall_one_div hu_ball
      obtain ⟨n, xq, hxq, hle⟩ := ((hseq p u hu).1 x ε hε).exists
      exact hu_fail n xq hxq hle
    · by_contra! hnot
      have hex : ∀ n : ℕ, ∃ xn : X, ∃ q ∈ Metric.closedBall p (1 / ((n : ℝ) + 1)),
          ¬ (ballInfReg (f p) ε xn - (ε : EReal) ≤ f q xn) := by
        intro n
        obtain ⟨xn, q, hq, hlt⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
        exact ⟨xn, q, hq, hlt.not_ge⟩
      choose xseq u hu_ball hu_fail using hex
      have hu : Tendsto u atTop (𝓝 p) := tendsto_of_mem_closedBall_one_div hu_ball
      obtain ⟨n, hn⟩ := ((hseq p u hu).2 ε hε).exists
      exact hu_fail n (hn (xseq n))

end Sequential

/-! ### 5. Stability of Uniform Epi-Continuity Under `BUC(X)` Addition -/

section AdditionStability

/-- If `g p` is uniformly continuous on `X` and `q ↦ g q` converges to `g p` uniformly on `X` as
`q → p`, then `(q, y) ↦ g q y` is locally close to `g p x` uniformly over `x : X`. -/
theorem exists_abs_sub_lt_of_buc {P X : Type*} [PseudoMetricSpace P] [PseudoMetricSpace X]
    {g : P → X → ℝ} {p : P} (huc : UniformContinuous (g p))
    (hcont : ∀ ε > 0, ∃ δ > 0, ∀ q, dist q p < δ → ∀ x, |g q x - g p x| < ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ, ∀ x : X,
      ∀ y ∈ Metric.closedBall x δ, |g q y - g p x| < ε := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ₁, hδ₁, hq⟩ := hcont (ε / 2) hε2
  obtain ⟨δ₂, hδ₂, hyx⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) hε2
  let δ : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hδ_lt₁ : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  have hδ_lt₂ : δ < δ₂ := (min_le_right _ _).trans_lt (half_lt_self hδ₂)
  refine ⟨δ, hδ, fun q hq_ball x y hy_ball ↦ ?_⟩
  have hqp : dist q p < δ₁ := (Metric.mem_closedBall.mp hq_ball).trans_lt hδ_lt₁
  have hyx_lt : dist y x < δ₂ := (Metric.mem_closedBall.mp hy_ball).trans_lt hδ_lt₂
  have h1 : |g q y - g p y| < ε / 2 := hq q hqp y
  have h2 : |g p y - g p x| < ε / 2 := by
    simpa [Real.dist_eq] using hyx hyx_lt
  calc
    |g q y - g p x| = |(g q y - g p y) + (g p y - g p x)| := by ring_nf
    _ ≤ |g q y - g p y| + |g p y - g p x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- If each `g p` is uniformly continuous on `X`, `q ↦ g q` is continuous in supremum distance,
and `x : P → X` is continuous on `S`, then `p ↦ g p (x p)` is continuous on `S`. -/
theorem continuousOn_apply_of_buc {P X : Type*} [PseudoMetricSpace P] [PseudoMetricSpace X]
    {g : P → X → ℝ} (huc : ∀ p, UniformContinuous (g p))
    (hcont : ∀ p, ∀ ε > 0, ∃ δ > 0, ∀ q, dist q p < δ → ∀ y, |g q y - g p y| < ε)
    {S : Set P} {x : P → X} (hx : ContinuousOn x S) :
    ContinuousOn (fun p ↦ g p (x p)) S := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨δ₁, hδ₁, hjt⟩ := exists_abs_sub_lt_of_buc (huc p) (hcont p) ε hε
  obtain ⟨δ₂, hδ₂, hx_cont⟩ := Metric.continuousWithinAt_iff.mp (hx p hp) δ₁ hδ₁
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hqS hqp ↦ ?_⟩
  have hq_ball : q ∈ Metric.closedBall p δ₁ :=
    Metric.mem_closedBall.mpr (hqp.le.trans (min_le_left _ _))
  have hxq_ball : x q ∈ Metric.closedBall (x p) δ₁ :=
    Metric.mem_closedBall.mpr (hx_cont hqS (hqp.trans_le (min_le_right _ _))).le
  simpa [Real.dist_eq] using hjt q hq_ball (x p) (x q) hxq_ball

/-- Evaluation of a continuous `BUC(X)`-valued family `g` along a map `x : P → X` continuous on `S`
is continuous on `S`. -/
theorem Continuous.continuousOn_bucMap_apply {P X : Type*}
    [PseudoMetricSpace P] [PseudoMetricSpace X]
    {g : P → BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ} (hg : Continuous g)
    {S : Set P} {x : P → X} (hx : ContinuousOn x S) :
    ContinuousOn (fun p ↦ (g p : X →ᵇ ℝ) (x p)) S := by
  refine continuousOn_apply_of_buc
    (fun p ↦ (BoundedContinuousFunction.mem_uniformContinuousSubmodule _).mp (g p).2)
    (fun p ε hε ↦ ?_) hx
  obtain ⟨δ, hδ, hq⟩ := Metric.continuous_iff.mp hg p ε hε
  refine ⟨δ, hδ, fun q hqp y ↦ ?_⟩
  exact (BoundedContinuousFunction.dist_coe_le_dist y).trans_lt (hq q hqp)

/-- Closed-ball infimal regularization bound for `v + g`: if `|g y - g x| ≤ η` on
`Metric.closedBall x ξ`, then
`ballInfReg (fun y ↦ v y + (g y : EReal)) ξ x ≤ ballInfReg v ξ x + ((g x + η : ℝ) : EReal)`. -/
theorem ballInfReg_add_coe_le {X : Type*} [PseudoMetricSpace X] {v : X → EReal} {g : X → ℝ}
    {x : X} {ξ η : ℝ} (hg : ∀ y ∈ Metric.closedBall x ξ, |g y - g x| ≤ η) :
    ballInfReg (fun y ↦ v y + (g y : EReal)) ξ x ≤
      ballInfReg v ξ x + ((g x + η : ℝ) : EReal) := by
  by_contra! hlt
  obtain ⟨d, hd_low, hd_high⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  let c : ℝ := d - (g x + η)
  have hlt_c : ballInfReg v ξ x < (c : EReal) := by
    cases hval : ballInfReg v ξ x with
    | bot => exact EReal.bot_lt_coe c
    | coe r =>
      rw [hval, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hd_low
      rw [EReal.coe_lt_coe_iff]
      dsimp [c]
      linarith
    | top =>
      rw [hval, EReal.top_add_coe] at hd_low
      exact absurd hd_low (not_top_lt)
  have hnot_le : ¬ ((c : EReal) ≤ ballInfReg v ξ x) := hlt_c.not_ge
  rw [le_ballInfReg_iff] at hnot_le
  push Not at hnot_le
  obtain ⟨y, hy_mem, hvy⟩ := hnot_le
  have hgy : g y ≤ g x + η := by
    have habs := abs_sub_le_iff.mp (hg y hy_mem)
    linarith
  have hle_d : ballInfReg (fun z ↦ v z + (g z : EReal)) ξ x ≤ (d : EReal) := by
    calc
      ballInfReg (fun z ↦ v z + (g z : EReal)) ξ x ≤ v y + (g y : EReal) :=
        ballInfReg_le_of_mem_closedBall hy_mem
      _ ≤ (c : EReal) + ((g x + η : ℝ) : EReal) :=
        add_le_add hvy.le (EReal.coe_le_coe_iff.mpr hgy)
      _ = (d : EReal) := by
        rw [← EReal.coe_add]
        congr 1
        dsimp [c]
        ring
  exact lt_irrefl _ (hd_high.trans_le hle_d)

/-- Uniform epi-continuity is preserved under adding a family `g : P → X → ℝ` of uniformly
continuous functions varying continuously in supremum distance with the parameter `p`. -/
theorem IsUniformlyEpiContinuous.add_of_buc {P X : Type*}
    [PseudoMetricSpace P] [PseudoMetricSpace X] {f : P → X → EReal} {g : P → X → ℝ}
    (hf : IsUniformlyEpiContinuous f) (huc : ∀ p, UniformContinuous (g p))
    (hcont : ∀ p, ∀ ε > 0, ∃ δ > 0, ∀ q, dist q p < δ → ∀ x, |g q x - g p x| < ε) :
    IsUniformlyEpiContinuous (fun p x ↦ f p x + (g p x : EReal)) := by
  rw [isUniformlyEpiContinuous_iff]
  refine ⟨fun p x ε hε ↦ ?_, fun p ε hε ↦ ?_⟩
  · have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨δ₁, hδ₁, hjt⟩ := exists_abs_sub_lt_of_buc (huc p) (hcont p) (ε / 2) hε2
    let ξ : ℝ := min (ε / 2) δ₁
    have hξ : 0 < ξ := lt_min hε2 hδ₁
    have hξ_le_ε2 : ξ ≤ ε / 2 := min_le_left _ _
    have hξ_le_δ₁ : ξ ≤ δ₁ := min_le_right _ _
    obtain ⟨δ₂, hδ₂, hc1⟩ := hf.cond1 p x hξ
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq ↦ ?_⟩
    have hq₁ : q ∈ Metric.closedBall p δ₁ :=
      Metric.closedBall_subset_closedBall (min_le_left _ _) hq
    have hq₂ : q ∈ Metric.closedBall p δ₂ :=
      Metric.closedBall_subset_closedBall (min_le_right _ _) hq
    obtain ⟨xq, hxq_ξ, hfq⟩ := hc1 q hq₂
    have hxq_ε : xq ∈ Metric.closedBall x ε :=
      Metric.closedBall_subset_closedBall (by linarith) hxq_ξ
    have hxq_δ₁ : xq ∈ Metric.closedBall x δ₁ :=
      Metric.closedBall_subset_closedBall hξ_le_δ₁ hxq_ξ
    have hg_lt : |g q xq - g p x| < ε / 2 := hjt q hq₁ x xq hxq_δ₁
    have hg_le : g q xq ≤ g p x + ε / 2 := by
      have habs := abs_sub_lt_iff.mp hg_lt
      linarith
    refine ⟨xq, hxq_ε, ?_⟩
    calc
      f q xq + (g q xq : EReal)
        ≤ (f p x + (ξ : EReal)) + ((g p x + ε / 2 : ℝ) : EReal) :=
          add_le_add hfq (EReal.coe_le_coe_iff.mpr hg_le)
      _ = f p x + ((ξ + (g p x + ε / 2) : ℝ) : EReal) :=
          ereal_add_coe_add_coe (f p x) ξ (g p x + ε / 2)
      _ ≤ f p x + ((g p x + ε : ℝ) : EReal) :=
          add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by linarith))
      _ = f p x + (g p x : EReal) + (ε : EReal) :=
          (ereal_add_coe_add_coe (f p x) (g p x) ε).symm
  · have hε3 : 0 < ε / 3 := by positivity
    obtain ⟨ξ₀, hξ₀, huc_ξ₀⟩ := Metric.uniformContinuous_iff.mp (huc p) (ε / 3) hε3
    let ξ : ℝ := min (ε / 3) (ξ₀ / 2)
    have hξ : 0 < ξ := lt_min hε3 (half_pos hξ₀)
    have hξ_le_ε3 : ξ ≤ ε / 3 := min_le_left _ _
    have hξ_lt_ξ₀ : ξ < ξ₀ := (min_le_right _ _).trans_lt (half_lt_self hξ₀)
    obtain ⟨δ₁, hδ₁, hg_p⟩ := hcont p ξ hξ
    obtain ⟨δ₂, hδ₂, hc2⟩ := hf.cond2 p hξ
    let δ : ℝ := min (δ₁ / 2) δ₂
    have hδ : 0 < δ := lt_min (half_pos hδ₁) hδ₂
    have hδ_lt₁ : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
    refine ⟨δ, hδ, fun x q hq ↦ ?_⟩
    have hq_lt₁ : dist q p < δ₁ := (Metric.mem_closedBall.mp hq).trans_lt hδ_lt₁
    have hq₂ : q ∈ Metric.closedBall p δ₂ :=
      Metric.closedBall_subset_closedBall (min_le_right _ _) hq
    have hg_ball : ∀ y ∈ Metric.closedBall x ξ, |g p y - g p x| ≤ ε / 3 := by
      intro y hy
      have hyx : dist y x < ξ₀ := (Metric.mem_closedBall.mp hy).trans_lt hξ_lt_ξ₀
      have hlt : dist (g p y) (g p x) < ε / 3 := huc_ξ₀ hyx
      rw [Real.dist_eq] at hlt
      exact hlt.le
    have hreg : ballInfReg (fun y ↦ f p y + (g p y : EReal)) ξ x ≤
        ballInfReg (f p) ξ x + ((g p x + ε / 3 : ℝ) : EReal) :=
      ballInfReg_add_coe_le hg_ball
    have hreg_ε : ballInfReg (fun y ↦ f p y + (g p y : EReal)) ε x ≤
        ballInfReg (fun y ↦ f p y + (g p y : EReal)) ξ x :=
      ballInfReg_anti (by linarith) x
    have hgq : g p x - ξ ≤ g q x := by
      have habs := abs_sub_lt_iff.mp (hg_p q hq_lt₁ x)
      linarith
    have hfq : ballInfReg (f p) ξ x + ((-ξ : ℝ) : EReal) ≤ f q x := by
      simpa [ereal_sub_coe_eq_add_neg] using hc2 x q hq₂
    calc
      ballInfReg (fun y ↦ f p y + (g p y : EReal)) ε x - (ε : EReal)
        = ballInfReg (fun y ↦ f p y + (g p y : EReal)) ε x + ((-ε : ℝ) : EReal) :=
          ereal_sub_coe_eq_add_neg _ ε
      _ ≤ (ballInfReg (f p) ξ x + ((g p x + ε / 3 : ℝ) : EReal)) + ((-ε : ℝ) : EReal) :=
          add_le_add (hreg_ε.trans hreg) le_rfl
      _ = ballInfReg (f p) ξ x + ((g p x + ε / 3 + -ε : ℝ) : EReal) :=
          ereal_add_coe_add_coe _ _ _
      _ ≤ ballInfReg (f p) ξ x + ((-ξ + (g p x - ξ) : ℝ) : EReal) :=
          add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by linarith))
      _ = (ballInfReg (f p) ξ x + ((-ξ : ℝ) : EReal)) + ((g p x - ξ : ℝ) : EReal) :=
          (ereal_add_coe_add_coe _ _ _).symm
      _ ≤ f q x + (g q x : EReal) :=
          add_le_add hfq (EReal.coe_le_coe_iff.mpr hgq)

/-- Uniform epi-continuity is preserved under adding a continuous map
`g : P → BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ`. -/
theorem IsUniformlyEpiContinuous.add_bucMap {P X : Type*}
    [PseudoMetricSpace P] [PseudoMetricSpace X] {f : P → X → EReal}
    (hf : IsUniformlyEpiContinuous f)
    {g : P → BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ} (hg : Continuous g) :
    IsUniformlyEpiContinuous (fun p x ↦ f p x + (((g p : X →ᵇ ℝ) x : ℝ) : EReal)) := by
  refine hf.add_of_buc
    (fun p ↦ (BoundedContinuousFunction.mem_uniformContinuousSubmodule _).mp (g p).2)
    fun p ε hε ↦ ?_
  obtain ⟨δ, hδ, hq⟩ := Metric.continuous_iff.mp hg p ε hε
  refine ⟨δ, hδ, fun q hqp x ↦ ?_⟩
  exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (hq q hqp)

end AdditionStability

end Papers.arxiv_2410_09526
