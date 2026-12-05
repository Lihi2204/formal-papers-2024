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

public import PaperLib.Probability.Copula.Archimedean.AliMikhailHaq
public import Papers.arxiv_2404_17404.CondDepFrank

/-!
# Bivariate Ali–Mikhail–Haq Distributions and Conditional Dependence (Proposition 2.3)

This module formalizes bivariate Ali–Mikhail–Haq (AMH) distributions (`IsBivariateAMH`,
`amhMeasure`, Definition 2.3) and Proposition 2.3 of Zhaolei Cui and Yuebao Wang
(`arXiv:2404.17404`), proving uniform conditional dependence for `θ ∈ (-1, 1)` and, at the
boundary `θ = -1`, pointwise convergence on `rightPosSupport (P.map Y)`, local uniform convergence
on `rightPosSupport (P.map Y) ∩ (0, y₀]`, and failure of global uniform conditional dependence.

## Main declarations

- `IsBivariateAMH`, `isBivariateAMH_def`, `isBivariateAMH_iff`, `amhMeasure`, `amhMeasure_def`,
  `instIsProbabilityMeasureAmhMeasure`, `fst_amhMeasure`, `snd_amhMeasure`,
  `isBivariateAMH_amhMeasure`: Definition 2.3 and canonical realization.
- `prop2_3_amh_condTailLim`, `prop2_3_amh_isCondDepWith`, `prop2_3_amh_neg_one_pointwise`,
  `prop2_3_amh_neg_one_uniform`, `prop2_3_amh_neg_one_not_isCondDep`, `prop2_3_amh_neg_one`:
  repaired Proposition 2.3.

## Source correspondence

- `main.tex` (`arXiv:2404.17404`), lines 462–539 (Definition 2.3
  and Proposition 2.3).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2404_17404

/-! ### Definition 2.3 and Repaired Proposition 2.3 (Bivariate AMH) -/

section BivariateAMH

/-- **Bivariate Ali–Mikhail–Haq (AMH) distribution** with parameter `θ ∈ [-1, 1)`: the joint
CDF at `(x, y)` equals `F(x) G(y) / (1 - θ (1 - F(x)) (1 - G(y)))`. -/
def IsBivariateAMH {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (θ : ℝ) : Prop :=
  θ ∈ Set.Ico (-1 : ℝ) 1 ∧ ∀ x y : ℝ, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} =
    cdf (P.map X) x * cdf (P.map Y) y /
      (1 - θ * (1 - cdf (P.map X) x) * (1 - cdf (P.map Y) y))

/-- Definitional unfolding of `IsBivariateAMH`. -/
theorem isBivariateAMH_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (θ : ℝ) :
    IsBivariateAMH P X Y θ ↔
      θ ∈ Set.Ico (-1 : ℝ) 1 ∧ ∀ x y : ℝ, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} =
        cdf (P.map X) x * cdf (P.map Y) y /
          (1 - θ * (1 - cdf (P.map X) x) * (1 - cdf (P.map Y) y)) := Iff.rfl

/-- Characterization of `IsBivariateAMH`. -/
@[simp, grind =]
theorem isBivariateAMH_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (θ : ℝ) :
    IsBivariateAMH P X Y θ ↔
      θ ∈ Set.Ico (-1 : ℝ) 1 ∧ ∀ x y : ℝ, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} =
        cdf (P.map X) x * cdf (P.map Y) y /
          (1 - θ * (1 - cdf (P.map X) x) * (1 - cdf (P.map Y) y)) := Iff.rfl

/-- Canonical bivariate AMH probability measure on `ℝ × ℝ` with prescribed marginals `μ, ν` and
dependence parameter `θ ∈ [-1, 1)`. -/
def amhMeasure (μ ν : Measure ℝ) (θ : ℝ) (hθ : θ ∈ Set.Ico (-1 : ℝ) 1) : Measure (ℝ × ℝ) :=
  copulaCoupling μ ν (Copula.aliMikhailHaq (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)

/-- Definitional unfolding of `amhMeasure`. -/
theorem amhMeasure_def (μ ν : Measure ℝ) (θ : ℝ) (hθ : θ ∈ Set.Ico (-1 : ℝ) 1) :
    amhMeasure μ ν θ hθ =
      copulaCoupling μ ν (Copula.aliMikhailHaq (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩) :=
  (rfl)

/-- Every `amhMeasure μ ν θ hθ` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureAmhMeasure (μ ν : Measure ℝ) (θ : ℝ)
    (hθ : θ ∈ Set.Ico (-1 : ℝ) 1) : IsProbabilityMeasure (amhMeasure μ ν θ hθ) :=
  isProbabilityMeasure_copulaCoupling μ ν
    (Copula.aliMikhailHaq (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)

/-- The first marginal of `amhMeasure μ ν θ hθ` is `μ`. -/
@[simp]
theorem fst_amhMeasure (μ ν : Measure ℝ) [IsProbabilityMeasure μ] (θ : ℝ)
    (hθ : θ ∈ Set.Ico (-1 : ℝ) 1) : (amhMeasure μ ν θ hθ).fst = μ :=
  fst_copulaCoupling μ ν (Copula.aliMikhailHaq (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)

/-- The second marginal of `amhMeasure μ ν θ hθ` is `ν`. -/
@[simp]
theorem snd_amhMeasure (μ ν : Measure ℝ) [IsProbabilityMeasure ν] (θ : ℝ)
    (hθ : θ ∈ Set.Ico (-1 : ℝ) 1) : (amhMeasure μ ν θ hθ).snd = ν :=
  snd_copulaCoupling μ ν (Copula.aliMikhailHaq (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)

/-- The canonical `amhMeasure μ ν θ hθ` satisfies `IsBivariateAMH` with marginals `μ` and `ν`. -/
theorem isBivariateAMH_amhMeasure (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (θ : ℝ) (hθ : θ ∈ Set.Ico (-1 : ℝ) 1) :
    IsBivariateAMH (amhMeasure μ ν θ hθ) Prod.fst Prod.snd θ := by
  refine ⟨hθ, fun x y ↦ ?_⟩
  have h1 : (amhMeasure μ ν θ hθ).map Prod.fst = μ := fst_amhMeasure μ ν θ hθ
  have h2 : (amhMeasure μ ν θ hθ).map Prod.snd = ν := snd_amhMeasure μ ν θ hθ
  rw [h1, h2]
  have hθ_mem : -θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  exact (measureReal_Iic_copulaCoupling μ ν (Copula.aliMikhailHaq (-θ) hθ_mem) x y).trans
    (by rw [Copula.aliMikhailHaq_apply]; ring)

private lemma amh_denom_pos {θ u v : ℝ} (hθ : θ ∈ Set.Ico (-1 : ℝ) 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : 0 < 1 - θ * (1 - u) * (1 - v) := by
  have hprod : 0 ≤ (1 - u) * (1 - v) ∧ (1 - u) * (1 - v) ≤ 1 :=
    ⟨mul_nonneg (by linarith) (by linarith), by nlinarith⟩
  rcases le_or_gt θ 0 with hneg | _
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hprod.1]
  · nlinarith [hθ.2]

/-- Exact right-interval conditional tail limit for a bivariate AMH random vector `(X, Y)` with
parameter `θ ∈ [-1, 1)` and atomless second marginal `Y`. -/
theorem prop2_3_amh_condTailLim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ : ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (P.map Y)] (hAMH : IsBivariateAMH P X Y θ) (x : ℝ)
    {y : ℝ} (hy : y ∈ ProbabilityTheory.rightPosSupport (P.map Y)) :
    HasCondTailLim P X Y x y ∧
      condTailLim P X Y x y =
        (1 - cdf (P.map X) x) *
          (1 + θ - 2 * θ * (1 - cdf (P.map Y) y) - θ * (1 - cdf (P.map X) x) +
            θ ^ 2 * (1 - cdf (P.map X) x) * (1 - cdf (P.map Y) y) ^ 2) /
          (1 - θ * (1 - cdf (P.map X) x) * (1 - cdf (P.map Y) y)) ^ 2 := by
  obtain ⟨hθ, hcdf⟩ := hAMH
  let u := cdf (P.map X) x; let v := cdf (P.map Y) y
  let Φ : ℝ → ℝ → ℝ := fun a b ↦ a * b / (1 - θ * (1 - a) * (1 - b))
  let D : ℝ := 1 - θ * (1 - u) * (1 - v)
  let L : ℝ := (1 - u) * (1 + θ - 2 * θ * (1 - v) - θ * (1 - u) +
    θ ^ 2 * (1 - u) * (1 - v) ^ 2) / D ^ 2
  have hD_pos : 0 < D :=
    amh_denom_pos hθ (cdf_nonneg _ _) (cdf_le_one _ _) (cdf_nonneg _ _) (cdf_le_one _ _)
  have hnum_deriv : HasDerivAt (fun b : ℝ ↦ u * b) u v := by
    simpa using (hasDerivAt_id v).const_mul u
  have h1b : HasDerivAt (fun b : ℝ ↦ 1 - b) (-1) v := by
    simpa using (hasDerivAt_id v).const_sub (1 : ℝ)
  have hden_deriv : HasDerivAt (fun b : ℝ ↦ 1 - θ * (1 - u) * (1 - b)) (θ * (1 - u)) v := by
    simpa [mul_assoc] using (h1b.const_mul (θ * (1 - u))).const_sub (1 : ℝ)
  have hq_deriv : HasDerivAt (fun b : ℝ ↦ Φ u b) (1 - L) v := by
    have hq := hnum_deriv.div hden_deriv hD_pos.ne'
    change HasDerivAt (fun b : ℝ ↦ Φ u b) _ v at hq
    convert hq using 1
    have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD_pos.ne'
    have hD_eq : 1 - θ * (1 - u) * (1 - v) = D := rfl
    dsimp only [L]
    rw [hD_eq, sub_eq_iff_eq_add', div_add' _ _ _ hD2, div_mul_cancel₀ _ hD2, eq_div_iff hD2]
    dsimp only [D]; ring
  exact condTailLim_of_jointCdf_hasDerivAt hX hY Φ hcdf hy hq_deriv

/-- **Repaired Proposition 2.3 (`θ ∈ (-1, 1)`)**: a bivariate AMH random vector `(X, Y)` with
`θ ∈ (-1, 1)`, `HasInfiniteRightEndpoint (cdf (P.map X))`, and atomless second marginal
(`NullSingletonClass (P.map Y)`) satisfies `IsCondDepWith` with
`s y = 1 + θ * (1 - 2 * (1 - cdf (P.map Y) y))`. -/
theorem prop2_3_amh_isCondDepWith {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ : ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (P.map Y)] (hinf : HasInfiniteRightEndpoint (cdf (P.map X)))
    (hθ_gt : -1 < θ) (hAMH : IsBivariateAMH P X Y θ) :
    IsCondDepWith P X Y (fun y ↦ 1 + θ * (1 - 2 * (1 - cdf (P.map Y) y))) := by
  have hθ : θ ∈ Set.Ico (-1 : ℝ) 1 := hAMH.1
  have hθ_abs : |θ| < 1 := abs_lt.mpr ⟨hθ_gt, hθ.2⟩
  have hc_pos : 0 < 1 - |θ| := sub_pos.mpr hθ_abs
  have hs_meas : Measurable (fun y ↦ 1 + θ * (1 - 2 * (1 - cdf (P.map Y) y))) :=
    measurable_const.add (measurable_const.mul (measurable_const.sub
      (measurable_const.mul (measurable_const.sub (monotone_cdf _).measurable))))
  have hs_pos : ∀ y > 0, 0 < 1 + θ * (1 - 2 * (1 - cdf (P.map Y) y)) := fun y _ ↦ by
    have hv_bd : |1 - 2 * (1 - cdf (P.map Y) y)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [cdf_nonneg (P.map Y) y], by linarith [cdf_le_one (P.map Y) y]⟩
    have hmul : |θ * (1 - 2 * (1 - cdf (P.map Y) y))| ≤ |θ| := by
      rw [abs_mul]; nlinarith [abs_nonneg θ]
    linarith [(abs_le.mp hmul).1]
  rw [isCondDepWith_iff]
  refine ⟨hs_meas, hs_pos, hinf,
    fun x y hy ↦ (prop2_3_amh_condTailLim hX hY hAMH x hy).1, fun ε hε ↦ ?_⟩
  let C : ℝ := 4 * (3 + 2 / (1 - |θ|))
  have hC_pos : 0 < C := by positivity
  have h1F_tend : Tendsto (fun x ↦ 1 - cdf (P.map X) x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop (P.map X))
  filter_upwards [h1F_tend.eventually
    (Iio_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (div_pos hε hC_pos)))] with x hx y hy
  have hu_half : 1 - cdf (P.map X) x ≤ 1 / 2 := hx.le.trans (min_le_left _ _)
  have hu_eps : 1 - cdf (P.map X) x ≤ ε / C := hx.le.trans (min_le_right _ _)
  let uBar := 1 - cdf (P.map X) x; let vBar := 1 - cdf (P.map Y) y
  have huBar_pos : 0 < uBar := hinf.one_sub_pos x
  have hvBar_nn : 0 ≤ vBar := sub_nonneg.mpr (cdf_le_one _ _)
  have hvBar_le1 : vBar ≤ 1 := sub_le_self _ (cdf_nonneg _ _)
  let sv := 1 + θ * (1 - 2 * vBar)
  have hsv_ge : 1 - |θ| ≤ sv := by
    have hv_bd : |1 - 2 * vBar| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmul : |θ * (1 - 2 * vBar)| ≤ |θ| := by rw [abs_mul]; nlinarith [abs_nonneg θ]
    linarith [(abs_le.mp hmul).1]
  have hsv_pos : 0 < sv := hc_pos.trans_le hsv_ge
  have habs_prod : |θ * uBar * vBar| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos huBar_pos, abs_of_nonneg hvBar_nn]
    have h1 : |θ| * uBar ≤ 1 * (1 / 2) :=
      mul_le_mul hθ_abs.le hu_half huBar_pos.le zero_le_one
    have h2 : |θ| * uBar * vBar ≤ 1 * (1 / 2) * 1 :=
      mul_le_mul h1 hvBar_le1 hvBar_nn (by norm_num)
    linarith
  have hD_ge : (1 / 2 : ℝ) ≤ 1 - θ * uBar * vBar := by
    linarith [(abs_le.mp habs_prod).2]
  have hD_pos : 0 < 1 - θ * uBar * vBar := by linarith
  rw [(prop2_3_amh_condTailLim hX hY hAMH x hy).2]
  have hratio : (uBar * (1 + θ - 2 * θ * vBar - θ * uBar + θ ^ 2 * uBar * vBar ^ 2) /
      (1 - θ * uBar * vBar) ^ 2) / (uBar * sv) - 1 =
      (θ * uBar * (vBar * (2 - θ * uBar * vBar) * sv - (1 - θ * vBar ^ 2))) /
        (sv * (1 - θ * uBar * vBar) ^ 2) := by
    dsimp only [sv]
    have hden1 : (1 - θ * uBar * vBar) ^ 2 * (uBar * (1 + θ * (1 - 2 * vBar))) ≠ 0 := by positivity
    have hden2 : (1 + θ * (1 - 2 * vBar)) * (1 - θ * uBar * vBar) ^ 2 ≠ 0 := by positivity
    rw [div_div, div_sub' hden1, div_eq_div_iff hden1 hden2]; ring
  rw [hratio, abs_div, abs_of_pos (mul_pos hsv_pos (pow_pos hD_pos 2))]
  have hnum_bd : |θ * uBar * (vBar * (2 - θ * uBar * vBar) * sv - (1 - θ * vBar ^ 2))| ≤
      uBar * (3 * sv + 2) := by
    have h2 : |2 - θ * uBar * vBar| ≤ 3 :=
      abs_le.mpr ⟨by linarith [(abs_le.mp habs_prod).2], by linarith [(abs_le.mp habs_prod).1]⟩
    have h3 : |1 - θ * vBar ^ 2| ≤ 2 := by
      have hv2 : vBar ^ 2 ≤ 1 := by nlinarith
      have : |θ * vBar ^ 2| ≤ 1 := by
        rw [abs_mul, abs_sq]
        have := mul_le_mul hθ_abs.le hv2 (sq_nonneg vBar) zero_le_one
        linarith
      exact abs_le.mpr ⟨by linarith [(abs_le.mp this).2], by linarith [(abs_le.mp this).1]⟩
    have hsub : |vBar * (2 - θ * uBar * vBar) * sv - (1 - θ * vBar ^ 2)| ≤ 3 * sv + 2 :=
      calc |vBar * (2 - θ * uBar * vBar) * sv - (1 - θ * vBar ^ 2)|
          ≤ |vBar * (2 - θ * uBar * vBar) * sv| + |1 - θ * vBar ^ 2| := abs_sub _ _
        _ = |vBar| * |2 - θ * uBar * vBar| * |sv| + |1 - θ * vBar ^ 2| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 3 * sv + 2 := by rw [abs_of_nonneg hvBar_nn, abs_of_pos hsv_pos]; gcongr
        _ = 3 * sv + 2 := by ring
    rw [abs_mul, abs_mul, abs_of_pos huBar_pos]
    calc |θ| * uBar * |vBar * (2 - θ * uBar * vBar) * sv - (1 - θ * vBar ^ 2)|
        ≤ (1 * uBar) * (3 * sv + 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hθ_abs.le huBar_pos.le)
            hsub (abs_nonneg _) (by positivity)
      _ = uBar * (3 * sv + 2) := by ring
  calc |θ * uBar * (vBar * (2 - θ * uBar * vBar) * sv - (1 - θ * vBar ^ 2))| /
        (sv * (1 - θ * uBar * vBar) ^ 2)
      ≤ uBar * (3 * sv + 2) / (sv * (1 / 4 : ℝ)) :=
        div_le_div₀ (by positivity) hnum_bd (by positivity) (by gcongr; nlinarith)
    _ = uBar * (4 * (3 + 2 / sv)) := by field_simp [hsv_pos.ne']
    _ ≤ uBar * C := by dsimp [C]; gcongr
    _ ≤ (ε / C) * C := mul_le_mul_of_nonneg_right hu_eps hC_pos.le
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'

private lemma one_sub_cdf_pos_of_mem_rightPosSupport {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {y : ℝ} (hy : y ∈ ProbabilityTheory.rightPosSupport ν) :
    0 < 1 - cdf ν y := by
  have hpos := ProbabilityTheory.measureReal_Ico_pos_of_mem_rightPosSupport ν hy zero_lt_one
  have hle : ν.real (Set.Ico y (y + 1)) ≤ ν.real (Set.Ioi y) := by
    rw [measureReal_congr (ae_Ico_eq_Ioc_of_noAtoms y 1)]
    exact measureReal_mono Set.Ioc_subset_Ioi_self (measure_ne_top ν _)
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at hle
  exact hpos.trans_le hle

private lemma one_sub_cdf_zero_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) [NullSingletonClass (P.map Y)]
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) : 1 - cdf (P.map Y) 0 = 1 := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  refine TauCeti.Probability.one_sub_cdf_zero_eq_one ?_
  rw [Measure.map_apply hY measurableSet_Iio]
  exact measure_eq_zero_iff_ae_notMem.mpr (hYpos.mono fun _ hω ↦ not_lt.mpr hω.le)

/-- **Repaired Proposition 2.3 (`θ = -1`, pointwise limit)**: for a bivariate AMH random vector
`(X, Y)` with `θ = -1`, atomless second marginal, and `HasInfiniteRightEndpoint (cdf (P.map X))`,
for every `y ∈ rightPosSupport (P.map Y)`, `0 < 2 * (1 - cdf (P.map Y) y)` and
`condTailLim P X Y x y / (1 - cdf (P.map X) x) → 2 * (1 - cdf (P.map Y) y)` as `x → +∞`. -/
theorem prop2_3_amh_neg_one_pointwise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (P.map Y)] (hinf : HasInfiniteRightEndpoint (cdf (P.map X)))
    (hAMH : IsBivariateAMH P X Y (-1)) :
    ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y),
      0 < 2 * (1 - cdf (P.map Y) y) ∧
        Tendsto (fun x ↦ condTailLim P X Y x y / (1 - cdf (P.map X) x))
          atTop (𝓝 (2 * (1 - cdf (P.map Y) y))) := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  intro y hy
  refine ⟨mul_pos two_pos (one_sub_cdf_pos_of_mem_rightPosSupport hy), ?_⟩
  have h1F_tend : Tendsto (fun x ↦ 1 - cdf (P.map X) x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop (P.map X))
  let vBar := 1 - cdf (P.map Y) y
  have hlim_rat : Tendsto (fun uBar : ℝ ↦ (2 * vBar + uBar + uBar * vBar ^ 2) /
      (1 + uBar * vBar) ^ 2) (𝓝 (0 : ℝ)) (𝓝 (2 * vBar)) := by
    have hc : ContinuousAt (fun uBar : ℝ ↦ (2 * vBar + uBar + uBar * vBar ^ 2) /
        (1 + uBar * vBar) ^ 2) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa using hc.tendsto
  refine (hlim_rat.comp h1F_tend).congr fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [(prop2_3_amh_condTailLim hX hY hAMH x hy).2]
  rw [mul_div_assoc, mul_div_cancel_left₀ _ (hinf.one_sub_pos x).ne']
  congr 1 <;> ring

private lemma amh_neg_one_s_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) [NullSingletonClass (P.map Y)]
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) :
    let S := {y : ℝ | 0 < y ∧ 1 / 3 ≤ (1 - cdf (P.map Y) y) ^ 2}
    S.Nonempty ∧ BddAbove S ∧ 0 < sSup S ∧ 1 / 3 ≤ (1 - cdf (P.map Y) (sSup S)) ^ 2 := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  intro S
  have hG_cont : Continuous (cdf (P.map Y)) := Measure.continuous_cdf_of_noAtoms (P.map Y)
  have h0 : 1 - cdf (P.map Y) 0 = 1 := one_sub_cdf_zero_of_ae_pos hY hYpos
  have h0_lt : (1 / 3 : ℝ) < (1 - cdf (P.map Y) 0) ^ 2 := by rw [h0]; norm_num
  have hev0 : ∀ᶠ y in 𝓝 (0 : ℝ), 1 / 3 < (1 - cdf (P.map Y) y) ^ 2 :=
    ((continuous_const.sub hG_cont).pow 2).continuousAt.eventually (Ioi_mem_nhds h0_lt)
  have hSne : S.Nonempty := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev0
    exact ⟨δ / 2, half_pos hδ_pos, (hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith)).le⟩
  have htop : Tendsto (fun y : ℝ ↦ (1 - cdf (P.map Y) y) ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop (P.map Y))).pow 2
  obtain ⟨M, hM⟩ :=
    eventually_atTop.mp (htop.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)))
  have hSbdd : BddAbove S := ⟨M, fun y hy ↦
    not_lt.mp fun hlt ↦ not_le.mpr (hM y hlt.le) hy.2⟩
  obtain ⟨y₁, hy₁⟩ := hSne
  have hclosed : IsClosed {y : ℝ | 1 / 3 ≤ (1 - cdf (P.map Y) y) ^ 2} :=
    isClosed_Ici.preimage ((continuous_const.sub hG_cont).pow 2)
  have hsub_cl : closure S ⊆ {y : ℝ | 1 / 3 ≤ (1 - cdf (P.map Y) y) ^ 2} :=
    hclosed.closure_subset_iff.mpr fun _ hy ↦ hy.2
  exact ⟨⟨y₁, hy₁⟩, hSbdd, hy₁.1.trans_le (le_csSup hSbdd hy₁),
    hsub_cl (csSup_mem_closure ⟨y₁, hy₁⟩ hSbdd)⟩

/-- **Repaired Proposition 2.3 (`θ = -1`, local uniformity)**: for `y₀ = sup {y > 0 | 1 / 3 ≤
(1 - cdf (P.map Y) y) ^ 2}`, conditional dependence holds uniformly on
`rightPosSupport (P.map Y) ∩ Set.Ioc 0 y₀`. -/
theorem prop2_3_amh_neg_one_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (P.map Y)] (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hinf : HasInfiniteRightEndpoint (cdf (P.map X))) (hAMH : IsBivariateAMH P X Y (-1)) :
    let y₀ := sSup {y : ℝ | 0 < y ∧ 1 / 3 ≤ (1 - cdf (P.map Y) y) ^ 2}
    ∀ ε > 0, ∀ᶠ x in atTop, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y) ∩ Set.Ioc 0 y₀,
      |condTailLim P X Y x y / ((1 - cdf (P.map X) x) * (2 * (1 - cdf (P.map Y) y))) - 1| ≤ ε := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  intro y₀ ε hε
  obtain ⟨_, _, _, hy₀_mem⟩ := amh_neg_one_s_mem hY hYpos
  have h1F_tend : Tendsto (fun x ↦ 1 - cdf (P.map X) x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop (P.map X))
  filter_upwards [h1F_tend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 2 / 5 * ε))]
    with x hx y ⟨hy, hy_Ioc⟩
  let uBar := 1 - cdf (P.map X) x; let vBar := 1 - cdf (P.map Y) y
  have huBar_pos : 0 < uBar := hinf.one_sub_pos x
  have hvBar_pos : 0 < vBar := one_sub_cdf_pos_of_mem_rightPosSupport hy
  have hvBar_le1 : vBar ≤ 1 := sub_le_self _ (cdf_nonneg _ _)
  have h13 : (1 / 3 : ℝ) ≤ vBar ^ 2 := by
    have hmono : 1 - cdf (P.map Y) y₀ ≤ vBar :=
      sub_le_sub_left (monotone_cdf (P.map Y) hy_Ioc.2) 1
    have hy₀_nn : 0 ≤ 1 - cdf (P.map Y) y₀ := sub_nonneg.mpr (cdf_le_one _ _)
    exact hy₀_mem.trans (by nlinarith)
  rw [(prop2_3_amh_condTailLim hX hY hAMH x hy).2]
  have hD_pos : 0 < 1 + uBar * vBar := by positivity
  have hratio : (uBar * (1 + (-1 : ℝ) - 2 * (-1) * vBar - (-1) * uBar +
      (-1) ^ 2 * uBar * vBar ^ 2) / (1 - (-1) * uBar * vBar) ^ 2) / (uBar * (2 * vBar)) - 1 =
      -(uBar * (3 * vBar ^ 2 + 2 * uBar * vBar ^ 3 - 1) / (2 * vBar * (1 + uBar * vBar) ^ 2)) := by
    have hden2 : 2 * vBar * (1 + uBar * vBar) ^ 2 ≠ 0 := by positivity
    have hden1 : (1 - (-1 : ℝ) * uBar * vBar) ^ 2 * (uBar * (2 * vBar)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (by linarith)) (by positivity)
    rw [sub_eq_iff_eq_add', div_div]
    conv_rhs => rw [← sub_eq_add_neg, one_sub_div hden2]
    rw [div_eq_div_iff hden1 hden2]; ring
  rw [hratio, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg huBar_pos.le (by
    have : 0 ≤ 2 * uBar * vBar ^ 3 := by positivity
    linarith)) (by positivity))]
  have huBar_le1 : uBar ≤ 1 := sub_le_self _ (cdf_nonneg _ _)
  have hnum_le : uBar * (3 * vBar ^ 2 + 2 * uBar * vBar ^ 3 - 1) ≤ uBar * (5 * vBar) :=
    mul_le_mul_of_nonneg_left (by
      have hv2 : vBar ^ 2 ≤ vBar := by nlinarith
      have hv3 : vBar ^ 3 ≤ vBar := by nlinarith [pow_nonneg hvBar_pos.le 2]
      nlinarith) huBar_pos.le
  calc uBar * (3 * vBar ^ 2 + 2 * uBar * vBar ^ 3 - 1) / (2 * vBar * (1 + uBar * vBar) ^ 2)
      ≤ uBar * (5 * vBar) / (2 * vBar) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) (by nlinarith [sq_nonneg (uBar * vBar)])
    _ = (5 / 2 : ℝ) * uBar := by field_simp [hvBar_pos.ne']
    _ ≤ ε := by linarith [show uBar < 2 / 5 * ε from hx]

/-- **Repaired Proposition 2.3 (`θ = -1`, failure of uniform CD)**: a bivariate AMH random vector
`(X, Y)` with `θ = -1`, atomless second marginal, `∀ᵐ ω ∂P, 0 < Y ω`, and
`HasInfiniteRightEndpoint (cdf (P.map X))` is not uniformly conditionally dependent (`¬ IsCondDep
P X Y`). -/
theorem prop2_3_amh_neg_one_not_isCondDep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (P.map Y)] (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hinf : HasInfiniteRightEndpoint (cdf (P.map X))) (hAMH : IsBivariateAMH P X Y (-1)) :
    ¬ IsCondDep P X Y := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  intro hCD
  rw [isCondDep_iff] at hCD
  obtain ⟨s', hs'⟩ := hCD
  rw [isCondDepWith_iff] at hs'
  obtain ⟨_, hs'_pos, _, _, hs'_unif⟩ := hs'
  have hs'_eq : ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y),
      s' y = 2 * (1 - cdf (P.map Y) y) := by
    intro y hy
    have hrat : Tendsto (fun x ↦ condTailLim P X Y x y / ((1 - cdf (P.map X) x) * s' y))
        atTop (𝓝 1) := Metric.tendsto_nhds.mpr fun ε hε ↦
      (hs'_unif (ε / 2) (half_pos hε)).mono fun _ hx ↦ by
        rw [Real.dist_eq]; exact (hx y hy).trans_lt (half_lt_self hε)
    have h2 : Tendsto (fun x ↦ condTailLim P X Y x y / (1 - cdf (P.map X) x)) atTop (𝓝 (s' y)) :=
      (one_mul (s' y)) ▸ (hrat.mul_const (s' y)).congr fun _ ↦ by
        rw [div_mul_eq_div_div, div_mul_cancel₀ _ (hs'_pos y hy.1).ne']
    exact tendsto_nhds_unique h2 (prop2_3_amh_neg_one_pointwise hX hY hinf hAMH y hy).2
  have h1F_tend : Tendsto (fun x ↦ 1 - cdf (P.map X) x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop (P.map X))
  obtain ⟨x, hx_unif, hx_small⟩ :=
    ((hs'_unif (1 / 2) (by norm_num)).and
      (h1F_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)))).exists
  let uBar := 1 - cdf (P.map X) x
  have huBar_pos : 0 < uBar := hinf.one_sub_pos x
  let v_t : ℝ := uBar / 8
  have hv_t_pos : 0 < v_t := by positivity
  have hv_t_lt : v_t < 1 := by dsimp [v_t]; linarith [show uBar < 1 / 10 from hx_small]
  let A : Set ℝ := {w : ℝ | v_t ≤ 1 - cdf (P.map Y) w}
  let y : ℝ := sSup A
  have hG_cont : Continuous (cdf (P.map Y)) := Measure.continuous_cdf_of_noAtoms (P.map Y)
  have h0 : 1 - cdf (P.map Y) 0 = 1 := one_sub_cdf_zero_of_ae_pos hY hYpos
  have hAne : A.Nonempty := ⟨0, by dsimp [A]; linarith⟩
  have h1G_tend : Tendsto (fun w ↦ 1 - cdf (P.map Y) w) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop (P.map Y))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h1G_tend.eventually (Iio_mem_nhds hv_t_pos))
  have hAbdd : BddAbove A := ⟨M, fun w hw ↦
    not_lt.mp fun hlt ↦ not_le.mpr (hM w hlt.le) hw⟩
  have hy_pos : 0 < y := by
    have h0_vt : v_t < 1 - cdf (P.map Y) 0 := by rw [h0]; exact hv_t_lt
    have hev : ∀ᶠ w in 𝓝 (0 : ℝ), v_t < 1 - cdf (P.map Y) w :=
      (continuous_const.sub hG_cont).continuousAt.eventually (Ioi_mem_nhds h0_vt)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    exact (half_pos hδ_pos).trans_le (le_csSup hAbdd (hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith)).le)
  have hy_mem : y ∈ A :=
    (isClosed_Ici.preimage (continuous_const.sub hG_cont)).csSup_mem hAne hAbdd
  have hy_eq : 1 - cdf (P.map Y) y = v_t := by
    refine le_antisymm ?_ hy_mem
    refine le_of_tendsto ((continuous_const.sub hG_cont).tendsto y |>.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi y))) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (not_le.mp fun hwA ↦ (not_le_of_gt hw) (le_csSup hAbdd hwA)).le
  have hy_supp : y ∈ ProbabilityTheory.rightPosSupport (P.map Y) := by
    refine ⟨hy_pos, fun t ht ↦ ?_⟩
    have hlt : 1 - cdf (P.map Y) (y + t) < v_t :=
      not_le.mp fun hwA ↦ by linarith [le_csSup hAbdd hwA]
    have hIoc_real : 0 < (P.map Y).real (Set.Ioc y (y + t)) := by
      have hunion : (P.map Y).real (Set.Ioi y) =
          (P.map Y).real (Set.Ioc y (y + t)) + (P.map Y).real (Set.Ioi (y + t)) := by
        have hdisj : Disjoint (Set.Ioc y (y + t)) (Set.Ioi (y + t)) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
        rw [← Set.Ioc_union_Ioi_eq_Ioi (le_of_lt (lt_add_of_pos_right y ht)),
          measureReal_union hdisj measurableSet_Ioi]
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf] at hunion
      linarith
    have hIoc_pos : 0 < (P.map Y) (Set.Ioc y (y + t)) :=
      (ENNReal.toReal_pos_iff.mp hIoc_real).1
    have hdiff_eq : (P.map Y) (Set.Ico y (y + t)) = (P.map Y) (Set.Ioc y (y + t)) :=
      measure_congr (ae_Ico_eq_Ioc_of_noAtoms y t)
    rwa [hdiff_eq]
  have hbd := hx_unif y hy_supp
  rw [hs'_eq y hy_supp, (prop2_3_amh_condTailLim hX hY hAMH x hy_supp).2] at hbd
  have hratio : (uBar * (1 + (-1 : ℝ) - 2 * (-1) * (1 - cdf (P.map Y) y) - (-1) * uBar +
      (-1) ^ 2 * uBar * (1 - cdf (P.map Y) y) ^ 2) /
      (1 - (-1) * uBar * (1 - cdf (P.map Y) y)) ^ 2) /
      (uBar * (2 * (1 - cdf (P.map Y) y))) - 1 =
      (uBar * (1 - 3 * v_t ^ 2 - 2 * uBar * v_t ^ 3)) / (2 * v_t * (1 + uBar * v_t) ^ 2) := by
    rw [hy_eq]; field_simp [huBar_pos.ne', hv_t_pos.ne', (by positivity : 0 < 1 + uBar * v_t).ne']
    ring
  rw [hratio] at hbd
  have hv_small : v_t < 1 / 80 := by dsimp [v_t]; linarith [show uBar < 1 / 10 from hx_small]
  have hprod : uBar * v_t < 1 / 800 := by dsimp [v_t]; nlinarith [show uBar < 1 / 10 from hx_small]
  have hv_sq : v_t ^ 2 < 1 / 6400 := by nlinarith
  have hv_cu : v_t ^ 3 < 1 / 512000 := by nlinarith
  have hnum_gt : (1 / 2 : ℝ) < 1 - 3 * v_t ^ 2 - 2 * uBar * v_t ^ 3 := by nlinarith
  have hden_lt : (1 + uBar * v_t) ^ 2 < 2 := by nlinarith [show 0 ≤ uBar * v_t by positivity]
  have hlow : (1 : ℝ) < (uBar * (1 - 3 * v_t ^ 2 - 2 * uBar * v_t ^ 3)) /
      (2 * v_t * (1 + uBar * v_t) ^ 2) := by
    rw [one_lt_div (by positivity), show uBar = 8 * v_t by dsimp [v_t]; ring]; nlinarith
  linarith [(le_abs_self _).trans hbd]

/-- **Repaired Proposition 2.3 (`θ = -1` summary)**: combining pointwise convergence on
`rightPosSupport (P.map Y)`, local uniform convergence on `(0, y₀]`, and failure of global
uniform conditional dependence. -/
theorem prop2_3_amh_neg_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (P.map Y)] (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hinf : HasInfiniteRightEndpoint (cdf (P.map X))) (hAMH : IsBivariateAMH P X Y (-1)) :
    (∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y),
      0 < 2 * (1 - cdf (P.map Y) y) ∧
        Tendsto (fun x ↦ condTailLim P X Y x y / (1 - cdf (P.map X) x))
          atTop (𝓝 (2 * (1 - cdf (P.map Y) y)))) ∧
    (let y₀ := sSup {y : ℝ | 0 < y ∧ 1 / 3 ≤ (1 - cdf (P.map Y) y) ^ 2}
      ∀ ε > 0, ∀ᶠ x in atTop, ∀ y ∈ ProbabilityTheory.rightPosSupport (P.map Y) ∩ Set.Ioc 0 y₀,
        |condTailLim P X Y x y / ((1 - cdf (P.map X) x) * (2 * (1 - cdf (P.map Y) y))) - 1| ≤
          ε) ∧
    ¬ IsCondDep P X Y :=
  ⟨prop2_3_amh_neg_one_pointwise hX hY hinf hAMH,
    prop2_3_amh_neg_one_uniform hX hY hYpos hinf hAMH,
    prop2_3_amh_neg_one_not_isCondDep hX hY hYpos hinf hAMH⟩

end BivariateAMH

end Papers.arxiv_2404_17404

end

end
