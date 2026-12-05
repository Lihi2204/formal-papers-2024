module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.ExamplesTriangleBase
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Section 5.3 (Part 2): Triangle-Cutout Height Function, Maximization, and `b → a` Limit

This module completes Section 5.3 (`6v_perm4.tex:1294-1356`) of Gorin–Kenyon (`arXiv:2408.14446`)
using standard Lean axioms:

1. **Restricted height function and unique maximization (`eq_x52`, `6v_perm4.tex:1297-1306`)**:
   construction of `triangleHeightFun`, membership in `triangleRestrictedHeightSet a b`,
   identification of `permutonEnergy 0` with `-\int_0^1 \int_0^1 g \ln g dx dy`, strict unique
   maximization of `permutonEnergy 0` over `triangleRestrictedHeightSet a b`, and the Figure 15
   specialization `(a, b) = (3 / 2, 2)` (`Figure_triangle`, `6v_perm4.tex:1350-1355`).
2. **Diagonal limit `b → a` (`6v_perm4.tex:1349`)**:
   pointwise convergence of `triangleDensity a b (x, y)` as `b → a` (`b ≠ a`) to the explicit
   exponential density `triangleDensityDiag a (x, y)` across all five open regions of `[0, 1]²`.
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_14446

/-- `triangleDensity a b` is nonneg, bounded, measurable, and induces a permuton measure. -/
theorem isPermuton_withDensity_triangle {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b) :
    (∀ p, 0 ≤ triangleDensity a b p) ∧
    Measurable (triangleDensity a b) ∧
    Integrable (triangleDensity a b) Permuton.indep.toMeasure ∧
    IsPermuton (Permuton.indep.toMeasure.withDensity
      fun p ↦ ENNReal.ofReal (triangleDensity a b p)) := by
  obtain ⟨c₁, C₁, hc₁, hcC₁, hbnd₁⟩ := exists_pos_bounds_triangleLam ha hb
  obtain ⟨c₂, C₂, hc₂, hcC₂, hbnd₂⟩ := exists_pos_bounds_triangleLam hb ha
  have hC_pos : 0 < C₁ * C₂ := mul_pos (hc₁.trans_le hcC₁) (hc₂.trans_le hcC₂)
  have hg0 : ∀ p, 0 ≤ triangleDensity a b p := fun p ↦ by
    rw [triangleDensity_eq_factorization ha hb hab]
    by_cases hp : p ∈ triangleActiveSet a b
    · rw [Set.indicator_of_mem hp, triangleMu_def]
      exact mul_nonneg (triangleLam_pos ha hb hp.1.1.1).le
        (triangleLam_pos hb ha hp.1.2.1).le
    · rw [Set.indicator_of_notMem hp]
  have hg_le : ∀ p, triangleDensity a b p ≤ C₁ * C₂ := fun p ↦ by
    rw [triangleDensity_eq_factorization ha hb hab]
    by_cases hp : p ∈ triangleActiveSet a b
    · rw [Set.indicator_of_mem hp, triangleMu_def]
      exact mul_le_mul (hbnd₁ p.1 hp.1.1).2 (hbnd₂ p.2 hp.1.2).2
        (hc₂.le.trans (hbnd₂ p.2 hp.1.2).1) (hc₁.trans_le hcC₁).le
    · rw [Set.indicator_of_notMem hp]; exact hC_pos.le
  have hg_meas := measurable_triangleDensity ha hb hab
  let lam2 := Permuton.indep.toMeasure
  have hg_int : Integrable (triangleDensity a b) lam2 :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (C₁ * C₂) (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 p)]; exact hg_le p)
  let ν := lam2.withDensity (fun p ↦ ENNReal.ofReal (triangleDensity a b p))
  have hν_real : ∀ {S : Set (ℝ × ℝ)}, MeasurableSet S →
      ν.real S = ∫ p in S, triangleDensity a b p ∂lam2 := fun {S} hS ↦ by
    rw [measureReal_def, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg0),
      ENNReal.toReal_ofReal (setIntegral_nonneg hS fun p _ ↦ hg0 p)]
  obtain ⟨hrow_marg, hcol_marg⟩ := triangleDensity_uniform_marginals ha hb hab
  have hstrip_fst : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      ν.real (Set.Icc u v ×ˢ Set.Icc (0 : ℝ) 1) = v - u := by
    intro u v hu huv hv
    rw [hν_real (measurableSet_Icc.prod measurableSet_Icc)]
    have hres : lam2.restrict (Set.Icc u v ×ˢ Set.Icc (0 : ℝ) 1) =
        (volume.restrict (Set.Icc u v)).prod (volume.restrict (Set.Icc 0 1)) := by
      dsimp only [lam2]
      rw [Permuton.indep_def, ← Measure.prod_restrict, unitUniformMeasure_def,
        Measure.restrict_restrict measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc hu hv), Set.inter_self]
    have hg_prod : Integrable (triangleDensity a b)
        ((volume.restrict (Set.Icc u v)).prod (volume.restrict (Set.Icc 0 1))) :=
      hres ▸ hg_int.integrableOn
    rw [hres, integral_prod _ hg_prod, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le huv]
    have heq_s : Set.EqOn (fun s ↦ ∫ t in Set.Icc (0 : ℝ) 1, triangleDensity a b (s, t))
        (fun _ ↦ (1 : ℝ)) (Set.uIcc u v) := by
      intro s hs; dsimp only
      rw [Set.uIcc_of_le huv] at hs
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact hcol_marg s ⟨hu.trans hs.1, hs.2.trans hv⟩
    rw [intervalIntegral.integral_congr heq_s, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
  have hstrip_snd : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      ν.real (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc u v) = v - u := by
    intro u v hu huv hv
    rw [hν_real (measurableSet_Icc.prod measurableSet_Icc),
      setIntegral_rect_indep hg_int le_rfl zero_le_one le_rfl hu huv hv]
    have heq_t : Set.EqOn (fun t ↦ ∫ s in (0 : ℝ)..1, triangleDensity a b (s, t))
        (fun _ ↦ (1 : ℝ)) (Set.uIcc u v) := by
      intro t ht; dsimp only
      rw [Set.uIcc_of_le huv] at ht
      exact hrow_marg t ⟨hu.trans ht.1, ht.2.trans hv⟩
    rw [intervalIntegral.integral_congr heq_t, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
  have hν_compl : ν (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    withDensity_absolutelyContinuous lam2 _ Permuton.indep.isPermuton.measure_compl_Icc_prod_Icc
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have hunion : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∪
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = Set.univ := Set.union_compl_self _
    have hfin : ν (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
      rw [withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
        ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg0)]
      exact ENNReal.ofReal_ne_top
    have hsq1 : ν (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
      rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def,
        hstrip_fst 0 1 le_rfl zero_le_one le_rfl, sub_zero, ENNReal.ofReal_one]
    rw [← hunion, measure_union disjoint_compl_right
      (measurableSet_Icc.prod measurableSet_Icc).compl, hsq1, hν_compl, add_zero]
  have hν_perm : IsPermuton ν :=
    (isPermuton_iff_strip hν_compl).mpr ⟨hstrip_fst, hstrip_snd⟩
  exact ⟨hg0, hg_meas, hg_int, hν_perm⟩

/-- Height function associated to the explicit triangle-cutout density `triangleDensity a b`
(`6v_perm4.tex:1297-1348`). -/
def triangleHeightFun (a b : ℝ) (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b) : HeightFun :=
  HeightFun.equivPermuton.symm
    ⟨Permuton.indep.toMeasure.withDensity fun p ↦ ENNReal.ofReal (triangleDensity a b p),
      (isPermuton_withDensity_triangle ha hb hab).2.2.2⟩

/-- `triangleHeightFun a b ha hb hab` belongs to `triangleRestrictedHeightSet a b`. -/
theorem triangleHeightFun_mem_restricted {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b) :
    triangleHeightFun a b ha hb hab ∈ triangleRestrictedHeightSet a b := by
  have hmu : (triangleHeightFun a b ha hb hab).toPermuton.toMeasure =
      Permuton.indep.toMeasure.withDensity fun p ↦ ENNReal.ofReal (triangleDensity a b p) :=
    congrArg Permuton.toMeasure (HeightFun.toPermuton_equivPermuton_symm _)
  rw [mem_triangleRestrictedHeightSet]
  rw [hmu, withDensity_apply _ (measurableSet_triangleForbiddenSet a b)]
  have hzero : ∀ p ∈ triangleForbiddenSet a b, ENNReal.ofReal (triangleDensity a b p) = 0 := by
    intro p hp
    have hnot : p ∉ triangleActiveSet a b := fun hact ↦ not_le_of_gt hp.2 hact.2
    rw [triangleDensity_eq_factorization ha hb hab p, Set.indicator_of_notMem hnot,
      ENNReal.ofReal_zero]
  have hae : ∀ᵐ p ∂(Permuton.indep.toMeasure.restrict (triangleForbiddenSet a b)),
      ENNReal.ofReal (triangleDensity a b p) = 0 :=
    (ae_restrict_iff' (measurableSet_triangleForbiddenSet a b)).mpr (ae_of_all _ hzero)
  rw [lintegral_congr_ae hae, lintegral_zero]

private lemma integrable_triangleDensity_mul_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hab : a ≠ b) :
    Integrable (fun p ↦ triangleDensity a b p * Real.log (triangleDensity a b p))
      Permuton.indep.toMeasure := by
  obtain ⟨c₁, C₁, hc₁, hcC₁, hbnd₁⟩ := exists_pos_bounds_triangleLam ha hb
  obtain ⟨c₂, C₂, hc₂, hcC₂, hbnd₂⟩ := exists_pos_bounds_triangleLam hb ha
  have hg_meas := measurable_triangleDensity ha hb hab
  let c₀ := c₁ * c₂
  let C₀ := C₁ * C₂
  have hc₀_pos : 0 < c₀ := mul_pos hc₁ hc₂
  let B := C₀ * max |Real.log c₀| |Real.log C₀|
  refine Integrable.of_bound
    (hg_meas.mul (Real.measurable_log.comp hg_meas)).aestronglyMeasurable B
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hp : p ∈ triangleActiveSet a b
  · have hb1 := hbnd₁ p.1 hp.1.1
    have hb2 := hbnd₂ p.2 hp.1.2
    have hlo : c₀ ≤ triangleDensity a b p := by
      rw [triangleDensity_eq_factorization ha hb hab, Set.indicator_of_mem hp, triangleMu_def]
      exact mul_le_mul hb1.1 hb2.1 hc₂.le (hc₁.le.trans hb1.1)
    have hhi : triangleDensity a b p ≤ C₀ := by
      rw [triangleDensity_eq_factorization ha hb hab, Set.indicator_of_mem hp, triangleMu_def]
      exact mul_le_mul hb1.2 hb2.2 (hc₂.le.trans hb2.1) (hc₁.trans_le hcC₁).le
    have hg_pos : 0 < triangleDensity a b p := hc₀_pos.trans_le hlo
    have hlog_lo := Real.log_le_log hc₀_pos hlo
    have hlog_hi := Real.log_le_log hg_pos hhi
    have habs_log : |Real.log (triangleDensity a b p)| ≤ max |Real.log c₀| |Real.log C₀| := by
      rw [abs_le]
      exact ⟨by
          linarith [neg_abs_le (Real.log c₀), le_max_left |Real.log c₀| |Real.log C₀|],
        by linarith [le_abs_self (Real.log C₀), le_max_right |Real.log c₀| |Real.log C₀|]⟩
    rw [abs_mul, abs_of_pos hg_pos]
    exact mul_le_mul hhi habs_log (abs_nonneg _) (hg_pos.le.trans hhi)
  · rw [triangleDensity_eq_factorization ha hb hab, Set.indicator_of_notMem hp,
      zero_mul, abs_zero]
    exact mul_nonneg (mul_pos (hc₁.trans_le hcC₁) (hc₂.trans_le hcC₂)).le (by positivity)

/-- At `r = 0`, `permutonEnergy 0 (triangleHeightFun a b ha hb hab)` equals the Shannon entropy
functional `-\int_0^1 \int_0^1 g(x, y) \ln g(x, y) dx dy` (`eq_x52`, `6v_perm4.tex:1299-1301`). -/
theorem permutonEnergy_zero_triangleHeightFun {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hab : a ≠ b) :
    permutonEnergy 0 (triangleHeightFun a b ha hb hab) =
      ((-(∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        triangleDensity a b (x, y) * Real.log (triangleDensity a b (x, y))) : ℝ) : EReal) := by
  obtain ⟨hg0, hg_meas, _, _⟩ := isPermuton_withDensity_triangle ha hb hab
  have hmu : (triangleHeightFun a b ha hb hab).toPermuton.toMeasure =
      Permuton.indep.toMeasure.withDensity fun p ↦ ENNReal.ofReal (triangleDensity a b p) :=
    congrArg Permuton.toMeasure (HeightFun.toPermuton_equivPermuton_symm _)
  rw [permutonEnergy_eq_of_withDensity 0 _ hg_meas hg0 hmu
    (integrable_triangleDensity_mul_log ha hb hab)]
  simp

/-- Strict unique maximization of `permutonEnergy 0` (`eq_x52`, `6v_perm4.tex:1297-1306`) over
`triangleRestrictedHeightSet a b`. -/
theorem triangleHeightFun_strict_maximizer {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b)
    {h : HeightFun} (hh_mem : h ∈ triangleRestrictedHeightSet a b)
    (hne : h ≠ triangleHeightFun a b ha hb hab) :
    permutonEnergy 0 h < permutonEnergy 0 (triangleHeightFun a b ha hb hab) := by
  classical
  let h₀ := triangleHeightFun a b ha hb hab
  let ĝ := triangleDensity a b
  let lam2 := Permuton.indep.toMeasure
  obtain ⟨hĝ0, hĝ_meas, hĝ_int, _⟩ := isPermuton_withDensity_triangle ha hb hab
  have hĝlog_int := integrable_triangleDensity_mul_log ha hb hab
  have hμ₀_dens : h₀.toPermuton.toMeasure =
      lam2.withDensity (fun p ↦ ENNReal.ofReal (ĝ p)) :=
    congrArg Permuton.toMeasure (HeightFun.toPermuton_equivPermuton_symm _)
  have hE₀ := permutonEnergy_eq_of_withDensity 0 h₀ hĝ_meas hĝ0 hμ₀_dens hĝlog_int
  by_cases hbot : permutonEnergy 0 h = ⊥
  · rw [hbot, hE₀]; exact EReal.bot_lt_coe _
  let μ := h.toPermuton.toMeasure
  have hkl_ne_top : klDiv μ lam2 ≠ ⊤ := by
    intro htop
    apply hbot
    rw [permutonEnergy_def]
    change -((klDiv μ lam2 : EReal)) + ((0 * heightQuadTerm h : ℝ) : EReal) = ⊥
    rw [htop, EReal.coe_ennreal_top, EReal.neg_top, EReal.bot_add]
  obtain ⟨hac, hllr_int⟩ := klDiv_ne_top_iff.mp hkl_ne_top
  let g : ℝ × ℝ → ℝ := fun p ↦ (μ.rnDeriv lam2 p).toReal
  have hg0 : ∀ p, 0 ≤ g p := fun _ ↦ ENNReal.toReal_nonneg
  have hg_meas : Measurable g := (Measure.measurable_rnDeriv μ lam2).ennreal_toReal
  have hdens : μ = lam2.withDensity (fun p ↦ ENNReal.ofReal (g p)) := by
    have hae : (fun p ↦ ENNReal.ofReal (g p)) =ᵐ[lam2] μ.rnDeriv lam2 := by
      filter_upwards [μ.rnDeriv_lt_top lam2] with p hp
      exact ENNReal.ofReal_toReal hp.ne
    rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq μ lam2 hac]
  have hg_int : Integrable g lam2 := Measure.integrable_toReal_rnDeriv
  have hkl_rn_int : Integrable (fun p ↦ klFun (g p)) lam2 :=
    (integrable_klFun_rnDeriv_iff hac).mpr hllr_int
  have hglog_int : Integrable (fun p ↦ g p * Real.log (g p)) lam2 := by
    have heq : (fun p ↦ g p * Real.log (g p)) = fun p ↦ (klFun (g p) + g p) - 1 := by
      ext p; rw [klFun_apply]; ring
    rw [heq]
    exact (hkl_rn_int.add hg_int).sub (integrable_const 1)
  have hEh := permutonEnergy_eq_of_withDensity 0 h hg_meas hg0 hdens hglog_int
  rw [hEh, hE₀, zero_mul, zero_mul, add_zero, add_zero, EReal.coe_lt_coe_iff,
    neg_lt_neg_iff]
  have hdbl_to_lam2 : ∀ {F : ℝ × ℝ → ℝ}, Integrable F lam2 →
      (∫ y₀ in (0 : ℝ)..1, ∫ x₀ in (0 : ℝ)..1, F (x₀, y₀)) = ∫ p, F p ∂lam2 :=
    fun {F} hF ↦ by
    dsimp only [lam2] at hF ⊢
    have hFp : Integrable F (unitUniformMeasure.prod unitUniformMeasure) :=
      Permuton.indep_def ▸ hF
    rw [Permuton.indep_def, integral_prod_symm F hFp]
    simp_rw [integral_unitUniformMeasure]
  rw [hdbl_to_lam2 hĝlog_int, hdbl_to_lam2 hglog_int]
  -- Vanishing of `g` a.e. outside `triangleActiveSet a b`.
  have hAct_meas := measurableSet_triangleActiveSet a b
  have hμ_compl0 : μ (triangleActiveSet a b)ᶜ = 0 := by
    have hsub : (triangleActiveSet a b)ᶜ ⊆
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ ∪ triangleForbiddenSet a b := by
      intro p hp
      by_cases hsq : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      · refine Or.inr ⟨hsq, not_le.mp fun hge ↦ hp ⟨hsq, hge⟩⟩
      · exact Or.inl hsq
    refine le_antisymm ((measure_mono hsub).trans ?_) zero_le
    refine (measure_union_le _ _).trans ?_
    rw [h.toPermuton.isPermuton.measure_compl_Icc_prod_Icc, hh_mem, add_zero]
  have hg_out_ae : ∀ᵐ p ∂lam2, p ∉ triangleActiveSet a b → g p = 0 := by
    have hlin0 : ∫⁻ p in (triangleActiveSet a b)ᶜ, ENNReal.ofReal (g p) ∂lam2 = 0 := by
      rw [← withDensity_apply _ hAct_meas.compl, ← hdens]; exact hμ_compl0
    have hae0 := (lintegral_eq_zero_iff hg_meas.ennreal_ofReal).mp hlin0
    rw [Filter.EventuallyEq, ae_restrict_iff' hAct_meas.compl] at hae0
    filter_upwards [hae0] with p hp hnot
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hp hnot)) (hg0 p)
  -- Positive bounds on `triangleLam` and `triangleMu`.
  obtain ⟨c₁, C₁, hc₁, hcC₁, hbnd₁⟩ := exists_pos_bounds_triangleLam ha hb
  obtain ⟨c₂, C₂, hc₂, hcC₂, hbnd₂⟩ := exists_pos_bounds_triangleLam hb ha
  have hc₀_pos : 0 < c₁ * c₂ := mul_pos hc₁ hc₂
  -- Marginal cancellation: `∫ (g - ĝ) log ĝ ∂lam2 = 0`.
  let φ₁ : ℝ → ℝ := fun x ↦
    if x ∈ Set.Icc (0 : ℝ) 1 then Real.log (triangleLam a b x) else 0
  let φ₂ : ℝ → ℝ := fun y ↦
    if y ∈ Set.Icc (0 : ℝ) 1 then Real.log (triangleMu a b y) else 0
  have hφ₁_meas : Measurable φ₁ := by
    have heq : φ₁ = fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then
        Real.log (if x ∈ Set.Icc (0 : ℝ) 1 then triangleLam a b x else 0) else 0 := by
      ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · dsimp only [φ₁]; rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx]
      · dsimp only [φ₁]; rw [ite_eq_right hx, ite_eq_right hx]
    rw [heq]
    exact Measurable.ite measurableSet_Icc
      (Real.measurable_log.comp (measurable_triangleLam_ind ha hb)) measurable_const
  have hφ₂_meas : Measurable φ₂ := by
    have heq : φ₂ = fun y ↦ if y ∈ Set.Icc (0 : ℝ) 1 then
        Real.log (if y ∈ Set.Icc (0 : ℝ) 1 then triangleLam b a y else 0) else 0 := by
      ext y; by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
      · dsimp only [φ₂]; rw [ite_eq_left hy, ite_eq_left hy, ite_eq_left hy, triangleMu_def]
      · dsimp only [φ₂]; rw [ite_eq_right hy, ite_eq_right hy]
    rw [heq]
    exact Measurable.ite measurableSet_Icc
      (Real.measurable_log.comp (measurable_triangleLam_ind hb ha)) measurable_const
  let B₁ := max |Real.log c₁| |Real.log C₁|
  let B₂ := max |Real.log c₂| |Real.log C₂|
  have hφ₁_bnd : ∀ x, |φ₁ x| ≤ B₁ := fun x ↦ by
    dsimp [φ₁]; split_ifs with hx
    · have hb_x := hbnd₁ x hx
      have hlo := Real.log_le_log hc₁ hb_x.1
      have hhi := Real.log_le_log (hc₁.trans_le hb_x.1) hb_x.2
      rw [abs_le]
      exact ⟨by
          linarith [neg_abs_le (Real.log c₁), le_max_left |Real.log c₁| |Real.log C₁|],
        by linarith [le_abs_self (Real.log C₁), le_max_right |Real.log c₁| |Real.log C₁|]⟩
    · rw [abs_zero]; positivity
  have hφ₂_bnd : ∀ y, |φ₂ y| ≤ B₂ := fun y ↦ by
    dsimp only [φ₂]; split_ifs with hy
    · rw [triangleMu_def]
      have hb_y := hbnd₂ y hy
      have hlo := Real.log_le_log hc₂ hb_y.1
      have hhi := Real.log_le_log (hc₂.trans_le hb_y.1) hb_y.2
      rw [abs_le]
      exact ⟨by
          linarith [neg_abs_le (Real.log c₂), le_max_left |Real.log c₂| |Real.log C₂|],
        by linarith [le_abs_self (Real.log C₂), le_max_right |Real.log c₂| |Real.log C₂|]⟩
    · rw [abs_zero]; positivity
  have hint_prod_bdd : ∀ {f : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ} {M : ℝ},
      Integrable f lam2 → Measurable ψ → (∀ p, |ψ p| ≤ M) →
      Integrable (fun p ↦ f p * ψ p) lam2 := fun {f ψ M} hf hψ hM ↦ by
    refine (hf.norm.mul_const M).mono' (hf.1.mul hψ.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM p) (abs_nonneg _)
  have ig_φ1 := hint_prod_bdd hg_int (hφ₁_meas.comp measurable_fst) (fun p ↦ hφ₁_bnd p.1)
  have iĝ_φ1 := hint_prod_bdd hĝ_int (hφ₁_meas.comp measurable_fst) (fun p ↦ hφ₁_bnd p.1)
  have ig_φ2 := hint_prod_bdd hg_int (hφ₂_meas.comp measurable_snd) (fun p ↦ hφ₂_bnd p.2)
  have iĝ_φ2 := hint_prod_bdd hĝ_int (hφ₂_meas.comp measurable_snd) (fun p ↦ hφ₂_bnd p.2)
  have hg_m' : Measurable fun p ↦ ENNReal.ofReal (g p) := hg_meas.ennreal_ofReal
  have hĝ_m' : Measurable fun p ↦ ENNReal.ofReal (ĝ p) := hĝ_meas.ennreal_ofReal
  have hφ1_eq : ∫ p, g p * φ₁ p.1 ∂lam2 = ∫ p, ĝ p * φ₁ p.1 ∂lam2 := by
    have hm1 := integral_map (μ := μ) measurable_fst.aemeasurable hφ₁_meas.aestronglyMeasurable
    rw [show μ.map Prod.fst = unitUniformMeasure from h.toPermuton.fst_toMeasure] at hm1
    rw [hdens, integral_withDensity_eq_integral_toReal_smul hg_m'
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hm1
    have hm2 := integral_map (μ := h₀.toPermuton.toMeasure) measurable_fst.aemeasurable
      hφ₁_meas.aestronglyMeasurable
    rw [show h₀.toPermuton.toMeasure.map Prod.fst = unitUniformMeasure from
      h₀.toPermuton.fst_toMeasure] at hm2
    rw [hμ₀_dens, integral_withDensity_eq_integral_toReal_smul hĝ_m'
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hm2
    have heq1 : (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (g p)).toReal • φ₁ p.1) =
        fun p ↦ g p * φ₁ p.1 := by
      ext p; rw [ENNReal.toReal_ofReal (hg0 p), smul_eq_mul]
    have heq2 : (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (ĝ p)).toReal • φ₁ p.1) =
        fun p ↦ ĝ p * φ₁ p.1 := by
      ext p; rw [ENNReal.toReal_ofReal (hĝ0 p), smul_eq_mul]
    rw [heq1] at hm1; rw [heq2] at hm2
    exact hm1.symm.trans hm2
  have hφ2_eq : ∫ p, g p * φ₂ p.2 ∂lam2 = ∫ p, ĝ p * φ₂ p.2 ∂lam2 := by
    have hm1 := integral_map (μ := μ) measurable_snd.aemeasurable hφ₂_meas.aestronglyMeasurable
    rw [show μ.map Prod.snd = unitUniformMeasure from h.toPermuton.snd_toMeasure] at hm1
    rw [hdens, integral_withDensity_eq_integral_toReal_smul hg_m'
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hm1
    have hm2 := integral_map (μ := h₀.toPermuton.toMeasure) measurable_snd.aemeasurable
      hφ₂_meas.aestronglyMeasurable
    rw [show h₀.toPermuton.toMeasure.map Prod.snd = unitUniformMeasure from
      h₀.toPermuton.snd_toMeasure] at hm2
    rw [hμ₀_dens, integral_withDensity_eq_integral_toReal_smul hĝ_m'
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hm2
    have heq1 : (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (g p)).toReal • φ₂ p.2) =
        fun p ↦ g p * φ₂ p.2 := by
      ext p; rw [ENNReal.toReal_ofReal (hg0 p), smul_eq_mul]
    have heq2 : (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (ĝ p)).toReal • φ₂ p.2) =
        fun p ↦ ĝ p * φ₂ p.2 := by
      ext p; rw [ENNReal.toReal_ofReal (hĝ0 p), smul_eq_mul]
    rw [heq1] at hm1; rw [heq2] at hm2
    exact hm1.symm.trans hm2
  have hlog_diff_ae : (fun p ↦ (g p - ĝ p) * Real.log (ĝ p)) =ᵐ[lam2]
      fun p ↦ (g p * φ₁ p.1 - ĝ p * φ₁ p.1) + (g p * φ₂ p.2 - ĝ p * φ₂ p.2) := by
    filter_upwards [hg_out_ae] with p hg_out
    by_cases hp : p ∈ triangleActiveSet a b
    · have hĝ_eq : ĝ p = triangleLam a b p.1 * triangleMu a b p.2 := by
        dsimp only [ĝ]; rw [triangleDensity_eq_factorization ha hb hab, Set.indicator_of_mem hp]
      have hl1 := triangleLam_pos ha hb hp.1.1.1
      have hl2 : 0 < triangleMu a b p.2 := by
        rw [triangleMu_def]; exact triangleLam_pos hb ha hp.1.2.1
      have hlog : Real.log (ĝ p) = φ₁ p.1 + φ₂ p.2 := by
        rw [hĝ_eq, Real.log_mul hl1.ne' hl2.ne']
        dsimp only [φ₁, φ₂]; rw [ite_eq_left hp.1.1, ite_eq_left hp.1.2]
      rw [hlog]; ring
    · have hĝ_out : ĝ p = 0 := by
        dsimp only [ĝ]; rw [triangleDensity_eq_factorization ha hb hab, Set.indicator_of_notMem hp]
      rw [hg_out hp, hĝ_out]; simp
  have hlog_diff_int : Integrable (fun p ↦ (g p - ĝ p) * Real.log (ĝ p)) lam2 :=
    ((ig_φ1.sub iĝ_φ1).add (ig_φ2.sub iĝ_φ2)).congr hlog_diff_ae.symm
  have hlog_diff_zero : ∫ p, (g p - ĝ p) * Real.log (ĝ p) ∂lam2 = 0 := by
    have s1 := integral_add (ig_φ1.sub iĝ_φ1) (ig_φ2.sub iĝ_φ2)
    have s2 := integral_sub ig_φ1 iĝ_φ1
    have s3 := integral_sub ig_φ2 iĝ_φ2
    dsimp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply] at s1 s2 s3
    rw [integral_congr_ae hlog_diff_ae]
    dsimp only [ĝ] at hφ1_eq hφ2_eq ⊢
    rw [s1, s2, s3, hφ1_eq, hφ2_eq]; ring
  have hg_mass1 : ∫ p, g p ∂lam2 = 1 := by
    have h1 : ∫ _, (1 : ℝ) ∂μ = 1 := by simp [μ]
    rw [hdens, integral_withDensity_eq_integral_toReal_smul hg_m'
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    have heq : (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (g p)).toReal • (1 : ℝ)) = g := by
      ext p; rw [ENNReal.toReal_ofReal (hg0 p), smul_eq_mul, mul_one]
    rwa [heq] at h1
  have hĝ_mass1 : ∫ p, ĝ p ∂lam2 = 1 := by
    have h1 : ∫ _, (1 : ℝ) ∂h₀.toPermuton.toMeasure = 1 := by simp
    rw [hμ₀_dens, integral_withDensity_eq_integral_toReal_smul hĝ_m'
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    have heq : (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (ĝ p)).toReal • (1 : ℝ)) = ĝ := by
      ext p; rw [ENNReal.toReal_ofReal (hĝ0 p), smul_eq_mul, mul_one]
    rwa [heq] at h1
  -- Relative perturbation `ν` and strict KL positivity.
  let ν : ℝ × ℝ → ℝ := fun p ↦
    if p ∈ triangleActiveSet a b then (g p - ĝ p) / ĝ p else 0
  have hkl_pt_ae : (fun p ↦ ĝ p * klFun (1 + ν p)) =ᵐ[lam2]
      fun p ↦ ((g p * Real.log (g p) - ĝ p * Real.log (ĝ p)) -
        (g p - ĝ p) * Real.log (ĝ p)) - (g p - ĝ p) := by
    filter_upwards [hg_out_ae] with p hg_out
    by_cases hp : p ∈ triangleActiveSet a b
    · have hĝ_pos : 0 < ĝ p := by
        dsimp only [ĝ]
        rw [triangleDensity_eq_factorization ha hb hab, Set.indicator_of_mem hp, triangleMu_def]
        exact mul_pos (triangleLam_pos ha hb hp.1.1.1) (triangleLam_pos hb ha hp.1.2.1)
      have hν2 : g p = ĝ p * (1 + ν p) := by
        dsimp only [ν]; rw [ite_eq_left hp]; field_simp [hĝ_pos.ne']; ring
      rw [klFun_apply]
      by_cases hg_pos : 0 < g p
      · have h1ν_pos : 0 < 1 + ν p := by
          by_contra hle; push Not at hle
          have : g p ≤ 0 := by rw [hν2]; exact mul_nonpos_of_nonneg_of_nonpos hĝ_pos.le hle
          linarith
        rw [hν2, Real.log_mul hĝ_pos.ne' h1ν_pos.ne']
        ring
      · have hg_eq0 : g p = 0 := le_antisymm (le_of_not_gt hg_pos) (hg0 p)
        have h1ν_eq0 : 1 + ν p = 0 := by
          rw [hg_eq0] at hν2
          exact (mul_eq_zero.mp hν2.symm).resolve_left hĝ_pos.ne'
        rw [hg_eq0, h1ν_eq0]; simp
    · have hĝ_out : ĝ p = 0 := by
        dsimp only [ĝ]; rw [triangleDensity_eq_factorization ha hb hab, Set.indicator_of_notMem hp]
      rw [hg_out hp, hĝ_out]; simp
  have hkl_int : Integrable (fun p ↦ ĝ p * klFun (1 + ν p)) lam2 :=
    (((hglog_int.sub hĝlog_int).sub hlog_diff_int).sub (hg_int.sub hĝ_int)).congr hkl_pt_ae.symm
  have hkl_eq : ∫ p, ĝ p * klFun (1 + ν p) ∂lam2 =
      ∫ p, g p * Real.log (g p) ∂lam2 - ∫ p, ĝ p * Real.log (ĝ p) ∂lam2 := by
    have s1 := integral_sub ((hglog_int.sub hĝlog_int).sub hlog_diff_int) (hg_int.sub hĝ_int)
    have s2 := integral_sub (hglog_int.sub hĝlog_int) hlog_diff_int
    have s3 := integral_sub hglog_int hĝlog_int
    have s4 := integral_sub hg_int hĝ_int
    dsimp only [Pi.sub_apply] at s1 s2 s3 s4
    rw [integral_congr_ae hkl_pt_ae, s1, s2, s3, s4, hlog_diff_zero, hg_mass1, hĝ_mass1]
    ring
  have hν_ge_neg1 : ∀ p, -1 ≤ ν p := fun p ↦ by
    dsimp only [ν]; split_ifs with hp
    · have hĝ_pos : 0 < ĝ p := by
        dsimp only [ĝ]
        rw [triangleDensity_eq_factorization ha hb hab, Set.indicator_of_mem hp, triangleMu_def]
        exact mul_pos (triangleLam_pos ha hb hp.1.1.1) (triangleLam_pos hb ha hp.1.2.1)
      have h1 : 0 ≤ 1 + (g p - ĝ p) / ĝ p := by
        have heq : 1 + (g p - ĝ p) / ĝ p = g p / ĝ p := by field_simp [hĝ_pos.ne']; ring
        rw [heq]; exact div_nonneg (hg0 p) hĝ_pos.le
      linarith
    · norm_num
  have hkl_nn : ∀ p, 0 ≤ ĝ p * klFun (1 + ν p) := fun p ↦ by
    refine mul_nonneg (hĝ0 p) ?_
    have hlb := klFun_one_add_ge (hν_ge_neg1 p)
    refine le_trans ?_ hlb
    split_ifs <;> positivity
  have hint_nn : 0 ≤ ∫ p, ĝ p * klFun (1 + ν p) ∂lam2 :=
    integral_nonneg hkl_nn
  suffices hne0 : ∫ p, ĝ p * klFun (1 + ν p) ∂lam2 ≠ 0 by
    have hpos : 0 < ∫ p, ĝ p * klFun (1 + ν p) ∂lam2 := lt_of_le_of_ne hint_nn hne0.symm
    linarith [hkl_eq]
  intro heq0
  have hae_kl0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hkl_nn) hkl_int).mp heq0
  have hg_eq_ĝ_ae : g =ᵐ[lam2] ĝ := by
    filter_upwards [hae_kl0, hg_out_ae] with p hp_kl0 hg_out
    change ĝ p * klFun (1 + ν p) = 0 at hp_kl0
    by_cases hp : p ∈ triangleActiveSet a b
    · have hĝ_pos : 0 < ĝ p := by
        dsimp only [ĝ]
        rw [triangleDensity_eq_factorization ha hb hab, Set.indicator_of_mem hp, triangleMu_def]
        exact mul_pos (triangleLam_pos ha hb hp.1.1.1) (triangleLam_pos hb ha hp.1.2.1)
      have hkl0 : klFun (1 + ν p) = 0 := (mul_eq_zero.mp hp_kl0).resolve_left hĝ_pos.ne'
      have hlb := klFun_one_add_ge (hν_ge_neg1 p)
      rw [hkl0] at hlb
      have hνp0 : ν p = 0 := by
        by_cases habs : |ν p| ≤ 1 / 2
        · rw [ite_eq_left habs] at hlb
          exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
        · rw [ite_eq_right habs] at hlb
          exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
      dsimp only [ν] at hνp0
      rw [ite_eq_left hp, div_eq_zero_iff] at hνp0
      linarith [hνp0.resolve_right hĝ_pos.ne']
    · have hĝ_out : ĝ p = 0 := by
        dsimp only [ĝ]; rw [triangleDensity_eq_factorization ha hb hab, Set.indicator_of_notMem hp]
      rw [hg_out hp, hĝ_out]
  have hmu_eq : h.toPermuton.toMeasure = h₀.toPermuton.toMeasure := by
    change μ = h₀.toPermuton.toMeasure
    rw [hdens, hμ₀_dens]
    exact withDensity_congr_ae (hg_eq_ĝ_ae.mono fun p hp ↦ by dsimp only; rw [hp])
  exact hne (HeightFun.equivPermuton.injective (Permuton.ext hmu_eq))

/-- Global maximization of `permutonEnergy 0` on `triangleRestrictedHeightSet a b` (`eq_x52`). -/
theorem triangleHeightFun_maximizer {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b)
    {h : HeightFun} (hh_mem : h ∈ triangleRestrictedHeightSet a b) :
    permutonEnergy 0 h ≤ permutonEnergy 0 (triangleHeightFun a b ha hb hab) := by
  by_cases hne : h = triangleHeightFun a b ha hb hab
  · rw [hne]
  · exact (triangleHeightFun_strict_maximizer ha hb hab hh_mem hne).le

/-- Figure 15 (`\label{Figure_triangle}`, `6v_perm4.tex:1350-1355`): explicit unique maximizer of
`permutonEnergy 0` on `(3 / 2) x + 2 y ≥ 1`. -/
theorem figure_triangle_maximizer :
    triangleHeightFun (3 / 2) 2 (by norm_num) (by norm_num) (by norm_num) ∈
      triangleRestrictedHeightSet (3 / 2) 2 ∧
    ∀ h ∈ triangleRestrictedHeightSet (3 / 2) 2,
      h ≠ triangleHeightFun (3 / 2) 2 (by norm_num) (by norm_num) (by norm_num) →
      permutonEnergy 0 h <
        permutonEnergy 0 (triangleHeightFun (3 / 2) 2 (by norm_num) (by norm_num) (by norm_num)) :=
  ⟨triangleHeightFun_mem_restricted (by norm_num) (by norm_num) (by norm_num),
    fun _ hh hne ↦ triangleHeightFun_strict_maximizer (by norm_num) (by norm_num) (by norm_num)
      hh hne⟩

/-! ### 5. Diagonal Limit `b → a` (`6v_perm4.tex:1349`) -/

/-- Limiting permuton density on `[0, 1]²` as `b → a` (`6v_perm4.tex:1349`) for `a > 1`. -/
def triangleDensityDiag (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 then
    let x := p.1
    let y := p.2
    if a * (x + y) < 1 then 0
    else if x ≤ 1 / a ∧ 1 / a < y then
      (a / (a - 1)) * Real.exp (-(a / (a - 1)) * x)
    else if 1 / a < x ∧ y ≤ 1 / a then
      (a / (a - 1)) * Real.exp (-(a / (a - 1)) * y)
    else if x ≤ 1 / a ∧ y ≤ 1 / a then
      (a / (a - 1)) * Real.exp ((1 - a * (x + y)) / (a - 1))
    else
      (a / (a - 1)) * Real.exp (-1 / (a - 1))
  else 0

/-- Pointwise convergence `lim_{b → a, b ≠ a} triangleDensity a b (x, y) =
triangleDensityDiag a (x, y)` across all five open regions of `[0, 1]²` (`6v_perm4.tex:1349`). -/
theorem tendsto_triangleDensity_diag {a x y : ℝ} (ha : 1 < a)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (x < 1 / a ∧ 1 / a < y →
      Tendsto (fun b ↦ triangleDensity a b (x, y)) (𝓝[≠] a)
        (𝓝 (triangleDensityDiag a (x, y)))) ∧
    (1 / a < x ∧ y < 1 / a →
      Tendsto (fun b ↦ triangleDensity a b (x, y)) (𝓝[≠] a)
        (𝓝 (triangleDensityDiag a (x, y)))) ∧
    (1 < a * (x + y) ∧ x < 1 / a ∧ y < 1 / a →
      Tendsto (fun b ↦ triangleDensity a b (x, y)) (𝓝[≠] a)
        (𝓝 (triangleDensityDiag a (x, y)))) ∧
    (1 / a < x ∧ 1 / a < y →
      Tendsto (fun b ↦ triangleDensity a b (x, y)) (𝓝[≠] a)
        (𝓝 (triangleDensityDiag a (x, y)))) ∧
    (a * (x + y) < 1 →
      Tendsto (fun b ↦ triangleDensity a b (x, y)) (𝓝[≠] a)
        (𝓝 (triangleDensityDiag a (x, y)))) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hsq : (x, y) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := ⟨hx, hy⟩
  have hmem_gt1 : {b : ℝ | 1 < b} ∈ 𝓝[≠] a :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ha)
  have hmem_ne : ({a}ᶜ : Set ℝ) ∈ 𝓝[≠] a := self_mem_nhdsWithin
  have hmem_ux : {b : ℝ | 0 < (a - b) * x + b - 1} ∈ 𝓝[≠] a := by
    have hcont : Continuous (fun b : ℝ ↦ (a - b) * x + b - 1) := by fun_prop
    refine mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const hcont).mem_nhds ?_)
    change 0 < (a - a) * x + a - 1; simp only [sub_self, zero_mul, zero_add]; linarith
  have hmem_uy : {b : ℝ | 0 < (b - a) * y + a - 1} ∈ 𝓝[≠] a := by
    have hcont : Continuous (fun b : ℝ ↦ (b - a) * y + a - 1) := by fun_prop
    refine mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const hcont).mem_nhds ?_)
    change 0 < (a - a) * y + a - 1; simp only [sub_self, zero_mul, zero_add]; linarith
  have hd_tlogt : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log a + a * a⁻¹) a :=
    (hasDerivAt_id a).mul (Real.hasDerivAt_log ha0.ne')
  have hd_tlogt1 : HasDerivAt (fun t : ℝ ↦ t * Real.log (t - 1))
      (1 * Real.log (a - 1) + a * (a - 1)⁻¹) a := by
    have hd_sub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 a := by
      simpa using (hasDerivAt_id a).sub_const 1
    have hd_lg : HasDerivAt (fun t : ℝ ↦ Real.log (t - 1)) (a - 1)⁻¹ a := by
      simpa using hd_sub.log ha1.ne'
    exact (hasDerivAt_id a).mul hd_lg
  have hd_ux : HasDerivAt (fun t : ℝ ↦ a * Real.log ((a - t) * x + t - 1))
      (a * ((1 - x) / (a - 1))) a := by
    have hd_aff : HasDerivAt (fun t : ℝ ↦ (a - t) * x + t - 1) (1 - x) a :=
      ((((hasDerivAt_id a).const_sub a).mul_const x).add (hasDerivAt_id a)
        |>.sub_const 1).congr_deriv (by ring)
    have ha_val : (a - a) * x + a - 1 = a - 1 := by ring
    have hd_lg := hd_aff.log (by rw [ha_val]; exact ha1.ne')
    rw [ha_val] at hd_lg
    exact hd_lg.const_mul a
  have hd_uy : HasDerivAt (fun t : ℝ ↦ t * Real.log ((t - a) * y + a - 1))
      (1 * Real.log (a - 1) + a * (y / (a - 1))) a := by
    have hd_aff : HasDerivAt (fun t : ℝ ↦ (t - a) * y + a - 1) y a :=
      (((((hasDerivAt_id a).sub_const a).mul_const y).add_const a).sub_const 1).congr_deriv
        (by ring)
    have ha_val : (a - a) * y + a - 1 = a - 1 := by ring
    have hd_lg := hd_aff.log (by rw [ha_val]; exact ha1.ne')
    rw [ha_val] at hd_lg
    have hd_prod := (hasDerivAt_id a).mul hd_lg
    rw [ha_val] at hd_prod
    exact hd_prod
  refine ⟨fun ⟨hx1, hy1⟩ ↦ ?_, fun ⟨hx1, hy1⟩ ↦ ?_, fun ⟨hgt, hx1, hy1⟩ ↦ ?_,
    fun ⟨hx1, hy1⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · -- Region 1: `x < 1 / a ∧ 1 / a < y`.
    have hby_gt : 1 < a * y := by
      have h := mul_lt_mul_of_pos_left hy1 ha0; rwa [mul_one_div_cancel ha0.ne'] at h
    have hge_diag : ¬ (a * (x + y) < 1) := not_lt.mpr (by nlinarith [hx.1])
    have hdiag : triangleDensityDiag a (x, y) =
        (a / (a - 1)) * Real.exp (-(a / (a - 1)) * x) := by
      dsimp [triangleDensityDiag]
      rw [ite_eq_left hsq, ite_eq_right hge_diag, ite_eq_left ⟨hx1.le, hy1⟩]
    rw [hdiag]
    have hmem_y : {b : ℝ | 1 / b < y} ∈ 𝓝[≠] a := by
      have hcont : ContinuousAt (fun b : ℝ ↦ 1 / b) a :=
        continuousAt_const.div continuousAt_id ha0.ne'
      exact mem_nhdsWithin_of_mem_nhds (hcont.eventually (isOpen_Iio.mem_nhds hy1))
    let F₁ : ℝ → ℝ := fun t ↦ a * Real.log ((a - t) * x + t - 1) - t * Real.log (t - 1)
    have hF₁_a : F₁ a = 0 := by
      dsimp only [F₁]; simp only [sub_self, zero_mul, zero_add]
    have hdF₁ : HasDerivAt F₁
        (a * ((1 - x) / (a - 1)) - (1 * Real.log (a - 1) + a * (a - 1)⁻¹)) a :=
      hd_ux.sub hd_tlogt1
    have ht_logb : Tendsto Real.log (𝓝[≠] a) (𝓝 (Real.log a)) :=
      (Real.continuousAt_log ha0.ne').tendsto.mono_left nhdsWithin_le_nhds
    have ht_sum := ht_logb.add hdF₁.tendsto_slope
    have ht_exp := (Real.continuous_exp.tendsto _).comp ht_sum
    have hlim_eq : Real.exp (Real.log a + (a * ((1 - x) / (a - 1)) -
        (1 * Real.log (a - 1) + a * (a - 1)⁻¹))) =
        (a / (a - 1)) * Real.exp (-(a / (a - 1)) * x) := by
      have hexp_arg : Real.log a + (a * ((1 - x) / (a - 1)) -
          (1 * Real.log (a - 1) + a * (a - 1)⁻¹)) =
          Real.log (a / (a - 1)) + (-(a / (a - 1)) * x) := by
        rw [Real.log_div ha0.ne' ha1.ne']
        field_simp [ha1.ne']; ring
      rw [hexp_arg, Real.exp_add, Real.exp_log (div_pos ha0 ha1)]
    rw [← hlim_eq]
    refine ht_exp.congr' ?_
    filter_upwards [hmem_gt1, hmem_ne, hmem_ux, hmem_y] with b hb1 hb_ne hux hby
    dsimp only [Function.comp_apply]
    rw [(triangleDensity_five_branches ha hb1 hx hy).1 ⟨hx1, hby⟩]
    have hb0 : 0 < b := by linarith
    have hb1' : 0 < b - 1 := by linarith
    have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb_ne)
    have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hb_ne
    have hpos : 0 < b * (b - 1) ^ (b / (a - b)) * ((a - b) * x + b - 1) ^ (a / (b - a)) :=
      mul_pos (mul_pos hb0 (Real.rpow_pos_of_pos hb1' _)) (Real.rpow_pos_of_pos hux _)
    rw [← Real.exp_log hpos]
    congr 1
    rw [slope_def_field, hF₁_a, sub_zero,
      Real.log_mul (mul_pos hb0 (Real.rpow_pos_of_pos hb1' _)).ne'
        (Real.rpow_pos_of_pos hux _).ne',
      Real.log_mul hb0.ne' (Real.rpow_pos_of_pos hb1' _).ne',
      Real.log_rpow hb1', Real.log_rpow hux]
    dsimp [F₁]
    field_simp [hab_ne, hba_ne]; ring
  · -- Region 2: `1 / a < x ∧ y < 1 / a`.
    have hax_gt : 1 < a * x := by
      have h := mul_lt_mul_of_pos_left hx1 ha0; rwa [mul_one_div_cancel ha0.ne'] at h
    have hge_diag : ¬ (a * (x + y) < 1) := not_lt.mpr (by nlinarith [hy.1])
    have hc1_diag : ¬ (x ≤ 1 / a ∧ 1 / a < y) := fun h ↦ not_lt_of_ge h.1 hx1
    have hdiag : triangleDensityDiag a (x, y) =
        (a / (a - 1)) * Real.exp (-(a / (a - 1)) * y) := by
      dsimp [triangleDensityDiag]
      rw [ite_eq_left hsq, ite_eq_right hge_diag, ite_eq_right hc1_diag,
        ite_eq_left ⟨hx1, hy1.le⟩]
    rw [hdiag]
    have hmem_y : {b : ℝ | y < 1 / b} ∈ 𝓝[≠] a := by
      have hcont : ContinuousAt (fun b : ℝ ↦ 1 / b) a :=
        continuousAt_const.div continuousAt_id ha0.ne'
      exact mem_nhdsWithin_of_mem_nhds (hcont.eventually (isOpen_Ioi.mem_nhds hy1))
    let F₂ : ℝ → ℝ := fun t ↦ a * Real.log (a - 1) - t * Real.log ((t - a) * y + a - 1)
    have hF₂_a : F₂ a = 0 := by
      dsimp only [F₂]; simp only [sub_self, zero_mul, zero_add]
    have hdF₂ : HasDerivAt F₂
        (0 - (1 * Real.log (a - 1) + a * (y / (a - 1)))) a :=
      (hasDerivAt_const a (a * Real.log (a - 1))).sub hd_uy
    have ht_sum := tendsto_const_nhds (x := Real.log a) |>.add hdF₂.tendsto_slope
    have ht_exp := (Real.continuous_exp.tendsto _).comp ht_sum
    have hlim_eq : Real.exp (Real.log a +
        (0 - (1 * Real.log (a - 1) + a * (y / (a - 1))))) =
        (a / (a - 1)) * Real.exp (-(a / (a - 1)) * y) := by
      have hexp_arg : Real.log a + (0 - (1 * Real.log (a - 1) + a * (y / (a - 1)))) =
          Real.log (a / (a - 1)) + (-(a / (a - 1)) * y) := by
        rw [Real.log_div ha0.ne' ha1.ne']
        field_simp [ha1.ne']; ring
      rw [hexp_arg, Real.exp_add, Real.exp_log (div_pos ha0 ha1)]
    rw [← hlim_eq]
    refine ht_exp.congr' ?_
    filter_upwards [hmem_gt1, hmem_ne, hmem_uy, hmem_y] with b hb1 hb_ne huy hby
    dsimp only [Function.comp_apply]
    rw [(triangleDensity_five_branches ha hb1 hx hy).2.1 ⟨hx1, hby⟩]
    have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb_ne)
    have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hb_ne
    have hpos : 0 < a * (a - 1) ^ (a / (b - a)) * ((b - a) * y + a - 1) ^ (b / (a - b)) :=
      mul_pos (mul_pos ha0 (Real.rpow_pos_of_pos ha1 _)) (Real.rpow_pos_of_pos huy _)
    rw [← Real.exp_log hpos]
    congr 1
    rw [slope_def_field, hF₂_a, sub_zero,
      Real.log_mul (mul_pos ha0 (Real.rpow_pos_of_pos ha1 _)).ne'
        (Real.rpow_pos_of_pos huy _).ne',
      Real.log_mul ha0.ne' (Real.rpow_pos_of_pos ha1 _).ne',
      Real.log_rpow ha1, Real.log_rpow huy]
    dsimp [F₂]
    field_simp [hab_ne, hba_ne]; ring
  · -- Region 3: `1 < a * (x + y) ∧ x < 1 / a ∧ y < 1 / a`.
    have hge_diag : ¬ (a * (x + y) < 1) := not_lt.mpr hgt.le
    have hc1_diag : ¬ (x ≤ 1 / a ∧ 1 / a < y) := fun h ↦ not_lt_of_ge hy1.le h.2
    have hc2_diag : ¬ (1 / a < x ∧ y ≤ 1 / a) := fun h ↦ not_lt_of_ge hx1.le h.1
    have hdiag : triangleDensityDiag a (x, y) =
        (a / (a - 1)) * Real.exp ((1 - a * (x + y)) / (a - 1)) := by
      dsimp [triangleDensityDiag]
      rw [ite_eq_left hsq, ite_eq_right hge_diag, ite_eq_right hc1_diag, ite_eq_right hc2_diag,
        ite_eq_left ⟨hx1.le, hy1.le⟩]
    rw [hdiag]
    have hmem_y : {b : ℝ | y < 1 / b} ∈ 𝓝[≠] a := by
      have hcont : ContinuousAt (fun b : ℝ ↦ 1 / b) a :=
        continuousAt_const.div continuousAt_id ha0.ne'
      exact mem_nhdsWithin_of_mem_nhds (hcont.eventually (isOpen_Ioi.mem_nhds hy1))
    have hmem_act : {b : ℝ | 1 < a * x + b * y} ∈ 𝓝[≠] a := by
      have hcont : Continuous (fun b : ℝ ↦ a * x + b * y) := by fun_prop
      refine mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const hcont).mem_nhds ?_)
      change 1 < a * x + a * y; linarith
    let F₃ : ℝ → ℝ := fun t ↦ t * Real.log a - a * Real.log t +
      a * Real.log ((a - t) * x + t - 1) - t * Real.log ((t - a) * y + a - 1)
    have hF₃_a : F₃ a = 0 := by
      dsimp only [F₃]; simp only [sub_self, zero_mul, zero_add]
    have hd_tloga : HasDerivAt (fun t : ℝ ↦ t * Real.log a) (1 * Real.log a) a :=
      (hasDerivAt_id a).mul_const (Real.log a)
    have hd_alogt : HasDerivAt (fun t : ℝ ↦ a * Real.log t) (a * a⁻¹) a :=
      (Real.hasDerivAt_log ha0.ne').const_mul a
    have hdF₃ : HasDerivAt F₃
        (((1 * Real.log a - a * a⁻¹) + a * ((1 - x) / (a - 1))) -
          (1 * Real.log (a - 1) + a * (y / (a - 1)))) a :=
      ((hd_tloga.sub hd_alogt).add hd_ux).sub hd_uy
    have ht_exp := (Real.continuous_exp.tendsto _).comp hdF₃.tendsto_slope
    have hlim_eq : Real.exp (((1 * Real.log a - a * a⁻¹) + a * ((1 - x) / (a - 1))) -
        (1 * Real.log (a - 1) + a * (y / (a - 1)))) =
        (a / (a - 1)) * Real.exp ((1 - a * (x + y)) / (a - 1)) := by
      have hexp_arg : ((1 * Real.log a - a * a⁻¹) + a * ((1 - x) / (a - 1))) -
          (1 * Real.log (a - 1) + a * (y / (a - 1))) =
          Real.log (a / (a - 1)) + (1 - a * (x + y)) / (a - 1) := by
        rw [Real.log_div ha0.ne' ha1.ne']
        field_simp [ha0.ne', ha1.ne']; ring
      rw [hexp_arg, Real.exp_add, Real.exp_log (div_pos ha0 ha1)]
    rw [← hlim_eq]
    refine ht_exp.congr' ?_
    filter_upwards [hmem_gt1, hmem_ne, hmem_ux, hmem_uy, hmem_y, hmem_act]
      with b hb1 hb_ne hux huy hby hact
    dsimp only [Function.comp_apply]
    rw [(triangleDensity_five_branches ha hb1 hx hy).2.2.1 ⟨hact, hx1, hby⟩]
    have hb0 : 0 < b := by linarith
    have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb_ne)
    have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hb_ne
    have hpos1 := Real.rpow_pos_of_pos hb0 (a / (a - b))
    have hpos2 := Real.rpow_pos_of_pos ha0 (b / (b - a))
    have hpos3 := Real.rpow_pos_of_pos hux (a / (b - a))
    have hpos4 := Real.rpow_pos_of_pos huy (b / (a - b))
    have hpos : 0 < b ^ (a / (a - b)) * a ^ (b / (b - a)) *
        ((a - b) * x + b - 1) ^ (a / (b - a)) *
        ((b - a) * y + a - 1) ^ (b / (a - b)) :=
      mul_pos (mul_pos (mul_pos hpos1 hpos2) hpos3) hpos4
    rw [← Real.exp_log hpos]
    congr 1
    rw [slope_def_field, hF₃_a, sub_zero,
      Real.log_mul (mul_pos (mul_pos hpos1 hpos2) hpos3).ne' hpos4.ne',
      Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne',
      Real.log_mul hpos1.ne' hpos2.ne',
      Real.log_rpow hb0, Real.log_rpow ha0, Real.log_rpow hux, Real.log_rpow huy]
    dsimp [F₃]
    field_simp [hab_ne, hba_ne]; ring
  · -- Region 4: `1 / a < x ∧ 1 / a < y`.
    have hax_gt : 1 < a * x := by
      have h := mul_lt_mul_of_pos_left hx1 ha0; rwa [mul_one_div_cancel ha0.ne'] at h
    have hge_diag : ¬ (a * (x + y) < 1) := not_lt.mpr (by nlinarith [hy.1])
    have hc1_diag : ¬ (x ≤ 1 / a ∧ 1 / a < y) := fun h ↦ not_lt_of_ge h.1 hx1
    have hc2_diag : ¬ (1 / a < x ∧ y ≤ 1 / a) := fun h ↦ not_lt_of_ge h.2 hy1
    have hc3_diag : ¬ (x ≤ 1 / a ∧ y ≤ 1 / a) := fun h ↦ not_lt_of_ge h.1 hx1
    have hdiag : triangleDensityDiag a (x, y) = (a / (a - 1)) * Real.exp (-1 / (a - 1)) := by
      dsimp [triangleDensityDiag]
      rw [ite_eq_left hsq, ite_eq_right hge_diag, ite_eq_right hc1_diag, ite_eq_right hc2_diag,
        ite_eq_right hc3_diag]
    rw [hdiag]
    have hmem_y : {b : ℝ | 1 / b < y} ∈ 𝓝[≠] a := by
      have hcont : ContinuousAt (fun b : ℝ ↦ 1 / b) a :=
        continuousAt_const.div continuousAt_id ha0.ne'
      exact mem_nhdsWithin_of_mem_nhds (hcont.eventually (isOpen_Iio.mem_nhds hy1))
    let F₄ : ℝ → ℝ := fun t ↦ t * Real.log t - t * Real.log (t - 1)
    have hdF₄ := hd_tlogt.sub hd_tlogt1
    have ht_exp := (Real.continuous_exp.tendsto _).comp hdF₄.tendsto_slope
    have hlim_eq : Real.exp ((1 * Real.log a + a * a⁻¹) -
        (1 * Real.log (a - 1) + a * (a - 1)⁻¹)) =
        (a / (a - 1)) * Real.exp (-1 / (a - 1)) := by
      have hexp_arg : (1 * Real.log a + a * a⁻¹) -
          (1 * Real.log (a - 1) + a * (a - 1)⁻¹) =
          Real.log (a / (a - 1)) + (-1 / (a - 1)) := by
        rw [Real.log_div ha0.ne' ha1.ne']
        field_simp [ha0.ne', ha1.ne']; ring
      rw [hexp_arg, Real.exp_add, Real.exp_log (div_pos ha0 ha1)]
    rw [← hlim_eq]
    refine ht_exp.congr' ?_
    filter_upwards [hmem_gt1, hmem_ne, hmem_y] with b hb1 hb_ne hby
    dsimp only [Function.comp_apply]
    rw [(triangleDensity_five_branches ha hb1 hx hy).2.2.2.1 ⟨hx1, hby⟩]
    have hb0 : 0 < b := by linarith
    have hb1' : 0 < b - 1 := by linarith
    have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb_ne)
    have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hb_ne
    have hpos1 := Real.rpow_pos_of_pos (div_pos hb0 hb1') (b / (b - a))
    have hpos2 := Real.rpow_pos_of_pos (div_pos ha0 ha1) (a / (a - b))
    rw [← Real.exp_log (mul_pos hpos1 hpos2)]
    congr 1
    rw [slope_def_field, Real.log_mul hpos1.ne' hpos2.ne',
      Real.log_rpow (div_pos hb0 hb1'), Real.log_rpow (div_pos ha0 ha1),
      Real.log_div hb0.ne' hb1'.ne', Real.log_div ha0.ne' ha1.ne']
    dsimp [F₄]
    field_simp [hab_ne, hba_ne]; ring
  · -- Region 5: `a * (x + y) < 1`.
    have hdiag : triangleDensityDiag a (x, y) = 0 := by
      dsimp [triangleDensityDiag]; rw [ite_eq_left hsq, ite_eq_left hlt]
    rw [hdiag]
    have hmem_lt : {b : ℝ | a * x + b * y < 1} ∈ 𝓝[≠] a := by
      have hcont : Continuous (fun b : ℝ ↦ a * x + b * y) := by fun_prop
      refine mem_nhdsWithin_of_mem_nhds ((isOpen_lt hcont continuous_const).mem_nhds ?_)
      change a * x + a * y < 1; linarith
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmem_gt1, hmem_lt] with b hb1 hlt_b
    exact ((triangleDensity_five_branches ha hb1 hx hy).2.2.2.2 hlt_b).symm

end Papers.arxiv_2408_14446

end

