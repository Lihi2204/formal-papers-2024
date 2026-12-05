module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Holden, "Some properties of Euler
   capital allocation", arXiv:2405.00606 (v1), https://arxiv.org/abs/2405.00606. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00606.Example3Brackets
import Papers.arxiv_2405_00606.EulerAllocation
import Papers.arxiv_2405_00606.VaRPropertiesAndEx1
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Example 3 (Part 4b): Continuous Mixture Conflict of Interest & VaR/ES RORAC Regimes

This module completes the formalization of Section 5, Example 3 (and Figures 1--3) of Lars Holden,
*Some properties of Euler capital allocation* (`arXiv:2405.00606v1`), directly on the continuous
two-asset Bernoulli--Pareto mixture `(ex3Measure, ex3X1, ex3X2)` at confidence level
`α = 99 / 100`:

- `ex3_mixture_es_bounds`: rigorous tail-moment brackets for the per-unit-weight Expected Shortfall
  Euler allocations of `![u • ex3X1, (1 - u) • ex3X2]`;
- `ex3_conflict_of_interest`: instantiates `mixedVaRES_conflict_of_interest` on
  `![(1 / 2) • ex3X1, (1 - 1 / 2) • ex3X2]`;
- `ex3_var_rorac_regime_reversal` and `ex3_es_rorac_regime_reversal`: prove the reversal of VaR
  Euler RORAC ordering across `(1 / 5, 1 / 2)` (Figure 1, crossing near `u ≈ 0.3`) and of ES Euler
  RORAC ordering across `(1 / 2, 17 / 20)` (Figure 2, crossing near `u ≈ 0.7`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_00606

open scoped Papers.arxiv_2405_00606

/-! ### Expected Shortfall Euler Allocation Bounds -/

section ESBounds

private lemma integral_ex3Bernoulli' (f : Bool → ℝ) :
    (∫ a, f a ∂ex3BernoulliMeasure) = (9 / 10 : ℝ) * f false + (1 / 10 : ℝ) * f true := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have htrue : ex3BernoulliMeasure.real {true} = 1 / 10 := by
    rw [measureReal_def, ex3BernoulliMeasure_def]
    simp
  have hfalse : ex3BernoulliMeasure.real {false} = 9 / 10 := by
    rw [measureReal_def, ex3BernoulliMeasure_def]
    simp
  rw [htrue, hfalse]
  simp [smul_eq_mul, add_comm]

private lemma integral_ex3AssetMeasure {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    {h : Bool × ℝ → ℝ} (hh : Integrable h (ex3AssetMeasure b γ)) :
    ∫ q, h q ∂ex3AssetMeasure b γ =
      (9 / 10 : ℝ) * (∫ x, h (false, x) ∂ProbabilityTheory.paretoMeasure b γ) +
        (1 / 10 : ℝ) * (∫ x, h (true, x) ∂ProbabilityTheory.paretoMeasure b γ) := by
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure b γ) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hb hγ
  rw [ex3AssetMeasure_def] at hh ⊢
  rw [integral_prod _ hh, integral_ex3Bernoulli']

private lemma ex3Measure_integral_eq {g : Ex3Omega → ℝ} (hg : Integrable g ex3Measure)
    (h_slices : ∀ (b₁ : Bool) (x : ℝ),
      Integrable (fun a₂ ↦ g ((b₁, x), a₂)) (ex3AssetMeasure (21 / 10) (17 / 10)))
    (h_branch : ∀ b₁ b₂ : Bool,
      Integrable (fun p : ℝ × ℝ ↦ g ((b₁, p.1), (b₂, p.2)))
        ((ProbabilityTheory.paretoMeasure 12 5).prod
          (ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)))) :
    ∫ ω, g ω ∂ex3Measure =
      (81 / 100 : ℝ) *
        (∫ p : ℝ × ℝ, g ((false, p.1), (false, p.2))
          ∂((ProbabilityTheory.paretoMeasure 12 5).prod
            (ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)))) +
      (9 / 100 : ℝ) *
        (∫ p : ℝ × ℝ, g ((true, p.1), (false, p.2))
          ∂((ProbabilityTheory.paretoMeasure 12 5).prod
            (ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)))) +
      (9 / 100 : ℝ) *
        (∫ p : ℝ × ℝ, g ((false, p.1), (true, p.2))
          ∂((ProbabilityTheory.paretoMeasure 12 5).prod
            (ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)))) +
      (1 / 100 : ℝ) *
        (∫ p : ℝ × ℝ, g ((true, p.1), (true, p.2))
          ∂((ProbabilityTheory.paretoMeasure 12 5).prod
            (ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)))) := by
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 12 5) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)
  set P₁ := ProbabilityTheory.paretoMeasure 12 5
  set P₂ := ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)
  rw [ex3Measure_def] at hg ⊢
  rw [integral_prod _ hg,
    integral_ex3AssetMeasure (by norm_num) (by norm_num) hg.integral_prod_left]
  have houter : ∀ b₁ : Bool,
      (∫ x : ℝ, (∫ a₂, g ((b₁, x), a₂) ∂ex3AssetMeasure (21 / 10) (17 / 10)) ∂P₁) =
        (9 / 10 : ℝ) * (∫ p : ℝ × ℝ, g ((b₁, p.1), (false, p.2)) ∂(P₁.prod P₂)) +
          (1 / 10 : ℝ) * (∫ p : ℝ × ℝ, g ((b₁, p.1), (true, p.2)) ∂(P₁.prod P₂)) := by
    intro b₁
    have hinner : ∀ x : ℝ,
        (∫ a₂, g ((b₁, x), a₂) ∂ex3AssetMeasure (21 / 10) (17 / 10)) =
          (9 / 10 : ℝ) * (∫ y, g ((b₁, x), (false, y)) ∂P₂) +
            (1 / 10 : ℝ) * (∫ y, g ((b₁, x), (true, y)) ∂P₂) :=
      fun x ↦ integral_ex3AssetMeasure (by norm_num) (by norm_num) (h_slices b₁ x)
    simp_rw [hinner]
    have hiF := (h_branch b₁ false).integral_prod_left.const_mul (9 / 10 : ℝ)
    have hiT := (h_branch b₁ true).integral_prod_left.const_mul (1 / 10 : ℝ)
    rw [integral_add hiF hiT, integral_const_mul, integral_const_mul,
      ← integral_prod _ (h_branch b₁ false), ← integral_prod _ (h_branch b₁ true)]
  rw [houter false, houter true]
  ring

/-- Tail-moment bounds on the per-unit-weight Expected Shortfall Euler allocations of the
continuous Example 3 mixture `![u • ex3X1, (1 - u) • ex3X2]` for `u ∈ (0, 1)`. -/
theorem ex3_mixture_es_bounds {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hG₀ : ex3MixtureSurv ![u, 1 - u] t₀ = 1 / 100) :
    let e₀ := eulerAllocation (cashFlowES ex3Measure (99 / 100)) ![u • ex3X1, (1 - u) • ex3X2] 0
    let e₁ := eulerAllocation (cashFlowES ex3Measure (99 / 100)) ![u • ex3X1, (1 - u) • ex3X2] 1
    (-1 / 2 + 9 * ex3ParetoTailMom 12 5 (t₀ / u) ≤ e₀ / u ∧
      e₀ / u ≤ -1 / 2 + 9 * ex3ParetoTailMom 12 5 (t₀ / u) + 3) ∧
    (-1 / 2 + 9 * ex3ParetoTailMom (21 / 10) (17 / 10) (t₀ / (1 - u)) ≤ e₁ / (1 - u) ∧
      e₁ / (1 - u) ≤ -1 / 2 + 9 * ex3ParetoTailMom (21 / 10) (17 / 10) (t₀ / (1 - u)) + 3) := by
  dsimp only
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 12 5) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)
  set P₁ := ProbabilityTheory.paretoMeasure 12 5
  set P₂ := ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)
  let Z : Ex3Omega → ℝ := fun ω ↦ u * ex3X1 ω + (1 - u) * ex3X2 ω
  let B : Set Ex3Omega := {ω | Z ω ≤ 1 / 2 - t₀}
  have hZ_meas : Measurable Z :=
    (measurable_const.mul measurable_ex3X1).add (measurable_const.mul measurable_ex3X2)
  have hB_meas : MeasurableSet B := measurableSet_le hZ_meas measurable_const
  have hB_prob : ex3Measure.real B = 1 / 100 := by
    let B_lt : Set Ex3Omega := {ω | Z ω < 1 / 2 - t₀}
    let B_eq : Set Ex3Omega := {ω | Z ω = 1 / 2 - t₀}
    have hB_lt_meas : MeasurableSet B_lt := measurableSet_lt hZ_meas measurable_const
    have hB_eq_meas : MeasurableSet B_eq := measurableSet_eq_fun hZ_meas measurable_const
    have hB_eq_zero : ex3Measure B_eq = 0 := by
      have heq : B_eq = {ω | u * ex3X1 ω + (1 - u) * ex3X2 ω = (u + (1 - u)) / 2 - t₀} := by
        ext ω; simp only [B_eq, Z, mem_ofPred_eq]; ring_nf
      rw [heq]
      exact ex3_mixture_no_atom hu0 hu1 ht₀
    have hB_union : B = B_lt ∪ B_eq := by
      ext ω; simp only [B, B_lt, B_eq, mem_ofPred_eq, mem_union]; exact le_iff_lt_or_eq
    have hB_disj : Disjoint B_lt B_eq :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ ne_of_lt h1 h2
    have hB_eq_lt : ex3Measure.real B = ex3Measure.real B_lt := by
      rw [measureReal_def, hB_union, measure_union hB_disj hB_eq_meas, hB_eq_zero, add_zero,
        ← measureReal_def]
    have hcdf := ex3_mixture_cdf_eq (w := ![u, 1 - u]) hu0 hu1 ht₀
    have hZ_fun : (fun ω ↦ ![u, 1 - u] 0 * ex3X1 ω + ![u, 1 - u] 1 * ex3X2 ω) = Z := by
      ext ω; simp [Z]
    have hsum_w : (![u, 1 - u] 0 + ![u, 1 - u] 1 : ℝ) / 2 = 1 / 2 := by simp
    rw [hZ_fun, hsum_w] at hcdf
    rw [Measure.cdf_map ex3Measure _ hZ_meas.neg.aemeasurable] at hcdf
    have hcompl : (-Z) ⁻¹' Iic (t₀ - 1 / 2) = B_ltᶜ := by
      ext ω
      simp only [B_lt, mem_preimage, mem_Iic, mem_ofPred_eq, mem_compl_iff, not_lt, Pi.neg_apply]
      constructor <;> intro h <;> linarith
    change ex3Measure.real ((-Z) ⁻¹' Iic (t₀ - 1 / 2)) = _ at hcdf
    rw [hcompl, probReal_compl_eq_one_sub hB_lt_meas, hG₀] at hcdf
    rw [hB_eq_lt]
    linarith
  let Y₁ : Ex3Omega → ℝ := fun ω ↦ if ω.1.1 then ω.1.2 - 12 else 0
  let Y₂ : Ex3Omega → ℝ := fun ω ↦ if ω.2.1 then ω.2.2 - 21 / 10 else 0
  have hY₁_meas : Measurable Y₁ :=
    Measurable.ite (measurableSet_eq_fun measurable_fst.fst measurable_const)
      (measurable_fst.snd.sub_const 12) measurable_const
  have hY₂_meas : Measurable Y₂ :=
    Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const)
      (measurable_snd.snd.sub_const (21 / 10)) measurable_const
  have hX1_split : ∀ ω, ex3X1 ω = 1 / 2 - Y₁ ω := fun ω ↦ by
    simp only [Y₁, ex3X1_apply]; split_ifs <;> ring
  have hX2_split : ∀ ω, ex3X2 ω = 1 / 2 - Y₂ ω := fun ω ↦ by
    simp only [Y₂, ex3X2_apply]; split_ifs <;> ring
  have hid1 : Integrable (fun w : ℝ ↦ w - 12) P₁ :=
    ((TauCeti.Probability.integrable_id_paretoMeasure_iff (by norm_num) (by norm_num)).mpr
      (by norm_num)).sub (integrable_const 12)
  have hid2 : Integrable (fun w : ℝ ↦ w - 21 / 10) P₂ :=
    ((TauCeti.Probability.integrable_id_paretoMeasure_iff (by norm_num) (by norm_num)).mpr
      (by norm_num)).sub (integrable_const (21 / 10))
  have hY₁_int : Integrable Y₁ ex3Measure := by
    have hfun : Y₁ = fun ω ↦ 1 / 2 - ex3X1 ω := by ext ω; linarith [hX1_split ω]
    rw [hfun]
    exact (integrable_const (1 / 2)).sub ex3_integrable_X1
  have hY₂_int : Integrable Y₂ ex3Measure := by
    have hfun : Y₂ = fun ω ↦ 1 / 2 - ex3X2 ω := by ext ω; linarith [hX2_split ω]
    rw [hfun]
    exact (integrable_const (1 / 2)).sub ex3_integrable_X2
  have he0_rw :
      eulerAllocation (cashFlowES ex3Measure (99 / 100)) ![u • ex3X1, (1 - u) • ex3X2] 0 / u =
        -1 / 2 + 100 * ∫ ω, B.indicator Y₁ ω ∂ex3Measure := by
    rw [ex3_mixture_es_euler_0 hu ht₀ hG₀]
    change -100 * (∫ ω in B, ex3X1 ω ∂ex3Measure) = _
    have hsub : ∫ ω in B, ex3X1 ω ∂ex3Measure =
        (∫ _ in B, (1 / 2 : ℝ) ∂ex3Measure) - ∫ ω in B, Y₁ ω ∂ex3Measure := by
      have hfun : ex3X1 = fun ω ↦ (1 / 2 : ℝ) - Y₁ ω := by ext ω; exact hX1_split ω
      rw [hfun, integral_sub (integrableOn_const (by simp)) hY₁_int.integrableOn]
    rw [hsub, setIntegral_const, smul_eq_mul, hB_prob, ← integral_indicator hB_meas]
    ring
  have he1_rw :
      eulerAllocation (cashFlowES ex3Measure (99 / 100))
          ![u • ex3X1, (1 - u) • ex3X2] 1 / (1 - u) =
        -1 / 2 + 100 * ∫ ω, B.indicator Y₂ ω ∂ex3Measure := by
    rw [ex3_mixture_es_euler_1 hu ht₀ hG₀]
    change -100 * (∫ ω in B, ex3X2 ω ∂ex3Measure) = _
    have hsub : ∫ ω in B, ex3X2 ω ∂ex3Measure =
        (∫ _ in B, (1 / 2 : ℝ) ∂ex3Measure) - ∫ ω in B, Y₂ ω ∂ex3Measure := by
      have hfun : ex3X2 = fun ω ↦ (1 / 2 : ℝ) - Y₂ ω := by ext ω; exact hX2_split ω
      rw [hfun, integral_sub (integrableOn_const (by simp)) hY₂_int.integrableOn]
    rw [hsub, setIntegral_const, smul_eq_mul, hB_prob, ← integral_indicator hB_meas]
    ring
  have hBY1_int : Integrable (B.indicator Y₁) ex3Measure := hY₁_int.indicator hB_meas
  have hBY2_int : Integrable (B.indicator Y₂) ex3Measure := hY₂_int.indicator hB_meas
  have hBY1_slices : ∀ (b₁ : Bool) (x : ℝ),
      Integrable (fun a₂ ↦ B.indicator Y₁ ((b₁, x), a₂)) (ex3AssetMeasure (21 / 10) (17 / 10)) :=
    fun b₁ x ↦ by
      have hm : Measurable (fun a₂ : Bool × ℝ ↦ B.indicator Y₁ ((b₁, x), a₂)) :=
        (hY₁_meas.indicator hB_meas).comp measurable_prodMk_left
      refine (integrable_const |x - 12|).mono' hm.aestronglyMeasurable (ae_of_all _ fun a₂ ↦ ?_)
      rw [Real.norm_eq_abs, Set.indicator_apply]
      split_ifs
      · cases b₁ <;> simp [Y₁]
      · simp
  have hBY1_branch : ∀ b₁ b₂ : Bool,
      Integrable (fun p : ℝ × ℝ ↦ B.indicator Y₁ ((b₁, p.1), (b₂, p.2))) (P₁.prod P₂) :=
    fun b₁ b₂ ↦ by
      have hm : Measurable (fun p : ℝ × ℝ ↦ B.indicator Y₁ ((b₁, p.1), (b₂, p.2))) :=
        (hY₁_meas.indicator hB_meas).comp
          ((measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
      refine (hid1.norm.comp_fst P₂).mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, Set.indicator_apply]
      split_ifs
      · cases b₁ <;> simp [Y₁]
      · simp
  have hBY2_slices : ∀ (b₁ : Bool) (x : ℝ),
      Integrable (fun a₂ ↦ B.indicator Y₂ ((b₁, x), a₂)) (ex3AssetMeasure (21 / 10) (17 / 10)) :=
    fun b₁ x ↦ by
      have hm : Measurable (fun a₂ : Bool × ℝ ↦ B.indicator Y₂ ((b₁, x), a₂)) :=
        (hY₂_meas.indicator hB_meas).comp measurable_prodMk_left
      have hdom : Integrable (fun a₂ : Bool × ℝ ↦ |a₂.2 - 21 / 10|)
          (ex3AssetMeasure (21 / 10) (17 / 10)) := by
        rw [ex3AssetMeasure_def]; exact hid2.norm.comp_snd ex3BernoulliMeasure
      refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun ⟨b₂, y⟩ ↦ ?_)
      rw [Real.norm_eq_abs, Set.indicator_apply]
      split_ifs
      · cases b₂ <;> simp [Y₂]
      · simp
  have hBY2_branch : ∀ b₁ b₂ : Bool,
      Integrable (fun p : ℝ × ℝ ↦ B.indicator Y₂ ((b₁, p.1), (b₂, p.2))) (P₁.prod P₂) :=
    fun b₁ b₂ ↦ by
      have hm : Measurable (fun p : ℝ × ℝ ↦ B.indicator Y₂ ((b₁, p.1), (b₂, p.2))) :=
        (hY₂_meas.indicator hB_meas).comp
          ((measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
      refine (hid2.norm.comp_snd P₁).mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, Set.indicator_apply]
      split_ifs
      · cases b₂ <;> simp [Y₂]
      · simp
  have hY1_dec := ex3Measure_integral_eq hBY1_int hBY1_slices hBY1_branch
  have hY2_dec := ex3Measure_integral_eq hBY2_int hBY2_slices hBY2_branch
  have hY1_ff : (∫ p : ℝ × ℝ, B.indicator Y₁ ((false, p.1), (false, p.2)) ∂(P₁.prod P₂)) = 0 :=
    integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [Set.indicator_apply]; simp [Y₁])
  have hY1_ft : (∫ p : ℝ × ℝ, B.indicator Y₁ ((false, p.1), (true, p.2)) ∂(P₁.prod P₂)) = 0 :=
    integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [Set.indicator_apply]; simp [Y₁])
  have hY2_ff : (∫ p : ℝ × ℝ, B.indicator Y₂ ((false, p.1), (false, p.2)) ∂(P₁.prod P₂)) = 0 :=
    integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [Set.indicator_apply]; simp [Y₂])
  have hY2_tf : (∫ p : ℝ × ℝ, B.indicator Y₂ ((true, p.1), (false, p.2)) ∂(P₁.prod P₂)) = 0 :=
    integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [Set.indicator_apply]; simp [Y₂])
  have hY1_tf : (∫ p : ℝ × ℝ, B.indicator Y₁ ((true, p.1), (false, p.2)) ∂(P₁.prod P₂)) =
      ex3ParetoTailMom 12 5 (t₀ / u) := by
    let s₁ : Set ℝ := {x | t₀ / u < x - 12}
    have hs₁ : MeasurableSet s₁ := measurableSet_lt measurable_const (measurable_id.sub_const 12)
    have hne : ∀ᵐ x ∂P₁, x ≠ t₀ / u + 12 := by
      change P₁ {x | ¬ (x ≠ t₀ / u + 12)} = 0
      simpa using paretoMeasure_singleton_zero 12 5 (t₀ / u + 12)
    have hae : (fun p : ℝ × ℝ ↦ B.indicator Y₁ ((true, p.1), (false, p.2))) =ᵐ[P₁.prod P₂]
        (s₁ ×ˢ (Set.univ : Set ℝ)).indicator (fun p ↦ p.1 - 12) := by
      filter_upwards [TauCeti.ae_of_ae_fst hne] with ⟨x, y⟩ hx
      rw [Set.indicator_apply, Set.indicator_apply]
      have hmem : ((true, x), (false, y)) ∈ B ↔ t₀ / u ≤ x - 12 := by
        simp only [B, Z, mem_ofPred_eq, ex3X1_apply, ex3X2_apply, Bool.false_eq_true, ↓reduceIte,
          div_le_iff₀ hu0]
        constructor <;> intro h <;> linarith
      have hne' : x - 12 ≠ t₀ / u := fun h ↦ hx (by linarith)
      simp only [hmem, mem_prod, mem_univ, and_true, s₁, mem_ofPred_eq, Y₁, ↓reduceIte]
      by_cases hlt : t₀ / u < x - 12
      · simp [hlt, hlt.le]
      · have hnotle : ¬ (t₀ / u ≤ x - 12) := fun hle ↦ hlt (lt_of_le_of_ne hle hne'.symm)
        simp [hlt, hnotle]
    rw [integral_congr_ae hae, integral_indicator (hs₁.prod MeasurableSet.univ)]
    have hmul : (∫ p in s₁ ×ˢ (Set.univ : Set ℝ), (p.1 - 12) ∂(P₁.prod P₂)) =
        ∫ p in s₁ ×ˢ (Set.univ : Set ℝ), (p.1 - 12) * (1 : ℝ) ∂(P₁.prod P₂) := by
      simp only [mul_one]
    rw [hmul, MeasureTheory.setIntegral_prod_mul (fun x ↦ x - 12) (fun _ ↦ (1 : ℝ)) s₁ Set.univ,
      setIntegral_const, probReal_univ, one_smul, mul_one]
    exact integral_paretoMeasure_tail_moment (by norm_num) (by norm_num) (div_pos ht₀ hu0).le
  have hY2_ft : (∫ p : ℝ × ℝ, B.indicator Y₂ ((false, p.1), (true, p.2)) ∂(P₁.prod P₂)) =
      ex3ParetoTailMom (21 / 10) (17 / 10) (t₀ / (1 - u)) := by
    let s₂ : Set ℝ := {y | t₀ / (1 - u) < y - 21 / 10}
    have hs₂ : MeasurableSet s₂ :=
      measurableSet_lt measurable_const (measurable_id.sub_const (21 / 10))
    have hne : ∀ᵐ y ∂P₂, y ≠ t₀ / (1 - u) + 21 / 10 := by
      change P₂ {y | ¬ (y ≠ t₀ / (1 - u) + 21 / 10)} = 0
      simpa using paretoMeasure_singleton_zero (21 / 10) (17 / 10) (t₀ / (1 - u) + 21 / 10)
    have hae : (fun p : ℝ × ℝ ↦ B.indicator Y₂ ((false, p.1), (true, p.2))) =ᵐ[P₁.prod P₂]
        ((Set.univ : Set ℝ) ×ˢ s₂).indicator (fun p ↦ p.2 - 21 / 10) := by
      filter_upwards [TauCeti.ae_of_ae_snd hne] with ⟨x, y⟩ hy
      rw [Set.indicator_apply, Set.indicator_apply]
      have hmem : ((false, x), (true, y)) ∈ B ↔ t₀ / (1 - u) ≤ y - 21 / 10 := by
        simp only [B, Z, mem_ofPred_eq, ex3X1_apply, ex3X2_apply, Bool.false_eq_true, ↓reduceIte,
          div_le_iff₀ hu1]
        constructor <;> intro h <;> linarith
      have hne' : y - 21 / 10 ≠ t₀ / (1 - u) := fun h ↦ hy (by linarith)
      simp only [hmem, mem_prod, mem_univ, true_and, s₂, mem_ofPred_eq, Y₂, ↓reduceIte]
      by_cases hlt : t₀ / (1 - u) < y - 21 / 10
      · simp [hlt, hlt.le]
      · have hnotle : ¬ (t₀ / (1 - u) ≤ y - 21 / 10) := fun hle ↦ hlt (lt_of_le_of_ne hle hne'.symm)
        simp [hlt, hnotle]
    rw [integral_congr_ae hae, integral_indicator (MeasurableSet.univ.prod hs₂)]
    have hmul : (∫ p in (Set.univ : Set ℝ) ×ˢ s₂, (p.2 - 21 / 10) ∂(P₁.prod P₂)) =
        ∫ p in (Set.univ : Set ℝ) ×ˢ s₂, (1 : ℝ) * (p.2 - 21 / 10) ∂(P₁.prod P₂) := by
      simp only [one_mul]
    rw [hmul,
      MeasureTheory.setIntegral_prod_mul (fun _ ↦ (1 : ℝ)) (fun y ↦ y - 21 / 10) Set.univ s₂,
      setIntegral_const, probReal_univ, one_smul, one_mul]
    exact integral_paretoMeasure_tail_moment (by norm_num) (by norm_num) (div_pos ht₀ hu1).le
  have hY1_tt_bounds :
      0 ≤ (∫ p : ℝ × ℝ, B.indicator Y₁ ((true, p.1), (true, p.2)) ∂(P₁.prod P₂)) ∧
        (∫ p : ℝ × ℝ, B.indicator Y₁ ((true, p.1), (true, p.2)) ∂(P₁.prod P₂)) ≤ 3 := by
    have hae_nn : ∀ᵐ p : ℝ × ℝ ∂(P₁.prod P₂), 0 ≤ B.indicator Y₁ ((true, p.1), (true, p.2)) := by
      filter_upwards [TauCeti.ae_of_ae_fst (TauCeti.Probability.ae_paretoMeasure_mem_Ici 12 5)]
        with p hp
      rw [Set.indicator_apply]
      split_ifs
      · simp only [Y₁, ↓reduceIte]; linarith
      · exact le_rfl
    have hae_le : ∀ᵐ p : ℝ × ℝ ∂(P₁.prod P₂),
        B.indicator Y₁ ((true, p.1), (true, p.2)) ≤ p.1 - 12 := by
      filter_upwards [TauCeti.ae_of_ae_fst (TauCeti.Probability.ae_paretoMeasure_mem_Ici 12 5)]
        with p hp
      rw [Set.indicator_apply]
      split_ifs
      · simp only [Y₁, ↓reduceIte, le_rfl]
      · linarith
    have hE1 : (∫ p : ℝ × ℝ, (p.1 - 12) ∂(P₁.prod P₂)) = 3 := by
      rw [integral_prod _ (hid1.comp_fst P₂)]
      simp only [integral_const, probReal_univ, one_smul]
      have heq : (∫ x, (x - 12) ∂P₁) = ex3ParetoTailMom 12 5 0 := by
        have hae0 : ∀ᵐ x ∂P₁, 0 < x - 12 := by
          have h0 : P₁ {12} = 0 := paretoMeasure_singleton_zero 12 5 12
          have hne : ∀ᵐ x ∂P₁, x ≠ 12 := by change P₁ {x | ¬ (x ≠ 12)} = 0; simpa using h0
          filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 12 5, hne] with x hx hxn
          exact sub_pos.mpr (lt_of_le_of_ne hx hxn.symm)
        have hs₁ : MeasurableSet {x : ℝ | 0 < x - 12} :=
          measurableSet_lt measurable_const (measurable_id.sub_const 12)
        have hind : (fun x : ℝ ↦ x - 12) =ᵐ[P₁] {x : ℝ | 0 < x - 12}.indicator (fun x ↦ x - 12) :=
          hae0.mono fun x hx ↦ by
            dsimp only; rw [Set.indicator_of_mem (s := {x | 0 < x - 12}) (mem_ofPred_eq.mpr hx)]
        rw [integral_congr_ae hind, integral_indicator hs₁]
        exact integral_paretoMeasure_tail_moment (by norm_num) (by norm_num) le_rfl
      rw [heq, ex3ParetoTailMom_apply]
      norm_num
    refine ⟨integral_nonneg_of_ae hae_nn, ?_⟩
    calc (∫ p : ℝ × ℝ, B.indicator Y₁ ((true, p.1), (true, p.2)) ∂(P₁.prod P₂))
        ≤ ∫ p : ℝ × ℝ, (p.1 - 12) ∂(P₁.prod P₂) :=
          integral_mono_ae (hBY1_branch true true) (hid1.comp_fst P₂) hae_le
      _ = 3 := hE1
  have hY2_tt_bounds :
      0 ≤ (∫ p : ℝ × ℝ, B.indicator Y₂ ((true, p.1), (true, p.2)) ∂(P₁.prod P₂)) ∧
        (∫ p : ℝ × ℝ, B.indicator Y₂ ((true, p.1), (true, p.2)) ∂(P₁.prod P₂)) ≤ 3 := by
    have hae_nn : ∀ᵐ p : ℝ × ℝ ∂(P₁.prod P₂), 0 ≤ B.indicator Y₂ ((true, p.1), (true, p.2)) := by
      filter_upwards [TauCeti.ae_of_ae_snd
          (TauCeti.Probability.ae_paretoMeasure_mem_Ici (21 / 10) (17 / 10))] with p hp
      rw [Set.indicator_apply]
      split_ifs
      · simp only [Y₂, ↓reduceIte]; linarith
      · exact le_rfl
    have hae_le : ∀ᵐ p : ℝ × ℝ ∂(P₁.prod P₂),
        B.indicator Y₂ ((true, p.1), (true, p.2)) ≤ p.2 - 21 / 10 := by
      filter_upwards [TauCeti.ae_of_ae_snd
          (TauCeti.Probability.ae_paretoMeasure_mem_Ici (21 / 10) (17 / 10))] with p hp
      rw [Set.indicator_apply]
      split_ifs
      · simp only [Y₂, ↓reduceIte, le_rfl]
      · linarith
    have hE2 : (∫ p : ℝ × ℝ, (p.2 - 21 / 10) ∂(P₁.prod P₂)) = 3 := by
      rw [integral_prod _ (hid2.comp_snd P₁)]
      simp only [integral_const, probReal_univ, one_smul]
      have heq : (∫ y, (y - 21 / 10) ∂P₂) = ex3ParetoTailMom (21 / 10) (17 / 10) 0 := by
        have hae0 : ∀ᵐ y ∂P₂, 0 < y - 21 / 10 := by
          have h0 : P₂ {21 / 10} = 0 := paretoMeasure_singleton_zero (21 / 10) (17 / 10) (21 / 10)
          have hne : ∀ᵐ y ∂P₂, y ≠ 21 / 10 := by
            change P₂ {y | ¬ (y ≠ 21 / 10)} = 0; simpa using h0
          filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici (21 / 10) (17 / 10), hne]
            with y hy hyn
          exact sub_pos.mpr (lt_of_le_of_ne hy hyn.symm)
        have hs₂ : MeasurableSet {y : ℝ | 0 < y - 21 / 10} :=
          measurableSet_lt measurable_const (measurable_id.sub_const (21 / 10))
        have hind : (fun y : ℝ ↦ y - 21 / 10) =ᵐ[P₂]
            {y : ℝ | 0 < y - 21 / 10}.indicator (fun y ↦ y - 21 / 10) :=
          hae0.mono fun y hy ↦ by
            dsimp only
            rw [Set.indicator_of_mem (s := {y | 0 < y - 21 / 10}) (mem_ofPred_eq.mpr hy)]
        rw [integral_congr_ae hind, integral_indicator hs₂]
        exact integral_paretoMeasure_tail_moment (by norm_num) (by norm_num) le_rfl
      rw [heq, ex3ParetoTailMom_apply]
      norm_num
    refine ⟨integral_nonneg_of_ae hae_nn, ?_⟩
    calc (∫ p : ℝ × ℝ, B.indicator Y₂ ((true, p.1), (true, p.2)) ∂(P₁.prod P₂))
        ≤ ∫ p : ℝ × ℝ, (p.2 - 21 / 10) ∂(P₁.prod P₂) :=
          integral_mono_ae (hBY2_branch true true) (hid2.comp_snd P₁) hae_le
      _ = 3 := hE2
  rw [he0_rw, he1_rw, hY1_dec, hY2_dec, hY1_ff, hY1_ft, hY1_tf, hY2_ff, hY2_tf, hY2_ft]
  constructor
  · constructor <;> linarith [hY1_tt_bounds.1, hY1_tt_bounds.2]
  · constructor <;> linarith [hY2_tt_bounds.1, hY2_tt_bounds.2]

end ESBounds

/-! ### Continuous Example 3 Theorems (Conflict of Interest & Regime Reversals) -/

section ContinuousTheorems

private lemma ex3_rorac_sandwich_of_lt {ρ : (Ex3Omega → ℝ) → ℝ} {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hfull : eulerAllocation ρ ![u • ex3X1, (1 - u) • ex3X2] 0 +
        eulerAllocation ρ ![u • ex3X1, (1 - u) • ex3X2] 1 =
      ρ (portfolio ![u • ex3X1, (1 - u) • ex3X2]))
    (h0_pos : 0 < eulerAllocation ρ ![u • ex3X1, (1 - u) • ex3X2] 0)
    (h1_pos : 0 < eulerAllocation ρ ![u • ex3X1, (1 - u) • ex3X2] 1)
    (hlt : eulerAllocation ρ ![u • ex3X1, (1 - u) • ex3X2] 0 / u <
      eulerAllocation ρ ![u • ex3X1, (1 - u) • ex3X2] 1 / (1 - u)) :
    let W : Fin 2 → Ex3Omega → ℝ := ![u • ex3X1, (1 - u) • ex3X2]
    allocatedRorac ex3Measure (eulerAllocation ρ) W 1 <
        portfolioRorac ex3Measure ρ (portfolio W) ∧
      portfolioRorac ex3Measure ρ (portfolio W) <
        allocatedRorac ex3Measure (eulerAllocation ρ) W 0 := by
  dsimp only
  set W : Fin 2 → Ex3Omega → ℝ := ![u • ex3X1, (1 - u) • ex3X2]
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hρ_pos : 0 < ρ (portfolio W) := by linarith
  have hcross : eulerAllocation ρ W 0 * (1 - u) < eulerAllocation ρ W 1 * u :=
    (div_lt_div_iff₀ hu0 hu1).mp hlt
  have hlt0 : eulerAllocation ρ W 0 < u * ρ (portfolio W) := by nlinarith
  have hgt1 : (1 - u) * ρ (portfolio W) < eulerAllocation ρ W 1 := by nlinarith
  have hEW0 : (∫ ω, W 0 ω ∂ex3Measure) = u * (1 / 5) := by
    simp only [W, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, integral_const_mul,
      ex3_integral_X1]
  have hEW1 : (∫ ω, W 1 ω ∂ex3Measure) = (1 - u) * (1 / 5) := by
    simp only [W, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul,
      integral_const_mul, ex3_integral_X2]
  have hEW : (∫ ω, portfolio W ω ∂ex3Measure) = 1 / 5 := by
    have hp : portfolio W = fun ω ↦ (u • ex3X1 + (1 - u) • ex3X2) ω := by
      ext ω; simp [W, portfolio_apply, Fin.sum_univ_two]
    rw [hp, ex3_integral_convex_comb]
  simp only [allocatedRorac_apply, portfolioRorac_apply, hEW0, hEW1, hEW]
  constructor
  · rw [div_lt_div_iff₀ h1_pos hρ_pos]; nlinarith
  · rw [div_lt_div_iff₀ hρ_pos h0_pos]; nlinarith

private lemma ex3_rorac_sandwich_of_gt {ρ : (Ex3Omega → ℝ) → ℝ} {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hfull : eulerAllocation ρ ![u • ex3X1, (1 - u) • ex3X2] 0 +
        eulerAllocation ρ ![u • ex3X1, (1 - u) • ex3X2] 1 =
      ρ (portfolio ![u • ex3X1, (1 - u) • ex3X2]))
    (h0_pos : 0 < eulerAllocation ρ ![u • ex3X1, (1 - u) • ex3X2] 0)
    (h1_pos : 0 < eulerAllocation ρ ![u • ex3X1, (1 - u) • ex3X2] 1)
    (hgt : eulerAllocation ρ ![u • ex3X1, (1 - u) • ex3X2] 1 / (1 - u) <
      eulerAllocation ρ ![u • ex3X1, (1 - u) • ex3X2] 0 / u) :
    let W : Fin 2 → Ex3Omega → ℝ := ![u • ex3X1, (1 - u) • ex3X2]
    allocatedRorac ex3Measure (eulerAllocation ρ) W 0 <
        portfolioRorac ex3Measure ρ (portfolio W) ∧
      portfolioRorac ex3Measure ρ (portfolio W) <
        allocatedRorac ex3Measure (eulerAllocation ρ) W 1 := by
  dsimp only
  set W : Fin 2 → Ex3Omega → ℝ := ![u • ex3X1, (1 - u) • ex3X2]
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hρ_pos : 0 < ρ (portfolio W) := by linarith
  have hcross : eulerAllocation ρ W 1 * u < eulerAllocation ρ W 0 * (1 - u) :=
    (div_lt_div_iff₀ hu1 hu0).mp hgt
  have hlt1 : eulerAllocation ρ W 1 < (1 - u) * ρ (portfolio W) := by nlinarith
  have hgt0 : u * ρ (portfolio W) < eulerAllocation ρ W 0 := by nlinarith
  have hEW0 : (∫ ω, W 0 ω ∂ex3Measure) = u * (1 / 5) := by
    simp only [W, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, integral_const_mul,
      ex3_integral_X1]
  have hEW1 : (∫ ω, W 1 ω ∂ex3Measure) = (1 - u) * (1 / 5) := by
    simp only [W, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul,
      integral_const_mul, ex3_integral_X2]
  have hEW : (∫ ω, portfolio W ω ∂ex3Measure) = 1 / 5 := by
    have hp : portfolio W = fun ω ↦ (u • ex3X1 + (1 - u) • ex3X2) ω := by
      ext ω; simp [W, portfolio_apply, Fin.sum_univ_two]
    rw [hp, ex3_integral_convex_comb]
  simp only [allocatedRorac_apply, portfolioRorac_apply, hEW0, hEW1, hEW]
  constructor
  · rw [div_lt_div_iff₀ h0_pos hρ_pos]; nlinarith
  · rw [div_lt_div_iff₀ hρ_pos h1_pos]; nlinarith

/-- Conflict of interest under mixed VaR--ES capital allocation directly on the continuous
Bernoulli--Pareto portfolio `W = ![(1 / 2) • ex3X1, (1 - 1 / 2) • ex3X2]` of Example 3
(`capital-allocation-2024.tex:409–450`, Figure 3) at `α = 99 / 100`: asset 1 has strictly higher
mixed RORAC than both the portfolio and asset 2, yet increasing asset 1's weight (reducing the
lowest-RORAC asset 2) strictly decreases total portfolio VaR RORAC, refuting `IsRoracCompatible`. -/
theorem ex3_conflict_of_interest :
    let W : Fin 2 → Ex3Omega → ℝ := ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2]
    allocatedRorac ex3Measure (mixedVaRESAllocation ex3Measure (99 / 100)) W 1 <
        portfolioRorac ex3Measure (cashFlowVaR ex3Measure (99 / 100)) (portfolio W) ∧
      portfolioRorac ex3Measure (cashFlowVaR ex3Measure (99 / 100)) (portfolio W) <
        allocatedRorac ex3Measure (mixedVaRESAllocation ex3Measure (99 / 100)) W 0 ∧
      ¬ IsRoracCompatible ex3Measure (cashFlowVaR ex3Measure (99 / 100))
        (mixedVaRESAllocation ex3Measure (99 / 100)) W 0 := by
  rcases ex3_u_half_root with ⟨t₀, ht₀_mem, hG₀⟩
  have ht₀ : 0 < t₀ := by linarith [ht₀_mem.1]
  have hu : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hvar_fd := ex3_mixture_var_hasFDerivAt hu ht₀ hG₀
  have hes_fd := ex3_mixture_es_hasFDerivAt hu ht₀ hG₀
  have hes_bnds := ex3_mixture_es_bounds hu ht₀ hG₀
  have htm := ex3_u_half_tailmom_bounds ht₀_mem
  have hes0_pos : 0 < eulerAllocation (cashFlowES ex3Measure (99 / 100))
      ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 0 := by
    have hdiv_pos : 0 < eulerAllocation (cashFlowES ex3Measure (99 / 100))
        ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 0 / (1 / 2) := by
      linarith [hes_bnds.1.1, htm.1]
    linarith
  have hes_order :
      eulerAllocation (cashFlowES ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 0 / (1 / 2) <
        eulerAllocation (cashFlowES ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 1 / (1 - 1 / 2) := by
    linarith [hes_bnds.1.2, hes_bnds.2.1, htm.2]
  have hderiv := ex3_u_half_deriv_bounds ht₀_mem
  have hvar0 := ex3_mixture_var_euler_0 hu ht₀ hG₀
  have hvar1 := ex3_mixture_var_euler_1 hu ht₀ hG₀
  dsimp only at hvar0 hvar1
  have hda_pos : 0 < ex3ConvDeriv (21 / 10) (17 / 10) 12 5
      ((1 - 1 / 2 : ℝ) / t₀) ((1 / 2 : ℝ) / t₀) :=
    ex3ConvDeriv_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (div_pos (by norm_num) ht₀) (div_pos (by norm_num) ht₀)
  have hdb_pos : 0 < ex3ConvDeriv 12 5 (21 / 10) (17 / 10)
      ((1 / 2 : ℝ) / t₀) ((1 - 1 / 2 : ℝ) / t₀) :=
    ex3ConvDeriv_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (div_pos (by norm_num) ht₀) (div_pos (by norm_num) ht₀)
  have hSd_pos : 0 < ex3ConvDeriv (21 / 10) (17 / 10) 12 5
        ((1 - 1 / 2 : ℝ) / t₀) ((1 / 2 : ℝ) / t₀) * (1 / 2 : ℝ) +
      ex3ConvDeriv 12 5 (21 / 10) (17 / 10)
        ((1 / 2 : ℝ) / t₀) ((1 - 1 / 2 : ℝ) / t₀) * (1 - 1 / 2 : ℝ) := by positivity
  have hvar_order :
      eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 1 / (1 - 1 / 2) <
        eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 0 / (1 / 2) := by
    rw [hvar0, hvar1]
    have hnum :
        ex3ConvDeriv 12 5 (21 / 10) (17 / 10) ((1 / 2 : ℝ) / t₀) ((1 - 1 / 2 : ℝ) / t₀) * t₀ <
          ex3ConvDeriv (21 / 10) (17 / 10) 12 5 ((1 - 1 / 2 : ℝ) / t₀) ((1 / 2 : ℝ) / t₀) * t₀ :=
      mul_lt_mul_of_pos_right hderiv.1 ht₀
    linarith [div_lt_div_of_pos_right hnum hSd_pos]
  have hport_eq : portfolio ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] =
      fun ω ↦ ![1 / 2, 1 - 1 / 2] 0 * ex3X1 ω + ![1 / 2, 1 - 1 / 2] 1 * ex3X2 ω := by
    ext ω; simp [portfolio_apply, Fin.sum_univ_two]
  have hvar_pos : 0 < cashFlowVaR ex3Measure (99 / 100)
      (portfolio ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2]) := by
    rw [hport_eq, ex3_mixture_var_eq (by norm_num) (by norm_num) ht₀ hG₀]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [ht₀_mem.1]
  have hIntPort : Integrable (portfolio ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2])
      ex3Measure := by
    rw [hport_eq]
    exact (ex3_integrable_X1.const_mul _).add (ex3_integrable_X2.const_mul _)
  have hes_pos : 0 < cashFlowES ex3Measure (99 / 100)
      (portfolio ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2]) :=
    lt_of_lt_of_le hvar_pos (cashFlowVaR_le_cashFlowES ⟨by norm_num, by norm_num⟩ hIntPort)
  exact mixedVaRES_conflict_of_interest (P := ex3Measure) (α := 99 / 100) (u := 1 / 2)
    ⟨by norm_num, by norm_num⟩ hu ex3_integrable_X1 ex3_integrable_X2
    (ex3_integral_X1.trans ex3_integral_X2.symm) (by rw [ex3_integral_X1]; norm_num)
    hvar_fd.differentiableAt hes_fd.differentiableAt hvar_pos hes_pos hes0_pos hes_order hvar_order

/-- Regime reversal of Value-at-Risk Euler RORAC ordering across `(1 / 5, 1 / 2)` on the
continuous Example 3 portfolio (`capital-allocation-2024.tex:436–443`, Figure 1, crossing near
`u ≈ 0.3`): at `u = 1 / 5` asset 1 has strictly higher VaR RORAC than the portfolio and asset 2,
whereas at `u = 1 / 2` asset 2 has strictly higher VaR RORAC than the portfolio and asset 1. -/
theorem ex3_var_rorac_regime_reversal :
    let ρ := cashFlowVaR ex3Measure (99 / 100)
    let W_lo : Fin 2 → Ex3Omega → ℝ := ![(1 / 5 : ℝ) • ex3X1, (1 - 1 / 5 : ℝ) • ex3X2]
    let W_mid : Fin 2 → Ex3Omega → ℝ := ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2]
    (allocatedRorac ex3Measure (eulerAllocation ρ) W_lo 1 <
        portfolioRorac ex3Measure ρ (portfolio W_lo) ∧
      portfolioRorac ex3Measure ρ (portfolio W_lo) <
        allocatedRorac ex3Measure (eulerAllocation ρ) W_lo 0) ∧
    (allocatedRorac ex3Measure (eulerAllocation ρ) W_mid 0 <
        portfolioRorac ex3Measure ρ (portfolio W_mid) ∧
      portfolioRorac ex3Measure ρ (portfolio W_mid) <
        allocatedRorac ex3Measure (eulerAllocation ρ) W_mid 1) := by
  dsimp only
  have hpos_var : IsPosHomogeneous {Y : Ex3Omega → ℝ | AEMeasurable Y ex3Measure}
      (cashFlowVaR ex3Measure (99 / 100)) :=
    isPosHomogeneous_iff.mpr fun Y hY _ hh ↦ cashFlowVaR_posHom ⟨by norm_num, by norm_num⟩ Y hY hh
  constructor
  · rcases ex3_u_fifth_root with ⟨t₁, ht₁_mem, hG₁⟩
    have ht₁ : 0 < t₁ := by linarith [ht₁_mem.1]
    have hu : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hfd := ex3_mixture_var_hasFDerivAt hu ht₁ hG₁
    have hfull : eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
          ![(1 / 5 : ℝ) • ex3X1, (1 - 1 / 5 : ℝ) • ex3X2] 0 +
        eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
          ![(1 / 5 : ℝ) • ex3X1, (1 - 1 / 5 : ℝ) • ex3X2] 1 =
        cashFlowVaR ex3Measure (99 / 100)
          (portfolio ![(1 / 5 : ℝ) • ex3X1, (1 - 1 / 5 : ℝ) • ex3X2]) := by
      have hm : AEMeasurable (portfolio ![(1 / 5 : ℝ) • ex3X1, (1 - 1 / 5 : ℝ) • ex3X2])
          ex3Measure := by
        have hp : portfolio ![(1 / 5 : ℝ) • ex3X1, (1 - 1 / 5 : ℝ) • ex3X2] =
            fun ω ↦ (1 / 5 : ℝ) * ex3X1 ω + (1 - 1 / 5 : ℝ) * ex3X2 ω := by
          ext ω; simp [portfolio_apply, Fin.sum_univ_two]
        rw [hp]
        exact ((measurable_const.mul measurable_ex3X1).add
          (measurable_const.mul measurable_ex3X2)).aemeasurable
      have h := euler_full_allocation hpos_var hm hfd.differentiableAt
      rwa [Fin.sum_univ_two] at h
    have hderiv := ex3_u_fifth_deriv_bounds ht₁_mem
    have hvar0 := ex3_mixture_var_euler_0 hu ht₁ hG₁
    have hvar1 := ex3_mixture_var_euler_1 hu ht₁ hG₁
    dsimp only at hvar0 hvar1
    have hda_pos : 0 < ex3ConvDeriv (21 / 10) (17 / 10) 12 5
        ((1 - 1 / 5 : ℝ) / t₁) ((1 / 5 : ℝ) / t₁) :=
      ex3ConvDeriv_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (div_pos (by norm_num) ht₁) (div_pos (by norm_num) ht₁)
    have hdb_pos : 0 < ex3ConvDeriv 12 5 (21 / 10) (17 / 10)
        ((1 / 5 : ℝ) / t₁) ((1 - 1 / 5 : ℝ) / t₁) :=
      ex3ConvDeriv_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (div_pos (by norm_num) ht₁) (div_pos (by norm_num) ht₁)
    have hSd_pos : 0 < ex3ConvDeriv (21 / 10) (17 / 10) 12 5
          ((1 - 1 / 5 : ℝ) / t₁) ((1 / 5 : ℝ) / t₁) * (1 / 5 : ℝ) +
        ex3ConvDeriv 12 5 (21 / 10) (17 / 10)
          ((1 / 5 : ℝ) / t₁) ((1 - 1 / 5 : ℝ) / t₁) * (1 - 1 / 5 : ℝ) := by positivity
    have hlt : eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
          ![(1 / 5 : ℝ) • ex3X1, (1 - 1 / 5 : ℝ) • ex3X2] 0 / (1 / 5) <
        eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
          ![(1 / 5 : ℝ) • ex3X1, (1 - 1 / 5 : ℝ) • ex3X2] 1 / (1 - 1 / 5) := by
      rw [hvar0, hvar1]
      linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hderiv.1 ht₁) hSd_pos]
    have h0_pos : 0 < eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
        ![(1 / 5 : ℝ) • ex3X1, (1 - 1 / 5 : ℝ) • ex3X2] 0 := by
      have hdiv_pos : 0 < eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
          ![(1 / 5 : ℝ) • ex3X1, (1 - 1 / 5 : ℝ) • ex3X2] 0 / (1 / 5) := by
        rw [hvar0, sub_pos, lt_div_iff₀ hSd_pos]
        linarith [hderiv.2]
      linarith
    have h1_pos : 0 < eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
        ![(1 / 5 : ℝ) • ex3X1, (1 - 1 / 5 : ℝ) • ex3X2] 1 := by
      have h0_div : 0 < eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
          ![(1 / 5 : ℝ) • ex3X1, (1 - 1 / 5 : ℝ) • ex3X2] 0 / (1 / 5) :=
        div_pos h0_pos (by norm_num)
      have h1_div : 0 < eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
          ![(1 / 5 : ℝ) • ex3X1, (1 - 1 / 5 : ℝ) • ex3X2] 1 / (1 - 1 / 5) := h0_div.trans hlt
      exact (div_pos_iff_of_pos_right (by norm_num)).mp h1_div
    exact ex3_rorac_sandwich_of_lt hu hfull h0_pos h1_pos hlt
  · rcases ex3_u_half_root with ⟨t₂, ht₂_mem, hG₂⟩
    have ht₂ : 0 < t₂ := by linarith [ht₂_mem.1]
    have hu : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hfd := ex3_mixture_var_hasFDerivAt hu ht₂ hG₂
    have hfull : eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 0 +
        eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 1 =
        cashFlowVaR ex3Measure (99 / 100)
          (portfolio ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2]) := by
      have hm : AEMeasurable (portfolio ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2])
          ex3Measure := by
        have hp : portfolio ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] =
            fun ω ↦ (1 / 2 : ℝ) * ex3X1 ω + (1 - 1 / 2 : ℝ) * ex3X2 ω := by
          ext ω; simp [portfolio_apply, Fin.sum_univ_two]
        rw [hp]
        exact ((measurable_const.mul measurable_ex3X1).add
          (measurable_const.mul measurable_ex3X2)).aemeasurable
      have h := euler_full_allocation hpos_var hm hfd.differentiableAt
      rwa [Fin.sum_univ_two] at h
    have hderiv := ex3_u_half_deriv_bounds ht₂_mem
    have hvar0 := ex3_mixture_var_euler_0 hu ht₂ hG₂
    have hvar1 := ex3_mixture_var_euler_1 hu ht₂ hG₂
    dsimp only at hvar0 hvar1
    have hda_pos : 0 < ex3ConvDeriv (21 / 10) (17 / 10) 12 5
        ((1 - 1 / 2 : ℝ) / t₂) ((1 / 2 : ℝ) / t₂) :=
      ex3ConvDeriv_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (div_pos (by norm_num) ht₂) (div_pos (by norm_num) ht₂)
    have hdb_pos : 0 < ex3ConvDeriv 12 5 (21 / 10) (17 / 10)
        ((1 / 2 : ℝ) / t₂) ((1 - 1 / 2 : ℝ) / t₂) :=
      ex3ConvDeriv_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (div_pos (by norm_num) ht₂) (div_pos (by norm_num) ht₂)
    have hSd_pos : 0 < ex3ConvDeriv (21 / 10) (17 / 10) 12 5
          ((1 - 1 / 2 : ℝ) / t₂) ((1 / 2 : ℝ) / t₂) * (1 / 2 : ℝ) +
        ex3ConvDeriv 12 5 (21 / 10) (17 / 10)
          ((1 / 2 : ℝ) / t₂) ((1 - 1 / 2 : ℝ) / t₂) * (1 - 1 / 2 : ℝ) := by positivity
    have hgt : eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 1 / (1 - 1 / 2) <
        eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 0 / (1 / 2) := by
      rw [hvar0, hvar1]
      linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hderiv.1 ht₂) hSd_pos]
    have h1_pos : 0 < eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
        ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 1 := by
      have hdiv_pos : 0 < eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 1 / (1 - 1 / 2) := by
        rw [hvar1, sub_pos, lt_div_iff₀ hSd_pos]
        linarith [hderiv.2]
      exact (div_pos_iff_of_pos_right (by norm_num)).mp hdiv_pos
    have h0_pos : 0 < eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
        ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 0 := by
      have h1_div : 0 < eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 1 / (1 - 1 / 2) :=
        div_pos h1_pos (by norm_num)
      have h0_div : 0 < eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 0 / (1 / 2) := h1_div.trans hgt
      linarith
    exact ex3_rorac_sandwich_of_gt hu hfull h0_pos h1_pos hgt

/-- Regime reversal of Expected Shortfall Euler RORAC ordering across `(1 / 2, 17 / 20)` on the
continuous Example 3 portfolio (`capital-allocation-2024.tex:436–443`, Figure 2, crossing near
`u ≈ 0.7`): at `u = 1 / 2` asset 1 has strictly higher ES RORAC than the portfolio and asset 2,
whereas at `u = 17 / 20` asset 2 has strictly higher ES RORAC than the portfolio and asset 1. -/
theorem ex3_es_rorac_regime_reversal :
    let ρ := cashFlowES ex3Measure (99 / 100)
    let W_mid : Fin 2 → Ex3Omega → ℝ := ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2]
    let W_hi : Fin 2 → Ex3Omega → ℝ := ![(17 / 20 : ℝ) • ex3X1, (1 - 17 / 20 : ℝ) • ex3X2]
    (allocatedRorac ex3Measure (eulerAllocation ρ) W_mid 1 <
        portfolioRorac ex3Measure ρ (portfolio W_mid) ∧
      portfolioRorac ex3Measure ρ (portfolio W_mid) <
        allocatedRorac ex3Measure (eulerAllocation ρ) W_mid 0) ∧
    (allocatedRorac ex3Measure (eulerAllocation ρ) W_hi 0 <
        portfolioRorac ex3Measure ρ (portfolio W_hi) ∧
      portfolioRorac ex3Measure ρ (portfolio W_hi) <
        allocatedRorac ex3Measure (eulerAllocation ρ) W_hi 1) := by
  dsimp only
  have hpos_es : IsPosHomogeneous {Y : Ex3Omega → ℝ | Integrable Y ex3Measure}
      (cashFlowES ex3Measure (99 / 100)) :=
    isPosHomogeneous_iff.mpr fun _ hY _ hh ↦ cashFlowES_posHom ⟨by norm_num, by norm_num⟩ hY hh
  constructor
  · rcases ex3_u_half_root with ⟨t₁, ht₁_mem, hG₁⟩
    have ht₁ : 0 < t₁ := by linarith [ht₁_mem.1]
    have hu : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hfd := ex3_mixture_es_hasFDerivAt hu ht₁ hG₁
    have hes_bnds := ex3_mixture_es_bounds hu ht₁ hG₁
    have htm := ex3_u_half_tailmom_bounds ht₁_mem
    have hfull : eulerAllocation (cashFlowES ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 0 +
        eulerAllocation (cashFlowES ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 1 =
        cashFlowES ex3Measure (99 / 100)
          (portfolio ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2]) := by
      have hp : portfolio ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] =
          fun ω ↦ (1 / 2 : ℝ) * ex3X1 ω + (1 - 1 / 2 : ℝ) * ex3X2 ω := by
        ext ω; simp [portfolio_apply, Fin.sum_univ_two]
      have hInt : Integrable (portfolio ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2])
          ex3Measure := by
        rw [hp]; exact (ex3_integrable_X1.const_mul _).add (ex3_integrable_X2.const_mul _)
      have h := euler_full_allocation hpos_es hInt hfd.differentiableAt
      rwa [Fin.sum_univ_two] at h
    have h0_pos : 0 < eulerAllocation (cashFlowES ex3Measure (99 / 100))
        ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 0 := by
      have hdiv : 0 < eulerAllocation (cashFlowES ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 0 / (1 / 2) := by
        linarith [hes_bnds.1.1, htm.1]
      linarith
    have hlt : eulerAllocation (cashFlowES ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 0 / (1 / 2) <
        eulerAllocation (cashFlowES ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 1 / (1 - 1 / 2) := by
      linarith [hes_bnds.1.2, hes_bnds.2.1, htm.2]
    have h1_pos : 0 < eulerAllocation (cashFlowES ex3Measure (99 / 100))
        ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 1 := by
      have h0_div : 0 < eulerAllocation (cashFlowES ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 0 / (1 / 2) := by linarith
      have h1_div : 0 < eulerAllocation (cashFlowES ex3Measure (99 / 100))
          ![(1 / 2 : ℝ) • ex3X1, (1 - 1 / 2 : ℝ) • ex3X2] 1 / (1 - 1 / 2) := h0_div.trans hlt
      exact (div_pos_iff_of_pos_right (by norm_num)).mp h1_div
    exact ex3_rorac_sandwich_of_lt hu hfull h0_pos h1_pos hlt
  · rcases ex3_u_85_root with ⟨t₂, ht₂_mem, hG₂⟩
    have ht₂ : 0 < t₂ := by linarith [ht₂_mem.1]
    have hu : (17 / 20 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hfd := ex3_mixture_es_hasFDerivAt hu ht₂ hG₂
    have hes_bnds := ex3_mixture_es_bounds hu ht₂ hG₂
    have htm := ex3_u_85_tailmom_bounds ht₂_mem
    have hfull : eulerAllocation (cashFlowES ex3Measure (99 / 100))
          ![(17 / 20 : ℝ) • ex3X1, (1 - 17 / 20 : ℝ) • ex3X2] 0 +
        eulerAllocation (cashFlowES ex3Measure (99 / 100))
          ![(17 / 20 : ℝ) • ex3X1, (1 - 17 / 20 : ℝ) • ex3X2] 1 =
        cashFlowES ex3Measure (99 / 100)
          (portfolio ![(17 / 20 : ℝ) • ex3X1, (1 - 17 / 20 : ℝ) • ex3X2]) := by
      have hp : portfolio ![(17 / 20 : ℝ) • ex3X1, (1 - 17 / 20 : ℝ) • ex3X2] =
          fun ω ↦ (17 / 20 : ℝ) * ex3X1 ω + (1 - 17 / 20 : ℝ) * ex3X2 ω := by
        ext ω; simp [portfolio_apply, Fin.sum_univ_two]
      have hInt : Integrable (portfolio ![(17 / 20 : ℝ) • ex3X1, (1 - 17 / 20 : ℝ) • ex3X2])
          ex3Measure := by
        rw [hp]; exact (ex3_integrable_X1.const_mul _).add (ex3_integrable_X2.const_mul _)
      have h := euler_full_allocation hpos_es hInt hfd.differentiableAt
      rwa [Fin.sum_univ_two] at h
    have h1_pos : 0 < eulerAllocation (cashFlowES ex3Measure (99 / 100))
        ![(17 / 20 : ℝ) • ex3X1, (1 - 17 / 20 : ℝ) • ex3X2] 1 := by
      have hdiv : 0 < eulerAllocation (cashFlowES ex3Measure (99 / 100))
          ![(17 / 20 : ℝ) • ex3X1, (1 - 17 / 20 : ℝ) • ex3X2] 1 / (1 - 17 / 20) := by
        linarith [hes_bnds.2.1, htm.1]
      exact (div_pos_iff_of_pos_right (by norm_num)).mp hdiv
    have hgt : eulerAllocation (cashFlowES ex3Measure (99 / 100))
          ![(17 / 20 : ℝ) • ex3X1, (1 - 17 / 20 : ℝ) • ex3X2] 1 / (1 - 17 / 20) <
        eulerAllocation (cashFlowES ex3Measure (99 / 100))
          ![(17 / 20 : ℝ) • ex3X1, (1 - 17 / 20 : ℝ) • ex3X2] 0 / (17 / 20) := by
      linarith [hes_bnds.2.2, hes_bnds.1.1, htm.2]
    have h0_pos : 0 < eulerAllocation (cashFlowES ex3Measure (99 / 100))
        ![(17 / 20 : ℝ) • ex3X1, (1 - 17 / 20 : ℝ) • ex3X2] 0 := by
      have h1_div : 0 < eulerAllocation (cashFlowES ex3Measure (99 / 100))
          ![(17 / 20 : ℝ) • ex3X1, (1 - 17 / 20 : ℝ) • ex3X2] 1 / (1 - 17 / 20) :=
        div_pos h1_pos (by norm_num)
      have h0_div : 0 < eulerAllocation (cashFlowES ex3Measure (99 / 100))
          ![(17 / 20 : ℝ) • ex3X1, (1 - 17 / 20 : ℝ) • ex3X2] 0 / (17 / 20) := h1_div.trans hgt
      linarith
    exact ex3_rorac_sandwich_of_gt hu hfull h0_pos h1_pos hgt

end ContinuousTheorems

end Papers.arxiv_2405_00606
