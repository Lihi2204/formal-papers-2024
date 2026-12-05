module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał Barski, Rafał Łochowski, "On the reducibility of affine models with dependent Lévy
factors", arXiv:2407.21425 (v1), https://arxiv.org/abs/2407.21425. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2407_21425.Reducibility
public import Papers.arxiv_2407_21425.SphericalDisintegration

/-!
# Radial Measure Bounds and Jump-Density Reducibility Criteria

Formalization of Proposition 3.5 (`\label{prop o ograniczeniu miar promieniowych}`), the
spherically balanced example (Example 3.6), and Theorem 3.7 (`\label{th reducibility density}`)
with its `d = 2` simplification (Remark 3.8, `\label{sup inf definitions}`) from Section 3.1 of
`arXiv:2407.21425v1`.

## Main declarations

* `Papers.«arxiv-2407.21425».radialLaplace_comparability_of_envelope_measures`
* `Papers.«arxiv-2407.21425».radialLaplace_comparability_of_balanced`
* `Papers.«arxiv-2407.21425».radialWeightedDensity`
* `Papers.«arxiv-2407.21425».lowerRadialEnvelope`
* `Papers.«arxiv-2407.21425».upperRadialEnvelope`
* `Papers.«arxiv-2407.21425».densityDirectionSet`
* `Papers.«arxiv-2407.21425».lowerRadialEnvelope_two_eq`
* `Papers.«arxiv-2407.21425».upperRadialEnvelope_two_eq`
* `Papers.«arxiv-2407.21425».erratum_lowerRadialEnvelope_eq_zero_of_three_le`
* `Papers.«arxiv-2407.21425».erratum_lowerRadialEnvelope_integral_eq_zero_of_affineGenerating`
* `Papers.«arxiv-2407.21425».surfaceDirectionSet`
* `Papers.«arxiv-2407.21425».lowerDirectionalEnvelope`
* `Papers.«arxiv-2407.21425».upperDirectionalEnvelope`
* `Papers.«arxiv-2407.21425».reducibility_of_jump_density`

## Source correspondence

* `arXiv:2407.21425v1`, Section 3.1 (`\label{prop o ograniczeniu miar promieniowych}`,
  `\label{sec o Laplacach dla gestosci wiki}`, `\label{th reducibility density}`,
  `\label{sup inf definitions d>2 1}`, `\label{sup inf definitions d>2 2}`,
  `\label{sup inf definitions}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2407_21425

/-! ### Proposition 3.5: Uniform Radial Laplace Comparability via Envelope Measures -/

private lemma sigmaFinite_restrict_Ioi_of_integrableOn {ρ : Measure ℝ}
    (hρ : IntegrableOn (fun r : ℝ ↦ min (r ^ 2) r) (Set.Ioi 0) ρ) :
    SigmaFinite (ρ.restrict (Set.Ioi 0)) := by
  let S : ℕ → Set ℝ := fun n ↦
    match n with
    | 0 => Set.Iic 0
    | k + 1 => Set.Ioc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1)
  refine ⟨⟨{
    set := S
    set_mem := fun _ ↦ Set.mem_univ _
    finite := fun n ↦ by
      cases n with
      | zero =>
        dsimp [S]
        rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi]
        simp
      | succ k =>
        dsimp [S]
        have ha : 0 < 1 / ((k : ℝ) + 1) := by positivity
        have hc : 0 < min ((1 / ((k : ℝ) + 1)) ^ 2) (1 / ((k : ℝ) + 1)) :=
          lt_min (sq_pos_of_pos ha) ha
        have hsub : Set.Ioc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1) ⊆ Set.Ioi 0 :=
          fun _ hx ↦ lt_trans ha hx.1
        have hle : ENNReal.ofReal (min ((1 / ((k : ℝ) + 1)) ^ 2) (1 / ((k : ℝ) + 1))) *
            (ρ.restrict (Set.Ioi 0)) (Set.Ioc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1)) ≤
            ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (min (r ^ 2) r) ∂ρ := by
          rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
            ← setLIntegral_const]
          refine (setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_).trans
            (lintegral_mono_set hsub)
          refine ENNReal.ofReal_le_ofReal (le_min ?_ ?_)
          · exact (min_le_left _ _).trans (sq_le_sq.mpr (by
              rw [abs_of_pos ha, abs_of_pos (lt_trans ha hr.1)]; exact hr.1.le))
          · exact (min_le_right _ _).trans hr.1.le
        have hfin : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (min (r ^ 2) r) ∂ρ < ⊤ := by
          refine lt_of_le_of_lt ?_ hρ.hasFiniteIntegral
          refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_min (sq_nonneg r) hr.le)]
        have hlt_top : ENNReal.ofReal (min ((1 / ((k : ℝ) + 1)) ^ 2) (1 / ((k : ℝ) + 1))) *
            (ρ.restrict (Set.Ioi 0)) (Set.Ioc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1)) < ⊤ :=
          lt_of_le_of_lt hle hfin
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hlt_top
        exact lt_irrefl _ hlt_top
    spanning := by
      ext r
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases le_or_gt r 0 with hr_le | hr_pos
      · exact ⟨0, Set.mem_Iic.mpr hr_le⟩
      · obtain ⟨k, hk⟩ := exists_nat_gt (max r r⁻¹)
        refine ⟨k + 1, ?_, ?_⟩
        · have hk1 : (k : ℝ) + 1 > 0 := by positivity
          rw [div_lt_iff₀ hk1]
          have hr_inv : r⁻¹ < (k : ℝ) + 1 :=
            lt_of_le_of_lt (le_max_right _ _) (hk.trans (by linarith))
          calc (1 : ℝ) = r * r⁻¹ := (mul_inv_cancel₀ hr_pos.ne').symm
            _ < r * ((k : ℝ) + 1) := mul_lt_mul_of_pos_left hr_inv hr_pos
        · exact (le_max_left _ _).trans (hk.le.trans (by linarith))
  }⟩⟩

private lemma lintegral_min_mul_Ioi_eq_lintegral_tail {ρ : Measure ℝ}
    [SigmaFinite (ρ.restrict (Set.Ioi 0))] (y : ℝ) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * min y r) ∂ρ =
      ∫⁻ u in Set.Ioo (0 : ℝ) y, ∫⁻ r in Set.Ioi u, ENNReal.ofReal r ∂ρ := by
  let S : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  let F : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p ↦ ENNReal.ofReal p.2
  have hF : Measurable F := (measurable_snd.ennreal_ofReal).indicator hS
  have hton : (∫⁻ u in Set.Ioo (0 : ℝ) y, ∫⁻ r in Set.Ioi (0 : ℝ), F (u, r) ∂ρ) =
      ∫⁻ r in Set.Ioi (0 : ℝ), (∫⁻ u in Set.Ioo (0 : ℝ) y, F (u, r) ∂volume) ∂ρ := by
    rw [← lintegral_prod F hF.aemeasurable, lintegral_prod_symm F hF.aemeasurable]
  have hlhs : ∫⁻ u in Set.Ioo (0 : ℝ) y, ∫⁻ r in Set.Ioi (0 : ℝ), F (u, r) ∂ρ =
      ∫⁻ u in Set.Ioo (0 : ℝ) y, ∫⁻ r in Set.Ioi u, ENNReal.ofReal r ∂ρ := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hind : (fun r : ℝ ↦ F (u, r)) = (Set.Ioi u).indicator (fun r ↦ ENNReal.ofReal r) := by
      ext r; by_cases hr : u < r <;> simp [F, S, hr]
    rw [hind, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict_of_subset (Set.Ioi_subset_Ioi hu.1.le)]
  have hrhs : ∫⁻ r in Set.Ioi (0 : ℝ), (∫⁻ u in Set.Ioo (0 : ℝ) y, F (u, r) ∂volume) ∂ρ =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * min y r) ∂ρ := by
    refine setLIntegral_congr_fun (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hind : (fun u : ℝ ↦ F (u, r)) = (Set.Iio r).indicator (fun _ ↦ ENNReal.ofReal r) := by
      ext u; by_cases hu : u < r <;> simp [F, S, hu]
    rw [hind, lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioo,
      setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_mul hr.le]
    congr 1; simp [min_comm]
  rw [← hlhs, ← hrhs, hton]

private lemma lintegral_div_max_Ioi_eq_lintegral_trunc {ρ : Measure ℝ}
    [SigmaFinite (ρ.restrict (Set.Ioi 0))] {y : ℝ} (hy : 0 < y) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 / max y r) ∂ρ =
      ∫⁻ u in Set.Ioi y, ENNReal.ofReal (u ^ 2)⁻¹ *
        ∫⁻ r in Set.Ioc (0 : ℝ) u, ENNReal.ofReal (r ^ 2) ∂ρ := by
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  let F : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p ↦ ENNReal.ofReal (p.2 ^ 2 / p.1 ^ 2)
  have hF : Measurable F :=
    (((measurable_snd.pow_const 2).div (measurable_fst.pow_const 2)).ennreal_ofReal).indicator hS
  have hton : (∫⁻ u in Set.Ioi y, ∫⁻ r in Set.Ioi (0 : ℝ), F (u, r) ∂ρ) =
      ∫⁻ r in Set.Ioi (0 : ℝ), (∫⁻ u in Set.Ioi y, F (u, r) ∂volume) ∂ρ := by
    rw [← lintegral_prod F hF.aemeasurable, lintegral_prod_symm F hF.aemeasurable]
  have hlhs : ∫⁻ u in Set.Ioi y, ∫⁻ r in Set.Ioi (0 : ℝ), F (u, r) ∂ρ =
      ∫⁻ u in Set.Ioi y, ENNReal.ofReal (u ^ 2)⁻¹ *
        ∫⁻ r in Set.Ioc (0 : ℝ) u, ENNReal.ofReal (r ^ 2) ∂ρ := by
    refine setLIntegral_congr_fun (s := Set.Ioi y) measurableSet_Ioi fun u (hu : y < u) ↦ ?_
    have hind : (fun r : ℝ ↦ F (u, r)) =
        (Set.Iic u).indicator (fun r ↦ ENNReal.ofReal (u ^ 2)⁻¹ * ENNReal.ofReal (r ^ 2)) := by
      ext r
      by_cases hr : r ≤ u
      · simp only [F, S, Set.mem_ofPred_eq, hr, Set.indicator_of_mem, Set.mem_Iic]
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg u)), div_eq_inv_mul]
      · simp [F, S, hr]
    rw [hind, lintegral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi,
      lintegral_const_mul _ (by fun_prop)]
  have hrhs : ∫⁻ r in Set.Ioi (0 : ℝ), (∫⁻ u in Set.Ioi y, F (u, r) ∂volume) ∂ρ =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 / max y r) ∂ρ := by
    refine setLIntegral_congr_fun (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    let a := max y r
    have ha : 0 < a := lt_of_lt_of_le hy (le_max_left _ _)
    have hind : (fun u : ℝ ↦ F (u, r)) =
        (Set.Ici r).indicator (fun u ↦ ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (u ^ (-2 : ℝ))) := by
      ext u
      by_cases hu : r ≤ u
      · simp only [F, S, Set.mem_ofPred_eq, hu, Set.indicator_of_mem, Set.mem_Ici]
        rw [← ENNReal.ofReal_mul (sq_nonneg r), div_eq_mul_inv, Real.rpow_neg (le_trans hr.le hu),
          Real.rpow_two]
      · simp [F, S, hu]
    have hae_set : (Set.Ici r ∩ Set.Ioi y : Set ℝ) =ᵐ[volume] Set.Ioi a := by
      refine ae_eq_set.mpr ⟨measure_mono_null (fun u hu ↦ ?_) (measure_singleton r),
        measure_mono_null (fun u hu ↦ ?_) measure_empty⟩
      · simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi,
          Set.mem_singleton_iff, a, max_lt_iff] at hu ⊢
        by_contra hne; exact hu.2 ⟨hu.1.2, lt_of_le_of_ne hu.1.1 (Ne.symm hne)⟩
      · simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi,
          a, max_lt_iff] at hu
        exact absurd ⟨hu.1.2.le, hu.1.1⟩ hu.2
    have hint_rpow : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Set.Ioi a) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) ha
    have hint_val : ∫ u in Set.Ioi a, u ^ (-2 : ℝ) = a⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) ha]
      have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
      rw [h1, Real.rpow_neg_one]; ring
    rw [hind, lintegral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, setLIntegral_congr hae_set,
      lintegral_const_mul _ (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal hint_rpow
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            exact Real.rpow_nonneg (ha.le.trans hu.le) _),
      hint_val, ← ENNReal.ofReal_mul (sq_nonneg r), div_eq_mul_inv]
  rw [← hlhs, ← hrhs, hton]

/-- **Proposition 3.5 (`\label{prop o ograniczeniu miar promieniowych}`)**: if every radial
component `γ_ξ` (`ξ ∈ supp(λ)`) is sandwiched on `(0, ∞)` between two measures `γ ≤ γ_ξ ≤ Γ`
satisfying `0 < ∫_{(0, ∞)} (r^2 ∧ r) γ(dr) ≤ ∫_{(0, ∞)} (r^2 ∧ r) Γ(dr) < ∞` and finite
short-range and long-range ratio `limsup`s `q_0, q_∞ < ∞`, then `{γ_ξ}` satisfies uniform radial
Laplace comparability (`HasUniformRadialLaplaceComparability`). -/
theorem radialLaplace_comparability_of_envelope_measures {d : ℕ}
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ_dir : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    {γ Γ : Measure ℝ}
    (hγ_zero : γ (Set.Iic 0) = 0)
    (hΓ_zero : Γ (Set.Iic 0) = 0)
    (hdom : ∀ ξ ∈ lam.support, ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ioi 0 →
      γ A ≤ γ_dir ξ A ∧ γ_dir ξ A ≤ Γ A)
    (hγ_pos : 0 < ∫ r in Set.Ioi (0 : ℝ), min (r ^ 2) r ∂γ)
    (hΓ_int : IntegrableOn (fun r : ℝ ↦ min (r ^ 2) r) (Set.Ioi 0) Γ)
    (hsmall_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ∫ r in Set.Ioc ε 1, r ∂γ ∧ 0 < ∫ r in Set.Ioc 1 ε⁻¹, r ^ 2 ∂γ)
    (hq0_top : Filter.limsup
      (fun ε : ℝ ↦ ENNReal.ofReal ((∫ r in Set.Ioc ε 1, r ∂Γ) / (∫ r in Set.Ioc ε 1, r ∂γ)))
      (𝓝[>] 0) < ⊤)
    (hqinf_top : Filter.limsup
      (fun ε : ℝ ↦
        ENNReal.ofReal ((∫ r in Set.Ioc 1 ε⁻¹, r ^ 2 ∂Γ) / (∫ r in Set.Ioc 1 ε⁻¹, r ^ 2 ∂γ)))
      (𝓝[>] 0) < ⊤) :
    ∃ K : ℝ, HasUniformRadialLaplaceComparability lam γ_dir K := by
  by_cases hlam : lam.support.Nonempty
  · obtain ⟨ξ₀, hξ₀⟩ := hlam
    have hγΓ_le : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ioi 0 → γ A ≤ Γ A := fun A hA hsub ↦
      ((hdom ξ₀ hξ₀ A hA hsub).1).trans (hdom ξ₀ hξ₀ A hA hsub).2
    have hγ_rad : IsRadialLevyMeasure γ := by
      refine ⟨hγ_zero, hΓ_int.mono_measure (Measure.le_iff.mpr fun A hA ↦ ?_)⟩
      have hdisj : Disjoint (A ∩ Set.Ioi 0) (A ∩ Set.Iic 0) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.2 h1.2
      rw [← Set.inter_union_compl A (Set.Ioi 0), Set.compl_Ioi,
        measure_union hdisj (hA.inter measurableSet_Iic),
        measure_union hdisj (hA.inter measurableSet_Iic),
        measure_mono_null Set.inter_subset_right hγ_zero,
        measure_mono_null Set.inter_subset_right hΓ_zero, add_zero, add_zero]
      exact hγΓ_le _ (hA.inter measurableSet_Ioi) Set.inter_subset_right
    have hΓ_rad : IsRadialLevyMeasure Γ := ⟨hΓ_zero, hΓ_int⟩
    have hγ_sf : SigmaFinite (γ.restrict (Set.Ioi 0)) :=
      sigmaFinite_restrict_Ioi_of_integrableOn hγ_rad.2
    have hΓ_sf : SigmaFinite (Γ.restrict (Set.Ioi 0)) :=
      sigmaFinite_restrict_Ioi_of_integrableOn hΓ_rad.2
    let I_ρ (ρ : Measure ℝ) (b : ℝ) : ℝ≥0∞ :=
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (min ((b * r) ^ 2) (b * r)) ∂ρ
    -- Extract finite short-range and long-range ratio thresholds from `hq0_top` and `hqinf_top`
    obtain ⟨M₀, hM₀_lt, hM₀_top⟩ := exists_between hq0_top
    obtain ⟨M_inf, hMinf_lt, hMinf_top⟩ := exists_between hqinf_top
    have hev_q0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal ((∫ r in Set.Ioc ε 1, r ∂Γ) / (∫ r in Set.Ioc ε 1, r ∂γ)) < M₀ :=
      eventually_lt_of_limsup_lt hM₀_lt
    have hev_qinf : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal ((∫ r in Set.Ioc 1 ε⁻¹, r ^ 2 ∂Γ) / (∫ r in Set.Ioc 1 ε⁻¹, r ^ 2 ∂γ)) <
          M_inf :=
      eventually_lt_of_limsup_lt hMinf_lt
    have hev_all : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (0 < ∫ r in Set.Ioc ε 1, r ∂γ ∧ 0 < ∫ r in Set.Ioc 1 ε⁻¹, r ^ 2 ∂γ) ∧
        ENNReal.ofReal ((∫ r in Set.Ioc ε 1, r ∂Γ) / (∫ r in Set.Ioc ε 1, r ∂γ)) < M₀ ∧
        ENNReal.ofReal ((∫ r in Set.Ioc 1 ε⁻¹, r ^ 2 ∂Γ) / (∫ r in Set.Ioc 1 ε⁻¹, r ^ 2 ∂γ)) <
          M_inf :=
      hsmall_pos.and (hev_q0.and hev_qinf)
    obtain ⟨r_b, hr_b_pos, hr_b_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev_all
    have hr_b : ∀ {ε : ℝ}, 0 < ε → dist ε 0 < r_b →
        (0 < ∫ r in Set.Ioc ε 1, r ∂γ ∧ 0 < ∫ r in Set.Ioc 1 ε⁻¹, r ^ 2 ∂γ) ∧
        ENNReal.ofReal ((∫ r in Set.Ioc ε 1, r ∂Γ) / (∫ r in Set.Ioc ε 1, r ∂γ)) < M₀ ∧
        ENNReal.ofReal ((∫ r in Set.Ioc 1 ε⁻¹, r ^ 2 ∂Γ) / (∫ r in Set.Ioc 1 ε⁻¹, r ^ 2 ∂γ)) <
          M_inf :=
      fun hε_pos hε_dist ↦ hr_b_sub ⟨Metric.mem_ball.mpr hε_dist, hε_pos⟩
    let δ₀ : ℝ := min (r_b / 2) (1 / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr_b_pos) (by norm_num)
    have hδ₀_lt1 : δ₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hδ₀_dist : dist δ₀ 0 < r_b := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_b_pos)
    have hδ₀_prop := hr_b hδ₀_pos hδ₀_dist
    let C_Γ1 : ℝ := ∫ r in Set.Ioi (0 : ℝ), min (r ^ 2) r ∂Γ
    let C_γ1 : ℝ := ∫ r in Set.Ioi (0 : ℝ), min (r ^ 2) r ∂γ
    have hC_Γ1_nn : 0 ≤ C_Γ1 :=
      setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) ↦
        le_min (sq_nonneg r) hr.le
    let c₀ : ℝ := ∫ r in Set.Ioc δ₀ 1, r ∂γ
    have hc₀_pos : 0 < c₀ := hδ₀_prop.1.1
    let c_inf : ℝ := ∫ r in Set.Ioc 1 δ₀⁻¹, r ^ 2 ∂γ
    have hc_inf_pos : 0 < c_inf := hδ₀_prop.1.2
    let K₀ : ℝ := M₀.toReal + C_Γ1 / c₀
    let K_inf : ℝ := M_inf.toReal + C_Γ1 / c_inf
    have hK₀_nn : 0 ≤ K₀ := by positivity
    have hK_inf_nn : 0 ≤ K_inf := by positivity
    -- Helper: integrability of `r` on `(u, ∞)` and `r^2` on `(0, u]` for radial Lévy measures
    have hint_tail (ρ : Measure ℝ) (hρ : IsRadialLevyMeasure ρ) {u : ℝ} (hu : 0 < u) :
        IntegrableOn (fun r : ℝ ↦ r) (Set.Ioi u) ρ := by
      refine ((hρ.2.mono_set (Set.Ioi_subset_Ioi hu.le)).const_mul (max 1 u⁻¹)).mono'
        (measurable_id.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : u < r)
      rw [Real.norm_of_nonneg (hu.trans hr).le]
      rcases le_total r 1 with hr1 | hr1
      · have hmin : min (r ^ 2) r = r ^ 2 := min_eq_left (by nlinarith)
        rw [hmin]
        calc r = u⁻¹ * (u * r) := by field_simp [hu.ne']
          _ ≤ u⁻¹ * r ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hu.le)
          _ ≤ max 1 u⁻¹ * r ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg r)
      · have hmin : min (r ^ 2) r = r := min_eq_right (by nlinarith)
        rw [hmin]
        exact le_mul_of_one_le_left (hu.trans hr).le (le_max_left _ _)
    have hint_trunc (ρ : Measure ℝ) (hρ : IsRadialLevyMeasure ρ) {u : ℝ} (hu : 0 < u) :
        IntegrableOn (fun r : ℝ ↦ r ^ 2) (Set.Ioc 0 u) ρ := by
      refine ((hρ.2.mono_set Set.Ioc_subset_Ioi_self).const_mul (max 1 u)).mono'
        ((measurable_id.pow_const 2).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (sq_nonneg r)]
      rcases le_total r 1 with hr1 | hr1
      · have hmin : min (r ^ 2) r = r ^ 2 := min_eq_left (by nlinarith [hr.1])
        rw [hmin]
        exact le_mul_of_one_le_left (sq_nonneg r) (le_max_left _ _)
      · have hmin : min (r ^ 2) r = r := min_eq_right (by nlinarith [hr.1])
        rw [hmin]
        calc r ^ 2 = r * r := sq r
          _ ≤ u * r := mul_le_mul_of_nonneg_right hr.2 hr.1.le
          _ ≤ max 1 u * r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr.1.le
    -- Large-`b` bound (`b ≥ δ₀⁻¹`)
    have hI_large : ∀ {b : ℝ}, δ₀⁻¹ ≤ b → I_ρ Γ b ≤ ENNReal.ofReal K₀ * I_ρ γ b := by
      intro b hb
      have hb_pos : 0 < b := lt_of_lt_of_le (inv_pos.mpr hδ₀_pos) hb
      have hbinv_pos : 0 < b⁻¹ := inv_pos.mpr hb_pos
      have hbinv_le : b⁻¹ ≤ δ₀ := (inv_le_comm₀ hb_pos hδ₀_pos).mpr hb
      have hrewrite (ρ : Measure ℝ) [SigmaFinite (ρ.restrict (Set.Ioi 0))] :
          I_ρ ρ b = ENNReal.ofReal (b ^ 2) *
            ∫⁻ u in Set.Ioo (0 : ℝ) b⁻¹, ∫⁻ r in Set.Ioi u, ENNReal.ofReal r ∂ρ := by
        dsimp [I_ρ]
        rw [← lintegral_min_mul_Ioi_eq_lintegral_tail b⁻¹,
          ← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg b)]
        congr 1
        rcases le_total r b⁻¹ with hr_le | hr_gt
        · have hbr : b * r ≤ 1 := (le_inv_mul_iff₀ hb_pos).mp (hr_le.trans_eq (mul_one _).symm)
          have hsq : (b * r) ^ 2 ≤ b * r := by
            rw [sq]; exact mul_le_of_le_one_left (mul_nonneg hb_pos.le hr.le) hbr
          rw [min_eq_left hsq, min_eq_right hr_le]; ring
        · have hbr : 1 ≤ b * r := (inv_mul_le_iff₀ hb_pos).mp ((mul_one _).trans_le hr_gt)
          have hsq : b * r ≤ (b * r) ^ 2 := by
            rw [sq]; exact le_mul_of_one_le_left (mul_nonneg hb_pos.le hr.le) hbr
          rw [min_eq_right hsq, min_eq_left hr_gt]
          field_simp [hb_pos.ne']
      have hanti_meas : Measurable fun u : ℝ ↦ ∫⁻ r in Set.Ioi u, ENNReal.ofReal r ∂γ :=
        Antitone.measurable fun _ _ huv ↦ lintegral_mono_set (Set.Ioi_subset_Ioi huv)
      rw [hrewrite Γ, hrewrite γ, mul_left_comm]
      refine mul_le_mul_of_nonneg_left
        ((setLIntegral_mono' (f := fun u ↦ ∫⁻ r in Set.Ioi u, ENNReal.ofReal r ∂Γ)
          (g := fun u ↦ ENNReal.ofReal K₀ * ∫⁻ r in Set.Ioi u, ENNReal.ofReal r ∂γ)
          measurableSet_Ioo fun u hu ↦ ?_).trans_eq (lintegral_const_mul _ hanti_meas))
        (by positivity)
      have hu_pos : 0 < u := hu.1
      have hu_lt_δ₀ : u < δ₀ := lt_of_lt_of_le hu.2 hbinv_le
      have hu_lt1 : u < 1 := lt_trans hu_lt_δ₀ hδ₀_lt1
      have hu_dist : dist u 0 < r_b := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
        exact lt_trans hu_lt_δ₀ (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_b_pos))
      have hu_prop := hr_b hu_pos hu_dist
      have hsplit (ρ : Measure ℝ) :
          ∫⁻ r in Set.Ioi u, ENNReal.ofReal r ∂ρ =
            (∫⁻ r in Set.Ioc u 1, ENNReal.ofReal r ∂ρ) +
            (∫⁻ r in Set.Ioi 1, ENNReal.ofReal r ∂ρ) := by
        rw [← lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same,
          Set.Ioc_union_Ioi_eq_Ioi hu_lt1.le]
      have hK₀_split : ENNReal.ofReal K₀ =
          ENNReal.ofReal M₀.toReal + ENNReal.ofReal (C_Γ1 / c₀) := by
        dsimp [K₀]
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (div_nonneg hC_Γ1_nn hc₀_pos.le)]
      rw [hsplit Γ, hK₀_split, add_mul]
      refine add_le_add ?_ ?_
      · have hpos_u : 0 < ∫ r in Set.Ioc u 1, r ∂γ := hu_prop.1.1
        have hratio : (∫ r in Set.Ioc u 1, r ∂Γ) / (∫ r in Set.Ioc u 1, r ∂γ) ≤ M₀.toReal :=
          (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
            (hu_prop.2.1.le.trans_eq (ENNReal.ofReal_toReal hM₀_top.ne).symm)
        have hle_real : ∫ r in Set.Ioc u 1, r ∂Γ ≤ M₀.toReal * ∫ r in Set.Ioc u 1, r ∂γ :=
          (div_le_iff₀ hpos_u).mp hratio
        have h1 : ∫⁻ r in Set.Ioc u 1, ENNReal.ofReal r ∂Γ ≤
            ENNReal.ofReal M₀.toReal * ∫⁻ r in Set.Ioc u 1, ENNReal.ofReal r ∂γ := by
          rw [← ofReal_integral_eq_lintegral_ofReal
                ((hint_tail Γ hΓ_rad hu_pos).mono_set Set.Ioc_subset_Ioi_self)
                (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
                    exact (hu_pos.trans hr.1).le),
              ← ofReal_integral_eq_lintegral_ofReal
                ((hint_tail γ hγ_rad hu_pos).mono_set Set.Ioc_subset_Ioi_self)
                (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
                    exact (hu_pos.trans hr.1).le),
              ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_le_ofReal hle_real
        rw [hsplit γ]
        exact h1.trans (mul_le_mul_of_nonneg_left le_self_add (by positivity))
      · have hΓ_tail1 : ∫⁻ r in Set.Ioi 1, ENNReal.ofReal r ∂Γ ≤ ENNReal.ofReal C_Γ1 := by
          rw [ofReal_integral_eq_lintegral_ofReal hΓ_rad.2
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
                exact le_min (sq_nonneg r) hr.le)]
          refine (setLIntegral_mono' measurableSet_Ioi fun r (hr : 1 < r) ↦ ?_).trans
            (lintegral_mono_set (Set.Ioi_subset_Ioi zero_le_one))
          exact ENNReal.ofReal_le_ofReal (le_min (by nlinarith) le_rfl)
        have hc₀_le : ENNReal.ofReal c₀ ≤ ∫⁻ r in Set.Ioc u 1, ENNReal.ofReal r ∂γ := by
          rw [ofReal_integral_eq_lintegral_ofReal
            ((hint_tail γ hγ_rad hδ₀_pos).mono_set Set.Ioc_subset_Ioi_self)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
                exact (hδ₀_pos.trans hr.1).le)]
          exact lintegral_mono_set (Set.Ioc_subset_Ioc_left hu_lt_δ₀.le)
        calc ∫⁻ r in Set.Ioi 1, ENNReal.ofReal r ∂Γ
            ≤ ENNReal.ofReal C_Γ1 := hΓ_tail1
          _ = ENNReal.ofReal (C_Γ1 / c₀) * ENNReal.ofReal c₀ := by
              rw [← ENNReal.ofReal_mul (div_nonneg hC_Γ1_nn hc₀_pos.le),
                div_mul_cancel₀ _ hc₀_pos.ne']
          _ ≤ ENNReal.ofReal (C_Γ1 / c₀) * ∫⁻ r in Set.Ioc u 1, ENNReal.ofReal r ∂γ :=
              mul_le_mul_of_nonneg_left hc₀_le (by positivity)
          _ ≤ ENNReal.ofReal (C_Γ1 / c₀) *
                ∫⁻ r in Set.Ioi u, ENNReal.ofReal r ∂γ := by
              rw [hsplit γ]; exact mul_le_mul_of_nonneg_left le_self_add (by positivity)
    -- Small-`b` bound (`0 < b ≤ δ₀`)
    have hI_small : ∀ {b : ℝ}, 0 < b → b ≤ δ₀ → I_ρ Γ b ≤ ENNReal.ofReal K_inf * I_ρ γ b := by
      intro b hb_pos hb_le
      have hbinv_pos : 0 < b⁻¹ := inv_pos.mpr hb_pos
      have hδ₀inv_le : δ₀⁻¹ ≤ b⁻¹ := inv_anti₀ hb_pos hb_le
      have hrewrite (ρ : Measure ℝ) [SigmaFinite (ρ.restrict (Set.Ioi 0))] :
          I_ρ ρ b = ENNReal.ofReal b *
            ∫⁻ u in Set.Ioi b⁻¹, ENNReal.ofReal (u ^ 2)⁻¹ *
              ∫⁻ r in Set.Ioc (0 : ℝ) u, ENNReal.ofReal (r ^ 2) ∂ρ := by
        dsimp [I_ρ]
        rw [← lintegral_div_max_Ioi_eq_lintegral_trunc hbinv_pos,
          ← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        rw [← ENNReal.ofReal_mul hb_pos.le]
        congr 1
        rcases le_total r b⁻¹ with hr_le | hr_gt
        · have hbr : b * r ≤ 1 := (le_inv_mul_iff₀ hb_pos).mp (hr_le.trans_eq (mul_one _).symm)
          have hsq : (b * r) ^ 2 ≤ b * r := by
            rw [sq]; exact mul_le_of_le_one_left (mul_nonneg hb_pos.le hr.le) hbr
          rw [min_eq_left hsq, max_eq_left hr_le]
          field_simp [hb_pos.ne']
        · have hbr : 1 ≤ b * r := (inv_mul_le_iff₀ hb_pos).mp ((mul_one _).trans_le hr_gt)
          have hsq : b * r ≤ (b * r) ^ 2 := by
            rw [sq]; exact le_mul_of_one_le_left (mul_nonneg hb_pos.le hr.le) hbr
          rw [min_eq_right hsq, max_eq_right hr_gt]
          field_simp [hr.ne']
      have hmon_meas : Measurable fun u : ℝ ↦
          ENNReal.ofReal (u ^ 2)⁻¹ * ∫⁻ r in Set.Ioc (0 : ℝ) u, ENNReal.ofReal (r ^ 2) ∂γ :=
        ((measurable_id.pow_const 2).inv.ennreal_ofReal).mul
          (Monotone.measurable fun _ _ huv ↦ lintegral_mono_set (Set.Ioc_subset_Ioc_right huv))
      rw [hrewrite Γ, hrewrite γ, mul_left_comm]
      refine mul_le_mul_of_nonneg_left
        ((setLIntegral_mono'
          (f := fun u ↦ ENNReal.ofReal (u ^ 2)⁻¹ *
            ∫⁻ r in Set.Ioc (0 : ℝ) u, ENNReal.ofReal (r ^ 2) ∂Γ)
          (g := fun u ↦ ENNReal.ofReal K_inf *
            (ENNReal.ofReal (u ^ 2)⁻¹ * ∫⁻ r in Set.Ioc (0 : ℝ) u, ENNReal.ofReal (r ^ 2) ∂γ))
          measurableSet_Ioi fun u (hu : b⁻¹ < u) ↦ ?_).trans_eq
          (lintegral_const_mul _ hmon_meas))
        (by positivity)
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hu_gt_δ₀inv : δ₀⁻¹ < u := lt_of_le_of_lt hδ₀inv_le hu
      have hu_gt1 : 1 < u := lt_trans (one_lt_inv₀ hδ₀_pos |>.mpr hδ₀_lt1) hu_gt_δ₀inv
      have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
      let ε : ℝ := u⁻¹
      have hε_pos : 0 < ε := inv_pos.mpr hu_pos
      have hε_lt_δ₀ : ε < δ₀ := inv_lt_of_inv_lt₀ hδ₀_pos hu_gt_δ₀inv
      have hε_dist : dist ε 0 < r_b := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact lt_trans hε_lt_δ₀ (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_b_pos))
      have hε_prop := hr_b hε_pos hε_dist
      have hε_inv : ε⁻¹ = u := inv_inv u
      have hsplit (ρ : Measure ℝ) :
          ∫⁻ r in Set.Ioc (0 : ℝ) u, ENNReal.ofReal (r ^ 2) ∂ρ =
            (∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) ∂ρ) +
            (∫⁻ r in Set.Ioc 1 u, ENNReal.ofReal (r ^ 2) ∂ρ) := by
        rw [← lintegral_union measurableSet_Ioc
              (Set.disjoint_left.mpr fun _ (hx1 : _ ∈ Set.Ioc (0 : ℝ) 1)
                (hx2 : _ ∈ Set.Ioc 1 u) ↦ not_lt.mpr hx1.2 hx2.1),
          Set.Ioc_union_Ioc_eq_Ioc zero_le_one hu_gt1.le]
      have hK_split : ENNReal.ofReal K_inf =
          ENNReal.ofReal (C_Γ1 / c_inf) + ENNReal.ofReal M_inf.toReal := by
        dsimp [K_inf]
        rw [add_comm, ENNReal.ofReal_add (div_nonneg hC_Γ1_nn hc_inf_pos.le) ENNReal.toReal_nonneg]
      rw [hsplit Γ, hK_split, add_mul]
      refine add_le_add ?_ ?_
      · have hΓ_head1 : ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) ∂Γ ≤
            ENNReal.ofReal C_Γ1 := by
          rw [ofReal_integral_eq_lintegral_ofReal hΓ_rad.2
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
                exact le_min (sq_nonneg r) hr.le)]
          refine (setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_).trans
            (lintegral_mono_set Set.Ioc_subset_Ioi_self)
          exact ENNReal.ofReal_le_ofReal (le_min le_rfl (by nlinarith [hr.1, hr.2]))
        have hcinf_le : ENNReal.ofReal c_inf ≤ ∫⁻ r in Set.Ioc 1 u, ENNReal.ofReal (r ^ 2) ∂γ := by
          rw [ofReal_integral_eq_lintegral_ofReal
            ((hint_trunc γ hγ_rad hu_pos).mono_set
              (Set.Ioc_subset_Ioc zero_le_one hu_gt_δ₀inv.le))
            (Eventually.of_forall fun r ↦ sq_nonneg r)]
          exact lintegral_mono_set (Set.Ioc_subset_Ioc_right hu_gt_δ₀inv.le)
        calc ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) ∂Γ
            ≤ ENNReal.ofReal C_Γ1 := hΓ_head1
          _ = ENNReal.ofReal (C_Γ1 / c_inf) * ENNReal.ofReal c_inf := by
              rw [← ENNReal.ofReal_mul (div_nonneg hC_Γ1_nn hc_inf_pos.le),
                div_mul_cancel₀ _ hc_inf_pos.ne']
          _ ≤ ENNReal.ofReal (C_Γ1 / c_inf) * ∫⁻ r in Set.Ioc 1 u, ENNReal.ofReal (r ^ 2) ∂γ :=
              mul_le_mul_of_nonneg_left hcinf_le (by positivity)
          _ ≤ ENNReal.ofReal (C_Γ1 / c_inf) *
                ∫⁻ r in Set.Ioc (0 : ℝ) u, ENNReal.ofReal (r ^ 2) ∂γ := by
              rw [hsplit γ]; exact mul_le_mul_of_nonneg_left le_add_self (by positivity)
      · have hpos_u : 0 < ∫ r in Set.Ioc 1 u, r ^ 2 ∂γ := by
          simpa [hε_inv] using hε_prop.1.2
        have hratio : (∫ r in Set.Ioc 1 u, r ^ 2 ∂Γ) / (∫ r in Set.Ioc 1 u, r ^ 2 ∂γ) ≤
            M_inf.toReal := by
          have hr' := hε_prop.2.2
          simp only [hε_inv] at hr'
          exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
            (hr'.le.trans_eq (ENNReal.ofReal_toReal hMinf_top.ne).symm)
        have hle_real :
            ∫ r in Set.Ioc 1 u, r ^ 2 ∂Γ ≤ M_inf.toReal * ∫ r in Set.Ioc 1 u, r ^ 2 ∂γ :=
          (div_le_iff₀ hpos_u).mp hratio
        have h1 : ∫⁻ r in Set.Ioc 1 u, ENNReal.ofReal (r ^ 2) ∂Γ ≤
            ENNReal.ofReal M_inf.toReal * ∫⁻ r in Set.Ioc 1 u, ENNReal.ofReal (r ^ 2) ∂γ := by
          rw [← ofReal_integral_eq_lintegral_ofReal
                ((hint_trunc Γ hΓ_rad hu_pos).mono_set (Set.Ioc_subset_Ioc_left zero_le_one))
                (Eventually.of_forall fun r ↦ sq_nonneg r),
              ← ofReal_integral_eq_lintegral_ofReal
                ((hint_trunc γ hγ_rad hu_pos).mono_set (Set.Ioc_subset_Ioc_left zero_le_one))
                (Eventually.of_forall fun r ↦ sq_nonneg r),
              ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_le_ofReal hle_real
        rw [hsplit γ]
        exact h1.trans (mul_le_mul_of_nonneg_left le_add_self (by positivity))
    -- Middle compact interval `[δ₀, δ₀⁻¹]`
    let K_mid : ℝ := (max 1 (δ₀⁻¹ ^ 2) * C_Γ1) / (min 1 (δ₀ ^ 2) * C_γ1)
    have hK_mid_nn : 0 ≤ K_mid := by positivity
    have hI_mid : ∀ {b : ℝ}, δ₀ ≤ b → b ≤ δ₀⁻¹ → I_ρ Γ b ≤ ENNReal.ofReal K_mid * I_ρ γ b := by
      intro b hb_lo hb_hi
      have hb_pos : 0 < b := lt_of_lt_of_le hδ₀_pos hb_lo
      have hup : I_ρ Γ b ≤ ENNReal.ofReal (max 1 (δ₀⁻¹ ^ 2) * C_Γ1) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ofReal_integral_eq_lintegral_ofReal hΓ_rad.2
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
                exact le_min (sq_nonneg r) hr.le),
          ← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc min ((b * r) ^ 2) (b * r)
            ≤ max 1 (b ^ 2) * min (r ^ 2) r := by
              rw [mul_min_of_nonneg (r ^ 2) r (by positivity : (0 : ℝ) ≤ max 1 (b ^ 2))]
              refine le_min ?_ ?_
              · exact (min_le_left _ _).trans (by
                  rw [show (b * r) ^ 2 = b ^ 2 * r ^ 2 by ring]
                  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg r))
              · have hb_le_max : b ≤ max 1 (b ^ 2) := by
                  rcases le_total b 1 with hb1 | hb1
                  · exact hb1.trans (le_max_left _ _)
                  · exact (by nlinarith : b ≤ b ^ 2).trans (le_max_right _ _)
                exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right hb_le_max hr.le)
          _ ≤ max 1 (δ₀⁻¹ ^ 2) * min (r ^ 2) r := by
              refine mul_le_mul_of_nonneg_right ?_ (le_min (sq_nonneg r) hr.le)
              exact max_le_max_left _ (sq_le_sq.mpr (by
                rw [abs_of_pos hb_pos, abs_of_pos (inv_pos.mpr hδ₀_pos)]; exact hb_hi))
      have hlo : ENNReal.ofReal (min 1 (δ₀ ^ 2) * C_γ1) ≤ I_ρ γ b := by
        rw [ENNReal.ofReal_mul (by positivity),
          ofReal_integral_eq_lintegral_ofReal hγ_rad.2
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
                exact le_min (sq_nonneg r) hr.le),
          ← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmin_nn : 0 ≤ min (r ^ 2) r := le_min (sq_nonneg r) hr.le
        have hmin_le_b : min 1 (b ^ 2) ≤ b := by
          rcases le_total b 1 with hb1 | hb1
          · exact (min_le_right _ _).trans (by nlinarith)
          · exact (min_le_left _ _).trans hb1
        calc min 1 (δ₀ ^ 2) * min (r ^ 2) r
            ≤ min 1 (b ^ 2) * min (r ^ 2) r := by
              refine mul_le_mul_of_nonneg_right ?_ hmin_nn
              exact min_le_min_left _ (sq_le_sq.mpr (by
                rw [abs_of_pos hδ₀_pos, abs_of_pos hb_pos]; exact hb_lo))
          _ ≤ min ((b * r) ^ 2) (b * r) := by
              refine le_min ?_ ?_
              · rw [show (b * r) ^ 2 = b ^ 2 * r ^ 2 by ring]
                exact mul_le_mul (min_le_right _ _) (min_le_left _ _) hmin_nn (by positivity)
              · exact mul_le_mul hmin_le_b (min_le_right _ _) hmin_nn hb_pos.le
      have hden_pos : 0 < min 1 (δ₀ ^ 2) * C_γ1 :=
        mul_pos (lt_min zero_lt_one (sq_pos_of_pos hδ₀_pos)) hγ_pos
      calc I_ρ Γ b ≤ ENNReal.ofReal (max 1 (δ₀⁻¹ ^ 2) * C_Γ1) := hup
        _ = ENNReal.ofReal K_mid * ENNReal.ofReal (min 1 (δ₀ ^ 2) * C_γ1) := by
            dsimp [K_mid]
            rw [← ENNReal.ofReal_mul hK_mid_nn, div_mul_cancel₀ _ hden_pos.ne']
        _ ≤ ENNReal.ofReal K_mid * I_ρ γ b := mul_le_mul_of_nonneg_left hlo (by positivity)
    -- Combine all three regimes into a single uniform constant `K ≥ 1`
    let C_all : ℝ := max K₀ (max K_mid K_inf)
    have hC_all_nn : 0 ≤ C_all := le_trans hK₀_nn (le_max_left _ _)
    let K : ℝ := max 1 (6 * C_all)
    refine ⟨K, le_max_left 1 _, fun b hb ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_⟩
    rcases hb.eq_or_lt with rfl | hb_pos
    · simp [radialLaplaceExponent_zero]
    have hI_bound : I_ρ Γ b ≤ ENNReal.ofReal C_all * I_ρ γ b := by
      by_cases hb1 : δ₀⁻¹ ≤ b
      · exact (hI_large hb1).trans (mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (by positivity))
      · push Not at hb1
        by_cases hb2 : b ≤ δ₀
        · exact (hI_small hb_pos hb2).trans (mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _)))
            (by positivity))
        · push Not at hb2
          exact (hI_mid hb2.le hb1.le).trans (mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _)))
            (by positivity))
    have hξ₁_le_Γ : radialLaplaceExponent (γ_dir ξ₁) b ≤ radialLaplaceExponent Γ b := by
      rw [radialLaplaceExponent_def, radialLaplaceExponent_def]
      refine integral_mono_measure (Measure.le_iff.mpr fun A hA ↦ ?_)
        (Eventually.of_forall fun _ ↦ laplaceJumpKernel_nonneg _)
        (integrableOn_laplaceJumpKernel_Ioi hΓ_rad hb)
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
      exact (hdom ξ₁ hξ₁ _ (hA.inter measurableSet_Ioi) Set.inter_subset_right).2
    have hγ_le_ξ₂ : radialLaplaceExponent γ b ≤ radialLaplaceExponent (γ_dir ξ₂) b := by
      have hint_ξ₂ :
          IntegrableOn (fun v : ℝ ↦ laplaceJumpKernel (b * v)) (Set.Ioi 0) (γ_dir ξ₂) := by
        refine Integrable.mono_measure (integrableOn_laplaceJumpKernel_Ioi hΓ_rad hb)
          (Measure.le_iff.mpr fun A hA ↦ ?_)
        rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
        exact (hdom ξ₂ hξ₂ _ (hA.inter measurableSet_Ioi) Set.inter_subset_right).2
      rw [radialLaplaceExponent_def, radialLaplaceExponent_def]
      refine integral_mono_measure (Measure.le_iff.mpr fun A hA ↦ ?_)
        (Eventually.of_forall fun _ ↦ laplaceJumpKernel_nonneg _) hint_ξ₂
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
      exact (hdom ξ₂ hξ₂ _ (hA.inter measurableSet_Ioi) Set.inter_subset_right).1
    have hJΓ_le_I : ENNReal.ofReal (radialLaplaceExponent Γ b) ≤ I_ρ Γ b := by
      rw [radialLaplaceExponent_def,
        ofReal_integral_eq_lintegral_ofReal (integrableOn_laplaceJumpKernel_Ioi hΓ_rad hb)
          (Eventually.of_forall fun _ ↦ laplaceJumpKernel_nonneg _)]
      refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      exact ENNReal.ofReal_le_ofReal
        ((laplaceJumpKernel_le_min_sq_self (mul_nonneg hb hr.le)).trans_eq (min_comm _ _))
    have hI_le_Jγ : ENNReal.ofReal (1 / 6) * I_ρ γ b ≤
        ENNReal.ofReal (radialLaplaceExponent γ b) := by
      dsimp [I_ρ]
      rw [radialLaplaceExponent_def,
        ofReal_integral_eq_lintegral_ofReal (integrableOn_laplaceJumpKernel_Ioi hγ_rad hb)
          (Eventually.of_forall fun _ ↦ laplaceJumpKernel_nonneg _),
        ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left (min_comm _ _).le (by norm_num)).trans
          (one_sixth_min_sq_self_le_laplaceJumpKernel (mul_nonneg hb hr.le)))
    have hJΓ_le_KJγ : radialLaplaceExponent Γ b ≤ K * radialLaplaceExponent γ b := by
      have h1 : ENNReal.ofReal (radialLaplaceExponent Γ b) ≤
          ENNReal.ofReal (K * radialLaplaceExponent γ b) := by
        calc ENNReal.ofReal (radialLaplaceExponent Γ b)
            ≤ I_ρ Γ b := hJΓ_le_I
          _ ≤ ENNReal.ofReal C_all * I_ρ γ b := hI_bound
          _ = ENNReal.ofReal (6 * C_all) * (ENNReal.ofReal (1 / 6) * I_ρ γ b) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring
          _ ≤ ENNReal.ofReal K * ENNReal.ofReal (radialLaplaceExponent γ b) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right 1 _)) hI_le_Jγ
          _ = ENNReal.ofReal (K * radialLaplaceExponent γ b) :=
              (ENNReal.ofReal_mul (le_trans zero_le_one (le_max_left 1 _))).symm
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (le_trans zero_le_one (le_max_left 1 _))
          (radialLaplaceExponent_nonneg γ b))).mp h1
    calc radialLaplaceExponent (γ_dir ξ₁) b
        ≤ radialLaplaceExponent Γ b := hξ₁_le_Γ
      _ ≤ K * radialLaplaceExponent γ b := hJΓ_le_KJγ
      _ ≤ K * radialLaplaceExponent (γ_dir ξ₂) b :=
          mul_le_mul_of_nonneg_left hγ_le_ξ₂ (le_trans zero_le_one (le_max_left 1 _))
  · rw [Set.not_nonempty_iff_eq_empty] at hlam
    exact ⟨1, le_rfl, fun _ _ ξ₁ hξ₁ ↦ by simp [hlam] at hξ₁⟩

/-- **Spherically Balanced Example** (Section 3.1): if `γ(A) ≤ γ_ξ(A) ≤ K · γ(A)` for all
`ξ ∈ supp(λ)` with `K ≥ 1` and `0 < ∫_{(0, ∞)} (r^2 ∧ r) γ(dr) < ∞`, then `{γ_ξ}` satisfies
uniform radial Laplace comparability (`HasUniformRadialLaplaceComparability lam γ_dir K`). -/
theorem radialLaplace_comparability_of_balanced {d : ℕ}
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ_dir : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    {γ : Measure ℝ} {K : ℝ} (hK : 1 ≤ K)
    (hγ_rad : IsRadialLevyMeasure γ)
    (hbal : ∀ ξ ∈ lam.support, ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ioi 0 →
      γ A ≤ γ_dir ξ A ∧ γ_dir ξ A ≤ ENNReal.ofReal K * γ A) :
    HasUniformRadialLaplaceComparability lam γ_dir K := by
  refine ⟨hK, fun b hb ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_⟩
  have hK_nn : 0 ≤ K := zero_le_one.trans hK
  have h1 : radialLaplaceExponent (γ_dir ξ₁) b ≤ K * radialLaplaceExponent γ b := by
    have hKγ_rad : IsRadialLevyMeasure (ENNReal.ofReal K • γ) :=
      ⟨by simp [hγ_rad.1], by
        rw [IntegrableOn, Measure.restrict_smul]
        exact hγ_rad.2.smul_measure ENNReal.ofReal_ne_top⟩
    calc radialLaplaceExponent (γ_dir ξ₁) b
        ≤ radialLaplaceExponent (ENNReal.ofReal K • γ) b := by
          rw [radialLaplaceExponent_def, radialLaplaceExponent_def]
          refine integral_mono_measure (Measure.le_iff.mpr fun A hA ↦ ?_)
            (Eventually.of_forall fun _ ↦ laplaceJumpKernel_nonneg _)
            (integrableOn_laplaceJumpKernel_Ioi hKγ_rad hb)
          rw [Measure.restrict_apply hA, Measure.restrict_apply hA, smul_apply, smul_eq_mul]
          exact (hbal ξ₁ hξ₁ _ (hA.inter measurableSet_Ioi) Set.inter_subset_right).2
      _ = K * radialLaplaceExponent γ b := by
          rw [radialLaplaceExponent_def, Measure.restrict_smul, integral_smul_measure,
            ENNReal.toReal_ofReal hK_nn, smul_eq_mul, ← radialLaplaceExponent_def]
  have h2 : radialLaplaceExponent γ b ≤ radialLaplaceExponent (γ_dir ξ₂) b := by
    have hint_ξ₂ : IntegrableOn (fun v : ℝ ↦ laplaceJumpKernel (b * v)) (Set.Ioi 0) (γ_dir ξ₂) := by
      refine ((integrableOn_laplaceJumpKernel_Ioi hγ_rad hb).smul_measure
        (ENNReal.ofReal_ne_top (r := K))).mono_measure (Measure.le_iff.mpr fun A hA ↦ ?_)
      rw [Measure.restrict_apply hA, smul_apply, Measure.restrict_apply hA, smul_eq_mul]
      exact (hbal ξ₂ hξ₂ _ (hA.inter measurableSet_Ioi) Set.inter_subset_right).2
    rw [radialLaplaceExponent_def, radialLaplaceExponent_def]
    refine integral_mono_measure (Measure.le_iff.mpr fun A hA ↦ ?_)
      (Eventually.of_forall fun _ ↦ laplaceJumpKernel_nonneg _) hint_ξ₂
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    exact (hbal ξ₂ hξ₂ _ (hA.inter measurableSet_Ioi) Set.inter_subset_right).1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hK_nn)

/-! ### Radial Density Envelopes (`\label{sup inf definitions d>2 1}`)
and Theorem 3.7 (`\label{th reducibility density}`) -/

/-- Weighted density `g(x) ∏_{k=0}^{d-3} √(1 - (x_1^2 + ⋯ + x_{k+1}^2) / ‖x‖^2)` appearing in
`\label{sup inf definitions d>2 1}` and `\label{sup inf definitions d>2 2}`. -/
def radialWeightedDensity {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  g x * ∏ k : Fin (d - 2),
    Real.sqrt (1 - (∑ j : Fin (k.1 + 1), (x ⟨j.1, by omega⟩) ^ 2) / ‖x‖ ^ 2)

/-- Lower spherical radial envelope `\underline{g}(r)` (`\label{sup inf definitions d>2 1}`). -/
def lowerRadialEnvelope {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) : ℝ :=
  sInf (radialWeightedDensity g '' {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = r})

/-- Upper spherical radial envelope `\bar{g}(r)` (`\label{sup inf definitions d>2 2}`). -/
def upperRadialEnvelope {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) : ℝ :=
  sSup (radialWeightedDensity g '' {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = r})

/-- Directional support set `𝒢` (`\label{mathcal G}`) on `𝕊^{d-1}` where the radial density
`r ↦ g(r ξ) r^{d-1} w(ξ)` is non-trivial on `(0, ∞)`. -/
def densityDirectionSet {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {ξ | ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) *
    r ^ (d - 1) * spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))) ≠ 0}

/-- **Remark 3.8 (`\label{sup inf definitions}`)**: in dimension `d = 2`, the angular weight is
empty (`1`), so `\underline{g}(r) = inf_{|x| = r} g(x)`. -/
theorem lowerRadialEnvelope_two_eq (g : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ) :
    lowerRadialEnvelope g r = sInf (g '' {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = r}) := by
  have hfn : radialWeightedDensity g = g := by
    ext x; simp [radialWeightedDensity]
  rw [lowerRadialEnvelope, hfn]

/-- **Remark 3.8 (`\label{sup inf definitions}`)**: in dimension `d = 2`,
`\bar{g}(r) = sup_{|x| = r} g(x)`. -/
theorem upperRadialEnvelope_two_eq (g : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ) :
    upperRadialEnvelope g r = sSup (g '' {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = r}) := by
  have hfn : radialWeightedDensity g = g := by
    ext x; simp [radialWeightedDensity]
  rw [upperRadialEnvelope, hfn]

lemma radialWeightedDensity_smul_sphere {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    {r : ℝ} (hr : 0 < r) (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    radialWeightedDensity g (r • (ξ : EuclideanSpace ℝ (Fin d))) =
      g (r • (ξ : EuclideanSpace ℝ (Fin d))) *
        spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d)) := by
  have hξ_norm : ‖(ξ : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  have hnorm_eq : ‖r • (ξ : EuclideanSpace ℝ (Fin d))‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hξ_norm, mul_one]
  have hne : r • (ξ : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm_eq]; exact hr.ne'
  have hdir : ‖r • (ξ : EuclideanSpace ℝ (Fin d))‖⁻¹ • (r • (ξ : EuclideanSpace ℝ (Fin d))) =
      (ξ : EuclideanSpace ℝ (Fin d)) := by
    rw [hnorm_eq, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [radialWeightedDensity, ← spherePolarWeight_norm_inv_smul hne, hdir]

/-- Pointwise lower envelope bound `\underline{g}(r) ≤ g(r ξ) w(ξ)` for `r > 0` and
`ξ ∈ 𝕊^{d-1}` whenever `g ≥ 0`. -/
theorem lowerRadialEnvelope_le_mul_spherePolarWeight {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    {r : ℝ} (hr : 0 < r) (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    lowerRadialEnvelope g r ≤
      g (r • (ξ : EuclideanSpace ℝ (Fin d))) *
        spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d)) := by
  have hξ_norm : ‖(ξ : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  have hnorm_eq : ‖r • (ξ : EuclideanSpace ℝ (Fin d))‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hξ_norm, mul_one]
  rw [← radialWeightedDensity_smul_sphere g hr ξ]
  refine csInf_le ⟨0, ?_⟩ ⟨r • (ξ : EuclideanSpace ℝ (Fin d)), hnorm_eq, rfl⟩
  rintro _ ⟨x, _, rfl⟩
  exact mul_nonneg (hg_nn x) (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)

/-- Pointwise upper envelope bound `g(r ξ) w(ξ) ≤ \bar{g}(r)` for `r > 0` and `ξ ∈ 𝕊^{d-1}`
whenever the weighted density is bounded above on `{x | ‖x‖ = r}`. -/
theorem mul_spherePolarWeight_le_upperRadialEnvelope {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) {r : ℝ} (hr : 0 < r)
    (hbdd : BddAbove (radialWeightedDensity g '' {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = r}))
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    g (r • (ξ : EuclideanSpace ℝ (Fin d))) * spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d)) ≤
      upperRadialEnvelope g r := by
  have hξ_norm : ‖(ξ : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  have hnorm_eq : ‖r • (ξ : EuclideanSpace ℝ (Fin d))‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hξ_norm, mul_one]
  rw [← radialWeightedDensity_smul_sphere g hr ξ]
  exact le_csSup hbdd ⟨r • (ξ : EuclideanSpace ℝ (Fin d)), hnorm_eq, rfl⟩

/-- **Source Erratum Counterexample (`main.tex` eq. `\label{sup inf definitions d>2 1}`, line
848)**: for every dimension `d ≥ 3`, every nonnegative density `g : ℝ^d → ℝ`, and every radius
`r > 0`, the literal polar-weighted lower envelope `lowerRadialEnvelope g r` vanishes identically
because `spherePolarWeight (e_0) = 0`. -/
theorem erratum_lowerRadialEnvelope_eq_zero_of_three_le {d : ℕ} (hd : 3 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ x, 0 ≤ g x) {r : ℝ} (hr : 0 < r) :
    lowerRadialEnvelope g r = 0 := by
  let ξ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  have hle : lowerRadialEnvelope g r ≤ 0 := by
    have h1 := lowerRadialEnvelope_le_mul_spherePolarWeight hg_nn hr ξ₀
    rw [spherePolarWeight_single_mk_zero hd, mul_zero] at h1
    exact h1
  have hge : 0 ≤ lowerRadialEnvelope g r := by
    refine le_csInf ⟨radialWeightedDensity g (r • (ξ₀ : EuclideanSpace ℝ (Fin d))),
      ⟨r • (ξ₀ : EuclideanSpace ℝ (Fin d)), by
        simp only [Set.mem_ofPred_eq]
        rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp ξ₀.2, mul_one],
        rfl⟩⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    exact mul_nonneg (hg_nn x) (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  exact le_antisymm hle hge

/-- For every `d ≥ 3` and every nonnegative `g : ℝ^d → ℝ`, the integral in
`\label{war cccalk d,d+1}` (`main.tex` line 855) vanishes identically:
`∫_{(0, ∞)} min(r^d, r^{d+1}) * lowerRadialEnvelope g r = 0`. -/
theorem erratum_lowerRadialEnvelope_integral_eq_zero_of_three_le {d : ℕ} (hd : 3 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ x, 0 ≤ g x) :
    ∫ r in Set.Ioi (0 : ℝ), min (r ^ d) (r ^ (d + 1)) * lowerRadialEnvelope g r = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun r (hr : 0 < r) ↦ ?_
  rw [erratum_lowerRadialEnvelope_eq_zero_of_three_le hd hg_nn hr, mul_zero]

/-- For every `d ≥ 2`, under `IsAffineGeneratingModel` with unit directional limit `G_0`
(`‖G_0‖ = 1`), `g` vanishes a.e. on an open half-space, forcing the un-restricted sphere envelope
`lowerRadialEnvelope g r` to vanish for Lebesgue-a.e. `r > 0` and making the integral in
`\label{war cccalk d,d+1}` (`main.tex` line 855) equal `0`. -/
theorem erratum_lowerRadialEnvelope_integral_eq_zero_of_affineGenerating {d : ℕ} (hd : 2 ≤ d)
    {Q : Matrix (Fin d) (Fin d) ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)} {a b c : ℝ} {μ : Measure ℝ}
    (hgen : IsAffineGeneratingModel Q
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) F G a b c μ)
    {G_0 : EuclideanSpace ℝ (Fin d)} (hG_0_norm : ‖G_0‖ = 1)
    (hG_dir_lim : Tendsto (fun x : ℝ ↦ ‖G x‖⁻¹ • G x) (𝓝[>] 0) (𝓝 G_0)) :
    ∫ r in Set.Ioi (0 : ℝ), min (r ^ d) (r ^ (d + 1)) * lowerRadialEnvelope g r = 0 := by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp hG_dir_lim (1 / 2) (by norm_num)
  let x₀ : ℝ := r₀ / 2
  have hx₀_pos : 0 < x₀ := half_pos hr₀_pos
  have hd_lt : dist (‖G x₀‖⁻¹ • G x₀) G_0 < 1 / 2 :=
    hr₀ hx₀_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]; dsimp [x₀]; linarith)
  have hGx₀_ne : G x₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero, inv_zero, zero_smul, dist_zero_left, hG_0_norm] at hd_lt
    linarith
  let H_neg : Set (EuclideanSpace ℝ (Fin d)) := {y | ⟪G x₀, y⟫ < 0}
  have hH_meas : MeasurableSet H_neg := measurableSet_lt (by fun_prop) measurable_const
  have hH_null : (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) H_neg = 0 :=
    hgen.2.2.2.2.2.1 x₀ hx₀_pos.le
  rw [← lintegral_indicator_one hH_meas,
    lintegral_withDensity_sphericalSurfaceMeasure hd hg_meas hg_nn MeasurableSet.univ
      (Set.subset_univ _) (measurable_one.indicator hH_meas),
    Measure.restrict_univ,
    lintegral_eq_zero_iff (measurable_lintegral_surfaceRadialMeasure hg_meas
      (measurable_one.indicator hH_meas))] at hH_null
  let U_neg : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {ξ | ⟪G x₀, (ξ : EuclideanSpace ℝ (Fin d))⟫ < 0}
  have hU_open : IsOpen U_neg :=
    isOpen_lt (continuous_const.inner continuous_subtype_val) continuous_const
  have hU_ne : U_neg.Nonempty := by
    let w : EuclideanSpace ℝ (Fin d) := -(‖G x₀‖⁻¹ • G x₀)
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hGx₀_ne)]
    refine ⟨⟨w, mem_sphere_zero_iff_norm.mpr hw_norm⟩, ?_⟩
    change ⟪G x₀, w⟫ < 0
    dsimp [w]
    rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    exact neg_lt_zero.mpr (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hGx₀_ne))
      (sq_pos_of_pos (norm_pos_iff.mpr hGx₀_ne)))
  have hU_pos : sphericalSurfaceMeasure d hd U_neg ≠ 0 :=
    (sphericalSurfaceMeasure_open_pos hd hU_open hU_ne).ne'
  have hex_ξ : ∃ ξ ∈ U_neg,
      ∫⁻ r in Set.Ioi (0 : ℝ),
        H_neg.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
          (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂surfaceRadialMeasure g ξ = 0 := by
    by_contra hall; push Not at hall; apply hU_pos
    exact measure_mono_null (fun ξ hξ ↦ hall ξ hξ) (ae_iff.mp hH_null)
  obtain ⟨ξ₁, hξ₁_neg, hξ₁_zero⟩ := hex_ξ
  rw [setLIntegral_surfaceRadialMeasure_Ioi hg_meas] at hξ₁_zero
  have hcongr_r : ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (g (r • (ξ₁ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)) = 0 := by
    rw [← hξ₁_zero]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hmem : r • (ξ₁ : EuclideanSpace ℝ (Fin d)) ∈ H_neg := by
      change ⟪G x₀, r • (ξ₁ : EuclideanSpace ℝ (Fin d))⟫ < 0
      rw [inner_smul_right]
      exact mul_neg_of_pos_of_neg hr hξ₁_neg
    rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
  have hw_meas : Measurable fun r : ℝ ↦
      ENNReal.ofReal (g (r • (ξ₁ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)) :=
    ((hg_meas.comp (measurable_id.smul measurable_const)).mul
      (measurable_id.pow_const _)).ennreal_ofReal
  have hae_r := ae_imp_of_ae_restrict ((lintegral_eq_zero_iff hw_meas).mp hcongr_r)
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hae_r] with r hr_imp (hr_pos : 0 < r)
  have hr0 := hr_imp hr_pos
  change ENNReal.ofReal (g (r • (ξ₁ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)) = 0 at hr0
  rw [ENNReal.ofReal_eq_zero] at hr0
  have hg_r0 : g (r • (ξ₁ : EuclideanSpace ℝ (Fin d))) = 0 := by
    have hnn := mul_nonneg (hg_nn (r • (ξ₁ : EuclideanSpace ℝ (Fin d))))
      (pow_nonneg hr_pos.le (d - 1))
    have hmul0 := le_antisymm hr0 hnn
    exact (mul_eq_zero.mp hmul0).resolve_right (pow_pos hr_pos (d - 1)).ne'
  have hlow_le : lowerRadialEnvelope g r ≤ 0 := by
    have h1 := lowerRadialEnvelope_le_mul_spherePolarWeight hg_nn hr_pos ξ₁
    rw [hg_r0, zero_mul] at h1; exact h1
  have hlow_ge : 0 ≤ lowerRadialEnvelope g r := by
    refine le_csInf ⟨radialWeightedDensity g (r • (ξ₁ : EuclideanSpace ℝ (Fin d))),
      ⟨r • (ξ₁ : EuclideanSpace ℝ (Fin d)), by
        simp only [Set.mem_ofPred_eq]
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mem_sphere_zero_iff_norm.mp ξ₁.2, mul_one],
        rfl⟩⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    exact mul_nonneg (hg_nn x) (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  rw [le_antisymm hlow_le hlow_ge, mul_zero]

/-- Singularity-free directional support set `𝒢` (`\label{mathcal G}`, `main.tex` line 813) on
`𝕊^{d-1}` where the radial density `r ↦ g(r ξ) r^{d-1}` is non-trivial on `(0, ∞)`. -/
def surfaceDirectionSet {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {ξ | ∫⁻ r in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)) ≠ 0}

theorem surfaceDirectionSet_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    surfaceDirectionSet g =
      {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)) ≠ 0} := rfl

/-- Singularity-free lower directional radial envelope `\underline{g}_S(r) = inf_{ξ ∈ S} g(r ξ)`
for a directional subset `S ⊆ 𝕊^{d-1}`. -/
def lowerDirectionalEnvelope {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (r : ℝ) : ℝ :=
  sInf ((fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
    g (r • (ξ : EuclideanSpace ℝ (Fin d)))) '' S)

theorem lowerDirectionalEnvelope_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (r : ℝ) :
    lowerDirectionalEnvelope g S r =
      sInf ((fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        g (r • (ξ : EuclideanSpace ℝ (Fin d)))) '' S) := rfl

/-- Singularity-free upper directional radial envelope `\bar{g}_S(r) = sup_{ξ ∈ S} g(r ξ)` for a
directional subset `S ⊆ 𝕊^{d-1}`. -/
def upperDirectionalEnvelope {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (r : ℝ) : ℝ :=
  sSup ((fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
    g (r • (ξ : EuclideanSpace ℝ (Fin d)))) '' S)

theorem upperDirectionalEnvelope_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (r : ℝ) :
    upperDirectionalEnvelope g S r =
      sSup ((fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        g (r • (ξ : EuclideanSpace ℝ (Fin d)))) '' S) := rfl

/-- In dimension `d = 2` for `r > 0`, `lowerDirectionalEnvelope g Set.univ r` coincides with
`lowerRadialEnvelope g r` (`\label{sup inf definitions}`). -/
theorem lowerDirectionalEnvelope_univ_two_eq (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    {r : ℝ} (hr : 0 < r) :
    lowerDirectionalEnvelope g Set.univ r = lowerRadialEnvelope g r := by
  rw [lowerDirectionalEnvelope, lowerRadialEnvelope_two_eq]
  congr 1; ext y
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  refine ⟨fun ⟨ξ, hξ⟩ ↦ ⟨r • (ξ : EuclideanSpace ℝ (Fin 2)), ?_, hξ⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp ξ.2, mul_one]
  · refine ⟨⟨r⁻¹ • x, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hx,
        inv_mul_cancel₀ hr.ne']
    · dsimp only; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, hxy]

/-- In dimension `d = 2` for `r > 0`, `upperDirectionalEnvelope g Set.univ r` coincides with
`upperRadialEnvelope g r` (`\label{sup inf definitions}`). -/
theorem upperDirectionalEnvelope_univ_two_eq (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    {r : ℝ} (hr : 0 < r) :
    upperDirectionalEnvelope g Set.univ r = upperRadialEnvelope g r := by
  rw [upperDirectionalEnvelope, upperRadialEnvelope_two_eq]
  congr 1; ext y
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  refine ⟨fun ⟨ξ, hξ⟩ ↦ ⟨r • (ξ : EuclideanSpace ℝ (Fin 2)), ?_, hξ⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp ξ.2, mul_one]
  · refine ⟨⟨r⁻¹ • x, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hx,
        inv_mul_cancel₀ hr.ne']
    · dsimp only; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, hxy]

/-- Pointwise lower directional envelope bound `\underline{g}_S(r) ≤ g(r ξ)` for `ξ ∈ S` whenever
`g ≥ 0`. -/
theorem lowerDirectionalEnvelope_le {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nn : ∀ x, 0 ≤ g x) {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hξ : ξ ∈ S) (r : ℝ) :
    lowerDirectionalEnvelope g S r ≤ g (r • (ξ : EuclideanSpace ℝ (Fin d))) := by
  refine csInf_le ⟨0, ?_⟩ ⟨ξ, hξ, rfl⟩
  rintro _ ⟨η, _, rfl⟩
  exact hg_nn _

/-- Pointwise upper directional envelope bound `g(r ξ) ≤ \bar{g}_S(r)` for `ξ ∈ S` whenever
`{g(r η) : η ∈ S}` is bounded above. -/
theorem le_upperDirectionalEnvelope {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} {r : ℝ}
    (hbdd : BddAbove ((fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      g (r • (ξ : EuclideanSpace ℝ (Fin d)))) '' S))
    {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hξ : ξ ∈ S) :
    g (r • (ξ : EuclideanSpace ℝ (Fin d))) ≤ upperDirectionalEnvelope g S r :=
  le_csSup hbdd ⟨ξ, hξ, rfl⟩

/-- **Theorem 3.7 (`\label{th reducibility density}`)**: let `Z` be a Lévy martingale on `ℝ^d`
(`d ≥ 2`) with Wiener covariance `Q` and Lévy jump density `ν(dx) = g(x) dx` whose directional
support set `𝒢 = surfaceDirectionSet g` (`\label{mathcal G}`) is regular-closed, spans `ℝ^d`
(condition `b)`), and contains a `sphericalSurfaceMeasure`-positive set of infinite-variation
directions `∫_{(0, 1]} r^d g(r ξ) dr = +∞` (condition `c)`, `\label{wiecej niz niesk. wahanie}`).
Assume the directional radial envelopes `\underline{g}_𝒢, \bar{g}_𝒢` over `𝒢` satisfy
`0 < ∫_{(0, ∞)} (r^d ∧ r^{d+1}) \underline{g}_𝒢(r) dr` and
`∫_{(0, ∞)} (r^d ∧ r^{d+1}) \bar{g}_𝒢(r) dr < ∞`, with finite small-`r` / large-`r` integral
ratio `limsup`s (`\label{warunki epsilonowe d>2}`), and `G` is continuous on `[0, ∞)` with unit
directional limit `G_0 = lim_{x → 0+} G(x)/‖G(x)‖`.
Then `G(0) = 0` and the affine generating model reduces to a one-dimensional `α`-stable affine
generator (`c = 0`, `ν_{G(0)}|_{(0, ∞)} = 0`, and `μ|_{(0, ∞)}` is `α`-stable with `α ∈ (1, 2)`). -/
theorem reducibility_of_jump_density {d : ℕ} (hd : 2 ≤ d)
    {Q : Matrix (Fin d) (Fin d) ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hν : IsLevyMartingaleMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x)))
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)} {a b c : ℝ} {μ : Measure ℝ}
    (hgen : IsAffineGeneratingModel Q
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) F G a b c μ)
    (hG_reg : closure (interior (surfaceDirectionSet g)) = surfaceDirectionSet g)
    (hb_span : Submodule.span ℝ
      ((↑) '' surfaceDirectionSet g : Set (EuclideanSpace ℝ (Fin d))) = ⊤)
    (hc_inf : 0 < sphericalSurfaceMeasure d hd
      {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ξ ∈ surfaceDirectionSet g ∧
        ∫⁻ r in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (r ^ d * g (r • (ξ : EuclideanSpace ℝ (Fin d)))) = ⊤})
    (hunder_meas : Measurable (lowerDirectionalEnvelope g (surfaceDirectionSet g)))
    (hover_meas : Measurable (upperDirectionalEnvelope g (surfaceDirectionSet g)))
    (hbdd_dir : ∀ r : ℝ, 0 < r → BddAbove
      ((fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        g (r • (ξ : EuclideanSpace ℝ (Fin d)))) '' surfaceDirectionSet g))
    (hunder_pos : 0 < ∫ r in Set.Ioi (0 : ℝ),
      min (r ^ d) (r ^ (d + 1)) * lowerDirectionalEnvelope g (surfaceDirectionSet g) r)
    (hover_int : IntegrableOn
      (fun r : ℝ ↦ min (r ^ d) (r ^ (d + 1)) *
        upperDirectionalEnvelope g (surfaceDirectionSet g) r)
      (Set.Ioi 0))
    (hsmall_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ∫ r in Set.Ioc ε 1,
        r ^ d * lowerDirectionalEnvelope g (surfaceDirectionSet g) r ∧
      0 < ∫ r in Set.Ioc 1 ε⁻¹,
        r ^ (d + 1) * lowerDirectionalEnvelope g (surfaceDirectionSet g) r)
    (hq0_top : Filter.limsup
      (fun ε : ℝ ↦ ENNReal.ofReal
        ((∫ r in Set.Ioc ε 1, r ^ d * upperDirectionalEnvelope g (surfaceDirectionSet g) r) /
         (∫ r in Set.Ioc ε 1, r ^ d * lowerDirectionalEnvelope g (surfaceDirectionSet g) r)))
      (𝓝[>] 0) < ⊤)
    (hqinf_top : Filter.limsup
      (fun ε : ℝ ↦ ENNReal.ofReal
        ((∫ r in Set.Ioc 1 ε⁻¹,
            r ^ (d + 1) * upperDirectionalEnvelope g (surfaceDirectionSet g) r) /
         (∫ r in Set.Ioc 1 ε⁻¹,
            r ^ (d + 1) * lowerDirectionalEnvelope g (surfaceDirectionSet g) r)))
      (𝓝[>] 0) < ⊤)
    (hG_cont : ContinuousOn G (Set.Ici 0))
    {G_0 : EuclideanSpace ℝ (Fin d)} (hG_0_norm : ‖G_0‖ = 1)
    (hG_dir_lim : Tendsto (fun x : ℝ ↦ ‖G x‖⁻¹ • G x) (𝓝[>] 0) (𝓝 G_0)) :
    c = 0 ∧
    (projectedJumpMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (G 0)).restrict
      (Set.Ioi 0) = 0 ∧
    ∃ α : ℝ, 1 < α ∧ α < 2 ∧ ∃ σ : ℝ, 0 < σ ∧
      μ.restrict (Set.Ioi 0) =
        (ProbabilityTheory.alphaStableLevyMeasure α σ).restrict (Set.Ioi 0) := by
  let ν := volume.withDensity fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (g x)
  set S := surfaceDirectionSet g
  have hd1 : d - 1 + 1 = d := by omega
  have hS_closed : IsClosed S := by rw [← hG_reg]; exact isClosed_closure
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  let lam := (sphericalSurfaceMeasure d hd).restrict S
  have hlam_supp : lam.support = S :=
    support_restrict_sphericalSurfaceMeasure_eq_of_regularClosed hd hG_reg
  have hex_C : ∃ ξ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ξ₀ ∈ S ∧ ∫⁻ r in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (r ^ d * g (r • (ξ₀ : EuclideanSpace ℝ (Fin d)))) = ⊤ := by
    by_contra hall; push Not at hall
    have hemp : {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ξ ∈ S ∧ ∫⁻ r in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (r ^ d * g (r • (ξ : EuclideanSpace ℝ (Fin d)))) = ⊤} = ∅ := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact hall ξ
    rw [hemp, measure_empty] at hc_inf
    exact lt_irrefl 0 hc_inf
  obtain ⟨ξ_wit, hξ_wit_S, hξ_wit_top⟩ := hex_C
  have hunder_nn : ∀ r > 0, 0 ≤ lowerDirectionalEnvelope g S r := by
    intro r _
    refine le_csInf ⟨g (r • (ξ_wit : EuclideanSpace ℝ (Fin d))), ⟨ξ_wit, hξ_wit_S, rfl⟩⟩ ?_
    rintro _ ⟨ξ, _, rfl⟩
    exact hg_nn _
  have hover_nn : ∀ r > 0, 0 ≤ upperDirectionalEnvelope g S r := fun r hr ↦
    (hunder_nn r hr).trans ((lowerDirectionalEnvelope_le hg_nn hξ_wit_S r).trans
      (le_upperDirectionalEnvelope g (hbdd_dir r hr) hξ_wit_S))
  let γ_low : Measure ℝ := (volume.restrict (Set.Ioi 0)).withDensity
    fun r ↦ ENNReal.ofReal (lowerDirectionalEnvelope g S r * r ^ (d - 1))
  let Γ_high : Measure ℝ := (volume.restrict (Set.Ioi 0)).withDensity
    fun r ↦ ENNReal.ofReal (upperDirectionalEnvelope g S r * r ^ (d - 1))
  have hγ_low_zero : γ_low (Set.Iic 0) = 0 := by
    dsimp [γ_low]; refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi]; simp
  have hΓ_high_zero : Γ_high (Set.Iic 0) = 0 := by
    dsimp [Γ_high]; refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi]; simp
  have hmin_pow : ∀ r : ℝ, 0 ≤ r → min (r ^ 2) r * r ^ (d - 1) = min (r ^ d) (r ^ (d + 1)) := by
    intro r hr
    rcases le_total r 1 with hr1 | hr1
    · have h1 : min (r ^ 2) r = r ^ 2 := min_eq_left (by nlinarith)
      have h2 : min (r ^ d) (r ^ (d + 1)) = r ^ (d + 1) :=
        min_eq_right (pow_le_pow_of_le_one hr hr1 (by omega))
      rw [h1, h2, ← pow_add, show 2 + (d - 1) = d + 1 by omega]
    · have h1 : min (r ^ 2) r = r := min_eq_right (by nlinarith)
      have h2 : min (r ^ d) (r ^ (d + 1)) = r ^ d :=
        min_eq_left (pow_le_pow_right₀ hr1 (by omega))
      rw [h1, h2, mul_comm, ← pow_succ, hd1]
  have hΓ_high_int : IntegrableOn (fun r : ℝ ↦ min (r ^ 2) r) (Set.Ioi 0) Γ_high := by
    refine ⟨(measurable_id.pow_const 2 |>.min measurable_id).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    dsimp [Γ_high]
    rw [restrict_withDensity measurableSet_Ioi,
      Measure.restrict_restrict_of_subset Subset.rfl,
      lintegral_withDensity_eq_lintegral_mul (volume.restrict (Set.Ioi 0))
        (f := fun r ↦ ENNReal.ofReal (upperDirectionalEnvelope g S r * r ^ (d - 1)))
        (g := fun r ↦ ‖min (r ^ 2) r‖ₑ)
        ((hover_meas.mul (measurable_id.pow_const _)).ennreal_ofReal)
        (measurable_id.pow_const 2 |>.min measurable_id).eNorm]
    refine lt_of_le_of_lt ?_ hover_int.hasFiniteIntegral
    refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    simp only [Pi.mul_apply, Real.eNorm_eq_ofReal_abs]
    rw [abs_of_nonneg (le_min (sq_nonneg r) hr.le),
      abs_of_nonneg (mul_nonneg (le_min (pow_nonneg hr.le _) (pow_nonneg hr.le _)) (hover_nn r hr)),
      ← ENNReal.ofReal_mul (mul_nonneg (hover_nn r hr) (pow_nonneg hr.le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc upperDirectionalEnvelope g S r * r ^ (d - 1) * min (r ^ 2) r
        = (min (r ^ 2) r * r ^ (d - 1)) * upperDirectionalEnvelope g S r := by ring
      _ ≤ min (r ^ d) (r ^ (d + 1)) * upperDirectionalEnvelope g S r :=
          le_of_eq (by rw [hmin_pow r hr.le])
  have hγ_low_pos : 0 < ∫ r in Set.Ioi (0 : ℝ), min (r ^ 2) r ∂γ_low := by
    have heq : ∫ r in Set.Ioi (0 : ℝ), min (r ^ 2) r ∂γ_low =
        ∫ r in Set.Ioi (0 : ℝ), min (r ^ d) (r ^ (d + 1)) * lowerDirectionalEnvelope g S r := by
      dsimp [γ_low]
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
        (f := fun r ↦ ENNReal.ofReal (lowerDirectionalEnvelope g S r * r ^ (d - 1)))
        (s := Set.Ioi 0)
        ((hunder_meas.mul (measurable_id.pow_const _)).ennreal_ofReal)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Ioi,
        Measure.restrict_restrict_of_subset Subset.rfl]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [ENNReal.toReal_ofReal (mul_nonneg (hunder_nn r hr) (pow_nonneg hr.le _)), smul_eq_mul]
      calc lowerDirectionalEnvelope g S r * r ^ (d - 1) * min (r ^ 2) r
          = (min (r ^ 2) r * r ^ (d - 1)) * lowerDirectionalEnvelope g S r := by ring
        _ = min (r ^ d) (r ^ (d + 1)) * lowerDirectionalEnvelope g S r := by rw [hmin_pow r hr.le]
    rwa [heq]
  have hdom_supp : ∀ ξ ∈ lam.support, ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ioi 0 →
      γ_low A ≤ surfaceRadialMeasure g ξ A ∧ surfaceRadialMeasure g ξ A ≤ Γ_high A := by
    intro ξ hξ A hA hA_sub
    have hξ_S : ξ ∈ S := hlam_supp ▸ hξ
    dsimp [γ_low, Γ_high]
    simp only [surfaceRadialMeasure_def]
    rw [withDensity_apply _ hA, withDensity_apply _ hA, withDensity_apply _ hA,
      Measure.restrict_restrict_of_subset hA_sub]
    refine ⟨setLIntegral_mono' hA fun r hr ↦ ENNReal.ofReal_le_ofReal ?_,
      setLIntegral_mono' hA fun r hr ↦ ENNReal.ofReal_le_ofReal ?_⟩
    · exact mul_le_mul_of_nonneg_right (lowerDirectionalEnvelope_le hg_nn hξ_S r)
        (pow_nonneg (hA_sub hr).le _)
    · exact mul_le_mul_of_nonneg_right
        (le_upperDirectionalEnvelope g (hbdd_dir r (hA_sub hr)) hξ_S)
        (pow_nonneg (hA_sub hr).le _)
  have hsph : HasSphericalDecomposition ν lam (surfaceRadialMeasure g) := by
    refine ⟨by dsimp [lam]; infer_instance, fun ξ ↦ surfaceRadialMeasure_Iic_zero g ξ,
      fun ξ hξ ↦ ?_, fun h hh ↦ measurable_lintegral_surfaceRadialMeasure hg_meas hh,
      fun f hf ↦ lintegral_withDensity_sphericalSurfaceMeasure hd hg_meas hg_nn hS_meas
        Subset.rfl hf⟩
    have hξ_S : ξ ∈ S := hlam_supp ▸ hξ
    rw [surfaceRadialMeasure_def, withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict_of_subset Subset.rfl]
    exact hξ_S
  have hrad_supp : ∀ ξ ∈ lam.support, IsRadialLevyMeasure (surfaceRadialMeasure g ξ) := by
    intro ξ hξ
    refine ⟨surfaceRadialMeasure_Iic_zero g ξ,
      hΓ_high_int.mono_measure (Measure.le_iff.mpr fun A hA ↦ ?_)⟩
    have hdisj : Disjoint (A ∩ Set.Ioi 0) (A ∩ Set.Iic 0) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.2 h1.2
    rw [← Set.inter_union_compl A (Set.Ioi 0), Set.compl_Ioi,
      measure_union hdisj (hA.inter measurableSet_Iic),
      measure_union hdisj (hA.inter measurableSet_Iic),
      measure_mono_null Set.inter_subset_right (surfaceRadialMeasure_Iic_zero g ξ),
      measure_mono_null Set.inter_subset_right hΓ_high_zero, add_zero, add_zero]
    exact (hdom_supp ξ hξ _ (hA.inter measurableSet_Ioi) Set.inter_subset_right).2
  have hint_pow_eq (f : ℝ → ℝ) (hf_meas : Measurable f)
      (hf_nn : ∀ r > 0, 0 ≤ f r) (k : ℕ) (hk : d - 1 + k = d + k - 1) (A : Set ℝ)
      (hA : MeasurableSet A) (hA_sub : A ⊆ Set.Ioi 0) :
      ∫ r in A, r ^ k ∂((volume.restrict (Set.Ioi 0)).withDensity
        fun r ↦ ENNReal.ofReal (f r * r ^ (d - 1))) =
      ∫ r in A, r ^ (d + k - 1) * f r := by
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
      (f := fun r ↦ ENNReal.ofReal (f r * r ^ (d - 1))) (s := A)
      ((hf_meas.mul (measurable_id.pow_const _)).ennreal_ofReal)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ hA,
      Measure.restrict_restrict_of_subset hA_sub]
    refine setIntegral_congr_fun hA fun r hr ↦ ?_
    have hr_pos : 0 < r := hA_sub hr
    rw [ENNReal.toReal_ofReal (mul_nonneg (hf_nn r hr_pos) (pow_nonneg hr_pos.le _)), smul_eq_mul]
    calc f r * r ^ (d - 1) * r ^ k = (r ^ (d - 1) * r ^ k) * f r := by ring
      _ = r ^ (d + k - 1) * f r := by rw [← pow_add, hk]
  have hsmall_γ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ∫ r in Set.Ioc ε 1, r ∂γ_low ∧ 0 < ∫ r in Set.Ioc 1 ε⁻¹, r ^ 2 ∂γ_low := by
    filter_upwards [hsmall_pos, self_mem_nhdsWithin] with ε ⟨h1, h2⟩ (hε_pos : 0 < ε)
    have hε1 : Set.Ioc ε 1 ⊆ Set.Ioi 0 := fun _ h ↦ lt_trans hε_pos h.1
    have hε2 : Set.Ioc 1 ε⁻¹ ⊆ Set.Ioi 0 := fun _ h ↦ lt_trans zero_lt_one h.1
    refine ⟨?_, ?_⟩
    · rw [show (fun r : ℝ ↦ r) = (fun r : ℝ ↦ r ^ 1) by ext; simp,
        hint_pow_eq _ hunder_meas hunder_nn 1 (by omega) _ measurableSet_Ioc hε1]
      simpa using h1
    · rw [hint_pow_eq _ hunder_meas hunder_nn 2 (by omega) _ measurableSet_Ioc hε2]
      simpa using h2
  have hq0_γ : Filter.limsup
      (fun ε : ℝ ↦ ENNReal.ofReal ((∫ r in Set.Ioc ε 1, r ∂Γ_high) /
        (∫ r in Set.Ioc ε 1, r ∂γ_low)))
      (𝓝[>] 0) < ⊤ := by
    refine lt_of_le_of_lt (Filter.limsup_le_limsup ?_) hq0_top
    filter_upwards [self_mem_nhdsWithin] with ε (hε_pos : 0 < ε)
    have hε1 : Set.Ioc ε 1 ⊆ Set.Ioi 0 := fun _ h ↦ lt_trans hε_pos h.1
    rw [show (fun r : ℝ ↦ r) = (fun r : ℝ ↦ r ^ 1) by ext; simp,
      hint_pow_eq _ hover_meas hover_nn 1 (by omega) _ measurableSet_Ioc hε1,
      hint_pow_eq _ hunder_meas hunder_nn 1 (by omega) _ measurableSet_Ioc hε1]
    simp
  have hqinf_γ : Filter.limsup
      (fun ε : ℝ ↦ ENNReal.ofReal ((∫ r in Set.Ioc 1 ε⁻¹, r ^ 2 ∂Γ_high) /
        (∫ r in Set.Ioc 1 ε⁻¹, r ^ 2 ∂γ_low)))
      (𝓝[>] 0) < ⊤ := by
    refine lt_of_le_of_lt (Filter.limsup_le_limsup ?_) hqinf_top
    filter_upwards [self_mem_nhdsWithin] with ε (hε_pos : 0 < ε)
    have hε2 : Set.Ioc 1 ε⁻¹ ⊆ Set.Ioi 0 := fun _ h ↦ lt_trans zero_lt_one h.1
    rw [hint_pow_eq _ hover_meas hover_nn 2 (by omega) _ measurableSet_Ioc hε2,
      hint_pow_eq _ hunder_meas hunder_nn 2 (by omega) _ measurableSet_Ioc hε2]
    simp
  obtain ⟨K, hcomp⟩ := radialLaplace_comparability_of_envelope_measures
    hγ_low_zero hΓ_high_zero hdom_supp hγ_low_pos hΓ_high_int hsmall_γ hq0_γ hqinf_γ
  have hξ_wit_inf : ξ_wit ∈ infiniteVariationDirections lam (surfaceRadialMeasure g) :=
    ⟨hlam_supp.symm ▸ hξ_wit_S,
      (setLIntegral_Ioc_surfaceRadialMeasure_eq_top_iff hd hg_meas hg_nn ξ_wit).mpr hξ_wit_top⟩
  have hΓ_eq_S : infiniteVariationDirections lam (surfaceRadialMeasure g) = S :=
    (infiniteVariationDirections_eq_support_of_nonempty hrad_supp hcomp ⟨ξ_wit, hξ_wit_inf⟩).trans
      hlam_supp
  have hspan_inf : Submodule.span ℝ
      ((↑) '' infiniteVariationDirections lam (surfaceRadialMeasure g) :
        Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
    rw [hΓ_eq_S]; exact hb_span
  exact reducibility_of_spherical_infiniteVariation
    hν hgen hsph hrad_supp hcomp hspan_inf hG_cont hG_0_norm hG_dir_lim

end Papers.arxiv_2407_21425

