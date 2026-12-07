module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Sanjeev Kulkarni, H. Vincent
   Poor, Taposh Banerjee, Vahid Tarokh, "Asymptotically Optimal Change Detection for
   Unnormalized Pre- and Post-Change Distributions", arXiv:2410.14615 (v2),
   https://arxiv.org/abs/2410.14615. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14615.Defs
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Basic

import PaperLib.Statistics.Sequential.Ville
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.ProductMeasure

/-!
# False Alarm Analysis for LPA-CUSUM

This module formalizes the false-alarm analysis of Adibi et al., *Asymptotically Optimal Change
Detection for Unnormalized Pre- and Post-Change Distributions* (`arXiv:2410.14615v2`, Section 5.1
and Appendices A–C), under standard Lean axioms:

- Maximal inequality for nonnegative discrete-time supermartingales (Ville's inequality, both
  0-indexed and 1-indexed forms).
- Jensen inequality bound comparing the moment generating function of the empirical oracle
  average `oracleAverage` to that of a single oracle draw.
- Existence of a strictly positive scaling parameter `γ > 0` achieving unit-or-less exponential
  increment expectation under the pre-change law, and transfer from a single oracle draw to the
  averaged oracle increment `lpaIncrement`.
- Average run length (ARL) lower bounds for the LPA-CUSUM stopping time at a general positive
  threshold `b > 0` (`exp b ≤ E₀[τ]`) and at the logarithmic threshold `b = log h` for `h > 1`
  (`h ≤ E₀[τ]`).
- Genuine non-degenerate Bernoulli counterexamples at `h = 1` and `h = 2 > 1` disproving the
  literal claim `E₀[τ] ≥ exp h` when `τ` uses threshold `log h`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory InformationTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2410_14615

/-! ### Supermartingale maximal inequality -/

section SupermartingaleMaximal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Finite-horizon Ville maximal inequality for a nonnegative discrete-time supermartingale
indexed from `0` to `n`. -/
theorem supermartingale_max_prob_le_zero {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : Supermartingale X ℱ P) (hnn : ∀ k, 0 ≤ᵐ[P] X k)
    (n : ℕ) {c : ℝ} (hc : 0 < c) :
    P.real {ω | ∃ k ≤ n, c ≤ X k ω} ≤ (∫ ω, X 0 ω ∂P) / c := by
  refine (measureReal_mono ?_).trans (hX.measureReal_exists_ge_le_div hnn hc)
  rintro ω ⟨k, _, hk⟩
  exact ⟨k, hk⟩

/-- Finite-horizon maximal inequality for a nonnegative discrete-time supermartingale over
indices `1 ≤ k ≤ n`. -/
theorem supermartingale_max_prob_le {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : Supermartingale X ℱ P) (hnn : ∀ k, 0 ≤ᵐ[P] X k)
    (n : ℕ) {c : ℝ} (hc : 0 < c) :
    P.real {ω | ∃ k ∈ Finset.Icc 1 n, c ≤ X k ω} ≤ (∫ ω, X 1 ω ∂P) / c := by
  let ℱ' : Filtration ℕ mΩ :=
    { seq := fun k ↦ ℱ (k + 1)
      mono' := fun _ _ hij ↦ ℱ.mono (Nat.add_le_add_right hij 1)
      le' := fun k ↦ ℱ.le (k + 1) }
  let X' : ℕ → Ω → ℝ := fun k ↦ X (k + 1)
  have hX' : Supermartingale X' ℱ' P :=
    ⟨fun k ↦ hX.1 (k + 1),
      fun _ _ hij ↦ hX.2.1 _ _ (Nat.add_le_add_right hij 1),
      fun k ↦ hX.2.2 (k + 1)⟩
  have hnn' : ∀ k, 0 ≤ᵐ[P] X' k := fun k ↦ hnn (k + 1)
  refine (measureReal_mono ?_).trans (hX'.measureReal_exists_ge_le_div hnn' hc)
  rintro ω ⟨k, hk, hck⟩
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  refine ⟨k - 1, ?_⟩
  simpa [X', Nat.sub_add_cancel hk1] using hck

/-- Finite-horizon maximal inequality expressed via `Finset.sup'` over `1 ≤ k ≤ n`. -/
theorem supermartingale_sup'_prob_le {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : Supermartingale X ℱ P) (hnn : ∀ k, 0 ≤ᵐ[P] X k)
    {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun k ↦ X k ω)} ≤
      (∫ ω, X 1 ω ∂P) / c := by
  have heq : {ω | c ≤ (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun k ↦ X k ω)} =
      {ω | ∃ k ∈ Finset.Icc 1 n, c ≤ X k ω} := by
    ext ω
    simp [Finset.le_sup'_iff]
  rw [heq]
  exact supermartingale_max_prob_le hX hnn n hc

end SupermartingaleMaximal

/-! ### Exponential moment bound for empirical oracle averages -/

section OracleAverageJensen

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma exp_div_nat_le_one_add_exp {i : ℕ} (hi : 1 ≤ i) (u : ℝ) :
    Real.exp (u / (i : ℝ)) ≤ 1 + Real.exp u := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hi_one : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi
  rcases le_or_gt u 0 with hu | hu
  · have hdiv : u / (i : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu hi_pos.le
    calc Real.exp (u / (i : ℝ)) ≤ Real.exp 0 := Real.exp_le_exp.mpr hdiv
      _ = 1 := Real.exp_zero
      _ ≤ 1 + Real.exp u := le_add_of_nonneg_right (Real.exp_pos u).le
  · have hdiv : u / (i : ℝ) ≤ u := div_le_self hu.le hi_one
    calc Real.exp (u / (i : ℝ)) ≤ Real.exp u := Real.exp_le_exp.mpr hdiv
      _ ≤ 1 + Real.exp u := le_add_of_nonneg_left zero_le_one

/-- For i.i.d. oracle draws `Y 0 n, ..., Y (i - 1) n` distributed as `Y₀`, the exponential moment
of the empirical average `oracleAverage Y i n` is bounded above by the exponential moment of
`Y₀`. -/
theorem exp_oracleAverage_le {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {Y : ℕ → ℕ → Ω → ℝ} {Y₀ : Ω → ℝ} {i n : ℕ} (hi : 1 ≤ i) (γ : ℝ)
    (hY_indep : iIndepFun (fun k : Fin i ↦ Y k n) P₀)
    (hY_ident : ∀ k : Fin i, IdentDistrib (Y k n) Y₀ P₀ P₀)
    (hY₀_int : Integrable (fun ω ↦ Real.exp (γ * Y₀ ω)) P₀) :
    ∫ ω, Real.exp (γ * oracleAverage Y i n ω) ∂P₀ ≤
      ∫ ω, Real.exp (γ * Y₀ ω) ∂P₀ := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hY₀_meas : AEMeasurable Y₀ P₀ := (hY_ident ⟨0, hi⟩).aemeasurable_snd
  have hY_meas : ∀ k : Fin i, AEMeasurable (Y k n) P₀ := fun k ↦
    (hY_ident k).aemeasurable_fst
  have hlhs : ∫ ω, Real.exp (γ * oracleAverage Y i n ω) ∂P₀ =
      (∫ ω, Real.exp ((γ / (i : ℝ)) * Y₀ ω) ∂P₀) ^ i := by
    have hfun : (fun ω ↦ Real.exp (γ * oracleAverage Y i n ω)) =
        fun ω ↦ Real.exp ((γ / (i : ℝ)) * (∑ k : Fin i, Y k n ω)) := by
      ext ω
      rw [oracleAverage_apply, Fin.sum_univ_eq_sum_range (fun k ↦ Y k n ω) i]
      congr 1
      ring
    rw [hfun]
    change mgf (fun ω ↦ ∑ k : Fin i, Y k n ω) P₀ (γ / (i : ℝ)) = _
    have hsum : (fun ω ↦ ∑ k : Fin i, Y k n ω) = ∑ k ∈ (Finset.univ : Finset (Fin i)), Y k n := by
      ext ω
      simp
    rw [hsum, hY_indep.mgf_sum₀ hY_meas Finset.univ]
    have hprod : ∏ k : Fin i, mgf (Y k n) P₀ (γ / (i : ℝ)) =
        ∏ _k : Fin i, mgf Y₀ P₀ (γ / (i : ℝ)) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [mgf, mgf]
      exact ((hY_ident k).comp
        (Real.continuous_exp.measurable.comp (measurable_const_mul _))).integral_eq
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [hlhs]
  set U : Ω → ℝ := fun ω ↦ Real.exp ((γ / (i : ℝ)) * Y₀ ω)
  have hU_int : Integrable U P₀ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hY₀_int) ?_ ?_
    · exact (hY₀_meas.const_mul (γ / (i : ℝ))).exp.aestronglyMeasurable
    · refine Eventually.of_forall fun ω ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have harg : (γ / (i : ℝ)) * Y₀ ω = (γ * Y₀ ω) / (i : ℝ) := by ring
      change Real.exp ((γ / (i : ℝ)) * Y₀ ω) ≤ 1 + Real.exp (γ * Y₀ ω)
      rw [harg]
      exact exp_div_nat_le_one_add_exp hi (γ * Y₀ ω)
  have hUpow_eq : (fun ω ↦ U ω ^ i) = fun ω ↦ Real.exp (γ * Y₀ ω) := by
    ext ω
    simp only [U, ← Real.exp_nat_mul]
    congr 1
    field_simp [hi_pos.ne']
  have hUpow_int : Integrable (fun ω ↦ U ω ^ i) P₀ := by
    rw [hUpow_eq]
    exact hY₀_int
  have hjensen := (convexOn_pow i).map_integral_le (continuous_pow i).continuousOn isClosed_Ici
    (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le) hU_int hUpow_int
  calc (∫ ω, U ω ∂P₀) ^ i ≤ ∫ ω, U ω ^ i ∂P₀ := hjensen
    _ = ∫ ω, Real.exp (γ * Y₀ ω) ∂P₀ := by rw [hUpow_eq]

end OracleAverageJensen

/-! ### Existence of a valid scaling parameter `γ > 0` -/

section GoodGamma

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]

private lemma exp_t_mul_le_one_add_exp {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u : ℝ) :
    Real.exp (t * u) ≤ 1 + Real.exp u := by
  rcases le_or_gt u 0 with hu | hu
  · calc Real.exp (t * u) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos ht0 hu)
      _ = 1 := Real.exp_zero
      _ ≤ 1 + Real.exp u := le_add_of_nonneg_right (Real.exp_pos u).le
  · calc Real.exp (t * u) ≤ Real.exp (1 * u) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht1 hu.le)
      _ = Real.exp u := by rw [one_mul]
      _ ≤ 1 + Real.exp u := le_add_of_nonneg_left zero_le_one

private lemma norm_exp_sub_one_div_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (u : ℝ) :
    ‖(Real.exp (t * u) - 1) / t‖ ≤ |u| + Real.exp u := by
  rw [Real.norm_eq_abs]
  rcases le_or_gt u 0 with hu | hu
  · have hnonpos : (Real.exp (t * u) - 1) / t ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ ht0.le
      linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht0.le hu)]
    have hlow : u ≤ (Real.exp (t * u) - 1) / t := by
      rw [le_div_iff₀ ht0]
      linarith [Real.add_one_le_exp (t * u)]
    rw [abs_of_nonpos hnonpos, abs_of_nonpos hu]
    linarith [Real.exp_pos u]
  · have hnonneg : 0 ≤ (Real.exp (t * u) - 1) / t := by
      refine div_nonneg ?_ ht0.le
      linarith [Real.one_le_exp (mul_nonneg ht0.le hu.le)]
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ u)
      (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have hhigh : (Real.exp (t * u) - 1) / t ≤ Real.exp u := by
      rw [div_le_iff₀ ht0]
      linarith
    rw [abs_of_nonneg hnonneg, abs_of_pos hu]
    linarith

private lemma integrableExpSet_sub_const (Y₀ : Ω → ℝ) (Q₀ : Measure Ω) (c : ℝ) :
    integrableExpSet (fun ω ↦ Y₀ ω - c) Q₀ = integrableExpSet Y₀ Q₀ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq]
  have hfun : (fun ω ↦ Real.exp (t * (Y₀ ω - c))) =
      fun ω ↦ Real.exp (-(t * c)) * Real.exp (t * Y₀ ω) := by
    ext ω
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_pos _).ne') _

private lemma hasDerivWithinAt_mgf_logDensityRatio {μ : Measure 𝒳} [SigmaFinite μ]
    {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    (hkl_fin : klDiv (normalizedMeasure μ p₀Tilde) (normalizedMeasure μ p₁Tilde) ≠ ⊤) :
    HasDerivWithinAt
      (mgf (fun x ↦ Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x))
        (normalizedMeasure μ p₀Tilde))
      (-(klDiv (normalizedMeasure μ p₀Tilde) (normalizedMeasure μ p₁Tilde)).toReal)
      (Set.Ici 0) 0 := by
  set P₀ := normalizedMeasure μ p₀Tilde
  set P₁ := normalizedMeasure μ p₁Tilde
  set L : 𝒳 → ℝ :=
    fun x ↦ Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x)
  have : IsProbabilityMeasure P₀ :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_normalizedMeasure hp₁_int (hp₁_pos.mono fun _ h ↦ h.le) hZ₁
  have hP₀_ac_μ : P₀ ≪ μ := normalizedMeasure_absolutelyContinuous μ p₀Tilde
  have hP₀_ac_P₁ : P₀ ≪ P₁ :=
    normalizedMeasure_absolutelyContinuous_normalizedMeasure hp₁_int.aemeasurable hp₁_pos hZ₁
  have hp₀_pos_P₀ : ∀ᵐ x ∂P₀, 0 < p₀Tilde x := hP₀_ac_μ hp₀_pos
  have hp₁_pos_P₀ : ∀ᵐ x ∂P₀, 0 < p₁Tilde x := hP₀_ac_μ hp₁_pos
  have hL_eq : L = fun x ↦ Real.log ((p₁Tilde x / partitionFn μ p₁Tilde) /
      (p₀Tilde x / partitionFn μ p₀Tilde)) := by
    ext x
    simp [L, normalizedDensity_apply]
  have hL_meas_μ : AEMeasurable L μ := by
    rw [hL_eq]
    exact ((hp₁_int.aemeasurable.div_const _).div (hp₀_int.aemeasurable.div_const _)).log
  have hL_meas : AEMeasurable L P₀ := hL_meas_μ.mono_ac hP₀_ac_μ
  have hllr_int : Integrable (llr P₀ P₁) P₀ := by
    by_contra hnot
    exact hkl_fin (klDiv_eq_top_iff.mpr fun _ ↦ hnot)
  have hrn := rnDeriv_normalizedMeasure hp₁_int.aemeasurable hp₀_int.aemeasurable hp₁_pos hZ₁
  have hL_eq_neg_llr : L =ᵐ[P₀] fun x ↦ -(llr P₀ P₁ x) := by
    filter_upwards [hP₀_ac_μ hrn, hp₀_pos_P₀, hp₁_pos_P₀] with x hrx h0 h1
    have h0' : 0 < normalizedDensity μ p₀Tilde x := by
      rw [normalizedDensity_apply]; exact div_pos h0 hZ₀
    have h1' : 0 < normalizedDensity μ p₁Tilde x := by
      rw [normalizedDensity_apply]; exact div_pos h1 hZ₁
    dsimp only [L, P₀, P₁]
    rw [llr_def]
    dsimp only
    rw [hrx, ENNReal.toReal_ofReal (div_pos h0' h1').le, ← Real.log_inv, inv_div]
  have hL_int : Integrable L P₀ := hllr_int.neg.congr hL_eq_neg_llr.symm
  have hexpL_int : Integrable (fun x ↦ Real.exp (L x)) P₀ := by
    have hratio_eq : (fun x ↦ Real.exp (L x)) =ᵐ[P₀]
        fun x ↦ normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x := by
      filter_upwards [hp₀_pos_P₀, hp₁_pos_P₀] with x h0 h1
      have h0' : 0 < normalizedDensity μ p₀Tilde x := by
        rw [normalizedDensity_apply]; exact div_pos h0 hZ₀
      have h1' : 0 < normalizedDensity μ p₁Tilde x := by
        rw [normalizedDensity_apply]; exact div_pos h1 hZ₁
      exact Real.exp_log (div_pos h1' h0')
    refine Integrable.congr ?_ hratio_eq.symm
    dsimp only [P₀]
    rw [normalizedMeasure_def]
    have hm_dens : AEMeasurable (fun x ↦ ENNReal.ofReal (normalizedDensity μ p₀Tilde x)) μ := by
      simp_rw [normalizedDensity_apply]
      exact (hp₀_int.aemeasurable.div_const _).ennreal_ofReal
    rw [integrable_withDensity_iff_integrable_smul₀' hm_dens
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hsmul_eq : (fun x ↦ (ENNReal.ofReal (normalizedDensity μ p₀Tilde x)).toReal •
        (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x)) =ᵐ[μ]
        fun x ↦ p₁Tilde x / partitionFn μ p₁Tilde := by
      filter_upwards [hp₀_pos] with x h0
      have h0' : 0 < normalizedDensity μ p₀Tilde x := by
        rw [normalizedDensity_apply]; exact div_pos h0 hZ₀
      rw [ENNReal.toReal_ofReal h0'.le, smul_eq_mul, mul_div_cancel₀ _ h0'.ne',
        normalizedDensity_apply]
    exact (hp₁_int.div_const (partitionFn μ p₁Tilde)).congr hsmul_eq.symm
  have hint_L : ∫ x, L x ∂P₀ = -(klDiv P₀ P₁).toReal := by
    have hkl := toReal_klDiv_normalizedMeasure hp₁_int hp₀_int hp₁_pos hp₀_pos hZ₁ hZ₀
    rw [hkl, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hp₀_pos_P₀, hp₁_pos_P₀] with x _ _
    simp only [L]
    rw [← Real.log_inv, inv_div]
  rw [← hint_L]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hnhds_eq : 𝓝[Set.Ici (0 : ℝ) \ {0}] (0 : ℝ) = 𝓝[>] (0 : ℝ) := by
    congr 1
    ext x
    simp [lt_iff_le_and_ne, eq_comm]
  rw [hnhds_eq]
  have hF_meas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ (Real.exp (t * L x) - 1) / t) P₀ := by
    refine Eventually.of_forall fun t ↦ ?_
    exact (((hL_meas.const_mul t).exp.sub aemeasurable_const).div_const t).aestronglyMeasurable
  have hbound_int : Integrable (fun x ↦ |L x| + Real.exp (L x)) P₀ :=
    hL_int.abs.add hexpL_int
  have hIoc_mem : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT zero_lt_one
  have hF_bound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ x ∂P₀, ‖(Real.exp (t * L x) - 1) / t‖ ≤ |L x| + Real.exp (L x) := by
    filter_upwards [hIoc_mem] with t ⟨ht0, ht1⟩
    exact Eventually.of_forall fun x ↦ norm_exp_sub_one_div_le ht0 ht1 (L x)
  have hF_lim : ∀ᵐ x ∂P₀,
      Tendsto (fun t : ℝ ↦ (Real.exp (t * L x) - 1) / t) (𝓝[>] (0 : ℝ)) (𝓝 (L x)) := by
    refine Eventually.of_forall fun x ↦ ?_
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (t * L x)) (L x) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * L x) (L x) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (L x)
      simpa using h1.exp
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t ht ↦ ne_of_gt ht
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono (0 : ℝ) hsub)
    have hseq : slope (fun t : ℝ ↦ Real.exp (t * L x)) 0 =
        fun t : ℝ ↦ (Real.exp (t * L x) - 1) / t := by
      ext t
      simp [slope_def_field]
    rwa [hseq] at hslope
  have htend := tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ |L x| + Real.exp (L x)) hF_meas hF_bound hbound_int hF_lim
  refine htend.congr' ?_
  filter_upwards [hIoc_mem] with t ⟨ht0, ht1⟩
  have hexpt_int : Integrable (fun x ↦ Real.exp (t * L x)) P₀ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hexpL_int) ?_ ?_
    · exact (hL_meas.const_mul t).exp.aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact exp_t_mul_le_one_add_exp ht0.le ht1 (L x)
  rw [slope_def_field, sub_zero, mgf_zero, mgf]
  rw [integral_div, integral_sub hexpt_int (integrable_const (1 : ℝ)), integral_const,
    probReal_univ, one_smul]

/-- Existence of a strictly positive scaling parameter `γ > 0` achieving
`E₀[exp(γ * log(p̃₁(X_n)/p̃₀(X_n)) + γ * Y₀)] ≤ 1` simultaneously for all `n`, together with
`Integrable (fun ω ↦ exp(γ * Y₀ ω)) Q₀`. -/
theorem exists_pos_gamma_exp_unnormalizedLogRatio_add_le_one {μ : Measure 𝒳} [SigmaFinite μ]
    {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    (hne : normalizedMeasure μ p₀Tilde ≠ normalizedMeasure μ p₁Tilde)
    (hkl_fin : klDiv (normalizedMeasure μ p₀Tilde) (normalizedMeasure μ p₁Tilde) ≠ ⊤)
    {Q₀ : Measure Ω} [IsProbabilityMeasure Q₀]
    {X : ℕ → Ω → 𝒳} {Y₀ : Ω → ℝ}
    (hX_law : ∀ n, HasLaw (X n) (normalizedMeasure μ p₀Tilde) Q₀)
    (hXY_indep : ∀ n, IndepFun (X n) Y₀ Q₀)
    (hY_mean : ∫ ω, Y₀ ω ∂Q₀ = Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde))
    (hY_mgf : (0 : ℝ) ∈ interior (integrableExpSet
      (fun ω ↦ Y₀ ω - Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)) Q₀)) :
    ∃ γ > 0, Integrable (fun ω ↦ Real.exp (γ * Y₀ ω)) Q₀ ∧
      ∀ n, ∫ ω, Real.exp (γ * unnormalizedLogRatio p₀Tilde p₁Tilde (X n ω) + γ * Y₀ ω) ∂Q₀ ≤ 1 := by
  set P₀ := normalizedMeasure μ p₀Tilde
  set P₁ := normalizedMeasure μ p₁Tilde
  set c := Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)
  set L : 𝒳 → ℝ :=
    fun x ↦ Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x)
  set Yt : Ω → ℝ := fun ω ↦ Y₀ ω - c
  have : IsProbabilityMeasure P₀ :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_normalizedMeasure hp₁_int (hp₁_pos.mono fun _ h ↦ h.le) hZ₁
  have hP₀_ac_μ : P₀ ≪ μ := normalizedMeasure_absolutelyContinuous μ p₀Tilde
  have hL_eq : L = fun x ↦ Real.log ((p₁Tilde x / partitionFn μ p₁Tilde) /
      (p₀Tilde x / partitionFn μ p₀Tilde)) := by
    ext x
    simp [L, normalizedDensity_apply]
  have hL_meas : AEMeasurable L P₀ := by
    rw [hL_eq]
    exact (((hp₁_int.aemeasurable.div_const _).div
      (hp₀_int.aemeasurable.div_const _)).log).mono_ac hP₀_ac_μ
  have hY₀_mgf : (0 : ℝ) ∈ interior (integrableExpSet Y₀ Q₀) := by
    rwa [integrableExpSet_sub_const] at hY_mgf
  have hY₀_int : Integrable Y₀ Q₀ := integrable_of_mem_interior_integrableExpSet hY₀_mgf
  have hYt_int : Integrable Yt Q₀ := hY₀_int.sub (integrable_const c)
  have hdL : HasDerivWithinAt (mgf L P₀) (-(klDiv P₀ P₁).toReal) (Set.Ici 0) 0 :=
    hasDerivWithinAt_mgf_logDensityRatio hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hkl_fin
  have hdY : HasDerivWithinAt (mgf Yt Q₀) 0 (Set.Ici 0) 0 := by
    have hd := (hasDerivAt_mgf hY_mgf).hasDerivWithinAt (s := Set.Ici (0 : ℝ))
    have hmean : ∫ ω, Yt ω * Real.exp (0 * Yt ω) ∂Q₀ = 0 := by
      simp only [zero_mul, Real.exp_zero, mul_one, Yt]
      rw [integral_sub hY₀_int (integrable_const c), hY_mean, integral_const, probReal_univ,
        one_smul, sub_self]
    simpa only [hmean] using hd
  have hprod_deriv : HasDerivWithinAt (fun t ↦ mgf L P₀ t * mgf Yt Q₀ t)
      (-(klDiv P₀ P₁).toReal) (Set.Ici 0) 0 := by
    have h := hdL.mul hdY
    simp only [mgf_zero, mul_one, mul_zero, add_zero] at h
    exact h
  have hkl_pos : 0 < (klDiv P₀ P₁).toReal := by
    have hne0 : klDiv P₀ P₁ ≠ 0 := by
      intro h0
      exact hne (klDiv_eq_zero_iff.mp h0)
    exact ENNReal.toReal_pos hne0 hkl_fin
  have hslope : Tendsto (fun t : ℝ ↦ (mgf L P₀ t * mgf Yt Q₀ t - 1) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(klDiv P₀ P₁).toReal)) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp hprod_deriv
    have hnhds : 𝓝[Set.Ici (0 : ℝ) \ {0}] (0 : ℝ) = 𝓝[>] (0 : ℝ) := by
      congr 1; ext x; simp [lt_iff_le_and_ne, eq_comm]
    rw [hnhds] at hs
    have hseq : slope (fun t : ℝ ↦ mgf L P₀ t * mgf Yt Q₀ t) 0 =
        fun t : ℝ ↦ (mgf L P₀ t * mgf Yt Q₀ t - 1) / t := by
      ext t
      simp [slope_def_field]
    rwa [hseq] at hs
  have hev_lt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (mgf L P₀ t * mgf Yt Q₀ t - 1) / t < 0 :=
    hslope.eventually_lt_const (neg_lt_zero.mpr hkl_pos)
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ integrableExpSet Y₀ Q₀ :=
    nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hY₀_mgf)
  obtain ⟨γ, hγ_lt, hγ_pos, hγ_int⟩ := (hev_lt.and (hev_pos.and hev_mem)).exists
  have hprod_le : mgf L P₀ γ * mgf Yt Q₀ γ ≤ 1 := by
    have hneg : mgf L P₀ γ * mgf Yt Q₀ γ - 1 < 0 := by
      rwa [div_lt_iff₀ hγ_pos, zero_mul] at hγ_lt
    linarith
  refine ⟨γ, hγ_pos, hγ_int, fun n ↦ ?_⟩
  set L_mk : 𝒳 → ℝ := hL_meas.mk L
  have hL_mk_meas : Measurable L_mk := hL_meas.measurable_mk
  have hL_mk_ae : L =ᵐ[P₀] L_mk := hL_meas.ae_eq_mk
  have hXn_map : Q₀.map (X n) = P₀ := (hX_law n).map_eq
  have hXn_meas : AEMeasurable (X n) Q₀ := (hX_law n).aemeasurable
  have hp₀_pos_n : ∀ᵐ ω ∂Q₀, 0 < p₀Tilde (X n ω) :=
    ae_of_ae_map hXn_meas (by rw [hXn_map]; exact hP₀_ac_μ hp₀_pos)
  have hp₁_pos_n : ∀ᵐ ω ∂Q₀, 0 < p₁Tilde (X n ω) :=
    ae_of_ae_map hXn_meas (by rw [hXn_map]; exact hP₀_ac_μ hp₁_pos)
  have hL_mk_n : ∀ᵐ ω ∂Q₀, L (X n ω) = L_mk (X n ω) :=
    ae_of_ae_map hXn_meas (by rw [hXn_map]; exact hL_mk_ae)
  have hint_eq : ∫ ω, Real.exp (γ * unnormalizedLogRatio p₀Tilde p₁Tilde (X n ω) + γ * Y₀ ω) ∂Q₀ =
      mgf (L_mk ∘ X n + Yt) Q₀ γ := by
    rw [mgf]
    refine integral_congr_ae ?_
    filter_upwards [hp₀_pos_n, hp₁_pos_n, hL_mk_n] with ω h0 h1 hmk
    simp only [Pi.add_apply, Function.comp_apply, Yt]
    rw [← hmk]
    congr 1
    have hadd := unnormalizedLogRatio_add_log_ratio_eq_normalized h0 h1 hZ₀ hZ₁
    dsimp only [L, c]
    rw [← hadd]
    ring
  rw [hint_eq]
  have hind : IndepFun (L_mk ∘ X n) Yt Q₀ :=
    (hXY_indep n).comp hL_mk_meas (measurable_id.sub_const c)
  have hLmkXn_meas : AEStronglyMeasurable (L_mk ∘ X n) Q₀ :=
    (hL_mk_meas.comp_aemeasurable hXn_meas).aestronglyMeasurable
  rw [hind.mgf_add' hLmkXn_meas hYt_int.aestronglyMeasurable]
  have hmgf_Xn : mgf (L_mk ∘ X n) Q₀ γ = mgf L P₀ γ := by
    rw [mgf, mgf]
    have hsm : AEStronglyMeasurable (fun x : 𝒳 ↦ Real.exp (γ * L_mk x)) (Q₀.map (X n)) :=
      (Real.continuous_exp.measurable.comp
        ((measurable_const_mul γ).comp hL_mk_meas)).aestronglyMeasurable
    have hmap := integral_map hXn_meas hsm
    rw [hXn_map] at hmap
    dsimp only [Function.comp_apply]
    rw [← hmap]
    refine integral_congr_ae ?_
    filter_upwards [hL_mk_ae] with x hx
    rw [hx]
  rw [hmgf_Xn]
  exact hprod_le

omit [MeasurableSpace 𝒳] in
/-- Transfer of the unit exponential-moment bound from a single oracle draw `Y₀` to the empirical
oracle average `oracleAverage Y i n` in `lpaIncrement`. -/
theorem exp_lpaIncrement_le_one_of_exp_oracle_le_one
    {p₀Tilde p₁Tilde : 𝒳 → ℝ} {Q₀ : Measure Ω} [IsProbabilityMeasure Q₀]
    {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {Y₀ : Ω → ℝ} {γ : ℝ} {i n : ℕ}
    (hi : 1 ≤ i)
    (hX_meas : AEMeasurable (fun ω ↦ unnormalizedLogRatio p₀Tilde p₁Tilde (X n ω)) Q₀)
    (hY_indep : iIndepFun (fun k : Fin i ↦ Y k n) Q₀)
    (hY_ident : ∀ k : Fin i, IdentDistrib (Y k n) Y₀ Q₀ Q₀)
    (hY₀_int : Integrable (fun ω ↦ Real.exp (γ * Y₀ ω)) Q₀)
    (hXT_indep :
      IndepFun (fun ω ↦ unnormalizedLogRatio p₀Tilde p₁Tilde (X n ω)) (oracleAverage Y i n) Q₀)
    (hXY₀_indep :
      IndepFun (fun ω ↦ unnormalizedLogRatio p₀Tilde p₁Tilde (X n ω)) Y₀ Q₀)
    (hbound :
      ∫ ω, Real.exp (γ * unnormalizedLogRatio p₀Tilde p₁Tilde (X n ω) + γ * Y₀ ω) ∂Q₀ ≤ 1) :
    ∫ ω, Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω) ∂Q₀ ≤ 1 := by
  set U : Ω → ℝ := fun ω ↦ unnormalizedLogRatio p₀Tilde p₁Tilde (X n ω)
  have hY₀_meas : AEMeasurable Y₀ Q₀ := (hY_ident ⟨0, hi⟩).aemeasurable_snd
  have hT_meas : AEMeasurable (oracleAverage Y i n) Q₀ := by
    have heq : oracleAverage Y i n = fun ω ↦ (∑ k : Fin i, Y k n ω) / (i : ℝ) := by
      ext ω
      rw [oracleAverage_apply, Fin.sum_univ_eq_sum_range (fun k ↦ Y k n ω) i]
    rw [heq]
    have hsum_m : AEMeasurable (fun ω ↦ ∑ k : Fin i, Y k n ω) Q₀ :=
      Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin i))
        (f := fun (k : Fin i) ω ↦ Y k n ω) fun k _ ↦
        (hY_ident k).aemeasurable_fst
    exact hsum_m.div_const _
  have hlhs : ∫ ω, Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω) ∂Q₀ =
      mgf (U + oracleAverage Y i n) Q₀ γ := by
    rw [mgf]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [lpaIncrement_apply, Pi.add_apply, U]
    congr 1
    ring
  have hrhs : ∫ ω, Real.exp (γ * U ω + γ * Y₀ ω) ∂Q₀ = mgf (U + Y₀) Q₀ γ := by
    rw [mgf]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply]
    congr 1
    ring
  rw [hlhs, hXT_indep.mgf_add' hX_meas.aestronglyMeasurable hT_meas.aestronglyMeasurable]
  calc mgf U Q₀ γ * mgf (oracleAverage Y i n) Q₀ γ
      ≤ mgf U Q₀ γ * mgf Y₀ Q₀ γ := by
        refine mul_le_mul_of_nonneg_left ?_ ?_
        · exact exp_oracleAverage_le hi γ hY_indep hY_ident hY₀_int
        · exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
    _ = mgf (U + Y₀) Q₀ γ :=
        (hXY₀_indep.mgf_add' hX_meas.aestronglyMeasurable hY₀_meas.aestronglyMeasurable).symm
    _ = ∫ ω, Real.exp (γ * U ω + γ * Y₀ ω) ∂Q₀ := hrhs.symm
    _ ≤ 1 := hbound

/-- Combined existence of a scaling parameter `γ > 0` satisfying both the single-oracle and
averaged-oracle exponential moment bounds for all time steps `n`. -/
theorem exists_pos_gamma_exp_lpaIncrement_le_one {μ : Measure 𝒳} [SigmaFinite μ]
    {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    (hne : normalizedMeasure μ p₀Tilde ≠ normalizedMeasure μ p₁Tilde)
    (hkl_fin : klDiv (normalizedMeasure μ p₀Tilde) (normalizedMeasure μ p₁Tilde) ≠ ⊤)
    {Q₀ : Measure Ω} [IsProbabilityMeasure Q₀]
    {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {Y₀ : Ω → ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hX_law : ∀ n, HasLaw (X n) (normalizedMeasure μ p₀Tilde) Q₀)
    (hXY₀_indep : ∀ n, IndepFun (X n) Y₀ Q₀)
    (hXT_indep : ∀ n, IndepFun (X n) (oracleAverage Y i n) Q₀)
    (hY_indep : ∀ n, iIndepFun (fun k : Fin i ↦ Y k n) Q₀)
    (hY_ident : ∀ n, ∀ k : Fin i, IdentDistrib (Y k n) Y₀ Q₀ Q₀)
    (hY_mean : ∫ ω, Y₀ ω ∂Q₀ = Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde))
    (hY_mgf : (0 : ℝ) ∈ interior (integrableExpSet
      (fun ω ↦ Y₀ ω - Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)) Q₀)) :
    ∃ γ > 0,
      (∀ n, ∫ ω, Real.exp (γ * unnormalizedLogRatio p₀Tilde p₁Tilde (X n ω) + γ * Y₀ ω) ∂Q₀ ≤ 1) ∧
      (∀ n, ∫ ω, Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω) ∂Q₀ ≤ 1) := by
  obtain ⟨γ, hγ_pos, hY₀_int, hsingle⟩ :=
    exists_pos_gamma_exp_unnormalizedLogRatio_add_le_one hp₀_int hp₁_int hp₀_pos hp₁_pos
      hZ₀ hZ₁ hne hkl_fin hX_law hXY₀_indep hY_mean hY_mgf
  refine ⟨γ, hγ_pos, hsingle, fun n ↦ ?_⟩
  set P₀ := normalizedMeasure μ p₀Tilde
  have hP₀_ac_μ : P₀ ≪ μ := normalizedMeasure_absolutelyContinuous μ p₀Tilde
  have hu_eq : unnormalizedLogRatio p₀Tilde p₁Tilde = fun x ↦ Real.log (p₁Tilde x / p₀Tilde x) := by
    ext x
    exact unnormalizedLogRatio_apply p₀Tilde p₁Tilde x
  have hu_meas : AEMeasurable (unnormalizedLogRatio p₀Tilde p₁Tilde) P₀ := by
    rw [hu_eq]
    exact ((hp₁_int.aemeasurable.div hp₀_int.aemeasurable).log).mono_ac hP₀_ac_μ
  set u_mk : 𝒳 → ℝ := hu_meas.mk (unnormalizedLogRatio p₀Tilde p₁Tilde)
  have hu_mk_meas : Measurable u_mk := hu_meas.measurable_mk
  have hu_mk_ae : (fun ω ↦ unnormalizedLogRatio p₀Tilde p₁Tilde (X n ω)) =ᵐ[Q₀] u_mk ∘ X n :=
    ae_of_ae_map (p := fun x ↦ unnormalizedLogRatio p₀Tilde p₁Tilde x = u_mk x)
      (hX_law n).aemeasurable (by rw [(hX_law n).map_eq]; exact hu_meas.ae_eq_mk)
  have hX_meas : AEMeasurable (fun ω ↦ unnormalizedLogRatio p₀Tilde p₁Tilde (X n ω)) Q₀ :=
    (hu_mk_meas.comp_aemeasurable (hX_law n).aemeasurable).congr hu_mk_ae.symm
  have hXT' : IndepFun (fun ω ↦ unnormalizedLogRatio p₀Tilde p₁Tilde (X n ω))
      (oracleAverage Y i n) Q₀ :=
    ((hXT_indep n).comp hu_mk_meas measurable_id).congr hu_mk_ae.symm (EventuallyEq.refl _ _)
  have hXY₀' : IndepFun (fun ω ↦ unnormalizedLogRatio p₀Tilde p₁Tilde (X n ω)) Y₀ Q₀ :=
    ((hXY₀_indep n).comp hu_mk_meas measurable_id).congr hu_mk_ae.symm (EventuallyEq.refl _ _)
  exact exp_lpaIncrement_le_one_of_exp_oracle_le_one hi hX_meas (hY_indep n) (hY_ident n)
    hY₀_int hXT' hXY₀' (hsingle n)

end GoodGamma

/-! ### Average run length (ARL) lower bounds -/

section ARLLowerBound

variable {𝒳 Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Exponential ARL lower bound for `lpaCusumStoppingTime` at any positive threshold `b > 0`
under conditional exponential supermartingale increments. -/
theorem arl_lower_bound_of_threshold {Q₀ : Measure Ω} [IsProbabilityMeasure Q₀]
    {ℱ : Filtration ℕ mΩ} {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ b : ℝ} {i : ℕ}
    (hb : 0 < b)
    (hmeas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (lpaIncrement p₀Tilde p₁Tilde X Y γ i n))
    (hint : ∀ n, Integrable (fun ω ↦ Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω)) Q₀)
    (hcond : ∀ n, Q₀[fun ω ↦ Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω) | ℱ n] ≤ᵐ[Q₀] 1) :
    ENNReal.ofReal (Real.exp b) ≤
      ∫⁻ ω, ENat.toENNReal (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i b ω) ∂Q₀ := by
  rw [lpaCusumStoppingTime_def]
  exact ProbabilityTheory.ofReal_exp_le_lintegral_cusumStoppingTime hb hmeas hint hcond

/-- Real-valued ARL lower bound for `lpaCusumStoppingTime` at a positive threshold `b > 0` when
the expected stopping time is finite. -/
theorem exp_le_toReal_arl_of_threshold {Q₀ : Measure Ω} [IsProbabilityMeasure Q₀]
    {ℱ : Filtration ℕ mΩ} {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ b : ℝ} {i : ℕ}
    (hb : 0 < b)
    (hmeas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (lpaIncrement p₀Tilde p₁Tilde X Y γ i n))
    (hint : ∀ n, Integrable (fun ω ↦ Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω)) Q₀)
    (hcond : ∀ n, Q₀[fun ω ↦ Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω) | ℱ n] ≤ᵐ[Q₀] 1)
    (hfin : ∫⁻ ω, ENat.toENNReal (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i b ω) ∂Q₀ ≠ ⊤) :
    Real.exp b ≤
      (∫⁻ ω, ENat.toENNReal (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i b ω) ∂Q₀).toReal := by
  rw [lpaCusumStoppingTime_def] at hfin ⊢
  exact ProbabilityTheory.exp_le_toReal_lintegral_cusumStoppingTime hb hmeas hint hcond hfin

/-- Exponential ARL lower bound for `lpaCusumStoppingTime` at any positive threshold `b > 0`
when each increment is independent of the past σ-algebra `ℱ n` and has exponential expectation
at most `1`. -/
theorem arl_lower_bound_of_indep {Q₀ : Measure Ω} [IsProbabilityMeasure Q₀]
    {ℱ : Filtration ℕ mΩ} {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ b : ℝ} {i : ℕ}
    (hb : 0 < b)
    (hmeas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (lpaIncrement p₀Tilde p₁Tilde X Y γ i n))
    (hint : ∀ n, Integrable (fun ω ↦ Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω)) Q₀)
    (hindep : ∀ n,
      Indep (MeasurableSpace.comap (lpaIncrement p₀Tilde p₁Tilde X Y γ i n) inferInstance)
        (ℱ n) Q₀)
    (hbound : ∀ n, ∫ ω, Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω) ∂Q₀ ≤ 1) :
    ENNReal.ofReal (Real.exp b) ≤
      ∫⁻ ω, ENat.toENNReal (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i b ω) ∂Q₀ := by
  refine arl_lower_bound_of_threshold hb hmeas hint fun n ↦ ?_
  set Z := lpaIncrement p₀Tilde p₁Tilde X Y γ i n
  have hle1 : MeasurableSpace.comap Z inferInstance ≤ mΩ :=
    ((hmeas n).measurable.mono (ℱ.le (n + 1)) le_rfl).comap_le
  have hexp_sm : StronglyMeasurable[MeasurableSpace.comap Z inferInstance]
      (fun ω ↦ Real.exp (Z ω)) :=
    (Real.continuous_exp.measurable.comp (comap_measurable Z)).stronglyMeasurable
  have hce := condExp_indep_eq hle1 (ℱ.le n) hexp_sm (hindep n)
  exact hce.trans_le (Eventually.of_forall fun _ ↦ hbound n)

/-- ARL lower bound for `lpaCusumStoppingTime` at the logarithmic threshold `b = Real.log h`
with `1 < h`: `ENNReal.ofReal h ≤ E₀[τ]`. -/
theorem arl_lower_bound_algorithm_one {Q₀ : Measure Ω} [IsProbabilityMeasure Q₀]
    {ℱ : Filtration ℕ mΩ} {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ h : ℝ} {i : ℕ}
    (hh : 1 < h)
    (hmeas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (lpaIncrement p₀Tilde p₁Tilde X Y γ i n))
    (hint : ∀ n, Integrable (fun ω ↦ Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω)) Q₀)
    (hcond : ∀ n, Q₀[fun ω ↦ Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω) | ℱ n] ≤ᵐ[Q₀] 1) :
    ENNReal.ofReal h ≤
      ∫⁻ ω, ENat.toENNReal (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h) ω) ∂Q₀ := by
  rw [lpaCusumStoppingTime_def]
  exact ProbabilityTheory.ofReal_le_lintegral_cusumStoppingTime_log hh hmeas hint hcond

/-- ARL lower bound at the logarithmic threshold `b = Real.log h` (`1 < h`) under independence
of each increment from `ℱ n` and unit exponential moment bound. -/
theorem arl_lower_bound_algorithm_one_of_indep {Q₀ : Measure Ω} [IsProbabilityMeasure Q₀]
    {ℱ : Filtration ℕ mΩ} {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ h : ℝ} {i : ℕ}
    (hh : 1 < h)
    (hmeas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (lpaIncrement p₀Tilde p₁Tilde X Y γ i n))
    (hint : ∀ n, Integrable (fun ω ↦ Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω)) Q₀)
    (hindep : ∀ n,
      Indep (MeasurableSpace.comap (lpaIncrement p₀Tilde p₁Tilde X Y γ i n) inferInstance)
        (ℱ n) Q₀)
    (hbound : ∀ n, ∫ ω, Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω) ∂Q₀ ≤ 1) :
    ENNReal.ofReal h ≤
      ∫⁻ ω, ENat.toENNReal (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h) ω) ∂Q₀ := by
  have hlog_pos : 0 < Real.log h := Real.log_pos hh
  have h1 := arl_lower_bound_of_indep hlog_pos hmeas hint hindep hbound
  rwa [Real.exp_log (zero_lt_one.trans hh)] at h1

end ARLLowerBound

/-! ### Counterexamples to the literal `exp h` bound under logarithmic threshold `log h` -/

section Counterexamples

private noncomputable def bernP0Tilde (b : Bool) : ℝ := if b then 1 / 4 else 3 / 4

private noncomputable def bernP1Tilde (b : Bool) : ℝ := if b then 3 / 4 else 1 / 4

private lemma bernP0Tilde_pos (b : Bool) : 0 < bernP0Tilde b := by
  cases b <;> norm_num [bernP0Tilde]

private lemma bernP1Tilde_pos (b : Bool) : 0 < bernP1Tilde b := by
  cases b <;> norm_num [bernP1Tilde]

private lemma partitionFn_bernP0Tilde :
    partitionFn (Measure.count : Measure Bool) bernP0Tilde = 1 := by
  rw [partitionFn_def, integral_fintype Integrable.of_finite]
  simp [bernP0Tilde]
  norm_num

private lemma partitionFn_bernP1Tilde :
    partitionFn (Measure.count : Measure Bool) bernP1Tilde = 1 := by
  rw [partitionFn_def, integral_fintype Integrable.of_finite]
  simp [bernP1Tilde]
  norm_num

private lemma normalizedMeasure_bern_ne :
    normalizedMeasure (Measure.count : Measure Bool) bernP0Tilde ≠
      normalizedMeasure (Measure.count : Measure Bool) bernP1Tilde := by
  intro heq
  have htrue := congrArg (fun m : Measure Bool ↦ m {true}) heq
  simp only [normalizedMeasure_def, withDensity_apply _ (measurableSet_singleton true),
    lintegral_singleton, normalizedDensity_apply, partitionFn_bernP0Tilde,
    partitionFn_bernP1Tilde, div_one, bernP0Tilde, bernP1Tilde, ↓reduceIte] at htrue
  have hreal := congrArg ENNReal.toReal htrue
  norm_num at hreal

private lemma bernP0_singleton_false :
    normalizedMeasure (Measure.count : Measure Bool) bernP0Tilde {false} =
      ENNReal.ofReal (3 / 4 : ℝ) := by
  simp [normalizedMeasure_def, withDensity_apply _ (measurableSet_singleton false),
    normalizedDensity_apply, partitionFn_bernP0Tilde, bernP0Tilde]

private lemma isProbabilityMeasure_bernP0 :
    IsProbabilityMeasure (normalizedMeasure (Measure.count : Measure Bool) bernP0Tilde) :=
  isProbabilityMeasure_normalizedMeasure Integrable.of_finite
    (Eventually.of_forall fun b ↦ (bernP0Tilde_pos b).le)
    (by rw [partitionFn_bernP0Tilde]; exact zero_lt_one)

private lemma enat_toENNReal_eq_tsum_indicator (x : WithTop ℕ) :
    ENat.toENNReal x = ∑' k : ℕ, if (k : WithTop ℕ) < x then (1 : ℝ≥0∞) else 0 := by
  cases x with
  | top =>
    have htop : ∀ k : ℕ, (k : WithTop ℕ) < (⊤ : WithTop ℕ) := fun k ↦ WithTop.coe_lt_top k
    simp only [htop, ↓reduceIte]
    change ENat.toENNReal (⊤ : ℕ∞) = _
    rw [ENat.toENNReal_top]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe m =>
    change ENat.toENNReal (m : ℕ∞) = ∑' k : ℕ, if (k : ℕ∞) < (m : ℕ∞) then (1 : ℝ≥0∞) else 0
    rw [ENat.toENNReal_coe]
    simp_rw [Nat.cast_lt]
    rw [tsum_eq_sum (s := Finset.range m)]
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one,
        Finset.filter_true_of_mem (fun k hk ↦ Finset.mem_range.mp hk), Finset.card_range]
    · intro k hk
      have hge : ¬ k < m := by simpa [Finset.mem_range] using hk
      simp [hge]

private lemma bern_exp_lpaIncrement_eq_one {Q₀ : Measure (ℕ → Bool)}
    {X : ℕ → (ℕ → Bool) → Bool}
    (hX_law : ∀ n, HasLaw (X n)
      (normalizedMeasure (Measure.count : Measure Bool) bernP0Tilde) Q₀)
    (n : ℕ) :
    ∫ ω, Real.exp (lpaIncrement bernP0Tilde bernP1Tilde X (fun _ _ _ ↦ 0) 1 1 n ω) ∂Q₀ = 1 := by
  have hfun : (fun ω ↦ Real.exp (lpaIncrement bernP0Tilde bernP1Tilde X
      (fun _ _ _ ↦ 0) 1 1 n ω)) =
      fun ω ↦ (fun b ↦ bernP1Tilde b / bernP0Tilde b) (X n ω) := by
    ext ω
    simp only [lpaIncrement_apply, unnormalizedLogRatio_apply, oracleAverage_apply,
      Finset.sum_const_zero, zero_div, mul_zero, add_zero, one_mul]
    exact Real.exp_log (div_pos (bernP1Tilde_pos (X n ω)) (bernP0Tilde_pos (X n ω)))
  have hsm : AEStronglyMeasurable (fun b : Bool ↦ bernP1Tilde b / bernP0Tilde b) (Q₀.map (X n)) :=
    Measurable.of_discrete.aestronglyMeasurable
  rw [hfun, ← integral_map (hX_law n).aemeasurable hsm, (hX_law n).map_eq]
  have hm_dens : AEMeasurable
      (fun x ↦ ENNReal.ofReal (normalizedDensity Measure.count bernP0Tilde x)) Measure.count := by
    simp_rw [normalizedDensity_apply]
    exact (Integrable.of_finite.aemeasurable.div_const _).ennreal_ofReal
  have hnn_dens : ∀ᵐ b ∂(Measure.count : Measure Bool),
      0 ≤ normalizedDensity Measure.count bernP0Tilde b :=
    Eventually.of_forall fun b ↦ by
      rw [normalizedDensity_apply, partitionFn_bernP0Tilde]
      exact div_nonneg (bernP0Tilde_pos b).le zero_le_one
  rw [integral_normalizedMeasure hm_dens hnn_dens, integral_fintype Integrable.of_finite]
  simp [normalizedDensity_apply, partitionFn_bernP0Tilde, bernP0Tilde, bernP1Tilde]
  norm_num

/-- Counterexample at `h = 1 > 0`: for a non-degenerate Bernoulli model with `P₀ ≠ P₁`,
exact unbiased oracle `Y = 0 = log (Z₀ / Z₁)`, and `γ = 1` achieving unit exponential increment
expectation, the stopping time at threshold `Real.log 1 = 0` stops immediately (`0` in 0-based
indexing, or `1` in 1-based indexing), strictly violating `exp 1 ≤ E₀[τ]`. -/
theorem thm1_literal_counterexample_at_one :
    ∃ (p₀Tilde p₁Tilde : Bool → ℝ) (Q₀ : Measure (ℕ → Bool))
      (X : ℕ → (ℕ → Bool) → Bool) (Y : ℕ → ℕ → (ℕ → Bool) → ℝ),
      IsProbabilityMeasure Q₀ ∧
      (∀ b, 0 < p₀Tilde b) ∧ (∀ b, 0 < p₁Tilde b) ∧
      0 < partitionFn Measure.count p₀Tilde ∧
      0 < partitionFn Measure.count p₁Tilde ∧
      normalizedMeasure Measure.count p₀Tilde ≠ normalizedMeasure Measure.count p₁Tilde ∧
      (∀ n, HasLaw (X n) (normalizedMeasure Measure.count p₀Tilde) Q₀) ∧
      iIndepFun X Q₀ ∧
      (∀ k n ω, Y k n ω = Real.log (partitionFn Measure.count p₀Tilde /
        partitionFn Measure.count p₁Tilde)) ∧
      (∀ n, ∫ ω, Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y 1 1 n ω) ∂Q₀ = 1) ∧
      (∫⁻ ω, ENat.toENNReal (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y 1 1 (Real.log 1) ω) ∂Q₀ <
        ENNReal.ofReal (Real.exp 1)) ∧
      (∫⁻ ω, ENat.toENNReal (sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | 1 ≤ n ∧ Real.log 1 ≤ lpaCusumStat p₀Tilde p₁Tilde X Y 1 1 n ω})) ∂Q₀ <
        ENNReal.ofReal (Real.exp 1)) := by
  let P₀ := normalizedMeasure (Measure.count : Measure Bool) bernP0Tilde
  have : IsProbabilityMeasure P₀ := isProbabilityMeasure_bernP0
  let Q₀ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ P₀)
  let X : ℕ → (ℕ → Bool) → Bool := fun n ω ↦ ω n
  let Y : ℕ → ℕ → (ℕ → Bool) → ℝ := fun _ _ _ ↦ 0
  have hX_law : ∀ n, HasLaw (X n) P₀ Q₀ := fun n ↦
    ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ P₀) n⟩
  have hX_indep : iIndepFun X Q₀ :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hexp_eq : ∀ n, ∫ ω, Real.exp (lpaIncrement bernP0Tilde bernP1Tilde X Y 1 1 n ω) ∂Q₀ = 1 :=
    bern_exp_lpaIncrement_eq_one hX_law
  have htau0 : ∀ ω, lpaCusumStoppingTime bernP0Tilde bernP1Tilde X Y 1 1 (Real.log 1) ω = 0 := by
    intro ω
    refine le_antisymm ?_ bot_le
    rw [lpaCusumStoppingTime_def]
    change cusumStoppingTime (lpaIncrement bernP0Tilde bernP1Tilde X Y 1 1) (Real.log 1) ω ≤
      ((0 : ℕ) : WithTop ℕ)
    rw [cusumStoppingTime_le_iff]
    exact ⟨0, le_rfl, by simp⟩
  have htau1 : ∀ ω, sInf ((Nat.cast : ℕ → WithTop ℕ) ''
      {n : ℕ | 1 ≤ n ∧ Real.log 1 ≤ lpaCusumStat bernP0Tilde bernP1Tilde X Y 1 1 n ω}) = 1 := by
    intro ω
    refine le_antisymm ?_ ?_
    · refine csInf_le (OrderBot.bddBelow _) ⟨1, ⟨le_rfl, ?_⟩, rfl⟩
      rw [Real.log_one, lpaCusumStat_def]
      exact cusumProcess_nonneg _ 1 ω
    · refine le_csInf ⟨(1 : ℕ), ⟨1, ⟨le_rfl, ?_⟩, rfl⟩⟩ ?_
      · rw [Real.log_one, lpaCusumStat_def]
        exact cusumProcess_nonneg _ 1 ω
      · rintro _ ⟨m, ⟨hm, _⟩, rfl⟩
        exact WithTop.coe_le_coe.mpr hm
  have hone_lt_exp : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.exp 1) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos 1)).mpr (by
      linarith [Real.add_one_lt_exp one_ne_zero])
  refine ⟨bernP0Tilde, bernP1Tilde, Q₀, X, Y, inferInstance, bernP0Tilde_pos, bernP1Tilde_pos,
    by rw [partitionFn_bernP0Tilde]; exact zero_lt_one,
    by rw [partitionFn_bernP1Tilde]; exact zero_lt_one,
    normalizedMeasure_bern_ne, hX_law, hX_indep, ?_, hexp_eq, ?_, ?_⟩
  · intro _ _ _
    simp [Y, partitionFn_bernP0Tilde, partitionFn_bernP1Tilde]
  · have h0 : ∀ ω, ENat.toENNReal
        (lpaCusumStoppingTime bernP0Tilde bernP1Tilde X Y 1 1 (Real.log 1) ω) = 0 :=
      fun ω ↦ (congrArg ENat.toENNReal (htau0 ω)).trans ENat.toENNReal_zero
    simp_rw [h0]
    rw [lintegral_zero]
    exact zero_lt_one.trans hone_lt_exp
  · have h1 : ∀ ω, ENat.toENNReal (sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | 1 ≤ n ∧ Real.log 1 ≤ lpaCusumStat bernP0Tilde bernP1Tilde X Y 1 1 n ω})) =
        1 := fun ω ↦ (congrArg ENat.toENNReal (htau1 ω)).trans ENat.toENNReal_one
    simp_rw [h1]
    rw [lintegral_const, measure_univ, mul_one]
    exact hone_lt_exp

/-- Counterexample at `h = 2 > 1` (strictly positive threshold `Real.log 2 > 0`): on an i.i.d.
Bernoulli(`1/4`) vs Bernoulli(`3/4`) model with `P₀ ≠ P₁`, exact unbiased oracle `Y = 0`, and
`γ = 1` achieving `E₀[exp(lpaIncrement)] = 1`, the stopping time `τ` at threshold `Real.log 2`
satisfies `1 ≤ τ` everywhere yet `E₀[τ] ≤ 4 < exp 2`. -/
theorem thm1_literal_counterexample_gt_one :
    ∃ (p₀Tilde p₁Tilde : Bool → ℝ) (Q₀ : Measure (ℕ → Bool))
      (X : ℕ → (ℕ → Bool) → Bool) (Y : ℕ → ℕ → (ℕ → Bool) → ℝ),
      IsProbabilityMeasure Q₀ ∧
      (∀ b, 0 < p₀Tilde b) ∧ (∀ b, 0 < p₁Tilde b) ∧
      0 < partitionFn Measure.count p₀Tilde ∧
      0 < partitionFn Measure.count p₁Tilde ∧
      normalizedMeasure Measure.count p₀Tilde ≠ normalizedMeasure Measure.count p₁Tilde ∧
      (∀ n, HasLaw (X n) (normalizedMeasure Measure.count p₀Tilde) Q₀) ∧
      iIndepFun X Q₀ ∧
      (∀ k n ω, Y k n ω = Real.log (partitionFn Measure.count p₀Tilde /
        partitionFn Measure.count p₁Tilde)) ∧
      (∀ n, ∫ ω, Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y 1 1 n ω) ∂Q₀ = 1) ∧
      (∀ ω, (1 : WithTop ℕ) ≤ lpaCusumStoppingTime p₀Tilde p₁Tilde X Y 1 1 (Real.log 2) ω) ∧
      (∫⁻ ω, ENat.toENNReal (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y 1 1 (Real.log 2) ω) ∂Q₀ ≤
        4) ∧
      (∫⁻ ω, ENat.toENNReal (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y 1 1 (Real.log 2) ω) ∂Q₀ <
        ENNReal.ofReal (Real.exp 2)) := by
  let P₀ := normalizedMeasure (Measure.count : Measure Bool) bernP0Tilde
  have : IsProbabilityMeasure P₀ := isProbabilityMeasure_bernP0
  let Q₀ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ P₀)
  let X : ℕ → (ℕ → Bool) → Bool := fun n ω ↦ ω n
  let Y : ℕ → ℕ → (ℕ → Bool) → ℝ := fun _ _ _ ↦ 0
  let τ : (ℕ → Bool) → WithTop ℕ :=
    lpaCusumStoppingTime bernP0Tilde bernP1Tilde X Y 1 1 (Real.log 2)
  have hX_law : ∀ n, HasLaw (X n) P₀ Q₀ := fun n ↦
    ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ P₀) n⟩
  have hX_indep : iIndepFun X Q₀ :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hexp_eq : ∀ n, ∫ ω, Real.exp (lpaIncrement bernP0Tilde bernP1Tilde X Y 1 1 n ω) ∂Q₀ = 1 :=
    bern_exp_lpaIncrement_eq_one hX_law
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hτ_eq : τ = cusumStoppingTime (lpaIncrement bernP0Tilde bernP1Tilde X Y 1 1) (Real.log 2) :=
    lpaCusumStoppingTime_def bernP0Tilde bernP1Tilde X Y 1 1 (Real.log 2)
  have hone_le : ∀ ω, (1 : WithTop ℕ) ≤ τ ω := fun ω ↦ by
    rw [hτ_eq]
    exact one_le_cusumStoppingTime hlog2_pos ω
  have htail_sub : ∀ k : ℕ, {ω : ℕ → Bool | (k : WithTop ℕ) < τ ω} ⊆
      Set.pi (↑(Finset.range k) : Set ℕ) (fun _ ↦ ({false} : Set Bool)) := by
    intro k ω hω j hj
    have hjk : j < k := Finset.mem_range.mp hj
    simp only [Set.mem_singleton_iff]
    by_contra hne
    have htrue : ω j = true := by
      cases h : ω j
      · exact False.elim (hne h)
      · rfl
    have hinc : lpaIncrement bernP0Tilde bernP1Tilde X Y 1 1 j ω = Real.log 3 := by
      simp only [lpaIncrement_apply, unnormalizedLogRatio_apply, oracleAverage_apply,
        Y, Finset.sum_const_zero, zero_div, mul_zero, add_zero, one_mul, X, htrue,
        bernP0Tilde, bernP1Tilde, ↓reduceIte]
      norm_num
    have hstat : Real.log 2 ≤ lpaCusumStat bernP0Tilde bernP1Tilde X Y 1 1 (j + 1) ω := by
      have hnn : 0 ≤ lpaCusumStat bernP0Tilde bernP1Tilde X Y 1 1 j ω := by
        rw [lpaCusumStat_def]
        exact cusumProcess_nonneg _ j ω
      have hlog_le : Real.log 2 ≤ Real.log 3 :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [lpaCusumStat_succ, hinc]
      exact hlog_le.trans (le_trans (by linarith) (le_max_left _ _))
    have hle_k : τ ω ≤ (k : WithTop ℕ) := by
      rw [hτ_eq, cusumStoppingTime_le_iff]
      refine ⟨j + 1, Nat.succ_le_of_lt hjk, ?_⟩
      rwa [← lpaCusumStat_def]
    exact (not_le_of_gt hω) hle_k
  have htail_meas : ∀ k : ℕ, MeasurableSet {ω : ℕ → Bool | (k : WithTop ℕ) < τ ω} := by
    intro k
    have hZ_meas : ∀ n, Measurable (lpaIncrement bernP0Tilde bernP1Tilde X Y 1 1 n) := by
      intro n
      have heq : lpaIncrement bernP0Tilde bernP1Tilde X Y 1 1 n =
          (fun b : Bool ↦ Real.log (bernP1Tilde b / bernP0Tilde b)) ∘ (fun ω ↦ ω n) := by
        ext ω
        simp [lpaIncrement_apply, unnormalizedLogRatio_apply, oracleAverage_apply, Y, X]
      rw [heq]
      exact Measurable.of_discrete.comp (measurable_pi_apply n)
    let ℱc : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
      { seq := fun _ ↦ inferInstance
        mono' := fun _ _ _ ↦ le_rfl
        le' := fun _ ↦ le_rfl }
    have hstop : IsStoppingTime ℱc τ := by
      rw [hτ_eq]
      exact isStoppingTime_cusumStoppingTime
        (fun n ↦ (hZ_meas n).stronglyMeasurable) (Real.log 2)
    have hcompl : {ω : ℕ → Bool | (k : WithTop ℕ) < τ ω} =
        {ω : ℕ → Bool | τ ω ≤ (k : WithTop ℕ)}ᶜ := by
      ext ω
      simp [not_le]
    rw [hcompl]
    exact (hstop k).compl
  have hle_four : ∫⁻ ω, ENat.toENNReal (τ ω) ∂Q₀ ≤ 4 := by
    have hfun : (fun ω ↦ ENat.toENNReal (τ ω)) =
        fun ω ↦ ∑' k : ℕ, Set.indicator {ω' | (k : WithTop ℕ) < τ ω'}
          (1 : (ℕ → Bool) → ℝ≥0∞) ω := by
      ext ω
      rw [enat_toENNReal_eq_tsum_indicator (τ ω)]
      refine tsum_congr fun k ↦ ?_
      simp [Set.indicator]
    have hmeas_ind : ∀ k : ℕ, AEMeasurable
        (Set.indicator {ω' : ℕ → Bool | (k : WithTop ℕ) < τ ω'} (1 : (ℕ → Bool) → ℝ≥0∞)) Q₀ :=
      fun k ↦ (measurable_one.indicator (htail_meas k)).aemeasurable
    rw [hfun, lintegral_tsum hmeas_ind]
    calc ∑' k : ℕ, ∫⁻ ω, Set.indicator {ω' | (k : WithTop ℕ) < τ ω'}
            (1 : (ℕ → Bool) → ℝ≥0∞) ω ∂Q₀
        = ∑' k : ℕ, Q₀ {ω | (k : WithTop ℕ) < τ ω} := by
          refine tsum_congr fun k ↦ ?_
          rw [lintegral_indicator_one (htail_meas k)]
      _ ≤ ∑' k : ℕ, (ENNReal.ofReal (3 / 4 : ℝ)) ^ k := by
          refine tsum_le_tsum fun k ↦ ?_
          refine (measure_mono (htail_sub k)).trans ?_
          dsimp only [Q₀]
          rw [Measure.infinitePi_pi (fun _ : ℕ ↦ P₀)
            (fun _ _ ↦ measurableSet_singleton false)]
          simp only [Finset.prod_const, Finset.card_range, P₀, bernP0_singleton_false, le_rfl]
      _ = (1 - ENNReal.ofReal (3 / 4 : ℝ))⁻¹ := ENNReal.tsum_geometric _
      _ = 4 := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 3 / 4)]
          norm_num
          rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          norm_num
  have hfour_lt : (4 : ℝ≥0∞) < ENNReal.ofReal (Real.exp 2) := by
    have h4 : (4 : ℝ) < Real.exp 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have h2 : (4 : ℝ) = 2 * 2 := by norm_num
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [h2, he2]
      nlinarith
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos 2)).mpr h4
  refine ⟨bernP0Tilde, bernP1Tilde, Q₀, X, Y, inferInstance, bernP0Tilde_pos, bernP1Tilde_pos,
    by rw [partitionFn_bernP0Tilde]; exact zero_lt_one,
    by rw [partitionFn_bernP1Tilde]; exact zero_lt_one,
    normalizedMeasure_bern_ne, hX_law, hX_indep, ?_, hexp_eq, hone_le, hle_four,
    lt_of_le_of_lt hle_four hfour_lt⟩
  intro _ _ _
  simp [Y, partitionFn_bernP0Tilde, partitionFn_bernP1Tilde]

end Counterexamples

end Papers.arxiv_2410_14615
