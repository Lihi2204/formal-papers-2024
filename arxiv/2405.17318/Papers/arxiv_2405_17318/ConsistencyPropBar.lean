module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kim, Piotr Kokoszka, "Extremal
   correlation coefficient for functional data", arXiv:2405.17318,
   https://arxiv.org/abs/2405.17318. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17318.ExtremalCorrelation
public import Papers.arxiv_2405_17318.MartingaleBernstein

/-!
# Tail Quadratic Sums, Martingale-Difference Bounds, and Proposition `p:bar`

Formalizes the intermediate tail quadratic sums and Proposition `p:bar` of `arXiv:2405.17318`
(under standard Lean axioms):

1. Tail quadratic sums (`eq:sg`), conditional tail quadratic means (`eq:sgbar`), and convergence
   of `condQuad` at the tail quantile `b (n_m / k_m)`.
2. Additive martingale-difference Bernstein simplifications for `deviationFun` and
   `stepCondVar`.
3. Proposition `p:bar` (`ecc.tex:1216-1296`): convergence in probability of the quantile-normalized
   tail sum `σ_{n,k}` to `σ_{XY}`, proved rigorously via `M`-truncation, `MartingaleBernstein`,
   Lemma `l:alM`, and `tendsto_integral_quadratic_of_scaledTailMeasure`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise InnerProductSpace Topology ProbabilityTheory

namespace Papers.arxiv_2405_17318

/-! ### 1. Tail sums (`eq:sg`, `eq:sgbar`) and conditional tail limit -/

section TailSums

/-- Quantile-normalized tail quadratic sum
`k⁻¹ ∑_{i=1}^n 1_{b ≤ ‖Z i‖} Φ (b⁻¹ • Z i)` (`eq:sg`, `ecc.tex:1212`). -/
def quantileQuad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : E → ℝ) (k n : ℕ)
    (b : ℝ) (Z : Fin n → E) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i : Fin n, if b ≤ ‖Z i‖ then Φ (b⁻¹ • Z i) else 0

/-- Definitional unfolding of `quantileQuad`. -/
theorem quantileQuad_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : E → ℝ)
    (k n : ℕ) (b : ℝ) (Z : Fin n → E) :
    quantileQuad Φ k n b Z =
      (k : ℝ)⁻¹ * ∑ i : Fin n, if b ≤ ‖Z i‖ then Φ (b⁻¹ • Z i) else 0 := by rfl

/-- Evaluation of `quantileQuad`. -/
@[simp, grind =]
theorem quantileQuad_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : E → ℝ)
    (k n : ℕ) (b : ℝ) (Z : Fin n → E) :
    quantileQuad Φ k n b Z =
      (k : ℝ)⁻¹ * ∑ i : Fin n, if b ≤ ‖Z i‖ then Φ (b⁻¹ • Z i) else 0 := by rfl

/-- Conditional tail quadratic mean
`(P.real {ω | b < ‖Z ω‖})⁻¹ * ∫ ω in {ω | b < ‖Z ω‖}, Φ (b⁻¹ • Z ω) ∂P`
(`eq:sgbar`, `ecc.tex:1227`). -/
def condQuad {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (Z : Ω → E) (Φ : E → ℝ) (b : ℝ) : ℝ :=
  (P.real {ω | b < ‖Z ω‖})⁻¹ * ∫ ω in {ω | b < ‖Z ω‖}, Φ (b⁻¹ • Z ω) ∂P

/-- Definitional unfolding of `condQuad`. -/
theorem condQuad_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (Z : Ω → E) (Φ : E → ℝ) (b : ℝ) :
    condQuad P Z Φ b =
      (P.real {ω | b < ‖Z ω‖})⁻¹ * ∫ ω in {ω | b < ‖Z ω‖}, Φ (b⁻¹ • Z ω) ∂P := by rfl

/-- Evaluation of `condQuad`. -/
@[simp, grind =]
theorem condQuad_apply {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (Z : Ω → E) (Φ : E → ℝ) (b : ℝ) :
    condQuad P Z Φ b =
      (P.real {ω | b < ‖Z ω‖})⁻¹ * ∫ ω in {ω | b < ‖Z ω‖}, Φ (b⁻¹ • Z ω) ∂P := by rfl

/-- Conditional-measure form of `condQuad`. -/
theorem condQuad_eq_integral_cond {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Measure Ω) (Z : Ω → E) (Φ : E → ℝ) (b : ℝ) :
    condQuad P Z Φ b = ∫ ω, Φ (b⁻¹ • Z ω) ∂P[| {ω | b < ‖Z ω‖}] := by
  rw [condQuad_def, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv]; rfl

private lemma map_comp_eq_of_map_eq {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {Z₁ Z₂ : Ω → α} (hZ₁ : AEMeasurable Z₁ P)
    (hZ₂ : AEMeasurable Z₂ P) (hlaw : P.map Z₁ = P.map Z₂) {g : α → β} (hg : Measurable g) :
    P.map (fun ω ↦ g (Z₁ ω)) = P.map (fun ω ↦ g (Z₂ ω)) := by
  ext s hs
  change (P.map (g ∘ Z₁)) s = (P.map (g ∘ Z₂)) s
  rw [Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable hZ₁) hs,
    Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable hZ₂) hs,
    Set.preimage_comp, Set.preimage_comp,
    ← Measure.map_apply_of_aemeasurable hZ₁ (hg hs), hlaw,
    Measure.map_apply_of_aemeasurable hZ₂ (hg hs)]

private lemma integral_scaledTailMeasure_annulusSet_one {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableConstSMul ℝ E] {P : Measure Ω} {Z : Ω → E} (hZ : AEMeasurable Z P) {u c : ℝ}
    (hu : 0 < u) (hc : 0 < c) {Φ : E → ℝ} (hΦ_meas : Measurable Φ) :
    ∫ x in annulusSet E 1, Φ x ∂scaledTailMeasure P Z (ENNReal.ofReal u) c =
      u * ∫ ω, {ω | c ≤ ‖Z ω‖}.indicator (fun ω ↦ Φ (c⁻¹ • Z ω)) ω ∂P := by
  have hsub : annulusSet E 1 ∩ ({0} : Set E)ᶜ = annulusSet E 1 := by
    ext x; refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun hx0 ↦ ?_⟩⟩
    have hx' : 1 ≤ ‖x‖ := (mem_annulusSet 1 x).mp hx
    rw [hx0, norm_zero] at hx'; linarith
  rw [scaledTailMeasure_def, Measure.restrict_smul,
    Measure.restrict_restrict (measurableSet_annulusSet E 1), hsub, integral_smul_measure,
    ENNReal.toReal_ofReal hu.le, smul_eq_mul, ← integral_indicator (measurableSet_annulusSet E 1),
    integral_map (show AEMeasurable (fun ω ↦ c⁻¹ • Z ω) P from hZ.const_smul c⁻¹)
      (hΦ_meas.indicator (measurableSet_annulusSet E 1)).aestronglyMeasurable]
  congr 1; refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  have hmem : c⁻¹ • Z ω ∈ annulusSet E 1 ↔ c ≤ ‖Z ω‖ := by
    rw [mem_annulusSet, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      inv_mul_eq_div, one_le_div hc]
  dsimp only
  by_cases h : c ≤ ‖Z ω‖
  · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h]
  · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h]

private lemma integral_scaledTailMeasure_openAnnulusSet_one {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableConstSMul ℝ E] {P : Measure Ω} {Z : Ω → E} (hZ : AEMeasurable Z P) {u c : ℝ}
    (hu : 0 < u) (hc : 0 < c) {Φ : E → ℝ} (hΦ_meas : Measurable Φ) :
    ∫ x in openAnnulusSet E 1, Φ x ∂scaledTailMeasure P Z (ENNReal.ofReal u) c =
      u * ∫ ω, {ω | c < ‖Z ω‖}.indicator (fun ω ↦ Φ (c⁻¹ • Z ω)) ω ∂P := by
  have hsub : openAnnulusSet E 1 ∩ ({0} : Set E)ᶜ = openAnnulusSet E 1 := by
    ext x; refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun hx0 ↦ ?_⟩⟩
    have hx' : 1 < ‖x‖ := (mem_openAnnulusSet 1 x).mp hx
    rw [hx0, norm_zero] at hx'; linarith
  rw [scaledTailMeasure_def, Measure.restrict_smul,
    Measure.restrict_restrict (measurableSet_openAnnulusSet E 1), hsub, integral_smul_measure,
    ENNReal.toReal_ofReal hu.le, smul_eq_mul,
    ← integral_indicator (measurableSet_openAnnulusSet E 1),
    integral_map (show AEMeasurable (fun ω ↦ c⁻¹ • Z ω) P from hZ.const_smul c⁻¹)
      (hΦ_meas.indicator (measurableSet_openAnnulusSet E 1)).aestronglyMeasurable]
  congr 1; refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  have hmem : c⁻¹ • Z ω ∈ openAnnulusSet E 1 ↔ c < ‖Z ω‖ := by
    rw [mem_openAnnulusSet, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      inv_mul_eq_div, one_lt_div hc]
  dsimp only
  by_cases h : c < ‖Z ω‖
  · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h]
  · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h]

/-- Convergence of the conditional tail quadratic mean `condQuad` at the tail quantile
`b (n_m / k_m)` (`eq:sgbar`, `ecc.tex:1227-1229`). -/
theorem tendsto_condQuad_tailQuantile {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z₀ : Ω → E} (hZ₀ : AEMeasurable Z₀ P) {α : ℝ} (hα : 2 < α)
    {b : ℕ → ℝ} {μ : Measure E} (hAlong : IsRegularlyVaryingAlong P Z₀ α b μ)
    (hμ1 : μ (openAnnulusSet E 1) = 1) {n k : ℕ → ℕ} (hk1 : ∀ᶠ m in atTop, 1 ≤ k m)
    (hkn : ∀ᶠ m in atTop, k m ≤ n m)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0))
    {Φ : E → ℝ} (hΦ_cont : Continuous Φ) (hΦ_bd : ∃ C ≥ 0, ∀ x : E, |Φ x| ≤ C * ‖x‖ ^ 2) :
    Tendsto
      (fun m ↦ condQuad P Z₀ Φ (tailQuantile (P.map fun ω ↦ ‖Z₀ ω‖) ((n m : ℝ) / (k m : ℝ))))
      atTop (𝓝 (∫ x in openAnnulusSet E 1, Φ x ∂μ)) := by
  have hμ1' : μ {x : E | 1 < ‖x‖} = 1 := by rwa [← openAnnulusSet_def]
  have hnk := tendsto_div_atTop_of_tendsto_div_nhds_zero hk1 hkn hkn_zero
  obtain ⟨hc_top, hc_norm⟩ := tailQuantile_nk_spec hZ₀.norm
    (hAlong.isRegularlyVarying.norm_isRegularlyVarying hZ₀) hk1 hkn hkn_zero
  have htail := (tendsto_integral_quadratic_of_scaledTailMeasure hZ₀ hα hAlong hμ1' hnk hc_top
    hc_norm hΦ_cont hΦ_bd).1
  have hinv : Tendsto (fun m ↦ (((n m : ℝ) / (k m : ℝ)) *
      P.real {ω | tailQuantile (P.map fun ω ↦ ‖Z₀ ω‖) ((n m : ℝ) / (k m : ℝ)) < ‖Z₀ ω‖})⁻¹)
      atTop (𝓝 1) := by
    have h1 := hc_norm.inv₀ one_ne_zero; rw [inv_one] at h1
    exact h1.congr fun m ↦ by rw [survivalFun_map_eq hZ₀.norm]
  have hmul := hinv.mul htail; rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [hnk.eventually (eventually_gt_atTop (0 : ℝ)),
    hc_top.eventually (eventually_gt_atTop (0 : ℝ))] with m hum hcm
  set c := tailQuantile (P.map fun ω ↦ ‖Z₀ ω‖) ((n m : ℝ) / (k m : ℝ))
  have hnull : NullMeasurableSet {ω | c < ‖Z₀ ω‖} P :=
    (measurableSet_lt measurable_const hZ₀.norm.measurable_mk).nullMeasurableSet.congr
      (hZ₀.norm.ae_eq_mk.symm.mono fun ω h ↦
        show (c < hZ₀.norm.mk (fun ω ↦ ‖Z₀ ω‖) ω) ↔ (c < ‖Z₀ ω‖) by rw [h])
  rw [integral_scaledTailMeasure_openAnnulusSet_one hZ₀ hum hcm hΦ_cont.measurable,
    integral_indicator₀ hnull, condQuad_def, mul_inv]
  have hcancel : (((n m : ℝ) / (k m : ℝ))⁻¹ * (P.real {ω | c < ‖Z₀ ω‖})⁻¹) *
      (((n m : ℝ) / (k m : ℝ)) * ∫ ω in {ω | c < ‖Z₀ ω‖}, Φ (c⁻¹ • Z₀ ω) ∂P) =
      (P.real {ω | c < ‖Z₀ ω‖})⁻¹ * ∫ ω in {ω | c < ‖Z₀ ω‖}, Φ (c⁻¹ • Z₀ ω) ∂P := by
    calc (((n m : ℝ) / (k m : ℝ))⁻¹ * (P.real {ω | c < ‖Z₀ ω‖})⁻¹) *
          (((n m : ℝ) / (k m : ℝ)) * ∫ ω in {ω | c < ‖Z₀ ω‖}, Φ (c⁻¹ • Z₀ ω) ∂P)
        = (((n m : ℝ) / (k m : ℝ))⁻¹ * ((n m : ℝ) / (k m : ℝ))) *
          ((P.real {ω | c < ‖Z₀ ω‖})⁻¹ * ∫ ω in {ω | c < ‖Z₀ ω‖}, Φ (c⁻¹ • Z₀ ω) ∂P) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hum.ne', one_mul]
  exact hcancel


end TailSums

/-! ### 2. Additive martingale-difference bounds and Proposition `p:bar` -/

section PropositionBar

/-- Explicit coordinate formula for `deviationFun` of an additive sum `z ↦ ∑ j, φ (z j)`. -/
theorem deviationFun_sum {Ω 𝓏 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Z : Fin n → Ω → 𝓏} {φ : 𝓏 → ℝ}
    (h_int : ∀ j : Fin n, Integrable (fun ω ↦ φ (Z j ω)) P) (i : Fin n) (z : Fin n → 𝓏) :
    deviationFun P Z (fun w ↦ ∑ j : Fin n, φ (w j)) i z = φ (z i) - ∫ ω, φ (Z i ω) ∂P := by
  let f : (Fin n → 𝓏) → ℝ := fun w ↦ ∑ j : Fin n, φ (w j)
  have h_spl : ∀ k : ℕ, Integrable (fun ω ↦ f (prefixSplice k z (fun j ↦ Z j ω))) P := by
    intro k
    refine (integral_finset_sum_real Finset.univ
      (fun (j : Fin n) (ω : Ω) ↦ φ (prefixSplice k z (fun l ↦ Z l ω) j)) fun j _ ↦ ?_).1
    by_cases hj : (j : ℕ) < k
    · simpa only [prefixSplice_apply, hj, ↓reduceIte] using integrable_const (φ (z j))
    · simpa only [prefixSplice_apply, hj, ↓reduceIte] using h_int j
  rw [deviationFun_eq_integral_sub (h_spl ((i : ℕ) + 1)) (h_spl (i : ℕ))]
  have hdiff : (fun ω ↦ f (prefixSplice ((i : ℕ) + 1) z (fun j ↦ Z j ω)) -
      f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) = fun ω ↦ φ (z i) - φ (Z i ω) := by
    ext ω; dsimp only [f]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [prefixSplice_apply]
    · intro j _ hji
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hji) with hlt | hgt
      · simp [prefixSplice_apply, hlt, Nat.lt_succ_of_lt hlt]
      · have h1 : ¬(j : ℕ) < (i : ℕ) + 1 := by omega
        have h0 : ¬(j : ℕ) < (i : ℕ) := by omega
        simp [prefixSplice_apply, h1, h0]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdiff, integral_sub (integrable_const _) (h_int i), integral_const, probReal_univ,
    smul_eq_mul, one_mul]

/-- Uniform bound on `|deviationFun|` for a bounded additive sum `z ↦ ∑ j, φ (z j)`. -/
theorem abs_deviationFun_sum_le {Ω 𝓏 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Z : Fin n → Ω → 𝓏} {φ : 𝓏 → ℝ}
    (h_int : ∀ j : Fin n, Integrable (fun ω ↦ φ (Z j ω)) P) {B : ℝ}
    (hB : ∀ x, |φ x| ≤ B) (i : Fin n) (z : Fin n → 𝓏) :
    |deviationFun P Z (fun w ↦ ∑ j : Fin n, φ (w j)) i z| ≤ 2 * B := by
  rw [deviationFun_sum h_int i z]
  have hint_abs : |∫ ω, φ (Z i ω) ∂P| ≤ B := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle := integral_mono (h_int i).norm (integrable_const B) fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hB (Z i ω)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hle
  have := abs_sub_le (φ (z i)) 0 (∫ ω, φ (Z i ω) ∂P)
  rw [sub_zero, zero_sub, abs_neg] at this
  linarith [hB (z i), hint_abs]

/-- Second-moment upper bound on `stepCondVar` for an additive sum `z ↦ ∑ j, φ (z j)`. -/
theorem stepCondVar_sum_le {Ω 𝓏 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Z : Fin n → Ω → 𝓏} {φ : 𝓏 → ℝ}
    (h_int : ∀ j : Fin n, Integrable (fun ω ↦ φ (Z j ω)) P)
    (i : Fin n) (h_sq : Integrable (fun ω ↦ φ (Z i ω) ^ 2) P) (z : Fin n → 𝓏) :
    stepCondVar P Z (fun w ↦ ∑ j : Fin n, φ (w j)) i z ≤ ∫ ω, φ (Z i ω) ^ 2 ∂P := by
  rw [stepCondVar_def]
  let m : ℝ := ∫ ω, φ (Z i ω) ∂P
  have heq : (fun ω' ↦ (deviationFun P Z (fun w ↦ ∑ j : Fin n, φ (w j)) i
      (Function.update z i (Z i ω'))) ^ 2) =
      fun ω' ↦ (φ (Z i ω') ^ 2 - 2 * m * φ (Z i ω')) + m ^ 2 := by
    ext ω'; rw [deviationFun_sum h_int i _, Function.update_self]; dsimp only [m]; ring
  have h_sub_int : Integrable (fun ω' ↦ φ (Z i ω') ^ 2 - 2 * m * φ (Z i ω')) P :=
    h_sq.sub ((h_int i).const_mul (2 * m))
  rw [heq, integral_add h_sub_int (integrable_const (m ^ 2)),
    integral_sub h_sq ((h_int i).const_mul (2 * m)), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul]
  change (∫ ω', φ (Z i ω') ^ 2 ∂P) - 2 * m * m + m ^ 2 ≤ ∫ ω', φ (Z i ω') ^ 2 ∂P
  linarith [sq_nonneg m]

private lemma integrable_quad_tail {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω}
    {Z : Ω → E} (hZ : AEMeasurable Z P) (hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P)
    {Φ : E → ℝ} (hΦ_cont : Continuous Φ) {C : ℝ} (hC : 0 ≤ C)
    (hΦ_le : ∀ x : E, |Φ x| ≤ C * ‖x‖ ^ 2) (c : ℝ) (hc : 0 < c) {S : Set E}
    (hS : MeasurableSet S) :
    Integrable (fun ω ↦ S.indicator Φ (c⁻¹ • Z ω)) P := by
  have hmeas : AEMeasurable (fun ω ↦ S.indicator Φ (c⁻¹ • Z ω)) P :=
    (hΦ_cont.measurable.indicator hS).comp_aemeasurable (hZ.const_smul c⁻¹)
  refine (hZ_sq.const_mul (C * c⁻¹ ^ 2)).mono' hmeas.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; by_cases h : c⁻¹ • Z ω ∈ S
  · rw [indicator_of_mem h]
    refine (hΦ_le _).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), mul_pow]; ring
  · rw [indicator_of_notMem h, abs_zero]
    exact mul_nonneg (mul_nonneg hC (sq_nonneg _)) (sq_nonneg _)

/-- **Proposition `p:bar` (general quadratic functional, `ecc.tex:1216-1296`)**:
for an i.i.d. sample `Z` from a unit-ball regularly varying law `Z₀` of index `-α` with `α > 2`,
and continuous `Φ : E → ℝ` bounded by `C * ‖x‖ ^ 2`, the quantile-normalized tail sum
`quantileQuad Φ (k m) (n m) (b_m) Z` converges in probability to `∫_{openAnnulusSet E 1} Φ ∂μ`. -/
theorem proposition_bar_of_quadratic {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → E} {Z₀ : Ω → E}
    (hZ₀ : AEMeasurable Z₀ P) (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (hZ_indep : iIndepFun Z P) (hZ_law : ∀ i, P.map (Z i) = P.map Z₀)
    {α : ℝ} (hα : 2 < α) {b : ℕ → ℝ} {μ : Measure E}
    (hAlong : IsRegularlyVaryingAlong P Z₀ α b μ) (hμ1 : μ (openAnnulusSet E 1) = 1)
    {n k : ℕ → ℕ} (hk1 : ∀ᶠ m in atTop, 1 ≤ k m) (hkn : ∀ᶠ m in atTop, k m ≤ n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0))
    {Φ : E → ℝ} (hΦ_cont : Continuous Φ) (hΦ_bd : ∃ C ≥ 0, ∀ x : E, |Φ x| ≤ C * ‖x‖ ^ 2) :
    TendstoInMeasure P
      (fun m ω ↦ quantileQuad Φ (k m) (n m)
        (tailQuantile (P.map fun ω ↦ ‖Z₀ ω‖) ((n m : ℝ) / (k m : ℝ)))
        (fun i : Fin (n m) ↦ Z i ω))
      atTop (fun _ ↦ ∫ x in openAnnulusSet E 1, Φ x ∂μ) := by
  obtain ⟨C₀, _, hΦ_le₀⟩ := hΦ_bd
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hΦ_le : ∀ x : E, |Φ x| ≤ C * ‖x‖ ^ 2 := fun x ↦
    (hΦ_le₀ x).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (sq_nonneg _))
  have hRV_norm := hAlong.isRegularlyVarying.norm_isRegularlyVarying hZ₀
  have hZ₀_sq : Integrable (fun ω ↦ ‖Z₀ ω‖ ^ 2) P :=
    integrable_sq_of_regularlyVarying hZ₀.norm (fun _ ↦ norm_nonneg _) hα hRV_norm
  have hlaw_norm (i : ℕ) : P.map (fun ω ↦ ‖Z i ω‖) = P.map (fun ω ↦ ‖Z₀ ω‖) :=
    map_comp_eq_of_map_eq (hZ_meas i) hZ₀ (hZ_law i) continuous_norm.measurable
  have hZ_sq (i : ℕ) : Integrable (fun ω ↦ ‖Z i ω‖ ^ 2) P := by
    have hmap : Integrable (fun r : ℝ ↦ r ^ 2) (P.map fun ω ↦ ‖Z₀ ω‖) :=
      (integrable_map_measure (continuous_pow 2).aestronglyMeasurable hZ₀.norm).mpr hZ₀_sq
    exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable (hZ_meas i).norm).mp
      (hlaw_norm i ▸ hmap)
  let bq : ℕ → ℝ := fun m ↦ tailQuantile (P.map fun ω ↦ ‖Z₀ ω‖) ((n m : ℝ) / (k m : ℝ))
  let L : ℝ := ∫ x in openAnnulusSet E 1, Φ x ∂μ
  have hnk := tendsto_div_atTop_of_tendsto_div_nhds_zero hk1 hkn hkn_zero
  obtain ⟨hb_top, hb_norm⟩ := tailQuantile_nk_spec hZ₀.norm hRV_norm hk1 hkn hkn_zero
  have hμ1' : μ {x : E | 1 < ‖x‖} = 1 := by rwa [← openAnnulusSet_def]
  have hmean_T : Tendsto (fun m ↦ ((n m : ℝ) / (k m : ℝ)) *
      ∫ ω, {ω | bq m ≤ ‖Z₀ ω‖}.indicator (fun ω ↦ Φ ((bq m)⁻¹ • Z₀ ω)) ω ∂P) atTop (𝓝 L) := by
    have hquad := tendsto_integral_quadratic_of_scaledTailMeasure hZ₀ hα hAlong hμ1' hnk hb_top
      hb_norm hΦ_cont ⟨C, hC_pos.le, hΦ_le⟩
    have hclosed := hquad.2.1
    rw [hquad.2.2] at hclosed
    refine hclosed.congr' ?_
    filter_upwards [hnk.eventually (eventually_gt_atTop (0 : ℝ)),
      hb_top.eventually (eventually_gt_atTop (0 : ℝ))] with m hum hbm
    exact integral_scaledTailMeasure_annulusSet_one hZ₀ hum hbm hΦ_cont.measurable
  have hIci_norm : Tendsto (fun m ↦ ((n m : ℝ) / (k m : ℝ)) * P.real {ω | bq m ≤ ‖Z₀ ω‖})
      atTop (𝓝 1) := by
    simpa only [mul_one, Real.one_rpow] using tendsto_seq_mul_measureReal_Ici_mul hZ₀.norm
      hRV_norm (hnk.eventually (eventually_ge_atTop (0 : ℝ))) hb_top hb_norm one_pos
  have hk_inv : Tendsto (fun m ↦ (k m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk_top)
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
  rw [Metric.tendsto_nhds]; intro δ hδ
  have hα2 : 0 < α - 2 := by linarith
  have hpow : Tendsto (fun M : ℝ ↦ C * (α / (α - 2)) * M ^ (2 - α)) atTop (𝓝 0) := by
    simpa [neg_sub, mul_assoc] using (tendsto_rpow_neg_atTop hα2).const_mul (C * (α / (α - 2)))
  have hpow_div : Tendsto (fun M : ℝ ↦ (C * (α / (α - 2)) * M ^ (2 - α)) / (ε / 3))
      atTop (𝓝 0) := by simpa using hpow.div_const (ε / 3)
  obtain ⟨M, hM_gt1, hM_err1, hM_err2⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    ((hpow.eventually (Iio_mem_nhds (div_pos hε (by norm_num : (0 : ℝ) < 6)))).and
      (hpow_div.eventually (Iio_mem_nhds (div_pos hδ (by norm_num : (0 : ℝ) < 3)))))).exists
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
  have halM := (lemma_alM hZ₀.norm (fun _ ↦ norm_nonneg _) hα hRV_norm hk1 hkn hkn_zero
    hM_pos).const_mul C
  have halM_div := halM.div_const (ε / 3)
  let S_M : Set E := {x : E | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ M}
  have hS_M_meas : MeasurableSet S_M :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  let g_M : E → ℝ := fun x ↦ if x ∈ S_M then Φ x else 0
  have hg_M_meas : Measurable g_M :=
    Measurable.ite hS_M_meas hΦ_cont.measurable measurable_const
  have hg_M_bd : ∀ x : E, |g_M x| ≤ C * M ^ 2 := fun x ↦ by
    dsimp only [g_M]; split_ifs with hx
    · exact (hΦ_le x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg x) hx.2 2) hC_pos.le)
    · rw [abs_zero]; positivity
  let b_bern : ℕ → ℝ := fun m ↦ 2 * ((k m : ℝ)⁻¹ * (C * M ^ 2))
  let v_bern : ℕ → ℝ := fun m ↦ (k m : ℝ)⁻¹ * (C * M ^ 2) ^ 2 *
    (((n m : ℝ) / (k m : ℝ)) * P.real {ω | bq m ≤ ‖Z₀ ω‖})
  have hb_bern_lim : Tendsto b_bern atTop (𝓝 0) := by
    simpa [b_bern] using (hk_inv.mul_const (C * M ^ 2)).const_mul 2
  have hv_bern_lim : Tendsto v_bern atTop (𝓝 0) := by
    simpa [v_bern] using ((hk_inv.mul_const ((C * M ^ 2) ^ 2)).mul hIci_norm)
  have hden_lim : Tendsto (fun m ↦ v_bern m + b_bern m * (ε / 3) / 3) atTop (𝓝 0) := by
    simpa using hv_bern_lim.add ((hb_bern_lim.mul_const (ε / 3)).div_const 3)
  have hpos_ev : ∀ᶠ m in atTop, 0 < v_bern m + b_bern m * (ε / 3) / 3 := by
    filter_upwards [hk1, hb_top.eventually (eventually_gt_atTop (0 : ℝ))] with m hkm1 _
    have hk_pos : (0 : ℝ) < k m := by exact_mod_cast (zero_lt_one.trans_le hkm1)
    have hv_nn : 0 ≤ v_bern m :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hk_pos.le) (sq_nonneg _))
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hk_pos.le) measureReal_nonneg)
    have hb_pos : 0 < b_bern m := by dsimp only [b_bern]; positivity
    linarith [show 0 < b_bern m * (ε / 3) / 3 by positivity]
  have hinv_top : Tendsto (fun m ↦ (v_bern m + b_bern m * (ε / 3) / 3)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_lim
      hpos_ev).inv_tendsto_nhdsGT_zero
  have harg_bot : Tendsto (fun m ↦ -(ε / 3) ^ 2 / (2 * (v_bern m + b_bern m * (ε / 3) / 3)))
      atTop atBot := by
    have hc_pos : 0 < (ε / 3) ^ 2 / 2 := by positivity
    have hmul : Tendsto (fun m ↦ -((ε / 3) ^ 2 / 2) * (v_bern m + b_bern m * (ε / 3) / 3)⁻¹)
        atTop atBot := by
      rw [tendsto_atBot]; intro B
      filter_upwards [hinv_top.eventually (eventually_ge_atTop (max (-B / ((ε / 3) ^ 2 / 2)) 0))]
        with m hm
      have h1 : -B / ((ε / 3) ^ 2 / 2) ≤ (v_bern m + b_bern m * (ε / 3) / 3)⁻¹ :=
        (le_max_left _ _).trans hm
      nlinarith [(div_le_iff₀ hc_pos).mp h1]
    have h1 : ∀ a b : ℝ, -(a / 2) * b⁻¹ = -a / (2 * b) := fun a b ↦ by
      rw [div_eq_mul_inv a 2, div_eq_mul_inv (-a) (2 * b), mul_inv_rev]; ring
    exact hmul.congr fun m ↦ h1 _ _
  have hexp_lim : Tendsto
      (fun m ↦ 2 * Real.exp (-(ε / 3) ^ 2 / (2 * (v_bern m + b_bern m * (ε / 3) / 3))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp harg_bot).const_mul 2
  filter_upwards [hk1, hkn, hb_top.eventually (eventually_gt_atTop (0 : ℝ)), hpos_ev,
    hmean_T.eventually (Metric.ball_mem_nhds L (div_pos hε (by norm_num : (0 : ℝ) < 6))),
    halM.eventually (Iio_mem_nhds (by rwa [← mul_assoc] :
      C * ((α / (α - 2)) * M ^ (2 - α)) < ε / 6)),
    halM_div.eventually (Iio_mem_nhds (by rwa [← mul_assoc] :
      C * ((α / (α - 2)) * M ^ (2 - α)) / (ε / 3) < δ / 3)),
    hexp_lim.eventually (Iio_mem_nhds (div_pos hδ (by norm_num : (0 : ℝ) < 3)))]
    with m hkm1 _ hbm hden_pos hmean_close htail_close hmarkov_close hexp_close
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hk_pos : (0 : ℝ) < k m := by exact_mod_cast (zero_lt_one.trans_le hkm1)
  let T_m : Ω → ℝ := fun ω ↦ quantileQuad Φ (k m) (n m) (bq m) (fun i : Fin (n m) ↦ Z i ω)
  let φ_m : E → ℝ := fun x ↦ (k m : ℝ)⁻¹ * g_M ((bq m)⁻¹ • x)
  let f_m : (Fin (n m) → E) → ℝ := fun z ↦ ∑ i : Fin (n m), φ_m (z i)
  let T_M : Ω → ℝ := fun ω ↦ f_m (fun i : Fin (n m) ↦ Z i ω)
  let R_M : Ω → ℝ := fun ω ↦
    (k m : ℝ)⁻¹ * ∑ i : Fin (n m), if M * bq m < ‖Z i ω‖ then Φ ((bq m)⁻¹ • Z i ω) else 0
  let Rabs_M : Ω → ℝ := fun ω ↦
    (k m : ℝ)⁻¹ * ∑ i : Fin (n m),
      C * (Set.Ici (M * bq m)).indicator (fun r : ℝ ↦ (r / bq m) ^ 2) ‖Z i ω‖
  have hsplit : ∀ ω, T_m ω = T_M ω + R_M ω := fun ω ↦ by
    simp only [T_m, quantileQuad_def, T_M, f_m, φ_m, R_M, g_M, S_M]
    rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : 1 ≤ ‖(bq m)⁻¹ • Z i ω‖ ↔ bq m ≤ ‖Z i ω‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbm.le), inv_mul_eq_div, one_le_div hbm]
    have hM : M < ‖(bq m)⁻¹ • Z i ω‖ ↔ M * bq m < ‖Z i ω‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbm.le), inv_mul_eq_div, lt_div_iff₀ hbm]
    by_cases hM_gt : M * bq m < ‖Z i ω‖
    · have hb_le : bq m ≤ ‖Z i ω‖ := by nlinarith
      have hnot_le : ¬ (‖(bq m)⁻¹ • Z i ω‖ ≤ M) := not_le.mpr (hM.mpr hM_gt)
      simp [hb_le, hM_gt, hnot_le]
    · have hle_M : ‖(bq m)⁻¹ • Z i ω‖ ≤ M := not_lt.mp (fun h ↦ hM_gt (hM.mp h))
      by_cases hb_le : bq m ≤ ‖Z i ω‖
      · simp [hb_le, h1.mpr hb_le, hle_M, hM_gt]
      · have hnot_1 : ¬ (1 ≤ ‖(bq m)⁻¹ • Z i ω‖) := fun h ↦ hb_le (h1.mp h)
        simp [hb_le, hnot_1, hM_gt]
  have hφ_meas : Measurable φ_m := (hg_M_meas.comp (measurable_const_smul (bq m)⁻¹)).const_mul _
  have hf_meas : Measurable f_m := Finset.measurable_sum Finset.univ fun i _ ↦
    hφ_meas.comp (measurable_pi_apply i)
  have hφ_bd : ∀ x : E, |φ_m x| ≤ (k m : ℝ)⁻¹ * (C * M ^ 2) := fun x ↦ by
    dsimp only [φ_m]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hk_pos.le)]
    exact mul_le_mul_of_nonneg_left (hg_M_bd _) (inv_nonneg.mpr hk_pos.le)
  have hf_bd : ∀ w : Fin (n m) → E, |f_m w| ≤ (n m : ℝ) * ((k m : ℝ)⁻¹ * (C * M ^ 2)) :=
    fun w ↦ by
      dsimp only [f_m]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact (Finset.sum_le_sum fun i _ ↦ hφ_bd (w i)).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
  have hφ_int (i : ℕ) : Integrable (fun ω ↦ φ_m (Z i ω)) P :=
    Integrable.of_bound (hφ_meas.comp_aemeasurable (hZ_meas i)).aestronglyMeasurable
      ((k m : ℝ)⁻¹ * (C * M ^ 2)) (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hφ_bd _)
  have hφ_sq_int (i : ℕ) : Integrable (fun ω ↦ φ_m (Z i ω) ^ 2) P :=
    Integrable.of_bound ((hφ_meas.pow_const 2).comp_aemeasurable
      (hZ_meas i)).aestronglyMeasurable (((k m : ℝ)⁻¹ * (C * M ^ 2)) ^ 2)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd _) 2)
  have hT_m_term (i : ℕ) :
      Integrable (fun ω ↦ if bq m ≤ ‖Z i ω‖ then Φ ((bq m)⁻¹ • Z i ω) else 0) P ∧
      ∫ ω, (if bq m ≤ ‖Z i ω‖ then Φ ((bq m)⁻¹ • Z i ω) else 0) ∂P =
        ∫ ω, {ω | bq m ≤ ‖Z₀ ω‖}.indicator (fun ω ↦ Φ ((bq m)⁻¹ • Z₀ ω)) ω ∂P := by
    have hind_eq (w : Ω → E) : (fun ω ↦ if bq m ≤ ‖w ω‖ then Φ ((bq m)⁻¹ • w ω) else 0) =
        fun ω ↦ (annulusSet E 1).indicator Φ ((bq m)⁻¹ • w ω) := by
      ext ω; have hmem : (bq m)⁻¹ • w ω ∈ annulusSet E 1 ↔ bq m ≤ ‖w ω‖ := by
        rw [mem_annulusSet, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbm.le),
          inv_mul_eq_div, one_le_div hbm]
      by_cases h : bq m ≤ ‖w ω‖
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn, indicator_of_mem (hmem.mpr h)]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h, indicator_of_notMem (mt hmem.mp h)]
    have hZ_i := integrable_quad_tail (hZ_meas i) (hZ_sq i) hΦ_cont hC_pos.le hΦ_le (bq m) hbm
      (measurableSet_annulusSet E 1)
    rw [hind_eq (Z i)]
    refine ⟨hZ_i, ?_⟩
    have hmeas_ind : Measurable (fun x : E ↦ (annulusSet E 1).indicator Φ ((bq m)⁻¹ • x)) :=
      (hΦ_cont.measurable.indicator (measurableSet_annulusSet E 1)).comp
        (measurable_const_smul (bq m)⁻¹)
    rw [← integral_map (hZ_meas i) hmeas_ind.aestronglyMeasurable, hZ_law i,
      integral_map hZ₀ hmeas_ind.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only
    have hmem : (bq m)⁻¹ • Z₀ ω ∈ annulusSet E 1 ↔ bq m ≤ ‖Z₀ ω‖ := by
      rw [mem_annulusSet, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbm.le),
        inv_mul_eq_div, one_le_div hbm]
    by_cases h : bq m ≤ ‖Z₀ ω‖
    · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h]
    · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h]
  have hT_m_int : Integrable T_m P := by
    simp only [T_m, quantileQuad_def]
    exact (integral_finset_sum_real (Finset.univ : Finset (Fin (n m)))
      (fun i ω ↦ if bq m ≤ ‖Z i ω‖ then Φ ((bq m)⁻¹ • Z i ω) else 0)
      fun i _ ↦ (hT_m_term i).1).1.const_mul (k m : ℝ)⁻¹
  have hT_m_exp : ∫ ω, T_m ω ∂P = ((n m : ℝ) / (k m : ℝ)) *
      ∫ ω, {ω | bq m ≤ ‖Z₀ ω‖}.indicator (fun ω ↦ Φ ((bq m)⁻¹ • Z₀ ω)) ω ∂P := by
    simp only [T_m, quantileQuad_def]
    rw [integral_const_mul,
      (integral_finset_sum_real (Finset.univ : Finset (Fin (n m)))
        (fun i ω ↦ if bq m ≤ ‖Z i ω‖ then Φ ((bq m)⁻¹ • Z i ω) else 0)
        fun i _ ↦ (hT_m_term i).1).2]
    simp_rw [(hT_m_term _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hT_M_int : Integrable T_M P :=
    (integral_finset_sum_real Finset.univ (fun i : Fin (n m) ↦ fun ω ↦ φ_m (Z i ω))
      fun i _ ↦ hφ_int i).1
  have hR_M_int : Integrable R_M P := by
    have : R_M = fun ω ↦ T_m ω - T_M ω := funext fun ω ↦ by linarith [hsplit ω]
    rw [this]; exact hT_m_int.sub hT_M_int
  have hRabs_term (i : ℕ) :
      Integrable (fun ω ↦ C * (Set.Ici (M * bq m)).indicator (fun r : ℝ ↦ (r / bq m) ^ 2)
        ‖Z i ω‖) P ∧
      ∫ ω, C * (Set.Ici (M * bq m)).indicator (fun r : ℝ ↦ (r / bq m) ^ 2) ‖Z i ω‖ ∂P =
        C * ∫ ω, (Set.Ici (M * bq m)).indicator (fun r : ℝ ↦ (r / bq m) ^ 2) ‖Z₀ ω‖ ∂P := by
    have hind_meas : Measurable
        ((Set.Ici (M * bq m)).indicator (fun r : ℝ ↦ (r / bq m) ^ 2)) :=
      ((measurable_id.div_const (bq m)).pow_const 2).indicator measurableSet_Ici
    have hZ_ind : Integrable (fun ω ↦
        (Set.Ici (M * bq m)).indicator (fun r : ℝ ↦ (r / bq m) ^ 2) ‖Z i ω‖) P :=
      ((hZ_sq i).const_mul ((bq m)⁻¹ ^ 2)).mono'
        (hind_meas.comp_aemeasurable (hZ_meas i).norm).aestronglyMeasurable
        (ae_of_all P fun ω ↦ by
          rw [Real.norm_of_nonneg (by by_cases h : M * bq m ≤ ‖Z i ω‖ <;> simp [h, sq_nonneg])]
          by_cases h : M * bq m ≤ ‖Z i ω‖
          · simp [h, div_eq_inv_mul, mul_pow]
          · rw [indicator_of_notMem h]; positivity)
    refine ⟨hZ_ind.const_mul C, ?_⟩
    rw [integral_const_mul, ← integral_map (hZ_meas i).norm hind_meas.aestronglyMeasurable,
      hlaw_norm i, integral_map hZ₀.norm hind_meas.aestronglyMeasurable]
  have hRabs_int : Integrable Rabs_M P := by
    dsimp only [Rabs_M]
    exact (integral_finset_sum_real (Finset.univ : Finset (Fin (n m)))
      (fun i ω ↦ C * (Set.Ici (M * bq m)).indicator (fun r : ℝ ↦ (r / bq m) ^ 2) ‖Z i ω‖)
      fun i _ ↦ (hRabs_term i).1).1.const_mul (k m : ℝ)⁻¹
  have hRabs_exp : ∫ ω, Rabs_M ω ∂P = C * (((n m : ℝ) / (k m : ℝ)) *
      ∫ ω, (Set.Ici (M * bq m)).indicator (fun r : ℝ ↦ (r / bq m) ^ 2) ‖Z₀ ω‖ ∂P) := by
    dsimp only [Rabs_M]
    rw [integral_const_mul,
      (integral_finset_sum_real (Finset.univ : Finset (Fin (n m)))
        (fun i ω ↦ C * (Set.Ici (M * bq m)).indicator (fun r : ℝ ↦ (r / bq m) ^ 2) ‖Z i ω‖)
        fun i _ ↦ (hRabs_term i).1).2]
    simp_rw [(hRabs_term _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hRabs_nn : ∀ ω, 0 ≤ Rabs_M ω := fun ω ↦ mul_nonneg (inv_nonneg.mpr hk_pos.le)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg hC_pos.le (by
      by_cases h : M * bq m ≤ ‖Z i ω‖ <;> simp [h, sq_nonneg]))
  have hR_le_abs : ∀ ω, |R_M ω| ≤ Rabs_M ω := fun ω ↦ by
    dsimp only [R_M, Rabs_M]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hk_pos.le)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr hk_pos.le)
    split_ifs with hi
    · rw [indicator_of_mem hi.le]
      refine (hΦ_le _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbm.le), inv_mul_eq_div]
    · rw [abs_zero]
      exact mul_nonneg hC_pos.le (by by_cases h : M * bq m ≤ ‖Z i ω‖ <;> simp [h, sq_nonneg])
  have hRabs_lt_eps : ∫ ω, Rabs_M ω ∂P < ε / 6 := by
    rw [hRabs_exp]; exact htail_close
  have hR_exp_lt : |∫ ω, R_M ω ∂P| < ε / 6 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    exact (integral_mono hR_M_int.norm hRabs_int fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hR_le_abs ω).trans_lt hRabs_lt_eps
  have hmean_TM_lt : |∫ ω, T_M ω ∂P - L| < ε / 3 := by
    have hid : ∫ ω, T_m ω ∂P = ∫ ω, T_M ω ∂P + ∫ ω, R_M ω ∂P := by
      have : T_m = fun ω ↦ T_M ω + R_M ω := funext hsplit
      rw [this, integral_add hT_M_int hR_M_int]
    have hmean_abs : |∫ ω, T_m ω ∂P - L| < ε / 6 := by
      rw [hT_m_exp]; simpa only [Real.dist_eq] using hmean_close
    have := abs_sub_le (∫ ω, T_M ω ∂P) (∫ ω, T_m ω ∂P) L
    linarith [show |∫ ω, T_M ω ∂P - ∫ ω, T_m ω ∂P| = |∫ ω, R_M ω ∂P| by
      rw [hid, sub_add_cancel_left, abs_neg]]
  have hmarkov_R : P.real {ω | ε / 3 ≤ |R_M ω|} < δ / 3 := by
    have hmono : P.real {ω | ε / 3 ≤ |R_M ω|} ≤ P.real {ω | ε / 3 ≤ Rabs_M ω} :=
      measureReal_mono (fun ω (h : ε / 3 ≤ |R_M ω|) ↦ h.trans (hR_le_abs ω))
        (measure_ne_top P _)
    have hmk : P.real {ω | ε / 3 ≤ Rabs_M ω} ≤ (∫ ω, Rabs_M ω ∂P) / (ε / 3) :=
      (le_div_iff₀' (div_pos hε three_pos)).mpr
        (mul_meas_ge_le_integral_of_nonneg (ae_of_all P hRabs_nn) hRabs_int (ε / 3))
    refine hmono.trans_lt (hmk.trans_lt ?_)
    rw [hRabs_exp]; exact hmarkov_close
  have hbern_TM : P.real {ω | ε / 3 ≤ |T_M ω - ∫ ω', T_M ω' ∂P|} < δ / 3 := by
    have h_indep_m : iIndepFun (fun i : Fin (n m) ↦ Z i) P :=
      hZ_indep.precomp Fin.val_injective
    have hf_L2 : ∀ (i : Fin (n m)) (z : Fin (n m) → E),
        MemLp (fun ω ↦ f_m (prefixSplice (i : ℕ) z (fun j : Fin (n m) ↦ Z j ω))) 2 P :=
      fun _ z ↦ memLp_prefixSplice_of_bound (fun j ↦ hZ_meas j) hf_meas hf_bd _ z
    have hdev_bd : ∀ (i : Fin (n m)) (z : Fin (n m) → E),
        |deviationFun P (fun j : Fin (n m) ↦ Z j) f_m i z| ≤ b_bern m := fun i z ↦
      abs_deviationFun_sum_le (fun j ↦ hφ_int j) hφ_bd i z
    have hvar_bd : ∀ z : Fin (n m) → E,
        ∑ i : Fin (n m), stepCondVar P (fun j : Fin (n m) ↦ Z j) f_m i z ≤ v_bern m := by
      intro z
      refine (Finset.sum_le_sum fun i _ ↦
        stepCondVar_sum_le (fun j ↦ hφ_int j) i (hφ_sq_int i) z).trans ?_
      have hterm_sq (i : Fin (n m)) :
          ∫ ω, φ_m (Z i ω) ^ 2 ∂P ≤
            ((k m : ℝ)⁻¹ ^ 2 * (C * M ^ 2) ^ 2) * P.real {ω | bq m ≤ ‖Z₀ ω‖} := by
        have hind_meas : MeasurableSet {r : ℝ | bq m ≤ r} := measurableSet_Ici
        have hI_int : Integrable
            (fun ω ↦ {r : ℝ | bq m ≤ r}.indicator (fun _ ↦ (1 : ℝ)) ‖Z i ω‖) P :=
          Integrable.of_bound ((measurable_const.indicator hind_meas).comp_aemeasurable
            (hZ_meas i).norm).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
              rw [Real.norm_eq_abs]; by_cases h : bq m ≤ ‖Z i ω‖ <;> simp [h])
        have hpt : ∀ ω, φ_m (Z i ω) ^ 2 ≤ ((k m : ℝ)⁻¹ ^ 2 * (C * M ^ 2) ^ 2) *
            {r : ℝ | bq m ≤ r}.indicator (fun _ ↦ (1 : ℝ)) ‖Z i ω‖ := fun ω ↦ by
          dsimp only [φ_m, g_M, S_M]
          split_ifs with h
          · have h1 : bq m ≤ ‖Z i ω‖ := by
              have h' := h.1
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbm.le), inv_mul_eq_div,
                one_le_div hbm] at h'
              exact h'
            rw [indicator_of_mem h1, mul_one, mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [← sq_abs]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            exact (hΦ_le _).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) h.2 2) hC_pos.le)
          · rw [mul_zero, zero_pow two_ne_zero]; by_cases h1 : bq m ≤ ‖Z i ω‖
            · rw [indicator_of_mem h1]; positivity
            · rw [indicator_of_notMem h1]; simp
        have hint_mono := integral_mono (hφ_sq_int i) (hI_int.const_mul _) hpt
        rw [integral_const_mul, ← integral_map (hZ_meas i).norm
          (measurable_const.indicator hind_meas).aestronglyMeasurable, hlaw_norm i,
          integral_indicator hind_meas, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def, Measure.map_apply_of_aemeasurable hZ₀.norm hind_meas] at hint_mono
        exact hint_mono
      refine (Finset.sum_le_sum fun i _ ↦ hterm_sq i).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by dsimp only [v_bern]; ring)
    have hbern := measureReal_abs_sub_integral_ge_le_two_mul_exp_bernstein h_indep_m
      (fun j ↦ hZ_meas j) hf_meas hf_L2 hdev_bd hvar_bd
      (by dsimp only [b_bern]; positivity)
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr hk_pos.le) (sq_nonneg _))
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hk_pos.le) measureReal_nonneg))
      (div_pos hε three_pos).le hden_pos
    exact hbern.trans_lt hexp_close
  have hsub_ev : {ω | ε ≤ dist (T_m ω) L} ⊆
      {ω | ε / 3 ≤ |T_M ω - ∫ ω', T_M ω' ∂P|} ∪ {ω | ε / 3 ≤ |R_M ω|} := by
    refine subset_union2_of_not fun ω hω hT hR ↦ ?_
    simp only [mem_ofPred_eq, not_le, Real.dist_eq] at hω hT hR
    have htri1 := abs_add_le (T_M ω - L) (R_M ω)
    have htri2 := abs_sub_le (T_M ω) (∫ ω', T_M ω' ∂P) L
    have hid : T_m ω - L = (T_M ω - L) + R_M ω := by linarith [hsplit ω]
    rw [hid] at hω; linarith
  calc P.real {ω | ε ≤ dist (T_m ω) L}
      ≤ P.real ({ω | ε / 3 ≤ |T_M ω - ∫ ω', T_M ω' ∂P|} ∪ {ω | ε / 3 ≤ |R_M ω|}) :=
        measureReal_mono hsub_ev (measure_ne_top P _)
    _ ≤ P.real {ω | ε / 3 ≤ |T_M ω - ∫ ω', T_M ω' ∂P|} + P.real {ω | ε / 3 ≤ |R_M ω|} :=
        measureReal_union_le _ _
    _ < δ / 3 + δ / 3 := add_lt_add hbern_TM hmarkov_R
    _ < δ := by linarith

/-- **Proposition `p:bar` (`ecc.tex:1216-1221`)**: convergence in probability of the
quantile-normalized tail covariance sum `σ_{n,k}` (`quantileQuad`) to `extremalCov μ`. -/
theorem proposition_bar {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → H} {X₀ Y₀ : Ω → H}
    (hXY₀ : AEMeasurable (fun ω ↦ (X₀ ω, Y₀ ω)) P)
    (hXY_meas : ∀ i, AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P)
    (hXY_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hXY_law : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X₀ ω, Y₀ ω)))
    {α : ℝ} (hα : 2 < α) {b : ℕ → ℝ} {μ : Measure (H × H)}
    (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X₀ ω, Y₀ ω)) α b μ)
    (hμ1 : μ (openAnnulusSet (H × H) 1) = 1)
    {n k : ℕ → ℕ} (hk1 : ∀ᶠ m in atTop, 1 ≤ k m) (hkn : ∀ᶠ m in atTop, k m ≤ n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun m ω ↦ quantileQuad (fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ) (k m) (n m)
        (tailQuantile (P.map fun ω ↦ max ‖X₀ ω‖ ‖Y₀ ω‖) ((n m : ℝ) / (k m : ℝ)))
        (fun i : Fin (n m) ↦ (X i ω, Y i ω)))
      atTop (fun _ ↦ extremalCov μ) := by
  have hbd : ∃ C ≥ 0, ∀ p : H × H, |⟪p.1, p.2⟫_ℝ| ≤ C * ‖p‖ ^ 2 := ⟨1, zero_le_one, fun p ↦ by
    rw [one_mul, sq]
    exact (abs_real_inner_le_norm p.1 p.2).trans
      (mul_le_mul (norm_fst_le p) (norm_snd_le p) (norm_nonneg _) (norm_nonneg _))⟩
  simpa only [extremalCov_def, norm_prod_eq_max] using
    proposition_bar_of_quadratic hXY₀ hXY_meas hXY_indep hXY_law hα hAlong hμ1 hk1 hkn hk_top
      hkn_zero (continuous_fst.inner continuous_snd) hbd

end PropositionBar

end Papers.arxiv_2405_17318

end
end
