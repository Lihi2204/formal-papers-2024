module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cinquini, Isacco Beretta, Salvatore
   Ruggieri, Isabel Valera, "A Practical Approach to Causal Inference over Time",
   arXiv:2410.10502 (v1), https://arxiv.org/abs/2410.10502, DOI:
   https://doi.org/10.1609/aaai.v39i14.33626. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10502.Forecasting

/-!
# Interventional Forecasting and Retrospective Counterfactuals

Formalizes Appendix C.2 and C.3 (`appendices/C-counterfactuals.tex`, lines 29–94) of
`arXiv:2410.10502v1`:

1. **Additive interventional forecasting (`\label{eq:forecast_additive_intervention}`, C.2)**:
   - Recursive forecast `additiveInterventionalForecastInt` / `additiveInterventionalForecast`,
   - Conditional-expectation equivalence, MSE optimality, invariance of the forecast error
     covariance `forecastErrorCov V covU h`, and deterministic shift identity
     `additiveInterventionalForecast I V X t₀ h ω - varForecast V X t₀ h ω = ∑_{l < h} Φ_l F`.
2. **Forcing interventional forecasting (`\label{eq:forecast_forcing_intervention}`, C.2)**:
   - Recursive forecast `forcingInterventionalForecast` via the reduced intervened model
     `I.toIntervenedVAR V`,
   - Conditional-expectation equivalence, MSE optimality, transformed MSE covariance
     `forecastErrorCov (I.toIntervenedVAR V) (I.diagScale⁻¹ * covU * (I.diagScale⁻¹)ᵀ) h`,
     difference-based causal effect `interventionalForecastCE`, long-horizon limit, and
     asymptotic convergence `ForcingIntervention.tendsto_timeCausalEffect_eq_scmCausalEffect`
     (`CE^I_t → CE^I`).
3. **Retrospective counterfactuals (`\label{app:counterfactuals_retro}`, C.3)**:
   - Abduction residuals `abductResiduals` and a.s. recovery of innovations,
   - Additive and forcing counterfactual forward simulations (`simulateAddCounterfactualInt`,
     `simulateForcingCounterfactualInt`), exact pathwise factual recovery when `F = 0`, and
     exact additive trajectory difference `∑_{l ≤ k} Φ_l F`.

## Source correspondence

- `Sections/03-model.tex`: asymptotic causal effect correspondence
  `CE^I_t → CE^I` (lines 40–41).
- `appendices/C-counterfactuals.tex`: Sections C.2–C.3
  (`\label{app:interventional_forecast}`, lines 29–94).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix NNReal ENNReal

namespace Papers.arxiv_2410_10502

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  ext i; simp

private lemma irf_congr_lag {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {V W : VectorAR ι p} (hlag : V.lag = W.lag) (l : ℕ) : V.irf l = W.irf l := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    cases l with
    | zero => simp
    | succ n =>
      rw [VectorAR.irf_succ, VectorAR.irf_succ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h
      · rw [ih _ (by omega), hlag]
      · rfl

private lemma irf_sum_of_lag_diff {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (V : VectorAR ι p) (f g : ℤ → EuclideanSpace ℝ ι) (t_start : ℤ) (F : EuclideanSpace ℝ ι)
    (hpre : ∀ s < t_start, f s = g s)
    (hstep : ∀ k : ℕ, f (t_start + k) - g (t_start + k) = F + ∑ m : Fin p,
      (V.lag m).toEuclideanLin
        (f (t_start + k - ((m : ℕ) + 1 : ℤ)) - g (t_start + k - ((m : ℕ) + 1 : ℤ))))
    (k : ℕ) :
    f (t_start + k) - g (t_start + k) =
      ∑ l ∈ Finset.range (k + 1), (V.irf l).toEuclideanLin F := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hlag (m : Fin p) :
        f (t_start + k - ((m : ℕ) + 1 : ℤ)) - g (t_start + k - ((m : ℕ) + 1 : ℤ)) =
          if (m : ℕ) + 1 ≤ k then
            ∑ l ∈ Finset.range (k + 1 - ((m : ℕ) + 1)), (V.irf l).toEuclideanLin F
          else 0 := by
      by_cases hmk : (m : ℕ) + 1 ≤ k
      · let j : ℕ := k - ((m : ℕ) + 1)
        have hj_lt : j < k := by omega
        have heq : t_start + k - ((m : ℕ) + 1 : ℤ) = t_start + j := by omega
        rw [heq, ih j hj_lt]
        simp only [hmk, ↓reduceIte]
        rw [show j + 1 = k + 1 - ((m : ℕ) + 1) by dsimp only [j]; omega]
      · have hlt : t_start + k - ((m : ℕ) + 1 : ℤ) < t_start := by omega
        rw [hpre _ hlt, sub_self]
        simp only [hmk, ↓reduceIte]
    rw [hstep k]
    simp_rw [hlag]
    cases k with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [VectorAR.irf_zero, toEuclideanLin_one_apply, add_comm]
      congr 1
      have hs (l : ℕ) : (V.irf (l + 1)).toEuclideanLin F =
          ∑ m : Fin p, if (m : ℕ) + 1 ≤ l + 1 then
            (V.lag m).toEuclideanLin ((V.irf (l + 1 - ((m : ℕ) + 1))).toEuclideanLin F)
          else 0 := by
        rw [V.irf_eq_sum_left (Nat.succ_pos l), map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs with h
        · rw [toEuclideanLin_mul_apply]
        · simp
      simp_rw [hs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hmn : (m : ℕ) + 1 ≤ n + 1
      · simp only [hmn, ↓reduceIte, map_sum]
        have hf_eq : (∑ l ∈ Finset.range (n + 1), if (m : ℕ) + 1 ≤ l + 1 then
            (V.lag m).toEuclideanLin ((V.irf (l + 1 - ((m : ℕ) + 1))).toEuclideanLin F) else 0) =
          ∑ l ∈ Finset.Ico (m : ℕ) (n + 1),
            (V.lag m).toEuclideanLin ((V.irf (l - (m : ℕ))).toEuclideanLin F) := by
          rw [← Finset.sum_filter]
          have hf : (Finset.range (n + 1)).filter (fun l ↦ (m : ℕ) + 1 ≤ l + 1) =
              Finset.Ico (m : ℕ) (n + 1) := by
            ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hf]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          exact congrArg
            (fun idx ↦ (V.lag m).toEuclideanLin ((V.irf idx).toEuclideanLin F)) (by omega)
        rw [hf_eq, Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr (by congr 1; omega) fun j _ ↦ ?_
        exact congrArg
          (fun idx ↦ (V.lag m).toEuclideanLin ((V.irf idx).toEuclideanLin F)) (by omega)
      · simp only [hmn, ↓reduceIte, map_zero]
        refine (Finset.sum_eq_zero fun l hl ↦ ?_).symm
        have hlt : ¬ (m : ℕ) + 1 ≤ l + 1 := by have := Finset.mem_range.1 hl; omega
        rw [ite_eq_right hlt]

private lemma isVecWhiteNoise_map_toEuclideanLin {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ}
    (hu : IsVecWhiteNoise u covU P) (A : Matrix ι ι ℝ) :
    IsVecWhiteNoise (fun t ω ↦ A.toEuclideanLin (u t ω)) (A * covU * Aᵀ) P := by
  rcases hu with ⟨hL2, hmean, hcov, hcross⟩
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := A.toEuclideanLin.toContinuousLinearMap
  refine ⟨fun t ↦ L.comp_memLp' (hL2 t), fun t ↦ ?_,
    fun t ↦ covMatrix_map_toEuclideanLin (hL2 t) (hcov t) A, fun t s hts i j ↦ ?_⟩
  · change ∫ ω, L (u t ω) ∂P = 0
    rw [L.integral_comp_comm ((hL2 t).integrable one_le_two), hmean t, map_zero]
  · have hlin (r : ℤ) (c : ι) :
        (fun ω ↦ (A.toEuclideanLin (u r ω)) c) = ∑ d : ι, fun ω ↦ A c d * u r ω d := by
      ext ω; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hmem_c (r : ℤ) (d : ι) : MemLp (fun ω ↦ u r ω d) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) d).comp_memLp' (hL2 r)
    rw [hlin t i, hlin s j,
      ProbabilityTheory.covariance_sum_sum (fun c ↦ (hmem_c t c).const_mul (A i c))
        (fun d ↦ (hmem_c s d).const_mul (A j d))]
    simp_rw [ProbabilityTheory.covariance_const_mul_left,
      ProbabilityTheory.covariance_const_mul_right]
    exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by simp [hcross t s hts c d]

/-! ### 1. Additive Interventional Forecasting (`eq:forecast_additive_intervention`) -/

section AdditiveForecasting

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- Recursive additive interventional forecast (`eq:forecast_additive_intervention`): equals
`X s ω` for `s ≤ t₀` and updates with shifted intercept `V.intercept + 1_{I.startTime ≤ s} F`
for `s > t₀`. -/
def additiveInterventionalForecastInt {p : ℕ} (I : AdditiveIntervention ι)
    (V : VectorAR ι p) (X : ℤ → Ω → EuclideanSpace ℝ ι) (t₀ s : ℤ) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  if _h : s ≤ t₀ then X s ω
  else (V.intercept + if I.startTime ≤ s then I.force else 0) + ∑ k : Fin p,
    (V.lag k).toEuclideanLin
      (additiveInterventionalForecastInt I V X t₀ (s - ((k : ℕ) + 1 : ℤ)) ω)
termination_by (s - t₀).toNat
decreasing_by omega

/-- `h`-step additive interventional VAR forecast `E[X^{I_a}_{t₀ + h} | X_{≤ t₀}]`. -/
def additiveInterventionalForecast {p : ℕ} (I : AdditiveIntervention ι) (V : VectorAR ι p)
    (X : ℤ → Ω → EuclideanSpace ℝ ι) (t₀ : ℤ) (h : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
  additiveInterventionalForecastInt I V X t₀ (t₀ + h) ω

lemma additiveInterventionalForecastInt_of_le {p : ℕ} (I : AdditiveIntervention ι)
    (V : VectorAR ι p) (X : ℤ → Ω → EuclideanSpace ℝ ι) {t₀ s : ℤ} (h : s ≤ t₀) (ω : Ω) :
    additiveInterventionalForecastInt I V X t₀ s ω = X s ω := by
  rw [additiveInterventionalForecastInt, dite_eq_left h]

lemma additiveInterventionalForecastInt_of_gt {p : ℕ} (I : AdditiveIntervention ι)
    (V : VectorAR ι p) (X : ℤ → Ω → EuclideanSpace ℝ ι) {t₀ s : ℤ} (h : t₀ < s) (ω : Ω) :
    additiveInterventionalForecastInt I V X t₀ s ω =
      (V.intercept + if I.startTime ≤ s then I.force else 0) + ∑ k : Fin p,
        (V.lag k).toEuclideanLin
          (additiveInterventionalForecastInt I V X t₀ (s - ((k : ℕ) + 1 : ℤ)) ω) := by
  rw [additiveInterventionalForecastInt, dite_eq_right (not_le.mpr h)]

/-- When `I.startTime ≤ t₀ + 1`, the additive interventional forecast coincides with the
observational forecast of `{ V with intercept := V.intercept + I.force }`
(`eq:forecast_additive_intervention`). -/
theorem additiveInterventionalForecastInt_eq_varForecastInt {p : ℕ} (I : AdditiveIntervention ι)
    (V : VectorAR ι p) (X : ℤ → Ω → EuclideanSpace ℝ ι) {t₀ : ℤ}
    (hstart : I.startTime ≤ t₀ + 1) (s : ℤ) (ω : Ω) :
    additiveInterventionalForecastInt I V X t₀ s ω =
      varForecastInt { V with intercept := V.intercept + I.force } X t₀ s ω := by
  have haux : ∀ n : ℕ, ∀ r : ℤ, (r - t₀).toNat = n →
      additiveInterventionalForecastInt I V X t₀ r ω =
        varForecastInt { V with intercept := V.intercept + I.force } X t₀ r ω := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hr
      by_cases hle : r ≤ t₀
      · rw [additiveInterventionalForecastInt_of_le I V X hle, varForecastInt_of_le _ X hle]
      · have hgt : t₀ < r := not_le.1 hle
        have his : I.startTime ≤ r := by omega
        rw [additiveInterventionalForecastInt_of_gt I V X hgt, varForecastInt_of_gt _ X hgt]
        simp only [his, ↓reduceIte]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hlt : (r - ((k : ℕ) + 1 : ℤ) - t₀).toNat < n := by omega
        exact congrArg (V.lag k).toEuclideanLin (ih _ hlt _ rfl)
  exact haux (s - t₀).toNat s rfl

private lemma additive_isSolution_shifted_var {p : ℕ} (I : AdditiveIntervention ι)
    (V : VectorAR ι p) [MeasurableSpace Ω] {P : Measure Ω} {X_I u : ℤ → Ω → EuclideanSpace ℝ ι}
    {t₀ : ℤ} (hstart : I.startTime ≤ t₀ + 1)
    (hXI : I.IsIntervenedSolution V P X_I u) (t : ℤ) (ht : t₀ < t) :
    ∀ᵐ ω ∂P,
      X_I t ω = ({ V with intercept := V.intercept + I.force } : VectorAR ι p).intercept +
        ∑ k : Fin p,
          (({ V with intercept := V.intercept + I.force } : VectorAR ι p).lag k).toEuclideanLin
            (X_I (t - ((k : ℕ) + 1 : ℤ)) ω) + u t ω := by
  filter_upwards [hXI t] with ω hω
  have his : I.startTime ≤ t := by omega
  simp only [his, ↓reduceIte] at hω
  rw [hω]; abel

/-- Conditional expectation identity for `additiveInterventionalForecast`
(`eq:forecast_additive_intervention`). -/
theorem additiveInterventionalForecast_ae_eq_condExp {p : ℕ} (I : AdditiveIntervention ι)
    (V : VectorAR ι p) {mPast : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : mPast ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {X_I u : ℤ → Ω → EuclideanSpace ℝ ι} {t₀ : ℤ}
    (hstart : I.startTime ≤ t₀ + 1) (hXI : I.IsIntervenedSolution V P X_I u)
    (hX_mem : ∀ s : ℤ, MemLp (X_I s) 2 P) (hu_mem : ∀ t : ℤ, MemLp (u t) 2 P)
    (hX_past : ∀ s ≤ t₀, StronglyMeasurable[mPast] (X_I s))
    (hu_ce : ∀ t : ℤ, t₀ < t → P[u t | mPast] =ᵐ[P] 0) (h : ℕ) :
    additiveInterventionalForecast I V X_I t₀ h =ᵐ[P] P[X_I (t₀ + h) | mPast] := by
  have heq : additiveInterventionalForecast I V X_I t₀ h =
      varForecast { V with intercept := V.intercept + I.force } X_I t₀ h :=
    funext fun ω ↦ additiveInterventionalForecastInt_eq_varForecastInt I V X_I hstart (t₀ + h) ω
  rw [heq]
  exact varForecast_ae_eq_condExp hm { V with intercept := V.intercept + I.force } t₀
    (additive_isSolution_shifted_var I V hstart hXI) hX_mem hu_mem hX_past hu_ce h

/-- MSE optimality of `additiveInterventionalForecast`. -/
theorem additiveInterventionalForecast_mse_optimal {p : ℕ} (I : AdditiveIntervention ι)
    (V : VectorAR ι p) {mPast : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : mPast ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {X_I u : ℤ → Ω → EuclideanSpace ℝ ι} {t₀ : ℤ}
    (hstart : I.startTime ≤ t₀ + 1) (hXI : I.IsIntervenedSolution V P X_I u)
    (hX_mem : ∀ s : ℤ, MemLp (X_I s) 2 P) (hu_mem : ∀ t : ℤ, MemLp (u t) 2 P)
    (hX_past : ∀ s ≤ t₀, StronglyMeasurable[mPast] (X_I s))
    (hu_ce : ∀ t : ℤ, t₀ < t → P[u t | mPast] =ᵐ[P] 0) (h : ℕ) :
    ∀ W : Ω → EuclideanSpace ℝ ι, StronglyMeasurable[mPast] W → MemLp W 2 P →
      ∫ ω, ‖X_I (t₀ + h) ω - additiveInterventionalForecast I V X_I t₀ h ω‖ ^ 2 ∂P ≤
        ∫ ω, ‖X_I (t₀ + h) ω - W ω‖ ^ 2 ∂P := by
  have heq : additiveInterventionalForecast I V X_I t₀ h =
      varForecast { V with intercept := V.intercept + I.force } X_I t₀ h :=
    funext fun ω ↦ additiveInterventionalForecastInt_eq_varForecastInt I V X_I hstart (t₀ + h) ω
  rw [heq]
  exact varForecast_mse_optimal hm { V with intercept := V.intercept + I.force } t₀
    (additive_isSolution_shifted_var I V hstart hXI) hX_mem hu_mem hX_past hu_ce h

/-- Invariance of the forecast error covariance under additive interventions
(`C-counterfactuals.tex`, line 41): the MSE matrix equals `forecastErrorCov V covU h`. -/
theorem covMatrix_additiveForecastError_eq [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} (I : AdditiveIntervention ι) (V : VectorAR ι p)
    {X_I u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsVecWhiteNoise u covU P)
    {t₀ : ℤ} (hstart : I.startTime ≤ t₀ + 1) (hXI : I.IsIntervenedSolution V P X_I u) (h : ℕ) :
    TauCeti.covMatrix
        (P.map fun ω ↦ X_I (t₀ + h) ω - additiveInterventionalForecast I V X_I t₀ h ω) =
      forecastErrorCov V covU h := by
  have heq : additiveInterventionalForecast I V X_I t₀ h =
      varForecast { V with intercept := V.intercept + I.force } X_I t₀ h :=
    funext fun ω ↦ additiveInterventionalForecastInt_eq_varForecastInt I V X_I hstart (t₀ + h) ω
  rw [heq, covMatrix_forecastError_eq { V with intercept := V.intercept + I.force } hu t₀
    (additive_isSolution_shifted_var I V hstart hXI) h]
  simp only [forecastErrorCov_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [irf_congr_lag (V := { V with intercept := V.intercept + I.force }) (W := V) rfl l]

/-- Exact deterministic shift identity (`C-counterfactuals.tex`, lines 43–48):
`additiveInterventionalForecast I V X t₀ h ω - varForecast V X t₀ h ω = ∑_{l < h} Φ_l F`. -/
theorem additiveInterventionalForecast_sub_varForecast {p : ℕ} (I : AdditiveIntervention ι)
    (V : VectorAR ι p) (X : ℤ → Ω → EuclideanSpace ℝ ι) {t₀ : ℤ}
    (hstart : I.startTime ≤ t₀ + 1) (h : ℕ) (ω : Ω) :
    additiveInterventionalForecast I V X t₀ h ω - varForecast V X t₀ h ω =
      ∑ l ∈ Finset.range h, (V.irf l).toEuclideanLin I.force := by
  cases h with
  | zero => simp [additiveInterventionalForecast, additiveInterventionalForecastInt_of_le]
  | succ n =>
    have hpre : ∀ s < t₀ + 1,
        additiveInterventionalForecastInt I V X t₀ s ω = varForecastInt V X t₀ s ω :=
      fun s hs ↦ by
        rw [additiveInterventionalForecastInt_of_le I V X (by omega),
          varForecastInt_of_le V X (by omega)]
    have hstep (k : ℕ) :
        additiveInterventionalForecastInt I V X t₀ (t₀ + 1 + k) ω -
            varForecastInt V X t₀ (t₀ + 1 + k) ω =
          I.force + ∑ m : Fin p, (V.lag m).toEuclideanLin
            (additiveInterventionalForecastInt I V X t₀
                (t₀ + 1 + k - ((m : ℕ) + 1 : ℤ)) ω -
              varForecastInt V X t₀ (t₀ + 1 + k - ((m : ℕ) + 1 : ℤ)) ω) := by
      have hgt : t₀ < t₀ + 1 + k := by omega
      have his : I.startTime ≤ t₀ + 1 + k := by omega
      rw [additiveInterventionalForecastInt_of_gt I V X hgt, varForecastInt_of_gt V X hgt]
      simp only [his, ↓reduceIte, map_sub, Finset.sum_sub_distrib]
      abel
    have hid := irf_sum_of_lag_diff V
      (fun s ↦ additiveInterventionalForecastInt I V X t₀ s ω)
      (fun s ↦ varForecastInt V X t₀ s ω) (t₀ + 1) I.force hpre hstep n
    have hidx : t₀ + ((n + 1 : ℕ) : ℤ) = t₀ + 1 + (n : ℤ) := by omega
    rw [additiveInterventionalForecast, varForecast_def, hidx]
    exact hid

end AdditiveForecasting

/-! ### 2. Forcing Interventional Forecasting (`eq:forecast_forcing_intervention`) -/

section ForcingForecasting

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- Recursive forcing interventional forecast (`eq:forecast_forcing_intervention`): equals
`varForecastInt (I.toIntervenedVAR V) X t₀ s ω`. -/
def forcingInterventionalForecastInt {p : ℕ} (I : ForcingIntervention ι) (V : VectorAR ι p)
    (X : ℤ → Ω → EuclideanSpace ℝ ι) (t₀ s : ℤ) (ω : Ω) : EuclideanSpace ℝ ι :=
  varForecastInt (I.toIntervenedVAR V) X t₀ s ω

/-- `h`-step forcing interventional VAR forecast `E[X^{I_f}_{t₀ + h} | X_{≤ t₀}]`. -/
def forcingInterventionalForecast {p : ℕ} (I : ForcingIntervention ι) (V : VectorAR ι p)
    (X : ℤ → Ω → EuclideanSpace ℝ ι) (t₀ : ℤ) (h : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
  varForecast (I.toIntervenedVAR V) X t₀ h ω

private lemma diagScale_toEuclideanLin' (I : ForcingIntervention ι) (x : EuclideanSpace ℝ ι) :
    I.diagScale.toEuclideanLin x = x + I.force ⊙ x := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ForcingIntervention.diagScale_apply,
    ite_mul, zero_mul, PiLp.add_apply, hadamard_apply]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp [add_mul]

private lemma forcing_isSolution_toIntervenedVAR {p : ℕ} (I : ForcingIntervention ι)
    (V : VectorAR ι p) [MeasurableSpace Ω] {P : Measure Ω} {X_I u : ℤ → Ω → EuclideanSpace ℝ ι}
    {t₀ : ℤ} (hstart : I.startTime ≤ t₀ + 1) (hXI : I.IsIntervenedSolution V P X_I u)
    (t : ℤ) (ht : t₀ < t) :
    ∀ᵐ ω ∂P, X_I t ω = (I.toIntervenedVAR V).intercept + ∑ k : Fin p,
      ((I.toIntervenedVAR V).lag k).toEuclideanLin (X_I (t - ((k : ℕ) + 1 : ℤ)) ω) +
        I.diagScale⁻¹.toEuclideanLin (u t ω) := by
  have hL : I.diagScale⁻¹ * I.diagScale = 1 :=
    Matrix.nonsing_inv_mul _ I.isUnit_det_diagScale
  filter_upwards [hXI t] with ω hω
  have his : I.startTime ≤ t := by omega
  simp only [his, ↓reduceIte, hadamard_sub_right] at hω
  have hdiag : I.diagScale.toEuclideanLin (X_I t ω) =
      V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X_I (t - ((k : ℕ) + 1 : ℤ)) ω) +
        I.force ⊙ I.target + u t ω := by
    rw [diagScale_toEuclideanLin']; nth_rw 1 [hω]; abel
  calc X_I t ω = (I.diagScale⁻¹ * I.diagScale).toEuclideanLin (X_I t ω) := by
        rw [hL, toEuclideanLin_one_apply]
    _ = I.diagScale⁻¹.toEuclideanLin (I.diagScale.toEuclideanLin (X_I t ω)) :=
        toEuclideanLin_mul_apply _ _ _
    _ = (I.toIntervenedVAR V).intercept + ∑ k : Fin p,
          ((I.toIntervenedVAR V).lag k).toEuclideanLin (X_I (t - ((k : ℕ) + 1 : ℤ)) ω) +
          I.diagScale⁻¹.toEuclideanLin (u t ω) := by
        rw [hdiag, map_add, map_add, map_add, map_sum]
        have hint : I.diagScale⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target) =
            (I.toIntervenedVAR V).intercept := rfl
        have hlag (k : Fin p) :
            I.diagScale⁻¹.toEuclideanLin
                ((V.lag k).toEuclideanLin (X_I (t - ((k : ℕ) + 1 : ℤ)) ω)) =
              ((I.toIntervenedVAR V).lag k).toEuclideanLin (X_I (t - ((k : ℕ) + 1 : ℤ)) ω) :=
          (toEuclideanLin_mul_apply _ _ _).symm
        simp_rw [hlag]
        have hmap_add_assoc :
            I.diagScale⁻¹.toEuclideanLin V.intercept +
              ∑ x : Fin p,
                ((I.toIntervenedVAR V).lag x).toEuclideanLin (X_I (t - ((x : ℕ) + 1 : ℤ)) ω) +
              I.diagScale⁻¹.toEuclideanLin (I.force ⊙ I.target) =
            I.diagScale⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target) +
              ∑ x : Fin p,
                ((I.toIntervenedVAR V).lag x).toEuclideanLin (X_I (t - ((x : ℕ) + 1 : ℤ)) ω) := by
          rw [map_add]; abel
        rw [hmap_add_assoc, hint]

/-- Conditional expectation identity for `forcingInterventionalForecast`
(`eq:forecast_forcing_intervention`). -/
theorem forcingInterventionalForecast_ae_eq_condExp {p : ℕ} (I : ForcingIntervention ι)
    (V : VectorAR ι p) {mPast : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : mPast ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {X_I u : ℤ → Ω → EuclideanSpace ℝ ι} {t₀ : ℤ}
    (hstart : I.startTime ≤ t₀ + 1) (hXI : I.IsIntervenedSolution V P X_I u)
    (hX_mem : ∀ s : ℤ, MemLp (X_I s) 2 P) (hu_mem : ∀ t : ℤ, MemLp (u t) 2 P)
    (hX_past : ∀ s ≤ t₀, StronglyMeasurable[mPast] (X_I s))
    (hu_ce : ∀ t : ℤ, t₀ < t → P[u t | mPast] =ᵐ[P] 0) (h : ℕ) :
    forcingInterventionalForecast I V X_I t₀ h =ᵐ[P] P[X_I (t₀ + h) | mPast] := by
  let L := I.diagScale⁻¹.toEuclideanLin.toContinuousLinearMap
  have huf_mem : ∀ t : ℤ, MemLp (fun ω ↦ I.diagScale⁻¹.toEuclideanLin (u t ω)) 2 P :=
    fun t ↦ L.comp_memLp' (hu_mem t)
  have huf_ce (t : ℤ) (ht : t₀ < t) :
      P[fun ω ↦ I.diagScale⁻¹.toEuclideanLin (u t ω) | mPast] =ᵐ[P] 0 := by
    have hlin := (L.comp_condExp_add_const_comm hm ((hu_mem t).integrable one_le_two)
      (0 : EuclideanSpace ℝ ι)).symm
    simp only [add_zero] at hlin
    refine hlin.trans ?_
    filter_upwards [hu_ce t ht] with ω hω
    change I.diagScale⁻¹.toEuclideanLin (P[u t | mPast] ω) = 0
    rw [hω, Pi.zero_apply, map_zero]
  exact varForecast_ae_eq_condExp hm (I.toIntervenedVAR V) t₀
    (forcing_isSolution_toIntervenedVAR I V hstart hXI) hX_mem huf_mem hX_past huf_ce h

/-- Exact forecast error covariance (MSE matrix) under a forcing intervention
(`C-counterfactuals.tex`, line 67): `forecastErrorCov (I.toIntervenedVAR V) (D⁻¹ covU (D⁻¹)ᵀ) h`.
-/
theorem covMatrix_forcingForecastError_eq [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} (I : ForcingIntervention ι) (V : VectorAR ι p)
    {X_I u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsVecWhiteNoise u covU P)
    {t₀ : ℤ} (hstart : I.startTime ≤ t₀ + 1) (hXI : I.IsIntervenedSolution V P X_I u) (h : ℕ) :
    TauCeti.covMatrix
        (P.map fun ω ↦ X_I (t₀ + h) ω - forcingInterventionalForecast I V X_I t₀ h ω) =
      forecastErrorCov (I.toIntervenedVAR V) (I.diagScale⁻¹ * covU * (I.diagScale⁻¹)ᵀ) h :=
  covMatrix_forecastError_eq (I.toIntervenedVAR V)
    (isVecWhiteNoise_map_toEuclideanLin hu I.diagScale⁻¹) t₀
    (forcing_isSolution_toIntervenedVAR I V hstart hXI) h

/-- Difference-based interventional forecast causal effect (`C-counterfactuals.tex`, lines 70–73).
-/
def interventionalForecastCE {p : ℕ} (I : ForcingIntervention ι) (V : VectorAR ι p)
    (X_I X : ℤ → Ω → EuclideanSpace ℝ ι) (t₀ : ℤ) (h : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
  forcingInterventionalForecast I V X_I t₀ h ω - varForecast V X t₀ h ω

/-- Conditional causal effect identity (`C-counterfactuals.tex`, lines 70–73): the difference
between forcing and observational forecasts equals `timeCausalEffect mPast P X_I X (t₀ + h)` a.s.
-/
theorem interventionalForecastCE_ae_eq_timeCausalEffect {p : ℕ} (I : ForcingIntervention ι)
    (V : VectorAR ι p) {mPast : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : mPast ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {X_I X u : ℤ → Ω → EuclideanSpace ℝ ι} {t₀ : ℤ}
    (hstart : I.startTime ≤ t₀ + 1)
    (hX : ∀ t : ℤ, t₀ < t → ∀ᵐ ω ∂P,
      X t ω = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω) +
        u t ω)
    (hXI : I.IsIntervenedSolution V P X_I u)
    (hX_mem : ∀ s : ℤ, MemLp (X s) 2 P) (hXI_mem : ∀ s : ℤ, MemLp (X_I s) 2 P)
    (hu_mem : ∀ t : ℤ, MemLp (u t) 2 P)
    (hX_past : ∀ s ≤ t₀, StronglyMeasurable[mPast] (X s))
    (hXI_past : ∀ s ≤ t₀, StronglyMeasurable[mPast] (X_I s))
    (hu_ce : ∀ t : ℤ, t₀ < t → P[u t | mPast] =ᵐ[P] 0) (h : ℕ) :
    interventionalForecastCE I V X_I X t₀ h =ᵐ[P] timeCausalEffect mPast P X_I X (t₀ + h) := by
  have h1 := forcingInterventionalForecast_ae_eq_condExp I V hm hstart hXI hXI_mem hu_mem hXI_past
    hu_ce h
  have h2 := varForecast_ae_eq_condExp hm V t₀ hX hX_mem hu_mem hX_past hu_ce h
  have hsub : P[fun ω ↦ X_I (t₀ + h) ω - X (t₀ + h) ω | mPast] =ᵐ[P]
      P[X_I (t₀ + h) | mPast] - P[X (t₀ + h) | mPast] :=
    condExp_sub ((hXI_mem (t₀ + h)).integrable one_le_two)
      ((hX_mem (t₀ + h)).integrable one_le_two) mPast
  filter_upwards [h1, h2, hsub] with ω h1ω h2ω hsubω
  change forcingInterventionalForecast I V X_I t₀ h ω - varForecast V X t₀ h ω =
    P[fun ω' ↦ X_I (t₀ + h) ω' - X (t₀ + h) ω' | mPast] ω
  rw [h1ω, h2ω, hsubω]; rfl

/-- Long-horizon convergence of the forcing interventional forecast to the intervened stationary
mean `(I.toIntervenedVAR V).woldMean` whenever `I.toIntervenedVAR V` is stable. -/
theorem tendsto_forcingInterventionalForecast_eq_woldMean {p : ℕ} (I : ForcingIntervention ι)
    (V : VectorAR ι p) (hVf : (I.toIntervenedVAR V).IsStable)
    (X : ℤ → Ω → EuclideanSpace ℝ ι) (t₀ : ℤ) (ω : Ω) :
    Tendsto (fun h : ℕ ↦ forcingInterventionalForecast I V X t₀ h ω) atTop
      (𝓝 (I.toIntervenedVAR V).woldMean) :=
  tendsto_varForecast_eq_woldMean hVf X t₀ ω

/-- Asymptotic correspondence `CE^I_{t₀ + h} → CE^I` for forcing interventions
(`03-model.tex`, lines 40–41): under stability of `V` and `I.toIntervenedVAR V`, the
conditional temporal causal effect `timeCausalEffect mPast P X_I X (t₀ + h)` converges almost
surely as `h → ∞` to the SCM causal effect `scmCausalEffect P' Xtilde_I Xtilde`. -/
theorem ForcingIntervention.tendsto_timeCausalEffect_eq_scmCausalEffect {p : ℕ}
    (I : ForcingIntervention ι) (V : VectorAR ι p) (hV : V.IsStable)
    (hVf : (I.toIntervenedVAR V).IsStable) {Ω' : Type*} {mPast : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm : mPast ≤ mΩ) [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X_I X u : ℤ → Ω → EuclideanSpace ℝ ι} {t₀ : ℤ} (hstart : I.startTime ≤ t₀ + 1)
    (hX : ∀ t : ℤ, t₀ < t → ∀ᵐ ω ∂P,
      X t ω = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω) +
        u t ω)
    (hXI : I.IsIntervenedSolution V P X_I u)
    (hX_mem : ∀ s : ℤ, MemLp (X s) 2 P) (hXI_mem : ∀ s : ℤ, MemLp (X_I s) 2 P)
    (hu_mem : ∀ t : ℤ, MemLp (u t) 2 P)
    (hX_past : ∀ s ≤ t₀, StronglyMeasurable[mPast] (X s))
    (hXI_past : ∀ s ≤ t₀, StronglyMeasurable[mPast] (X_I s))
    (hu_ce : ∀ t : ℤ, t₀ < t → P[u t | mPast] =ᵐ[P] 0)
    {Xtilde_I Xtilde utilde_I utilde : Ω' → EuclideanSpace ℝ ι}
    (hu_I_int : Integrable utilde_I P') (hu_I_mean : ∫ ω, utilde_I ω ∂P' = 0)
    (hSCM_I : (I.toIntervenedCausalEquations V.varSCM).IsSolution P' Xtilde_I utilde_I)
    (hu_int : Integrable utilde P') (hu_mean : ∫ ω, utilde ω ∂P' = 0)
    (hSCM : V.varSCM.toCausalEquations.IsSolution P' Xtilde utilde) :
    ∀ᵐ ω ∂P, Tendsto (fun h : ℕ ↦ timeCausalEffect mPast P X_I X (t₀ + h) ω) atTop
      (𝓝 (scmCausalEffect P' Xtilde_I Xtilde)) := by
  have hae : ∀ᵐ ω ∂P, ∀ h : ℕ,
      timeCausalEffect mPast P X_I X (t₀ + h) ω =
        forcingInterventionalForecast I V X_I t₀ h ω - varForecast V X t₀ h ω :=
    ae_all_iff.2 fun h ↦
      (interventionalForecastCE_ae_eq_timeCausalEffect I V hm hstart hX hXI hX_mem hXI_mem
        hu_mem hX_past hXI_past hu_ce h).symm
  have hscm := ForcingIntervention.scmCausalEffect_eq V hV I hVf hu_I_int hu_I_mean hSCM_I
    hu_int hu_mean hSCM
  filter_upwards [hae] with ω hω
  rw [hscm]
  have hlim_I := tendsto_forcingInterventionalForecast_eq_woldMean I V hVf X_I t₀ ω
  have hlim_0 := tendsto_varForecast_eq_woldMean hV X t₀ ω
  exact (hlim_I.sub hlim_0).congr fun h ↦ (hω h).symm

end ForcingForecasting

/-! ### 3. Retrospective Counterfactuals -/

section RetrospectiveCounterfactuals

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- Abduction residual `û_t = X_t - (ν + ∑_{k=1}^p A_k X_{t-k})` (`C-counterfactuals.tex`, §C.3).
-/
def abductResiduals {p : ℕ} (V : VectorAR ι p) (X : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℤ)
    (ω : Ω) : EuclideanSpace ℝ ι :=
  X t ω - (V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω))

/-- When `(X, u)` solves `V`, abduction recovers the exogenous noise `u t` almost surely. -/
theorem abductResiduals_ae_eq_noise [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ} (V : VectorAR ι p)
    {X u : ℤ → Ω → EuclideanSpace ℝ ι} (hsol : V.IsSolution P X u) (t : ℤ) :
    abductResiduals V X t =ᵐ[P] u t := by
  filter_upwards [hsol t] with ω hω
  simp only [abductResiduals, hω, add_sub_cancel_left]

/-- Retrospective counterfactual simulation under an additive intervention `I`
(`C-counterfactuals.tex`, lines 87–91). -/
def simulateAddCounterfactualInt {p : ℕ} (I : AdditiveIntervention ι) (V : VectorAR ι p)
    (X uhat : ℤ → Ω → EuclideanSpace ℝ ι) (s : ℤ) (ω : Ω) : EuclideanSpace ℝ ι :=
  if _h : s < I.startTime then X s ω
  else (V.intercept + I.force) + ∑ k : Fin p,
    (V.lag k).toEuclideanLin
      (simulateAddCounterfactualInt I V X uhat (s - ((k : ℕ) + 1 : ℤ)) ω) + uhat s ω
termination_by (s - (I.startTime - 1)).toNat
decreasing_by omega

lemma simulateAddCounterfactualInt_of_lt {p : ℕ} (I : AdditiveIntervention ι) (V : VectorAR ι p)
    (X uhat : ℤ → Ω → EuclideanSpace ℝ ι) {s : ℤ} (h : s < I.startTime) (ω : Ω) :
    simulateAddCounterfactualInt I V X uhat s ω = X s ω := by
  rw [simulateAddCounterfactualInt, dite_eq_left h]

lemma simulateAddCounterfactualInt_of_ge {p : ℕ} (I : AdditiveIntervention ι) (V : VectorAR ι p)
    (X uhat : ℤ → Ω → EuclideanSpace ℝ ι) {s : ℤ} (h : I.startTime ≤ s) (ω : Ω) :
    simulateAddCounterfactualInt I V X uhat s ω =
      (V.intercept + I.force) + ∑ k : Fin p,
        (V.lag k).toEuclideanLin
          (simulateAddCounterfactualInt I V X uhat (s - ((k : ℕ) + 1 : ℤ)) ω) + uhat s ω := by
  rw [simulateAddCounterfactualInt, dite_eq_right (not_lt.mpr h)]

/-- Exact pathwise factual recovery (`C-counterfactuals.tex`, line 93): simulating without
intervention (`I.force = 0`) using `abductResiduals V X` recovers `X s ω` identically. -/
theorem simulateAddCounterfactualInt_factual_recovery {p : ℕ} (I : AdditiveIntervention ι)
    (V : VectorAR ι p) (X : ℤ → Ω → EuclideanSpace ℝ ι) (hF : I.force = 0) (s : ℤ) (ω : Ω) :
    simulateAddCounterfactualInt I V X (abductResiduals V X) s ω = X s ω := by
  have haux : ∀ n : ℕ, ∀ r : ℤ, (r - (I.startTime - 1)).toNat = n →
      simulateAddCounterfactualInt I V X (abductResiduals V X) r ω = X r ω := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hr
      by_cases hlt : r < I.startTime
      · exact simulateAddCounterfactualInt_of_lt I V X _ hlt ω
      · have hge : I.startTime ≤ r := not_lt.1 hlt
        rw [simulateAddCounterfactualInt_of_ge I V X _ hge ω]
        have hrec : ∀ k : Fin p,
            simulateAddCounterfactualInt I V X (abductResiduals V X)
              (r - ((k : ℕ) + 1 : ℤ)) ω = X (r - ((k : ℕ) + 1 : ℤ)) ω := fun k ↦
          ih _ (by omega) _ rfl
        simp_rw [hrec, hF, add_zero, abductResiduals]
        abel
  exact haux (s - (I.startTime - 1)).toNat s rfl

/-- Exact trajectory difference of an additive retrospective counterfactual
(`C-counterfactuals.tex`, line 93): at `I.startTime + k`, `X^I - X = ∑_{l ≤ k} Φ_l F`. -/
theorem simulateAddCounterfactualInt_sub_factual {p : ℕ} (I : AdditiveIntervention ι)
    (V : VectorAR ι p) (X : ℤ → Ω → EuclideanSpace ℝ ι) (k : ℕ) (ω : Ω) :
    simulateAddCounterfactualInt I V X (abductResiduals V X) (I.startTime + k) ω -
        X (I.startTime + k) ω =
      ∑ l ∈ Finset.range (k + 1), (V.irf l).toEuclideanLin I.force := by
  refine irf_sum_of_lag_diff V
    (fun s ↦ simulateAddCounterfactualInt I V X (abductResiduals V X) s ω)
    (fun s ↦ X s ω) I.startTime I.force
    (fun s hs ↦ simulateAddCounterfactualInt_of_lt I V X _ hs ω) (fun m ↦ ?_) k
  have hge : I.startTime ≤ I.startTime + m := by omega
  rw [simulateAddCounterfactualInt_of_ge I V X _ hge ω]
  simp only [abductResiduals, map_sub, Finset.sum_sub_distrib]
  abel

/-- Retrospective counterfactual simulation under a forcing intervention `I`
(`C-counterfactuals.tex`, line 91), left-multiplying the right-hand side by `(1 + F_diag)⁻¹`. -/
def simulateForcingCounterfactualInt {p : ℕ} (I : ForcingIntervention ι) (V : VectorAR ι p)
    (X uhat : ℤ → Ω → EuclideanSpace ℝ ι) (s : ℤ) (ω : Ω) : EuclideanSpace ℝ ι :=
  if _h : s < I.startTime then X s ω
  else I.diagScale⁻¹.toEuclideanLin
    (V.intercept + I.force ⊙ I.target + ∑ k : Fin p,
      (V.lag k).toEuclideanLin
        (simulateForcingCounterfactualInt I V X uhat (s - ((k : ℕ) + 1 : ℤ)) ω) + uhat s ω)
termination_by (s - (I.startTime - 1)).toNat
decreasing_by omega

lemma simulateForcingCounterfactualInt_of_lt {p : ℕ} (I : ForcingIntervention ι)
    (V : VectorAR ι p) (X uhat : ℤ → Ω → EuclideanSpace ℝ ι) {s : ℤ} (h : s < I.startTime)
    (ω : Ω) : simulateForcingCounterfactualInt I V X uhat s ω = X s ω := by
  rw [simulateForcingCounterfactualInt, dite_eq_left h]

lemma simulateForcingCounterfactualInt_of_ge {p : ℕ} (I : ForcingIntervention ι)
    (V : VectorAR ι p) (X uhat : ℤ → Ω → EuclideanSpace ℝ ι) {s : ℤ} (h : I.startTime ≤ s)
    (ω : Ω) :
    simulateForcingCounterfactualInt I V X uhat s ω =
      I.diagScale⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target + ∑ k : Fin p,
        (V.lag k).toEuclideanLin
          (simulateForcingCounterfactualInt I V X uhat (s - ((k : ℕ) + 1 : ℤ)) ω) + uhat s ω) := by
  rw [simulateForcingCounterfactualInt, dite_eq_right (not_lt.mpr h)]

/-- For `s ≥ I.startTime`, `simulateForcingCounterfactualInt` satisfies the reduced `VAR(p)`
update of `I.toIntervenedVAR V` driven by `I.diagScale⁻¹ uhat`. -/
theorem simulateForcingCounterfactualInt_eq_toIntervenedVAR {p : ℕ} (I : ForcingIntervention ι)
    (V : VectorAR ι p) (X uhat : ℤ → Ω → EuclideanSpace ℝ ι) {s : ℤ} (h : I.startTime ≤ s)
    (ω : Ω) :
    simulateForcingCounterfactualInt I V X uhat s ω =
      (I.toIntervenedVAR V).intercept + ∑ k : Fin p, ((I.toIntervenedVAR V).lag k).toEuclideanLin
        (simulateForcingCounterfactualInt I V X uhat (s - ((k : ℕ) + 1 : ℤ)) ω) +
        I.diagScale⁻¹.toEuclideanLin (uhat s ω) := by
  rw [simulateForcingCounterfactualInt_of_ge I V X uhat h ω, map_add, map_add, map_sum]
  have hint : I.diagScale⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target) =
      (I.toIntervenedVAR V).intercept := rfl
  have hlag (k : Fin p) :
      I.diagScale⁻¹.toEuclideanLin ((V.lag k).toEuclideanLin
        (simulateForcingCounterfactualInt I V X uhat (s - ((k : ℕ) + 1 : ℤ)) ω)) =
      ((I.toIntervenedVAR V).lag k).toEuclideanLin
        (simulateForcingCounterfactualInt I V X uhat (s - ((k : ℕ) + 1 : ℤ)) ω) :=
    (toEuclideanLin_mul_apply _ _ _).symm
  simp_rw [hint, hlag]

/-- Exact pathwise factual recovery for forcing counterfactuals when `I.force = 0`
(`C-counterfactuals.tex`, line 93). -/
theorem simulateForcingCounterfactualInt_factual_recovery {p : ℕ} (I : ForcingIntervention ι)
    (V : VectorAR ι p) (X : ℤ → Ω → EuclideanSpace ℝ ι) (hF : I.force = 0) (s : ℤ) (ω : Ω) :
    simulateForcingCounterfactualInt I V X (abductResiduals V X) s ω = X s ω := by
  have hinv1 : I.diagScale⁻¹ = 1 := by
    rw [I.diagScale_inv_eq, ← Matrix.diagonal_one]
    congr 1; ext i; simp [hF]
  have haux : ∀ n : ℕ, ∀ r : ℤ, (r - (I.startTime - 1)).toNat = n →
      simulateForcingCounterfactualInt I V X (abductResiduals V X) r ω = X r ω := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hr
      by_cases hlt : r < I.startTime
      · exact simulateForcingCounterfactualInt_of_lt I V X _ hlt ω
      · have hge : I.startTime ≤ r := not_lt.1 hlt
        rw [simulateForcingCounterfactualInt_of_ge I V X _ hge ω, hinv1, toEuclideanLin_one_apply]
        have hrec : ∀ k : Fin p,
            simulateForcingCounterfactualInt I V X (abductResiduals V X)
              (r - ((k : ℕ) + 1 : ℤ)) ω = X (r - ((k : ℕ) + 1 : ℤ)) ω := fun k ↦
          ih _ (by omega) _ rfl
        simp_rw [hrec, hF, hadamard_zero_left, add_zero, abductResiduals]
        abel
  exact haux (s - (I.startTime - 1)).toNat s rfl

end RetrospectiveCounterfactuals

end Papers.arxiv_2410_10502
