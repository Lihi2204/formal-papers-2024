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

public import Papers.arxiv_2410_10502.InterventionalEquivalence
public import PaperLib.Statistics.Bayesian.MeanSquareError

import Mathlib.Probability.Independence.Process.Basic

/-!
# Observational Forecasting and MSE Optimality

Formalizes Appendix C.1 (`\label{app:forecasting}`, `appendices/C-counterfactuals.tex`) of
`arXiv:2410.10502v1` (interventional forecasting and retrospective counterfactuals appear in
`Counterfactuals.lean`):

1. **Observational MSE forecasting (`\label{app:forecasting}`, lines 4–22)**:
   - Recursive $h$-step VAR predictor `varForecastInt` / `varForecast`,
   - Noise past σ-algebra `noisePastSigma` and future white-noise conditional zero identity,
   - Conditional expectation identity `varForecastInt_ae_eq_condExp` and MSE variational
     optimality `varForecast_mse_optimal` via `MeanSquareError`.
2. **Forecast error expansion, covariance, and long-horizon limit (lines 23–28)**:
   - Error expansion `varForecast_error_eq_sum_irf` (`∑_{i < h} Φ_i u_{t₀ + h - i}`),
   - Forecast error covariance `forecastErrorCov`, `covMatrix_forecastError_eq`, Loewner
     monotonicity `forecastErrorCov_posSemidef_and_mono`, `tendsto_forecastErrorCov`, and
     long-horizon forecast convergence `tendsto_varForecast_eq_woldMean` (`→ V.woldMean`).

## Source correspondence

- `appendices/C-counterfactuals.tex`: Section C.1
  (`\label{app:forecasting}`, lines 4–28).

## Formalization Notes

`appendices/C-counterfactuals.tex` (line 27) states that each forecast-error covariance summand
`Φ_i Σ_u Φ_i'` is positive definite (`PosDef`); `forecastErrorCov_posSemidef_and_mono`
formalizes the sharp positive-semidefinite (`PosSemidef`) monotonicity bound (see `Errata.lean`
for `erratumForecastSummand_not_posDef`).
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

/-! ### 1. Recursive VAR Forecasting and MSE Optimality -/

section ObservationalForecasting

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- Recursive VAR forecast (`eq:recursive_expected_var`): equals `X s ω` for `s ≤ t₀`, and
`V.intercept + ∑ k, A_k * forecast(s - (k + 1))` for `s > t₀`. -/
def varForecastInt {p : ℕ} (V : VectorAR ι p) (X : ℤ → Ω → EuclideanSpace ℝ ι)
    (t₀ s : ℤ) (ω : Ω) : EuclideanSpace ℝ ι :=
  if _h : s ≤ t₀ then X s ω
  else V.intercept + ∑ k : Fin p,
    (V.lag k).toEuclideanLin (varForecastInt V X t₀ (s - ((k : ℕ) + 1 : ℤ)) ω)
termination_by (s - t₀).toNat
decreasing_by omega

/-- `h`-step ahead forecast `E[X_{t₀ + h} | X_{≤ t₀}]` (`h : ℕ`). -/
def varForecast {p : ℕ} (V : VectorAR ι p) (X : ℤ → Ω → EuclideanSpace ℝ ι)
    (t₀ : ℤ) (h : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
  varForecastInt V X t₀ (t₀ + h) ω

lemma varForecast_def {p : ℕ} (V : VectorAR ι p) (X : ℤ → Ω → EuclideanSpace ℝ ι)
    (t₀ : ℤ) (h : ℕ) (ω : Ω) :
    varForecast V X t₀ h ω = varForecastInt V X t₀ (t₀ + h) ω := rfl

lemma varForecastInt_of_le {p : ℕ} (V : VectorAR ι p) (X : ℤ → Ω → EuclideanSpace ℝ ι)
    {t₀ s : ℤ} (h : s ≤ t₀) (ω : Ω) : varForecastInt V X t₀ s ω = X s ω := by
  rw [varForecastInt, dite_eq_left h]

lemma varForecastInt_of_gt {p : ℕ} (V : VectorAR ι p) (X : ℤ → Ω → EuclideanSpace ℝ ι)
    {t₀ s : ℤ} (h : t₀ < s) (ω : Ω) :
    varForecastInt V X t₀ s ω = V.intercept + ∑ k : Fin p,
      (V.lag k).toEuclideanLin (varForecastInt V X t₀ (s - ((k : ℕ) + 1 : ℤ)) ω) := by
  rw [varForecastInt, dite_eq_right (not_le.mpr h)]

@[simp] lemma varForecast_zero {p : ℕ} (V : VectorAR ι p) (X : ℤ → Ω → EuclideanSpace ℝ ι)
    (t₀ : ℤ) (ω : Ω) : varForecast V X t₀ 0 ω = X t₀ ω := by
  simp [varForecast, varForecastInt_of_le _ _ le_rfl]

lemma varForecast_one {p : ℕ} (V : VectorAR ι p) (X : ℤ → Ω → EuclideanSpace ℝ ι)
    (t₀ : ℤ) (ω : Ω) :
    varForecast V X t₀ 1 ω = V.intercept + ∑ k : Fin p,
      (V.lag k).toEuclideanLin (X (t₀ + 1 - ((k : ℕ) + 1 : ℤ)) ω) := by
  rw [varForecast, Nat.cast_one, varForecastInt_of_gt _ _ (by omega)]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [varForecastInt_of_le _ _ (by omega)]

lemma varForecastInt_stronglyMeasurable {p : ℕ} (V : VectorAR ι p)
    {mPast : MeasurableSpace Ω} {X : ℤ → Ω → EuclideanSpace ℝ ι} {t₀ : ℤ}
    (hX : ∀ s ≤ t₀, StronglyMeasurable[mPast] (X s)) (s : ℤ) :
    StronglyMeasurable[mPast] (varForecastInt V X t₀ s) := by
  have haux : ∀ n : ℕ, ∀ r : ℤ, (r - t₀).toNat = n →
      StronglyMeasurable[mPast] (varForecastInt V X t₀ r) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hr
      by_cases hle : r ≤ t₀
      · have heq : varForecastInt V X t₀ r = X r := funext (varForecastInt_of_le V X hle)
        rw [heq]; exact hX r hle
      · have heq : varForecastInt V X t₀ r = fun ω ↦ V.intercept + ∑ k : Fin p,
            (V.lag k).toEuclideanLin (varForecastInt V X t₀ (r - ((k : ℕ) + 1 : ℤ)) ω) :=
          funext (varForecastInt_of_gt V X (not_le.1 hle))
        rw [heq]
        refine stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ ?_)
        have hlt : (r - ((k : ℕ) + 1 : ℤ) - t₀).toNat < n := by omega
        exact (V.lag k).toEuclideanLin.continuous_of_finiteDimensional.comp_stronglyMeasurable
          (ih _ hlt _ rfl)
  exact haux (s - t₀).toNat s rfl

lemma varForecastInt_memLp [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} (V : VectorAR ι p) {X : ℤ → Ω → EuclideanSpace ℝ ι} {t₀ : ℤ}
    (hX : ∀ s ≤ t₀, MemLp (X s) 2 P) (s : ℤ) : MemLp (varForecastInt V X t₀ s) 2 P := by
  have haux : ∀ n : ℕ, ∀ r : ℤ, (r - t₀).toNat = n → MemLp (varForecastInt V X t₀ r) 2 P := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hr
      by_cases hle : r ≤ t₀
      · have heq : varForecastInt V X t₀ r = X r := funext (varForecastInt_of_le V X hle)
        rw [heq]; exact hX r hle
      · have heq : varForecastInt V X t₀ r = fun ω ↦ V.intercept + ∑ k : Fin p,
            (V.lag k).toEuclideanLin (varForecastInt V X t₀ (r - ((k : ℕ) + 1 : ℤ)) ω) :=
          funext (varForecastInt_of_gt V X (not_le.1 hle))
        rw [heq]
        refine (memLp_const V.intercept).add (memLp_finsetSum _ fun k _ ↦ ?_)
        have hlt : (r - ((k : ℕ) + 1 : ℤ) - t₀).toNat < n := by omega
        exact (V.lag k).toEuclideanLin.toContinuousLinearMap.comp_memLp' (ih _ hlt _ rfl)
  exact haux (s - t₀).toNat s rfl

end ObservationalForecasting

section NoisePast

variable {ι Ω : Type*}

/-- Canonical noise past σ-algebra generated by `{u r | r ≤ t₀}` via measurable versions of `u`. -/
@[instance_reducible]
def noisePastSigma [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (u : ℤ → Ω → EuclideanSpace ℝ ι) (hu : ∀ t : ℤ, AEMeasurable (u t) P)
    (t₀ : ℤ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (r : {r : ℤ // r ≤ t₀}) ↦ (hu r.1).mk (u r.1) ω) inferInstance

lemma noisePastSigma_le [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (u : ℤ → Ω → EuclideanSpace ℝ ι) (hu : ∀ t : ℤ, AEMeasurable (u t) P) (t₀ : ℤ) :
    noisePastSigma P u hu t₀ ≤ mΩ := by
  refine Measurable.comap_le (measurable_pi_iff.2 fun r ↦ (hu r.1).measurable_mk)

/-- For i.i.d. white noise `u` and any `t > t₀`, `u t` is independent of `noisePastSigma P u hu t₀`,
hence `P[u t | noisePastSigma P u hu t₀] =ᵐ[P] 0`. -/
theorem condExp_whiteNoise_noisePastSigma [Fintype ι] [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ}
    (hu : IsIIDWhiteNoise u covU P) (t₀ : ℤ) {t : ℤ} (ht : t₀ < t) :
    let ha := fun s : ℤ ↦ (hu.2.1 s).aemeasurable_fst
    P[u t | noisePastSigma P u ha t₀] =ᵐ[P] 0 := by
  intro ha
  let u_mk : ℤ → Ω → EuclideanSpace ℝ ι := fun s ↦ (ha s).mk (u s)
  have hu_mk_meas (s : ℤ) : Measurable (u_mk s) := (ha s).measurable_mk
  have hu_mk_ae (s : ℤ) : u_mk s =ᵐ[P] u s := (ha s).ae_eq_mk.symm
  have hind_mk : iIndepFun u_mk P := hu.1.congr fun s ↦ (hu_mk_ae s).symm
  let I : Set ℤ := {t}
  let J : Set ℤ := {r : ℤ | r ≤ t₀}
  have hIJ : Disjoint I J := by
    rw [Set.disjoint_left]; rintro s hs1 hs2
    have hst : s = t := hs1
    have hle : s ≤ t₀ := hs2
    omega
  have hind_IJ := hind_mk.indepFun_set I J hIJ hu_mk_meas
  have hmap1 : Measurable (fun f : I → EuclideanSpace ℝ ι ↦ f ⟨t, Set.mem_singleton t⟩) :=
    measurable_pi_apply (⟨t, Set.mem_singleton t⟩ : I)
  have hmap2 : Measurable (fun f : J → EuclideanSpace ℝ ι ↦
      fun r : {r : ℤ // r ≤ t₀} ↦ f (⟨r.1, r.2⟩ : J)) :=
    measurable_pi_iff.2 fun r ↦ measurable_pi_apply (⟨r.1, r.2⟩ : J)
  have hind_pair : IndepFun (u_mk t)
      (fun ω (r : {r : ℤ // r ≤ t₀}) ↦ u_mk r.1 ω) P :=
    hind_IJ.comp hmap1 hmap2
  have hind_m : Indep (MeasurableSpace.comap (u_mk t) inferInstance)
      (noisePastSigma P u ha t₀) P :=
    (IndepFun_iff_Indep (u_mk t) _ P).1 hind_pair
  have hce := MeasureTheory.condExp_indep_eq (hu_mk_meas t).comap_le (noisePastSigma_le P u ha t₀)
    (stronglyMeasurable_iff_measurable.2 measurable_id |>.comp_measurable
      (Measurable.of_comap_le le_rfl)) hind_m
  have hmean0 : ∫ ω, u_mk t ω ∂P = 0 := by
    rw [integral_congr_ae (hu_mk_ae t), (hu.2.1 t).integral_eq, hu.2.2.2.1]
  exact (condExp_congr_ae (hu_mk_ae t).symm).trans
    (hce.trans (EventuallyEq.of_eq (funext fun _ ↦ hmean0)))

end NoisePast

section CondExpForecast

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- Conditional expectation identity (`eq:recursive_expected_var`): if `mPast ≤ mΩ`, past states
`X s` (`s ≤ t₀`) are `mPast`-strongly measurable and `L²`, and future innovations satisfy
`P[u t | mPast] =ᵐ[P] 0` (`t > t₀`), then `varForecastInt V X t₀ s =ᵐ[P] P[X s | mPast]` for
every `s : ℤ`. -/
theorem varForecastInt_ae_eq_condExp {mPast : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hm : mPast ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} (V : VectorAR ι p) {X u : ℤ → Ω → EuclideanSpace ℝ ι} (t₀ : ℤ)
    (hsol : ∀ t : ℤ, t₀ < t → ∀ᵐ ω ∂P,
      X t ω = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω) +
        u t ω)
    (hX_mem : ∀ s : ℤ, MemLp (X s) 2 P) (hu_mem : ∀ t : ℤ, MemLp (u t) 2 P)
    (hX_past : ∀ s ≤ t₀, StronglyMeasurable[mPast] (X s))
    (hu_ce : ∀ t : ℤ, t₀ < t → P[u t | mPast] =ᵐ[P] 0) (s : ℤ) :
    varForecastInt V X t₀ s =ᵐ[P] P[X s | mPast] := by
  have haux : ∀ n : ℕ, ∀ r : ℤ, (r - t₀).toNat = n →
      varForecastInt V X t₀ r =ᵐ[P] P[X r | mPast] := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hr
      by_cases hle : r ≤ t₀
      · have heq : varForecastInt V X t₀ r = X r := funext (varForecastInt_of_le V X hle)
        rw [heq]
        exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm (hX_past r hle)
          ((hX_mem r).integrable one_le_two)).symm
      · have hgt : t₀ < r := not_le.1 hle
        have hstep := hsol r hgt
        have hlhs : P[X r | mPast] =ᵐ[P]
            P[fun ω ↦ V.intercept + ∑ k : Fin p,
              (V.lag k).toEuclideanLin (X (r - ((k : ℕ) + 1 : ℤ)) ω) + u r ω | mPast] :=
          condExp_congr_ae hstep
        have hint_sum : Integrable (fun ω ↦
            V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X (r - ((k : ℕ) + 1 : ℤ)) ω))
            P :=
          (integrable_const V.intercept).add (integrable_finsetSum _ fun k _ ↦
            ((V.lag k).toEuclideanLin.toContinuousLinearMap.comp_memLp'
              (hX_mem (r - ((k : ℕ) + 1 : ℤ)))).integrable one_le_two)
        have hadd1 : P[fun ω ↦ (V.intercept + ∑ k : Fin p,
              (V.lag k).toEuclideanLin (X (r - ((k : ℕ) + 1 : ℤ)) ω)) + u r ω | mPast] =ᵐ[P]
            P[fun ω ↦ V.intercept + ∑ k : Fin p,
              (V.lag k).toEuclideanLin (X (r - ((k : ℕ) + 1 : ℤ)) ω) | mPast] +
              P[u r | mPast] :=
          condExp_add hint_sum ((hu_mem r).integrable one_le_two) mPast
        have hadd2 : P[fun ω ↦ V.intercept + ∑ k : Fin p,
              (V.lag k).toEuclideanLin (X (r - ((k : ℕ) + 1 : ℤ)) ω) | mPast] =ᵐ[P]
            (fun _ ↦ V.intercept) + P[fun ω ↦ ∑ k : Fin p,
              (V.lag k).toEuclideanLin (X (r - ((k : ℕ) + 1 : ℤ)) ω) | mPast] := by
          let fsum : Ω → EuclideanSpace ℝ ι := fun ω ↦
            ∑ k : Fin p, (V.lag k).toEuclideanLin (X (r - ((k : ℕ) + 1 : ℤ)) ω)
          have hsum_int : Integrable fsum P := integrable_finsetSum Finset.univ fun k _ ↦
            ((V.lag k).toEuclideanLin.toContinuousLinearMap.comp_memLp'
              (hX_mem (r - ((k : ℕ) + 1 : ℤ)))).integrable one_le_two
          have hs := condExp_add (integrable_const V.intercept) hsum_int mPast
          have hpi : (fun _ ↦ V.intercept) + fsum = fun ω ↦ V.intercept + fsum ω := rfl
          rw [hpi] at hs
          filter_upwards [hs, EventuallyEq.of_eq (condExp_const (μ := P) hm V.intercept)] with
            ω h1 h2
          simpa [fsum, Pi.add_apply, h2] using h1
        have hsum_ce : P[fun ω ↦ ∑ k : Fin p,
              (V.lag k).toEuclideanLin (X (r - ((k : ℕ) + 1 : ℤ)) ω) | mPast] =ᵐ[P]
            ∑ k : Fin p, P[fun ω ↦
              (V.lag k).toEuclideanLin (X (r - ((k : ℕ) + 1 : ℤ)) ω) | mPast] := by
          have hce_sum := condExp_finsetSum (s := (Finset.univ : Finset (Fin p)))
            (fun k _ ↦ ((V.lag k).toEuclideanLin.toContinuousLinearMap.comp_memLp'
              (hX_mem (r - ((k : ℕ) + 1 : ℤ)))).integrable one_le_two) mPast
          have hfun1 : (∑ k : Fin p, ((V.lag k).toEuclideanLin.toContinuousLinearMap ∘
              X (r - ((k : ℕ) + 1 : ℤ)))) =
              fun ω ↦ ∑ k : Fin p, (V.lag k).toEuclideanLin (X (r - ((k : ℕ) + 1 : ℤ)) ω) := by
            ext ω; simp
          have hfun2 : (∑ k : Fin p, P[((V.lag k).toEuclideanLin.toContinuousLinearMap ∘
              X (r - ((k : ℕ) + 1 : ℤ))) | mPast]) =
              ∑ k : Fin p, P[fun ω ↦
                (V.lag k).toEuclideanLin (X (r - ((k : ℕ) + 1 : ℤ)) ω) | mPast] := rfl
          rwa [hfun1, hfun2] at hce_sum
        have hlag_ce (k : Fin p) : P[fun ω ↦
              (V.lag k).toEuclideanLin (X (r - ((k : ℕ) + 1 : ℤ)) ω) | mPast] =ᵐ[P]
            fun ω ↦ (V.lag k).toEuclideanLin (P[X (r - ((k : ℕ) + 1 : ℤ)) | mPast] ω) := by
          have hlin := (((V.lag k).toEuclideanLin.toContinuousLinearMap).comp_condExp_add_const_comm
            hm ((hX_mem (r - ((k : ℕ) + 1 : ℤ))).integrable one_le_two)
            (0 : EuclideanSpace ℝ ι)).symm
          change P[fun y ↦ (V.lag k).toEuclideanLin (X (r - ((k : ℕ) + 1 : ℤ)) y) + 0 | mPast]
              =ᵐ[P]
            fun x ↦ (V.lag k).toEuclideanLin (P[X (r - ((k : ℕ) + 1 : ℤ)) | mPast] x) + 0 at hlin
          simpa only [add_zero] using hlin
        have hih_all : ∀ᵐ ω ∂P, ∀ k : Fin p,
            varForecastInt V X t₀ (r - ((k : ℕ) + 1 : ℤ)) ω =
              P[X (r - ((k : ℕ) + 1 : ℤ)) | mPast] ω :=
          ae_all_iff.2 fun k ↦ ih _ (by omega) _ rfl
        filter_upwards [hlhs, hadd1, hadd2, hsum_ce, ae_all_iff.2 hlag_ce, hu_ce r hgt, hih_all]
          with ω h1 h2 h3 h4 h5 hu0 hih
        rw [varForecastInt_of_gt V X hgt]
        have hu_zero : P[u r | mPast] ω = 0 := hu0
        have hce_sum : (∑ k : Fin p, P[fun ω' ↦
              (V.lag k).toEuclideanLin (X (r - ((k : ℕ) + 1 : ℤ)) ω') | mPast] ω) =
            ∑ k : Fin p, (V.lag k).toEuclideanLin
              (varForecastInt V X t₀ (r - ((k : ℕ) + 1 : ℤ)) ω) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [h5 k, ← hih k]
        rw [h1, h2]; simp only [Pi.add_apply]
        rw [hu_zero, add_zero, h3]; simp only [Pi.add_apply]
        rw [h4]; simp only [Finset.sum_apply] at hce_sum ⊢
        rw [hce_sum]
  exact haux (s - t₀).toNat s rfl

/-- `h`-step conditional expectation identity: `varForecast V X t₀ h =ᵐ[P] P[X (t₀ + h) | mPast]`.
-/
theorem varForecast_ae_eq_condExp {mPast : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hm : mPast ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} (V : VectorAR ι p) {X u : ℤ → Ω → EuclideanSpace ℝ ι} (t₀ : ℤ)
    (hsol : ∀ t : ℤ, t₀ < t → ∀ᵐ ω ∂P,
      X t ω = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω) +
        u t ω)
    (hX_mem : ∀ s : ℤ, MemLp (X s) 2 P) (hu_mem : ∀ t : ℤ, MemLp (u t) 2 P)
    (hX_past : ∀ s ≤ t₀, StronglyMeasurable[mPast] (X s))
    (hu_ce : ∀ t : ℤ, t₀ < t → P[u t | mPast] =ᵐ[P] 0) (h : ℕ) :
    varForecast V X t₀ h =ᵐ[P] P[X (t₀ + h) | mPast] :=
  varForecastInt_ae_eq_condExp hm V t₀ hsol hX_mem hu_mem hX_past hu_ce (t₀ + h)

/-- MSE optimality of `varForecast` (`appendices/C-counterfactuals.tex`, lines 7–11): among all
`mPast`-strongly measurable `L²` predictors `W`, `varForecast V X t₀ h` uniquely minimizes
`∫ ω, ‖X (t₀ + h) ω - W ω‖ ^ 2 ∂P`. -/
theorem varForecast_mse_optimal {mPast : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hm : mPast ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} (V : VectorAR ι p) {X u : ℤ → Ω → EuclideanSpace ℝ ι} (t₀ : ℤ)
    (hsol : ∀ t : ℤ, t₀ < t → ∀ᵐ ω ∂P,
      X t ω = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω) +
        u t ω)
    (hX_mem : ∀ s : ℤ, MemLp (X s) 2 P) (hu_mem : ∀ t : ℤ, MemLp (u t) 2 P)
    (hX_past : ∀ s ≤ t₀, StronglyMeasurable[mPast] (X s))
    (hu_ce : ∀ t : ℤ, t₀ < t → P[u t | mPast] =ᵐ[P] 0) (h : ℕ) :
    ∀ W : Ω → EuclideanSpace ℝ ι, StronglyMeasurable[mPast] W → MemLp W 2 P →
      ∫ ω, ‖X (t₀ + h) ω - varForecast V X t₀ h ω‖ ^ 2 ∂P ≤
        ∫ ω, ‖X (t₀ + h) ω - W ω‖ ^ 2 ∂P := by
  have hce := varForecast_ae_eq_condExp hm V t₀ hsol hX_mem hu_mem hX_past hu_ce h
  have hsm := varForecastInt_stronglyMeasurable V (mPast := mPast) hX_past (t₀ + h)
  have hmem := varForecastInt_memLp V (t₀ := t₀) (fun s _ ↦ hX_mem s) (t₀ + h)
  exact (ProbabilityTheory.forall_integral_norm_sub_sq_le_iff_ae_eq_condExp hm
    (hX_mem (t₀ + h)) hsm hmem).2 hce

end CondExpForecast

/-! ### 2. Forecast Error Expansion, MSE Covariance, and Long-Horizon Limit -/

section ForecastError

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact `h`-step forecast error expansion (`C-counterfactuals.tex`, line 25):
`X (t₀ + h) - varForecast V X t₀ h =ᵐ[P] ∑_{i=0}^{h-1} Φ_i u_{t₀ + h - i}`. -/
theorem varForecast_error_eq_sum_irf [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} (V : VectorAR ι p) {X u : ℤ → Ω → EuclideanSpace ℝ ι} (t₀ : ℤ)
    (hsol : ∀ t : ℤ, t₀ < t → ∀ᵐ ω ∂P,
      X t ω = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω) +
        u t ω) (h : ℕ) :
    (fun ω ↦ X (t₀ + h) ω - varForecast V X t₀ h ω) =ᵐ[P]
      fun ω ↦ ∑ i ∈ Finset.range h, (V.irf i).toEuclideanLin (u (t₀ + h - (i : ℤ)) ω) := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    cases h with
    | zero =>
      refine Eventually.of_forall fun ω ↦ ?_
      simp [varForecast_zero]
    | succ n =>
      have hlag (k : Fin p) :
          (fun ω ↦ X (t₀ + (n + 1 : ℕ) - ((k : ℕ) + 1 : ℤ)) ω -
            varForecastInt V X t₀ (t₀ + (n + 1 : ℕ) - ((k : ℕ) + 1 : ℤ)) ω) =ᵐ[P]
          fun ω ↦ if (k : ℕ) + 1 ≤ n + 1 then
            ∑ i ∈ Finset.range (n + 1 - ((k : ℕ) + 1)),
              (V.irf i).toEuclideanLin (u (t₀ + (n + 1 : ℕ) - ((k : ℕ) + 1 : ℤ) - (i : ℤ)) ω)
          else 0 := by
        by_cases hkn : (k : ℕ) + 1 ≤ n + 1
        · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = (n + 1 : ℤ) - ((k : ℕ) + 1 : ℤ) :=
            ⟨n + 1 - ((k : ℕ) + 1), by omega⟩
          have hj_lt : j < n + 1 := by omega
          have heq : t₀ + (n + 1 : ℕ) - ((k : ℕ) + 1 : ℤ) = t₀ + j := by omega
          simpa only [heq, hkn, ↓reduceIte, varForecast,
            show j = n + 1 - ((k : ℕ) + 1) by omega] using ih j hj_lt
        · have hle : t₀ + (n + 1 : ℕ) - ((k : ℕ) + 1 : ℤ) ≤ t₀ := by omega
          refine Eventually.of_forall fun ω ↦ ?_
          dsimp only
          rw [varForecastInt_of_le V X hle, sub_self, ite_eq_right (fun hk ↦ absurd hk hkn)]
      filter_upwards [hsol (t₀ + (n + 1 : ℕ)) (by omega), ae_all_iff.2 hlag] with ω hω hlagω
      have hgt : t₀ < t₀ + (n + 1 : ℕ) := by omega
      have herr : X (t₀ + (n + 1 : ℕ)) ω - varForecast V X t₀ (n + 1) ω =
          u (t₀ + (n + 1 : ℕ)) ω + ∑ k : Fin p, (V.lag k).toEuclideanLin
            (X (t₀ + (n + 1 : ℕ) - ((k : ℕ) + 1 : ℤ)) ω -
              varForecastInt V X t₀ (t₀ + (n + 1 : ℕ) - ((k : ℕ) + 1 : ℤ)) ω) := by
        rw [varForecast, varForecastInt_of_gt V X hgt, hω]
        simp only [map_sub, Finset.sum_sub_distrib]; abel
      rw [herr]
      simp_rw [hlagω]
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, sub_zero, VectorAR.irf_zero, toEuclideanLin_one_apply, add_comm]
      congr 1
      have hs (l : ℕ) : (V.irf (l + 1)).toEuclideanLin
            (u (t₀ + (n + 1 : ℕ) - ((l + 1 : ℕ) : ℤ)) ω) =
          ∑ k : Fin p, if (k : ℕ) + 1 ≤ l + 1 then
            (V.lag k).toEuclideanLin ((V.irf (l + 1 - ((k : ℕ) + 1))).toEuclideanLin
              (u (t₀ + (n + 1 : ℕ) - ((l + 1 : ℕ) : ℤ)) ω))
          else 0 := by
        rw [V.irf_eq_sum_left (Nat.succ_pos l), map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with h
        · rw [toEuclideanLin_mul_apply]
        · simp
      simp_rw [hs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkn : (k : ℕ) + 1 ≤ n + 1
      · simp only [hkn, ↓reduceIte, map_sum]
        have hf_eq : (∑ l ∈ Finset.range n, if (k : ℕ) + 1 ≤ l + 1 then
            (V.lag k).toEuclideanLin ((V.irf (l + 1 - ((k : ℕ) + 1))).toEuclideanLin
              (u (t₀ + (n + 1 : ℕ) - ((l + 1 : ℕ) : ℤ)) ω))
            else 0) =
          ∑ l ∈ Finset.Ico (k : ℕ) n,
            (V.lag k).toEuclideanLin ((V.irf (l - (k : ℕ))).toEuclideanLin
              (u (t₀ + (n + 1 : ℕ) - ((k : ℕ) + 1 : ℤ) - ((l - (k : ℕ) : ℕ) : ℤ)) ω)) := by
          rw [← Finset.sum_filter]
          have hf : (Finset.range n).filter (fun l ↦ (k : ℕ) + 1 ≤ l + 1) =
              Finset.Ico (k : ℕ) n := by
            ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hf]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hk_le : (k : ℕ) ≤ l := (Finset.mem_Ico.1 hl).1
          have h1 : l + 1 - ((k : ℕ) + 1) = l - (k : ℕ) := by omega
          have h2 : t₀ + (n + 1 : ℕ) - ((l + 1 : ℕ) : ℤ) =
              t₀ + (n + 1 : ℕ) - ((k : ℕ) + 1 : ℤ) - ((l - (k : ℕ) : ℕ) : ℤ) := by omega
          rw [h1, h2]
        rw [hf_eq, Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr (by congr 1; omega) fun j _ ↦ ?_
        have h1 : (k : ℕ) + j - (k : ℕ) = j := by omega
        rw [h1]
      · simp only [hkn, ↓reduceIte, map_zero]
        refine (Finset.sum_eq_zero fun l hl ↦ ?_).symm
        have hlt : ¬ (k : ℕ) + 1 ≤ l + 1 := by have := Finset.mem_range.1 hl; omega
        rw [ite_eq_right hlt]

/-- `h`-step forecast error covariance (MSE) matrix `∑_{i < h} Φ_i Σ_u Φ_iᵀ`
(`C-counterfactuals.tex`, line 25). -/
def forecastErrorCov {p : ℕ} (V : VectorAR ι p) (covU : Matrix ι ι ℝ) (h : ℕ) : Matrix ι ι ℝ :=
  ∑ i ∈ Finset.range h, V.irf i * covU * (V.irf i)ᵀ

lemma forecastErrorCov_def {p : ℕ} (V : VectorAR ι p) (covU : Matrix ι ι ℝ) (h : ℕ) :
    forecastErrorCov V covU h = ∑ i ∈ Finset.range h, V.irf i * covU * (V.irf i)ᵀ := rfl

@[simp] lemma forecastErrorCov_zero {p : ℕ} (V : VectorAR ι p) (covU : Matrix ι ι ℝ) :
    forecastErrorCov V covU 0 = 0 := by simp [forecastErrorCov]

lemma forecastErrorCov_succ {p : ℕ} (V : VectorAR ι p) (covU : Matrix ι ι ℝ) (h : ℕ) :
    forecastErrorCov V covU (h + 1) =
      forecastErrorCov V covU h + V.irf h * covU * (V.irf h)ᵀ := by
  simp [forecastErrorCov, Finset.sum_range_succ]

/-- Exact covariance matrix of the `h`-step forecast error `X (t₀ + h) - varForecast V X t₀ h`. -/
theorem covMatrix_forecastError_eq [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} (V : VectorAR ι p) {X u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ}
    (hu : IsVecWhiteNoise u covU P) (t₀ : ℤ)
    (hsol : ∀ t : ℤ, t₀ < t → ∀ᵐ ω ∂P,
      X t ω = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω) +
        u t ω) (h : ℕ) :
    TauCeti.covMatrix (P.map fun ω ↦ X (t₀ + h) ω - varForecast V X t₀ h ω) =
      forecastErrorCov V covU h := by
  let S : Ω → EuclideanSpace ℝ ι := fun ω ↦
    ∑ i ∈ Finset.range h, (V.irf i).toEuclideanLin (u (t₀ + h - (i : ℤ)) ω)
  have herr := varForecast_error_eq_sum_irf V t₀ hsol h
  have hS_mem : MemLp S 2 P := memLp_finsetSum _ fun i _ ↦
    (V.irf i).toEuclideanLin.toContinuousLinearMap.comp_memLp' (hu.1 _)
  have hmap_eq : P.map (fun ω ↦ X (t₀ + h) ω - varForecast V X t₀ h ω) = P.map S :=
    Measure.map_congr herr
  rw [hmap_eq]
  ext a b
  rw [ProbabilityTheory.covMatrix_map_apply hS_mem a b]
  have hcoord (c : ι) : (fun ω ↦ S ω c) = ∑ i ∈ Finset.range h,
      fun ω ↦ ((V.irf i).toEuclideanLin (u (t₀ + h - (i : ℤ)) ω)) c := by
    ext ω; simp [S]
  have hterm_mem (i : ℕ) (c : ι) :
      MemLp (fun ω ↦ ((V.irf i).toEuclideanLin (u (t₀ + h - (i : ℤ)) ω)) c) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp'
      ((V.irf i).toEuclideanLin.toContinuousLinearMap.comp_memLp' (hu.1 _))
  rw [hcoord a, hcoord b,
    ProbabilityTheory.covariance_sum_sum' (fun i _ ↦ hterm_mem i a) (fun j _ ↦ hterm_mem j b)]
  have hcov_ij (i j : ℕ) :
      cov[fun ω ↦ ((V.irf i).toEuclideanLin (u (t₀ + h - (i : ℤ)) ω)) a,
          fun ω ↦ ((V.irf j).toEuclideanLin (u (t₀ + h - (j : ℤ)) ω)) b; P] =
        if i = j then (V.irf i * covU * (V.irf i)ᵀ) a b else 0 := by
    have hla (s : ℤ) (c : ι) (M : Matrix ι ι ℝ) :
        (fun ω ↦ (M.toEuclideanLin (u s ω)) c) = ∑ d : ι, fun ω ↦ M c d * u s ω d := by
      ext ω; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have huc_mem (s : ℤ) (c : ι) : MemLp (fun ω ↦ u s ω c) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' (hu.1 s)
    rw [hla _ a (V.irf i), hla _ b (V.irf j),
      ProbabilityTheory.covariance_sum_sum (fun c ↦ (huc_mem _ c).const_mul (V.irf i a c))
        (fun d ↦ (huc_mem _ d).const_mul (V.irf j b d))]
    simp_rw [ProbabilityTheory.covariance_const_mul_left,
      ProbabilityTheory.covariance_const_mul_right]
    split_ifs with hij
    · subst hij
      have hcov_cd (c d : ι) :
          cov[fun ω ↦ u (t₀ + h - (i : ℤ)) ω c, fun ω ↦ u (t₀ + h - (i : ℤ)) ω d; P] =
            covU c d := by
        rw [← ProbabilityTheory.covMatrix_map_apply (hu.1 _), hu.2.2.1]
      simp_rw [hcov_cd]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    · have hts : t₀ + h - (i : ℤ) ≠ t₀ + h - (j : ℤ) := by omega
      simp [hu.2.2.2 _ _ hts]
  simp_rw [hcov_ij]
  simp only [forecastErrorCov, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (fun hm ↦ absurd hi hm)]
  simp

/-- Every increment `V.irf i * covU * (V.irf i)ᵀ` is positive semidefinite, so `forecastErrorCov`
is positive semidefinite and monotonically nondecreasing in Loewner order (`C-counterfactuals.tex`,
lines 26–27). -/
theorem forecastErrorCov_posSemidef_and_mono {p : ℕ} (V : VectorAR ι p) {covU : Matrix ι ι ℝ}
    (hcov : covU.PosSemidef) :
    (∀ h : ℕ, (forecastErrorCov V covU h).PosSemidef) ∧
      ∀ {h₁ h₂ : ℕ}, h₁ ≤ h₂ →
        (forecastErrorCov V covU h₂ - forecastErrorCov V covU h₁).PosSemidef := by
  have hterm (i : ℕ) : (V.irf i * covU * (V.irf i)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hcov.mul_mul_conjTranspose_same (V.irf i)
  refine ⟨fun h ↦ ?_, fun {h₁ h₂} hle ↦ ?_⟩
  · induction h with
    | zero => simp [Matrix.PosSemidef.zero]
    | succ h ih => rw [forecastErrorCov_succ]; exact ih.add (hterm h)
  · have hsub : forecastErrorCov V covU h₂ - forecastErrorCov V covU h₁ =
        ∑ i ∈ Finset.Ico h₁ h₂, V.irf i * covU * (V.irf i)ᵀ := by
      simp only [forecastErrorCov]
      rw [← Finset.sum_range_add_sum_Ico (fun i ↦ V.irf i * covU * (V.irf i)ᵀ) hle,
        add_sub_cancel_left]
    rw [hsub]
    induction Finset.Ico h₁ h₂ using Finset.induction with
    | empty => simp [Matrix.PosSemidef.zero]
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hterm a).add ih

/-- Long-horizon convergence of the forecast MSE matrix (`C-counterfactuals.tex`, line 27):
`forecastErrorCov V covU h → maAutocov V.irf covU 0` as `h → ∞`. -/
theorem tendsto_forecastErrorCov {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable)
    (covU : Matrix ι ι ℝ) :
    Tendsto (forecastErrorCov V covU) atTop (𝓝 (maAutocov V.irf covU 0)) := by
  have hs : Summable fun l : ℕ ↦ V.irf l * covU * (V.irf l)ᵀ := by
    obtain ⟨C, ρ, _, hρ0, hρ1, hbd⟩ := hV.exists_irf_norm_bound
    refine Pi.summable.mpr fun a ↦ Pi.summable.mpr fun b ↦ ?_
    have hsum_entry : ∀ c d : ι,
        Summable fun l : ℕ ↦ covU c d * (V.irf l a c * V.irf l b d) := fun c d ↦ by
      refine (((summable_geometric_of_lt_one (mul_nonneg hρ0 hρ0)
        (by nlinarith : ρ * ρ < 1)).mul_left (|covU c d| * (C * C)))).of_norm_bounded fun l ↦ ?_
      have hb1 := hbd l a c
      have hb2 := hbd l b d
      have hnn : 0 ≤ C * ρ ^ l := (abs_nonneg _).trans hb1
      calc ‖covU c d * (V.irf l a c * V.irf l b d)‖
          = |covU c d| * (|V.irf l a c| * |V.irf l b d|) := by simp [Real.norm_eq_abs]
        _ ≤ |covU c d| * ((C * ρ ^ l) * (C * ρ ^ l)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hb1 hb2 (abs_nonneg _) hnn) (abs_nonneg _)
        _ = |covU c d| * (C * C) * (ρ * ρ) ^ l := by rw [mul_pow]; ring
    have heq : (fun l : ℕ ↦ (V.irf l * covU * (V.irf l)ᵀ) a b) =
        fun l : ℕ ↦ ∑ c : ι, ∑ d : ι, covU c d * (V.irf l a c * V.irf l b d) := by
      ext l; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    rw [heq]; exact summable_sum fun c _ ↦ summable_sum fun d _ ↦ hsum_entry c d
  have h0 : maAutocov V.irf covU 0 = ∑' l : ℕ, V.irf l * covU * (V.irf l)ᵀ := rfl
  rw [h0]
  exact hs.hasSum.tendsto_sum_nat

/-- Long-horizon deterministic convergence of the optimal forecast to the stationary mean
(`C-counterfactuals.tex`, line 27): `varForecast V X t₀ h ω → V.woldMean` as `h → ∞` for every
path `ω`. -/
theorem tendsto_varForecast_eq_woldMean {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable)
    (X : ℤ → Ω → EuclideanSpace ℝ ι) (t₀ : ℤ) (ω : Ω) :
    Tendsto (fun h : ℕ ↦ varForecast V X t₀ h ω) atTop (𝓝 V.woldMean) := by
  have hmean_eq : V.woldMean = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin V.woldMean := by
    have hinv : V.lagOne * V.lagOne⁻¹ = 1 := Matrix.mul_nonsing_inv V.lagOne hV.isUnit_det_lagOne
    have hsplit : V.lagOne⁻¹ = 1 + V.lagSum * V.lagOne⁻¹ := by
      rw [VectorAR.lagOne_def, Matrix.sub_mul, Matrix.one_mul] at hinv; exact eq_add_of_sub_eq hinv
    calc V.woldMean = (1 + V.lagSum * V.lagOne⁻¹).toEuclideanLin V.intercept := by
          rw [VectorAR.woldMean_def]; nth_rw 1 [hsplit]
      _ = V.intercept + (V.lagSum * V.lagOne⁻¹).toEuclideanLin V.intercept := by simp [map_add]
      _ = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin V.woldMean := by
          rw [VectorAR.lagSum_def, Matrix.sum_mul, map_sum, LinearMap.sum_apply]; congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by rw [toEuclideanLin_mul_apply]; rfl
  let V₀ : VectorAR ι p := ⟨0, V.lag⟩
  have hV₀ : V₀.IsStable := (VectorAR.isStable_congr_lag rfl).mpr hV
  let d : ℤ → EuclideanSpace ℝ ι := fun s ↦ varForecastInt V X t₀ s ω - V.woldMean
  have hd_post (s : ℤ) (hs : t₀ + 1 ≤ s) :
      d s = ∑ k : Fin p, (V.lag k).toEuclideanLin (d (s - ((k : ℕ) + 1 : ℤ))) := by
    dsimp [d]
    rw [varForecastInt_of_gt V X (by omega)]
    nth_rw 1 [hmean_eq]
    have hsum : ∑ k : Fin p, (V.lag k).toEuclideanLin
          (varForecastInt V X t₀ (s - ((k : ℕ) + 1 : ℤ)) ω - V.woldMean) =
        (∑ k : Fin p, (V.lag k).toEuclideanLin
          (varForecastInt V X t₀ (s - ((k : ℕ) + 1 : ℤ)) ω)) -
        (∑ k : Fin p, (V.lag k).toEuclideanLin V.woldMean) := by
      simp only [map_sub, Finset.sum_sub_distrib]
    rw [hsum, add_sub_add_left_eq_sub]
  let u₀ : ℤ → EuclideanSpace ℝ ι := fun s ↦
    if t₀ + 1 ≤ s then 0
    else d s - ∑ k : Fin p, (V.lag k).toEuclideanLin (d (s - ((k : ℕ) + 1 : ℤ)))
  have hsol : V₀.IsSolution (Measure.dirac ()) (fun s _ ↦ d s) (fun s _ ↦ u₀ s) := fun s ↦
    Eventually.of_forall fun _ ↦ by
      by_cases hs : t₀ + 1 ≤ s
      · have hnt : t₀ < s := by omega
        simp [V₀, u₀, hnt, hd_post s hs]
      · have hnt : ¬ t₀ < s := by omega
        simp [V₀, u₀, hnt]
  obtain ⟨K, ρ, hK0, hρ0, hρ1, hbd⟩ := hV₀.exists_irf_toEuclideanLin_opNorm_bound
  let L_lag : ℝ := ∑ k : Fin p, ‖(V.lag k).toEuclideanLin.toContinuousLinearMap‖
  let initSet : Finset ℤ := Finset.Icc (t₀ - (p : ℤ)) t₀
  let C_init : ℝ := initSet.sup' ⟨t₀, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩⟩ fun s ↦ ‖d s‖
  have hC_init0 : 0 ≤ C_init := (norm_nonneg (d t₀)).trans (Finset.le_sup' (fun s ↦ ‖d s‖)
    (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩))
  have hbd_step (h : ℕ) (hh : 1 ≤ h) :
      ‖d (t₀ + h)‖ ≤ (p : ℝ) * K * L_lag * C_init * ρ ^ (h - p) := by
    have hae := hsol.eval_sub_woldTrunc hh (t₀ + h)
    have hrem : d (t₀ + h) - V₀.woldTrunc (fun s _ ↦ u₀ s) h (t₀ + h) () =
        ∑ l ∈ Finset.range h, ∑ k : Fin p, if h ≤ l + (k : ℕ) + 1 then
          (V₀.irf l * V₀.lag k).toEuclideanLin (d (t₀ + h - (l + (k : ℕ) + 1 : ℤ)))
        else 0 := by
      by_contra hne
      have hnull : ({()} : Set Unit) ≤ {ω' | (fun _ ↦ d (t₀ + h)) ω' -
          V₀.woldTrunc (fun s _ ↦ u₀ s) h (t₀ + h) ω' ≠
          ∑ l ∈ Finset.range h, ∑ k : Fin p, if h ≤ l + (k : ℕ) + 1 then
            (V₀.irf l * V₀.lag k).toEuclideanLin (d (t₀ + h - (l + (k : ℕ) + 1 : ℤ)))
          else 0} := fun ω' _ ↦ hne
      have h1 : Measure.dirac () ({()} : Set Unit) = 0 := measure_mono_null hnull hae
      simp at h1
    have hw0 : V₀.woldTrunc (fun s _ ↦ u₀ s) h (t₀ + h) () = 0 := by
      simp only [VectorAR.woldTrunc_def, V₀, map_zero, Finset.sum_const_zero, zero_add]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hlt : t₀ < t₀ + h - (l : ℤ) := by have := Finset.mem_range.1 hl; omega
      simp [u₀, hlt]
    rw [hw0, sub_zero] at hrem
    have hterm_le (l : ℕ) (hl : l ∈ Finset.range h) (k : Fin p) :
        ‖if h ≤ l + (k : ℕ) + 1 then
          (V₀.irf l * V₀.lag k).toEuclideanLin (d (t₀ + h - (l + (k : ℕ) + 1 : ℤ))) else 0‖ ≤
        if h ≤ l + p then K * ρ ^ (h - p) * ‖(V.lag k).toEuclideanLin.toContinuousLinearMap‖ *
          C_init else 0 := by
      by_cases hcond : h ≤ l + (k : ℕ) + 1
      · have hcondp : h ≤ l + p := by omega
        have hnp : h - p ≤ l := by omega
        have hl_lt : l < h := Finset.mem_range.1 hl
        simp only [hcond, ↓reduceIte, hcondp]
        have hcomp : (V₀.irf l * V₀.lag k).toEuclideanLin
              (d (t₀ + h - (l + (k : ℕ) + 1 : ℤ))) =
            ((V₀.irf l).toEuclideanLin.toContinuousLinearMap.comp
              (V.lag k).toEuclideanLin.toContinuousLinearMap)
              (d (t₀ + h - (l + (k : ℕ) + 1 : ℤ))) := toEuclideanLin_mul_apply _ _ _
        rw [hcomp]
        have hop := ContinuousLinearMap.opNorm_comp_le
          (V₀.irf l).toEuclideanLin.toContinuousLinearMap
          (V.lag k).toEuclideanLin.toContinuousLinearMap
        have hd_bound : ‖d (t₀ + h - (l + (k : ℕ) + 1 : ℤ))‖ ≤ C_init := by
          refine Finset.le_sup' (fun s ↦ ‖d s‖) (Finset.mem_Icc.2 ⟨?_, ?_⟩)
          · have hk_lt : (k : ℕ) < p := k.isLt; omega
          · omega
        calc ‖_‖ ≤ ‖(V₀.irf l).toEuclideanLin.toContinuousLinearMap.comp
                (V.lag k).toEuclideanLin.toContinuousLinearMap‖ *
              ‖d (t₀ + h - (l + (k : ℕ) + 1 : ℤ))‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K * ρ ^ l * ‖(V.lag k).toEuclideanLin.toContinuousLinearMap‖) * C_init :=
              mul_le_mul (hop.trans (mul_le_mul_of_nonneg_right (hbd l) (norm_nonneg _))) hd_bound
                (norm_nonneg _) (by positivity)
          _ ≤ (K * ρ ^ (h - p) * ‖(V.lag k).toEuclideanLin.toContinuousLinearMap‖) * C_init := by
              have hpow : ρ ^ l ≤ ρ ^ (h - p) := pow_le_pow_of_le_one hρ0 hρ1.le hnp
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK0)
                  (norm_nonneg _)) hC_init0
      · simp only [hcond, ↓reduceIte, norm_zero]
        split_ifs
        · positivity
        · exact le_rfl
    have hM0 : 0 ≤ K * ρ ^ (h - p) * L_lag * C_init := by
      have hL0 : 0 ≤ L_lag := Finset.sum_nonneg fun k _ ↦ norm_nonneg _
      positivity
    calc ‖d (t₀ + h)‖
        = ‖∑ l ∈ Finset.range h, ∑ k : Fin p, if h ≤ l + (k : ℕ) + 1 then
            (V₀.irf l * V₀.lag k).toEuclideanLin (d (t₀ + h - (l + (k : ℕ) + 1 : ℤ)))
          else 0‖ := by rw [hrem]
      _ ≤ ∑ l ∈ Finset.range h, ∑ k : Fin p, ‖if h ≤ l + (k : ℕ) + 1 then
            (V₀.irf l * V₀.lag k).toEuclideanLin (d (t₀ + h - (l + (k : ℕ) + 1 : ℤ)))
          else 0‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ norm_sum_le _ _)
      _ ≤ ∑ l ∈ Finset.range h, ∑ k : Fin p,
            if h ≤ l + p then
              K * ρ ^ (h - p) * ‖(V.lag k).toEuclideanLin.toContinuousLinearMap‖ * C_init
            else 0 := Finset.sum_le_sum fun l hl ↦ Finset.sum_le_sum fun k _ ↦ hterm_le l hl k
      _ = ∑ l ∈ Finset.range h,
            if h ≤ l + p then K * ρ ^ (h - p) * L_lag * C_init else 0 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          by_cases hp : h ≤ l + p
          · simp only [hp, ↓reduceIte, L_lag, Finset.sum_mul, Finset.mul_sum]
          · simp [hp]
      _ = (((Finset.range h).filter (fun l ↦ h ≤ l + p)).card : ℝ) *
            (K * ρ ^ (h - p) * L_lag * C_init) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) * (K * ρ ^ (h - p) * L_lag * C_init) := by
          refine mul_le_mul_of_nonneg_right ?_ hM0
          have hsub : (Finset.range h).filter (fun l ↦ h ≤ l + p) ⊆ Finset.Ico (h - p) h := by
            intro l hl
            rw [Finset.mem_filter, Finset.mem_range] at hl
            exact Finset.mem_Ico.2 ⟨by omega, hl.1⟩
          have hc : ((Finset.range h).filter (fun l ↦ h ≤ l + p)).card ≤ p :=
            (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
          exact_mod_cast hc
      _ = (p : ℝ) * K * L_lag * C_init * ρ ^ (h - p) := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrhs : Tendsto (fun h : ℕ ↦ (p : ℝ) * K * L_lag * C_init * ρ ^ (h - p)) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
        (tendsto_sub_atTop_nat p)).const_mul ((p : ℝ) * K * L_lag * C_init)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop 1).mono fun h hh ↦ ?_)
  simpa only [d, varForecast] using hbd_step h hh

end ForecastError

end Papers.arxiv_2410_10502
