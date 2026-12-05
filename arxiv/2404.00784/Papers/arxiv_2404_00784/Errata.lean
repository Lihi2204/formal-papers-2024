module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Davies, "Estimating sample paths
   of Gauss-Markov processes from noisy data", arXiv:2404.00784,
   https://arxiv.org/abs/2404.00784v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00784.BrownianBridge

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Basic

/-!
# Counterexamples for Source Discrepancies in `arXiv:2404.00784`

Compiling Lean counterexamples instantiated on genuine drifted Brownian motions
(`ProbabilityTheory.gluedWienerProcess` on `BrownianWitnessSpace` with `brownianWitnessMeasure`)
for each mathematical discrepancy recorded in `README.md#formalization-notes`:

1. **Coincident sampling locations (`x' = x''` / `x_k = x_{k+1}`)** in Lemma 2
   (`main.tex`, line 162), Theorem 1(ii) (`main.tex`, line 200), and Corollary 1(ii)
   (`main.tex`, line 311): `x_i ≥ 0` is assumed only non-decreasing (`x = ![1, 1]`), yet
   `V(x') V(x'') - C(x', x'')^2 = 0` and `x_{k+1} - x_k = 0`, causing the printed two-point
   interpolation formulas to collapse rather than recovering `f(1)` under noise-free observation
   of a standard Brownian motion (`errata_coincident_sample_points_counterexample`).
2. **Single-observation regression factor typo** (`main.tex`, lines 249–250): the prose writes
   `C(x_1, x) / (V(x) + σ_ε^2)` and `V(x) + σ_ε^2` instead of `C(x_1, x) / (V(x_1) + σ_ε^2)` and
   `V(x_1) + σ_ε^2`, which disagrees with `\hat{f}_{\mathcal{D}}(x)` on a standard Brownian motion
   observed at `x_1 = 1` and evaluated at `x = 2` (`errata_single_obs_prose_factor_counterexample`).
3. **Unknown-endpoint Brownian bridge variance missing endpoint shifts `x_2, x_1`**
   (`main.tex`, line 398): the printed numerator `(1 - x)^2 σ₁^2 + 2x(1 - x)ρσ₁σ₂ + x^2 σ₂^2`
   omits the endpoint shifts `x_2` and `x_1` (valid only when `[x_1, x_2] = [0, 1]`), disagreeing
   with the true conditional variance `Var(f(x) | \mathcal{D})` on `[x_1, x_2] = [1, 3]` at
   `x = 2` (`errata_unknown_endpoint_bridge_variance_counterexample`).

## Main declarations

- `Papers.arxiv_2404_00784.errata_coincident_sample_points_counterexample`
- `Papers.arxiv_2404_00784.errata_single_obs_prose_factor_counterexample`
- `Papers.arxiv_2404_00784.errata_unknown_endpoint_bridge_variance_counterexample`

## Source correspondence

- `main.tex`, lines 143–165, 199–210, 249–250, 310–323, 383–399.
- `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix RealInnerProductSpace NNReal

namespace Papers.arxiv_2404_00784

section Counterexamples

private lemma witness_wiener_setup :
    let W : ℝ≥0 → BrownianWitnessSpace → ℝ := fun t ω ↦ gluedWienerProcess t ω.1
    let f₀ : BrownianWitnessSpace → ℝ := fun ω ↦ ω.2.1
    let P := brownianWitnessMeasure
    (∀ t : ℝ≥0, Measurable (W t)) ∧
    IsPreBrownianReal W P ∧
    Measurable f₀ ∧
    HasLaw f₀ (gaussianReal 0 1) P ∧
    IndepFun f₀ (fun ω t ↦ W t ω) P := by
  intro W f₀ P
  let P₂ : Measure (ℝ × (Fin 2 → ℝ)) :=
    (gaussianReal 0 1).prod (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
  have hP₁ : MeasurePreserving Prod.fst P stdWienerInfinitePi :=
    measurePreserving_fst (μ := stdWienerInfinitePi) (ν := P₂)
  have hP₂ : MeasurePreserving Prod.snd P P₂ :=
    measurePreserving_snd (μ := stdWienerInfinitePi) (ν := P₂)
  have hP_f₀ : MeasurePreserving f₀ P (gaussianReal 0 1) :=
    (measurePreserving_fst (μ := gaussianReal 0 1)
      (ν := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)).comp hP₂
  have hWm : ∀ t : ℝ≥0, Measurable (W t) := fun t ↦
    (measurable_gluedWienerProcess t).comp measurable_fst
  have hW : IsPreBrownianReal W P :=
    IsPreBrownianReal.mk' fun I ↦
      (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp hP₁.hasLaw
  have hf₀W : IndepFun f₀ (fun ω t ↦ W t ω) P := by
    have hind := (indepFun_prod (μ := stdWienerInfinitePi) (ν := P₂)
      measurable_id measurable_fst).symm
    exact hind.comp measurable_id (Measurable.of_eval measurable_gluedWienerProcess)
  exact ⟨hWm, hW, measurable_fst.comp measurable_snd, hP_f₀.hasLaw, hf₀W⟩

/-- **Counterexample 1 (Lemma 2 line 162, Theorem 1(ii) line 200, Corollary 1(ii) line 311)**:
On `BrownianWitnessSpace` with `f(t) = f₀ + W(t)` (`f₀ ~ N(0, 1)`, `W` a standard Wiener process),
taking non-decreasing coincident observation times `x = ![1, 1]` and `t = 1` with noise-free
observations `ε = 0`:
1. Every standing assumption of Theorem 1(ii) and Corollary 1(ii) holds (`Monotone x`,
   `x 0 ≤ t ≤ x 1`, `IsGaussMarkov f P`, `ε = 0` centered Gaussian independent of `f`);
2. Both `V(x_0) V(x_1) - C(x_0, x_1)^2 = 0` and `x_1 - x_0 = 0`;
3. Neither the literal Theorem 1(ii) formula nor the literal Corollary 1(ii) formula can equal
   `pointwiseEstimate P f x ε 1` `P`-almost everywhere (since `pointwiseEstimate P f x ε 1 =ᵐ f 1`
   has variance `2`, whereas any formula multiplying by `(x_1 - x_0)⁻¹ = 0` or `det⁻¹ = 0` is
   deterministic constant `0`). -/
theorem errata_coincident_sample_points_counterexample :
    let W : ℝ≥0 → BrownianWitnessSpace → ℝ := fun t ω ↦ gluedWienerProcess t ω.1
    let f₀ : BrownianWitnessSpace → ℝ := fun ω ↦ ω.2.1
    let P := brownianWitnessMeasure
    let f := driftedBrownian f₀ 0 1 W
    let x : Fin 2 → ℝ≥0 := ![1, 1]
    let ε : BrownianWitnessSpace → Fin 2 → ℝ := fun _ _ ↦ 0
    let k₀ : Fin 2 := ⟨0, by decide⟩
    let k₁ : Fin 2 := ⟨1, by decide⟩
    let w := weightTwo f P 1 (x k₀) (x k₁)
    let d : ℝ := (x k₁ : ℝ) - (x k₀ : ℝ)
    IsGaussMarkov f P ∧
    Monotone x ∧
    x k₀ ≤ (1 : ℝ≥0) ∧ (1 : ℝ≥0) ≤ x k₁ ∧
    varFun f P (x k₀) * varFun f P (x k₁) - covFun f P (x k₀) (x k₁) ^ 2 = 0 ∧
    d = 0 ∧
    ¬ (pointwiseEstimate P f x ε 1 =ᵐ[P]
        fun ω ↦ meanFun f P 1 +
          (w 0 * (pointwiseEstimate P f x ε (x k₀) ω - meanFun f P (x k₀)) +
           w 1 * (pointwiseEstimate P f x ε (x k₁) ω - meanFun f P (x k₁)))) ∧
    ¬ (pointwiseEstimate P f x ε 1 =ᵐ[P]
        fun ω ↦ (((x k₁ : ℝ) - (1 : ℝ)) / d) * pointwiseEstimate P f x ε (x k₀) ω +
          (((1 : ℝ) - (x k₀ : ℝ)) / d) * pointwiseEstimate P f x ε (x k₁) ω) := by
  intro W f₀ P f x ε k₀ k₁ w d
  obtain ⟨hWm, hW, hf₀_meas, hf₀_law, hf₀W⟩ := witness_wiener_setup
  have hgm := isGaussMarkov_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W 0 1
  have hx_mono : Monotone x := by
    intro i j _
    fin_cases i <;> fin_cases j <;> simp [x]
  have hdet0 : varFun f P (x k₀) * varFun f P (x k₁) - covFun f P (x k₀) (x k₁) ^ 2 = 0 := by
    change varFun f P 1 * varFun f P 1 - covFun f P 1 1 ^ 2 = 0
    rw [← varFun_def]
    ring
  have hd0 : d = 0 := by simp [d, x, k₀, k₁]
  have hw0 : w 0 = 0 := by
    dsimp only [w]
    rw [weightTwo_zero, hdet0, div_zero]
  have hw1 : w 1 = 0 := by
    dsimp only [w]
    rw [weightTwo_one, hdet0, div_zero]
  have hym : Measurable (noisyObs f x ε) :=
    measurable_noisyObs (fun i ↦ hgm.measurable (x i)) measurable_const
  have hf1_meas : Measurable[MeasurableSpace.comap (noisyObs f x ε) inferInstance] (f 1) := by
    have hcomp : f 1 = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k₀) ∘ noisyObs f x ε := by
      ext ω; simp [x, ε, k₀]
    rw [hcomp]
    exact ((EuclideanSpace.proj k₀).continuous.measurable).comp (comap_measurable _)
  have hpe_eq_f1 : pointwiseEstimate P f x ε 1 =ᵐ[P] f 1 :=
    (condExp_of_stronglyMeasurable hym.comap_le (stronglyMeasurable_iff_measurable.mpr hf1_meas)
      (hgm.integrable_eval 1)).eventuallyEq
  have hvar_f1 : Var[f 1; P] = 2 := by
    rw [← hgm.varFun_eq_variance 1,
      varFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W 0 1 1]
    norm_num
  have hnot_zero : ¬ (pointwiseEstimate P f x ε 1 =ᵐ[P] 0) := by
    intro hc
    have hvar0 : Var[f 1; P] = 0 := by
      rw [← variance_congr hpe_eq_f1, variance_congr hc, variance_zero]
    linarith
  have hm1 : meanFun f P 1 = 0 := by
    rw [meanFun_driftedBrownian hWm hW hf₀_meas hf₀_law 0 1 1]
    ring
  refine ⟨hgm, hx_mono, by simp [x, k₀], by simp [x, k₁], hdet0, hd0, ?_, ?_⟩
  · intro h_eq
    refine hnot_zero (h_eq.trans ?_)
    filter_upwards with ω
    change _ = 0
    rw [hm1, hw0, hw1]
    ring
  · intro h_eq
    refine hnot_zero (h_eq.trans ?_)
    filter_upwards with ω
    change _ = 0
    rw [hd0, div_zero, div_zero]
    ring

/-- **Counterexample 2 (`main.tex`, lines 249–250 single-observation prose factor)**:
For a standard drifted Brownian motion (`f₀ = 0`, `μ = 0`, `σ = 1`) on `BrownianWitnessSpace`
observed at `x_1 = 1` with unit Gaussian error `ε_1 ~ N(0, 1)` and evaluated at `t = 2`, the
estimator satisfies `\hat{f}_{\mathcal{D}}(2) = (1 / 2) y_1` (`C(1, 2) / (V(1) + σ_ε^2) = 1 / 2`),
whereas the prose factor `C(x_1, x) / (V(x) + σ_ε^2) = 1 / 3` gives `(1 / 3) y_1`, which differs
`P`-almost surely from `\hat{f}_{\mathcal{D}}(2)`. -/
theorem errata_single_obs_prose_factor_counterexample :
    let W : ℝ≥0 → BrownianWitnessSpace → ℝ := fun t ω ↦ gluedWienerProcess t ω.1
    let P := brownianWitnessMeasure
    let f := driftedBrownian (fun _ ↦ 0) 0 1 W
    let x : Fin 1 → ℝ≥0 := fun _ ↦ 1
    let ε : BrownianWitnessSpace → Fin 1 → ℝ := fun ω _ ↦ ω.2.2 0
    let y := noisyObs f x ε
    IsGaussMarkov f P ∧
    covFun f P 1 2 / (varFun f P 1 + 1) = 1 / 2 ∧
    covFun f P 1 2 / (varFun f P 2 + 1) = 1 / 3 ∧
    (pointwiseEstimate P f x ε 2 =ᵐ[P]
      fun ω ↦ meanFun f P 2 + (covFun f P 1 2 / (varFun f P 1 + 1)) * (y ω 0 - meanFun f P 1)) ∧
    ¬ (pointwiseEstimate P f x ε 2 =ᵐ[P]
      fun ω ↦ meanFun f P 2 + (covFun f P 1 2 / (varFun f P 2 + 1)) * (y ω 0 - meanFun f P 1)) := by
  intro W P f x ε y
  obtain ⟨hWm, hW, _, _, _⟩ := witness_wiener_setup
  let P₂ : Measure (ℝ × (Fin 2 → ℝ)) :=
    (gaussianReal 0 1).prod (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
  have hP₂ : MeasurePreserving Prod.snd P P₂ :=
    measurePreserving_snd (μ := stdWienerInfinitePi) (ν := P₂)
  have hP_ε : MeasurePreserving (fun ω : BrownianWitnessSpace ↦ ω.2.2) P
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) :=
    (measurePreserving_snd (μ := gaussianReal 0 1)
      (ν := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)).comp hP₂
  have hf₀_law : HasLaw (fun _ : BrownianWitnessSpace ↦ (0 : ℝ)) (gaussianReal 0 0) P := by
    rw [gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq (ae_of_all P fun _ ↦ rfl)
  have hf₀W : IndepFun (fun _ : BrownianWitnessSpace ↦ (0 : ℝ)) (fun ω t ↦ W t ω) P :=
    indepFun_const_left 0 _
  have hgm := isGaussMarkov_driftedBrownian hWm hW measurable_const hf₀_law hf₀W 0 1
  have hε0_law : HasLaw (fun ω : BrownianWitnessSpace ↦ ε ω 0) (gaussianReal 0 1) P :=
    ((measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0).comp hP_ε).hasLaw
  have hε_meas : Measurable ε :=
    Measurable.of_eval fun _ ↦
      (measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)
  have hfε_indep : IndepFun (fun ω s ↦ f s ω) ε P := by
    have hind := indepFun_prod (μ := stdWienerInfinitePi) (ν := P₂) measurable_id
      ((measurable_pi_apply (0 : Fin 2)).comp measurable_snd)
    let ψW : (ℕ → C(unitInterval, ℝ)) → (ℝ≥0 → ℝ) :=
      fun ω₁ s ↦ 0 + 0 * (s : ℝ) + 1 * gluedWienerProcess s ω₁
    let ψε : ℝ → (Fin 1 → ℝ) := fun r _ ↦ r
    have h1 : (fun ω s ↦ f s ω) = ψW ∘ Prod.fst := rfl
    have h2 : ε = ψε ∘ (fun ω : BrownianWitnessSpace ↦ (ω.2.2 0)) := rfl
    rw [h1, h2]
    exact hind.comp
      (Measurable.of_eval fun s ↦
        (measurable_const.add measurable_const).add
          (measurable_const.mul (measurable_gluedWienerProcess s)))
      (Measurable.of_eval fun _ ↦ measurable_id)
  have hv1 : varFun f P 1 = 1 := by
    rw [varFun_driftedBrownian hWm hW measurable_const hf₀_law hf₀W 0 1 1]
    norm_num
  have hv2 : varFun f P 2 = 2 := by
    rw [varFun_driftedBrownian hWm hW measurable_const hf₀_law hf₀W 0 1 2]
    norm_num
  have hc12 : covFun f P 1 2 = 1 := by
    rw [covFun_driftedBrownian hWm hW measurable_const hf₀_law hf₀W 0 1 1 2]
    norm_num
  have hm1 : meanFun f P 1 = 0 := by
    rw [meanFun_driftedBrownian hWm hW measurable_const hf₀_law 0 1 1]
    norm_num
  have hm2 : meanFun f P 2 = 0 := by
    rw [meanFun_driftedBrownian hWm hW measurable_const hf₀_law 0 1 2]
    norm_num
  have hpos : 0 < varFun f P 1 + ((1 : ℝ≥0) : ℝ) := by rw [hv1]; norm_num
  have hex := (example_single_observation hgm 1 hε_meas hε0_law hfε_indep hpos).2.2 2
  have hf1_Ratio : covFun f P 1 2 / (varFun f P 1 + 1) = 1 / 2 := by
    rw [hc12, hv1]; norm_num
  have hf2_Ratio : covFun f P 1 2 / (varFun f P 2 + 1) = 1 / 3 := by
    rw [hc12, hv2]; norm_num
  refine ⟨hgm, hf1_Ratio, hf2_Ratio, ?_, ?_⟩
  · simpa [x, y] using hex
  · intro hbad
    have hy0_zero : (fun ω ↦ y ω 0) =ᵐ[P] 0 := by
      filter_upwards [hex, hbad] with ω h1 h2
      have e1 : pointwiseEstimate P f x ε 2 ω = (1 / 2 : ℝ) * y ω 0 := by
        have h1' : pointwiseEstimate P f x ε 2 ω =
            meanFun f P 2 +
              (covFun f P 1 2 / (varFun f P 1 + 1)) * (y ω 0 - meanFun f P 1) := by
          simpa [x, y] using h1
        rw [h1', hm2, hm1, hf1_Ratio]
        ring
      have e2 : pointwiseEstimate P f x ε 2 ω = (1 / 3 : ℝ) * y ω 0 := by
        rw [h2, hm2, hm1, hf2_Ratio]
        ring
      change y ω 0 = 0
      linarith
    have hind0 : IndepFun (f 1) (fun ω ↦ ε ω 0) P :=
      hfε_indep.comp (measurable_pi_apply 1) (measurable_pi_apply 0)
    have hvar_y0 : Var[fun ω ↦ y ω 0; P] = 2 := by
      change Var[f 1 + (fun ω ↦ ε ω 0); P] = 2
      rw [hind0.variance_add (hgm.memLp_two_eval 1) hε0_law.hasGaussianLaw.memLp_two,
        ← hgm.varFun_eq_variance 1, hv1, hε0_law.variance_eq, variance_id_gaussianReal]
      norm_num
    have hvar_zero : Var[fun ω ↦ y ω 0; P] = 0 := by
      rw [variance_congr hy0_zero, variance_zero]
    linarith

private lemma witness_two_obs_indep :
    let W : ℝ≥0 → BrownianWitnessSpace → ℝ := fun t ω ↦ gluedWienerProcess t ω.1
    let f₀ : BrownianWitnessSpace → ℝ := fun ω ↦ ω.2.1
    let P := brownianWitnessMeasure
    let f := driftedBrownian f₀ 0 1 W
    let ε : BrownianWitnessSpace → Fin 2 → ℝ := fun ω ↦ ω.2.2
    Measurable ε ∧
    iIndepFun (fun i ω ↦ ε ω i) P ∧
    (∀ i : Fin 2, HasLaw (fun ω ↦ ε ω i) (gaussianReal 0 1) P) ∧
    HasGaussianLaw ε P ∧
    IndepFun (fun ω s ↦ f s ω) ε P := by
  intro W f₀ P f ε
  let P₂ : Measure (ℝ × (Fin 2 → ℝ)) :=
    (gaussianReal 0 1).prod (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
  have hP₂ : MeasurePreserving Prod.snd P P₂ :=
    measurePreserving_snd (μ := stdWienerInfinitePi) (ν := P₂)
  have hP_ε : MeasurePreserving ε P (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) :=
    (measurePreserving_snd (μ := gaussianReal 0 1)
      (ν := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)).comp hP₂
  have hε_meas : Measurable ε := measurable_snd.comp measurable_snd
  have hε_indep : iIndepFun (fun i ω ↦ ε ω i) P := by
    refine (iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω ↦ ε ω i)
      (fun i ↦ ((measurable_pi_apply i).comp hε_meas).aemeasurable)).2 ?_
    have hmap : P.map (fun ω i ↦ ε ω i) = Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1 :=
      hP_ε.map_eq
    have hcoord : (fun i : Fin 2 ↦ P.map (fun ω ↦ ε ω i)) = fun _ ↦ gaussianReal 0 1 :=
      funext fun i ↦
        ((measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).comp hP_ε).map_eq
    rw [hmap, hcoord]
  have hε_law : ∀ i : Fin 2, HasLaw (fun ω ↦ ε ω i) (gaussianReal 0 1) P := fun i ↦
    ((measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).comp hP_ε).hasLaw
  have hε_gauss : HasGaussianLaw ε P :=
    hε_indep.hasGaussianLaw fun i ↦ (hε_law i).hasGaussianLaw
  have hfε_indep : IndepFun (fun ω s ↦ f s ω) ε P := by
    let ψ : (ℕ → C(unitInterval, ℝ)) × ℝ → (ℝ≥0 → ℝ) :=
      fun p s ↦ p.2 + 0 * (s : ℝ) + 1 * gluedWienerProcess s p.1
    have hψ : Measurable ψ :=
      Measurable.of_eval fun s ↦
        (measurable_snd.add measurable_const).add
          (measurable_const.mul ((measurable_gluedWienerProcess s).comp measurable_fst))
    have hmp_assoc : MeasurePreserving
        (MeasurableEquiv.prodAssoc :
          ((ℕ → C(unitInterval, ℝ)) × ℝ) × (Fin 2 → ℝ) ≃ᵐ BrownianWitnessSpace)
        ((stdWienerInfinitePi.prod (gaussianReal 0 1)).prod
          (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) P :=
      measurePreserving_prodAssoc stdWienerInfinitePi (gaussianReal 0 1)
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
    have hbase : IndepFun (fun ω : BrownianWitnessSpace ↦ (ω.1, ω.2.1)) ε P := by
      have h1 : (fun ω : BrownianWitnessSpace ↦ (ω.1, ω.2.1)) =
          Prod.fst ∘ MeasurableEquiv.prodAssoc.symm := rfl
      have h2 : ε = Prod.snd ∘ MeasurableEquiv.prodAssoc.symm := rfl
      refine (indepFun_iff_map_prod_eq_prod_map_map
        (f := fun ω : BrownianWitnessSpace ↦ (ω.1, ω.2.1))
        (g := ε) (μ := P)
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).aemeasurable
        hε_meas.aemeasurable).2 ?_
      have hpair : (fun ω : BrownianWitnessSpace ↦ ((ω.1, ω.2.1), ε ω)) =
          MeasurableEquiv.prodAssoc.symm := rfl
      rw [hpair, hmp_assoc.symm.map_eq, h1, h2,
        ← Measure.map_map measurable_fst MeasurableEquiv.prodAssoc.symm.measurable,
        ← Measure.map_map measurable_snd MeasurableEquiv.prodAssoc.symm.measurable,
        hmp_assoc.symm.map_eq,
        (measurePreserving_fst (μ := stdWienerInfinitePi.prod (gaussianReal 0 1))
          (ν := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)).map_eq,
        (measurePreserving_snd (μ := stdWienerInfinitePi.prod (gaussianReal 0 1))
          (ν := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)).map_eq]
    have hf_eq : (fun ω s ↦ f s ω) = ψ ∘ (fun ω : BrownianWitnessSpace ↦ (ω.1, ω.2.1)) := rfl
    rw [hf_eq]
    exact hbase.comp hψ measurable_id
  exact ⟨hε_meas, hε_indep, hε_law, hε_gauss, hfε_indep⟩

private def bridgeM₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 4 else 2

private def bridgeM₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 3 else 2) else (if j = 0 then 2 else 5)

private lemma gaussianCondCov_bridge_blocks
    {S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} (hS : S.PosSemidef)
    (hS11 : S.submatrix Sum.inl Sum.inl = bridgeM₁)
    (hS12 : S.submatrix Sum.inl Sum.inr = bridgeM₁)
    (hS21 : S.submatrix Sum.inr Sum.inl = bridgeM₁)
    (hS22 : S.submatrix Sum.inr Sum.inr = bridgeM₂) :
    S.gaussianCondCov 0 0 = 6 / 11 ∧
    S.gaussianCondCov 1 1 = 8 / 11 ∧
    S.gaussianCondCov 0 1 = 2 / 11 := by
  let invS22 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 5 / 11 else -2 / 11)
    else (if j = 0 then -2 / 11 else 3 / 11)
  have hmul_inv : S.submatrix Sum.inr Sum.inr * invS22 = 1 := by
    rw [hS22]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bridgeM₂, invS22, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hunit22 : IsUnit (S.submatrix Sum.inr Sum.inr) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [hS22, Matrix.det_fin_two]
      simp only [bridgeM₂, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      norm_num)
  have hpd22 : (S.submatrix Sum.inr Sum.inr).PosDef :=
    (posDef_submatrix_inr_iff_isUnit hS).mpr hunit22
  have hpse22 : (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse = invS22 := by
    rw [Matrix.covariancePseudoInverse_of_posDef hpd22, Matrix.inv_eq_right_inv hmul_inv]
  have hexp : S.gaussianCondCov = bridgeM₁ - bridgeM₁ * invS22 * bridgeM₁ := by
    rw [Matrix.gaussianCondCov_def, hS11, hS12, hS21, hpse22]
  rw [hexp]
  refine ⟨?_, ?_, ?_⟩
  · simp only [bridgeM₁, invS22, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.isValue, zero_ne_one, one_ne_zero, and_false, and_self, ↓reduceIte]
    norm_num
  · simp only [bridgeM₁, invS22, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.isValue, zero_ne_one, one_ne_zero, and_false, and_self, ↓reduceIte]
    norm_num
  · simp only [bridgeM₁, invS22, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.isValue, zero_ne_one, one_ne_zero, and_self, ↓reduceIte]
    norm_num

private def bridgeGrid : Fin 2 → ℝ≥0 := fun i ↦ if i = 0 then 1 else 3

private lemma witness_bridge_condMoments :
    let W : ℝ≥0 → BrownianWitnessSpace → ℝ := fun t ω ↦ gluedWienerProcess t ω.1
    let f₀ : BrownianWitnessSpace → ℝ := fun ω ↦ ω.2.1
    let P := brownianWitnessMeasure
    let f := driftedBrownian f₀ 0 1 W
    let x := bridgeGrid
    let ε : BrownianWitnessSpace → Fin 2 → ℝ := fun ω ↦ ω.2.2
    let y := noisyObs f x ε
    (condVar P (f 1) y =ᵐ[P] fun _ ↦ (6 / 11 : ℝ)) ∧
    (condVar P (f 3) y =ᵐ[P] fun _ ↦ (8 / 11 : ℝ)) ∧
    (condCov P (f 1) (f 3) y =ᵐ[P] fun _ ↦ (2 / 11 : ℝ)) := by
  intro W f₀ P f x ε y
  obtain ⟨hWm, hW, hf₀_meas, hf₀_law, hf₀W⟩ := witness_wiener_setup
  obtain ⟨hε_meas, hε_indep, hε_law, hε_gauss, hfε_indep⟩ := witness_two_obs_indep
  have hgm := isGaussMarkov_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W 0 1
  let tIdx : Fin 2 ⊕ Fin 2 → ℝ≥0 := Sum.elim x x
  let Z : BrownianWitnessSpace → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := fun ω ↦
    WithLp.toLp 2 (Sum.elim (fun i : Fin 2 ↦ f (x i) ω) (fun j : Fin 2 ↦ f (x j) ω + ε ω j))
  let Fvec : BrownianWitnessSpace → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    fun ω ↦ WithLp.toLp 2 fun u ↦ f (tIdx u) ω
  let Eproj : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    (EuclideanSpace.equiv (Fin 2 ⊕ Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun u : Fin 2 ⊕ Fin 2 ↦
        match u with
        | Sum.inl _ => 0
        | Sum.inr j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j)
  have hZm : Measurable Z :=
    (MeasurableEquiv.toLp 2 _).measurable.comp
      (Measurable.of_eval fun u ↦ match u with
        | Sum.inl i => hgm.measurable (x i)
        | Sum.inr j => (hgm.measurable (x j)).add ((measurable_pi_apply j).comp hε_meas))
  have hZ_gauss : HasGaussianLaw Z P := by
    have hind : IndepFun Fvec (fun ω ↦ Eproj (ε ω)) P :=
      hfε_indep.comp ((MeasurableEquiv.toLp 2 _).measurable.comp
        (Measurable.of_eval fun u ↦ measurable_pi_apply (tIdx u)))
        Eproj.continuous.measurable
    have hpair := ProbabilityTheory.IndepFun.hasGaussianLaw (hgm.hasGaussianLaw_tuple tIdx)
      (hε_gauss.map Eproj) hind
    let sumCLM :=
      ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
        (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) +
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
        (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
    have hZ_sum : Z = sumCLM ∘ (fun ω ↦ (Fvec ω, Eproj (ε ω))) := by
      ext ω (i | j)
      · exact (add_zero _).symm
      · rfl
    rw [hZ_sum]
    exact hpair.map sumCLM
  obtain ⟨hZ_law, hS⟩ := hasLaw_multivariateGaussian_of_hasGaussianLaw hZm hZ_gauss
  let S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.of fun u v ↦ cov[fun ω ↦ Z ω u, fun ω ↦ Z ω v; P]
  have hy_eq : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) = y := by ext ω j; rfl
  have hcv_0 := condVar_fst_of_hasLaw_multivariateGaussian hZm hZ_law hS 0
  have hcv_1 := condVar_fst_of_hasLaw_multivariateGaussian hZm hZ_law hS 1
  have hcc_01 := condCov_fst_of_hasLaw_multivariateGaussian hZm hZ_law hS 0 1
  rw [hy_eq] at hcv_0 hcv_1 hcc_01
  have hcov_f : ∀ i j : Fin 2, covFun f P (x i) (x j) = if i = 1 ∧ j = 1 then 4 else 2 := by
    intro i j
    rw [covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W 0 1 (x i) (x j)]
    fin_cases i <;> fin_cases j <;> simp [x, bridgeGrid] <;> norm_num
  have hcov_fε : ∀ i j : Fin 2, cov[f (x i), fun ω ↦ ε ω j; P] = 0 := fun i j ↦
    (hfε_indep.comp (measurable_pi_apply (x i)) (measurable_pi_apply j)).covariance_eq_zero
      (hgm.memLp_two_eval (x i)) (hε_law j).hasGaussianLaw.memLp_two
  have hcov_ε : ∀ i j : Fin 2, cov[fun ω ↦ ε ω i, fun ω ↦ ε ω j; P] = if i = j then 1 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      have hself : cov[fun ω ↦ ε ω i, fun ω ↦ ε ω i; P] = Var[fun ω ↦ ε ω i; P] :=
        covariance_self (X := fun ω ↦ ε ω i) ((measurable_pi_apply i).comp hε_meas).aemeasurable
      rw [hself, (hε_law i).variance_eq, variance_id_gaussianReal]
      norm_num
    · exact (hε_indep.indepFun hij).covariance_eq_zero
        (hε_law i).hasGaussianLaw.memLp_two (hε_law j).hasGaussianLaw.memLp_two
  have hS11 : S.submatrix Sum.inl Sum.inl = bridgeM₁ := by
    ext i j
    have hc := hcov_f i j
    fin_cases i <;> fin_cases j <;> simpa [S, Z, bridgeM₁, covFun_def] using hc
  have hS12 : S.submatrix Sum.inl Sum.inr = bridgeM₁ := by
    ext i j
    change cov[f (x i), f (x j) + (fun ω ↦ ε ω j); P] = bridgeM₁ i j
    rw [covariance_add_right (hgm.memLp_two_eval (x i)) (hgm.memLp_two_eval (x j))
      (hε_law j).hasGaussianLaw.memLp_two, hcov_fε i j, add_zero, ← covFun_def, hcov_f i j]
    rfl
  have hS21 : S.submatrix Sum.inr Sum.inl = bridgeM₁ := by
    ext i j
    have hcomm : S (Sum.inr i) (Sum.inl j) = S (Sum.inl j) (Sum.inr i) := covariance_comm _ _
    change S (Sum.inr i) (Sum.inl j) = bridgeM₁ i j
    rw [hcomm]
    have h12 := congrFun (congrFun hS12 j) i
    fin_cases i <;> fin_cases j <;> simpa [bridgeM₁] using h12
  have hS22 : S.submatrix Sum.inr Sum.inr = bridgeM₂ := by
    ext i j
    change cov[f (x i) + (fun ω ↦ ε ω i), f (x j) + (fun ω ↦ ε ω j); P] = bridgeM₂ i j
    rw [covariance_add_left ((hgm.memLp_two_eval (x i))) (hε_law i).hasGaussianLaw.memLp_two
      ((hgm.memLp_two_eval (x j)).add (hε_law j).hasGaussianLaw.memLp_two),
      covariance_add_right (hgm.memLp_two_eval (x i)) (hgm.memLp_two_eval (x j))
        (hε_law j).hasGaussianLaw.memLp_two,
      covariance_add_right (hε_law i).hasGaussianLaw.memLp_two (hgm.memLp_two_eval (x j))
        (hε_law j).hasGaussianLaw.memLp_two,
      covariance_comm (fun ω ↦ ε ω i) (f (x j)),
      hcov_fε i j, hcov_fε j i, ← covFun_def, hcov_f i j, hcov_ε i j]
    fin_cases i <;> fin_cases j <;> simp [bridgeM₂] <;> norm_num
  obtain ⟨hcond_00, hcond_11, hcond_01⟩ := gaussianCondCov_bridge_blocks hS hS11 hS12 hS21 hS22
  have hfst0 : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 0) = f 1 := rfl
  have hfst1 : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 1) = f 3 := rfl
  rw [hfst0] at hcv_0 hcc_01
  rw [hfst1] at hcv_1 hcc_01
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hcv_0] with ω hω; exact hω.trans hcond_00
  · filter_upwards [hcv_1] with ω hω; exact hω.trans hcond_11
  · filter_upwards [hcc_01] with ω hω; exact hω.trans hcond_01

private lemma bridge_algebraic_discrepancy {σ₁ σ₂ ρ : ℝ}
    (hσ₁ : σ₁ ^ 2 = 6 / 11) (hσ₂ : σ₂ ^ 2 = 8 / 11) (hρ : ρ * σ₁ * σ₂ = 2 / 11) :
    (((3 : ℝ) - 2) ^ 2 * σ₁ ^ 2 +
      2 * ((3 : ℝ) - 2) * (2 - 1) * ρ * σ₁ * σ₂ +
      (2 - 1) ^ 2 * σ₂ ^ 2) / ((3 : ℝ) - 1) ^ 2 +
      1 ^ 2 * ((3 : ℝ) - 2) * (2 - 1) / ((3 : ℝ) - 1) ≠
    (((1 : ℝ) - 2) ^ 2 * σ₁ ^ 2 +
      2 * 2 * ((1 : ℝ) - 2) * ρ * σ₁ * σ₂ +
      2 ^ 2 * σ₂ ^ 2) / ((3 : ℝ) - 1) ^ 2 +
      1 ^ 2 * ((3 : ℝ) - 2) * (2 - 1) / ((3 : ℝ) - 1) := by
  have hrhs1 : (((3 : ℝ) - 2) ^ 2 * σ₁ ^ 2 +
      2 * ((3 : ℝ) - 2) * (2 - 1) * ρ * σ₁ * σ₂ +
      (2 - 1) ^ 2 * σ₂ ^ 2) / ((3 : ℝ) - 1) ^ 2 +
      1 ^ 2 * ((3 : ℝ) - 2) * (2 - 1) / ((3 : ℝ) - 1) =
    (σ₁ ^ 2 + 2 * (ρ * σ₁ * σ₂) + σ₂ ^ 2) / 4 + 1 / 2 := by ring
  have hrhs2 : (((1 : ℝ) - 2) ^ 2 * σ₁ ^ 2 +
      2 * 2 * ((1 : ℝ) - 2) * ρ * σ₁ * σ₂ +
      2 ^ 2 * σ₂ ^ 2) / ((3 : ℝ) - 1) ^ 2 +
      1 ^ 2 * ((3 : ℝ) - 2) * (2 - 1) / ((3 : ℝ) - 1) =
    (σ₁ ^ 2 - 4 * (ρ * σ₁ * σ₂) + 4 * σ₂ ^ 2) / 4 + 1 / 2 := by ring
  rw [hrhs1, hrhs2, hσ₁, hσ₂, hρ]
  norm_num

/-- **Counterexample 3 (`main.tex`, line 398 unknown-endpoint Brownian bridge variance)**:
On `BrownianWitnessSpace` with `f(t) = f₀ + W(t)` (`f₀ ~ N(0, 1)`), sample grid `x = (1, 3)`,
target `t = 2 ∈ [1, 3]`, and iid unit Gaussian errors `ε ~ N(0, I₂)`, the conditional covariance
matrix of `(f(1), f(3)) | \mathcal{D}` is constant with `σ₁^2 > 0`, `σ₂^2 > 0`, and correlation
`ρ ∈ [-1, 1]`. At `t = 2`, the true conditional variance `Var(f(2) | \mathcal{D})` equals the
repaired formula `((3 - 2)^2 σ₁^2 + 2(3 - 2)(2 - 1) ρ σ₁ σ₂ + (2 - 1)^2 σ₂^2) / 4 + 1 / 2`,
whereas the unshifted formula printed on line 398
`((1 - 2)^2 σ₁^2 + 2 * 2 * (1 - 2) ρ σ₁ σ₂ + 2^2 σ₂^2) / 4 + 1 / 2` is strictly different
`P`-almost surely (here `(σ₁^2, ρ σ₁ σ₂, σ₂^2) = (6 / 11, 2 / 11, 8 / 11)`). -/
theorem errata_unknown_endpoint_bridge_variance_counterexample :
    let W : ℝ≥0 → BrownianWitnessSpace → ℝ := fun t ω ↦ gluedWienerProcess t ω.1
    let f₀ : BrownianWitnessSpace → ℝ := fun ω ↦ ω.2.1
    let P := brownianWitnessMeasure
    let f := driftedBrownian f₀ 0 1 W
    let x : Fin 2 → ℝ≥0 := fun i ↦ if i = 0 then 1 else 3
    let ε : BrownianWitnessSpace → Fin 2 → ℝ := fun ω ↦ ω.2.2
    let y := noisyObs f x ε
    ∃ (σ₁ σ₂ ρ : ℝ),
      0 < σ₁ ∧ 0 < σ₂ ∧ ρ ∈ Set.Icc (-1 : ℝ) 1 ∧
      Monotone x ∧ x 0 = 1 ∧ x 1 = 3 ∧
      (condVar P (f 1) y =ᵐ[P] fun _ ↦ σ₁ ^ 2) ∧
      (condVar P (f 3) y =ᵐ[P] fun _ ↦ σ₂ ^ 2) ∧
      (condCov P (f 1) (f 3) y =ᵐ[P] fun _ ↦ ρ * σ₁ * σ₂) ∧
      (condVar P (f 2) y =ᵐ[P]
        fun _ ↦ (((3 : ℝ) - 2) ^ 2 * σ₁ ^ 2 +
          2 * ((3 : ℝ) - 2) * (2 - 1) * ρ * σ₁ * σ₂ +
          (2 - 1) ^ 2 * σ₂ ^ 2) / ((3 : ℝ) - 1) ^ 2 +
          1 ^ 2 * ((3 : ℝ) - 2) * (2 - 1) / ((3 : ℝ) - 1)) ∧
      ¬ (condVar P (f 2) y =ᵐ[P]
        fun _ ↦ (((1 : ℝ) - 2) ^ 2 * σ₁ ^ 2 +
          2 * 2 * ((1 : ℝ) - 2) * ρ * σ₁ * σ₂ +
          2 ^ 2 * σ₂ ^ 2) / ((3 : ℝ) - 1) ^ 2 +
          1 ^ 2 * ((3 : ℝ) - 2) * (2 - 1) / ((3 : ℝ) - 1)) := by
  intro W f₀ P f x ε y
  obtain ⟨hWm, hW, hf₀_meas, hf₀_law, hf₀W⟩ := witness_wiener_setup
  obtain ⟨hε_meas, _, _, hε_gauss, hfε_indep⟩ := witness_two_obs_indep
  obtain ⟨hcv_0, hcv_1, hcc_01⟩ := witness_bridge_condMoments
  let σ₁ : ℝ := Real.sqrt (6 / 11)
  let σ₂ : ℝ := Real.sqrt (8 / 11)
  let ρ : ℝ := (2 / 11) / (σ₁ * σ₂)
  have hσ₁_pos : 0 < σ₁ := Real.sqrt_pos.mpr (by norm_num)
  have hσ₂_pos : 0 < σ₂ := Real.sqrt_pos.mpr (by norm_num)
  have hσ₁_sq : σ₁ ^ 2 = 6 / 11 := Real.sq_sqrt (by norm_num)
  have hσ₂_sq : σ₂ ^ 2 = 8 / 11 := Real.sq_sqrt (by norm_num)
  have hρ_prod : ρ * σ₁ * σ₂ = 2 / 11 := by
    dsimp only [ρ]
    field_simp [hσ₁_pos.ne', hσ₂_pos.ne']
  have hρ_mem : ρ ∈ Set.Icc (-1 : ℝ) 1 := by
    have hprod_ge : (2 / 11 : ℝ) ≤ σ₁ * σ₂ := by
      have hsq : (2 / 11 : ℝ) ^ 2 ≤ (σ₁ * σ₂) ^ 2 := by
        rw [mul_pow, hσ₁_sq, hσ₂_sq]
        norm_num
      nlinarith [mul_pos hσ₁_pos hσ₂_pos]
    refine ⟨?_, ?_⟩
    · have : 0 ≤ ρ := div_nonneg (by norm_num) (mul_pos hσ₁_pos hσ₂_pos).le
      linarith
    · exact (div_le_one (mul_pos hσ₁_pos hσ₂_pos)).mpr hprod_ge
  have hcv_f1 : condVar P (f 1) y =ᵐ[P] fun _ ↦ σ₁ ^ 2 := by
    filter_upwards [hcv_0] with ω hω; exact hω.trans hσ₁_sq.symm
  have hcv_f3 : condVar P (f 3) y =ᵐ[P] fun _ ↦ σ₂ ^ 2 := by
    filter_upwards [hcv_1] with ω hω; exact hω.trans hσ₂_sq.symm
  have hcc_f13 : condCov P (f 1) (f 3) y =ᵐ[P] fun _ ↦ ρ * σ₁ * σ₂ := by
    filter_upwards [hcc_01] with ω hω; exact hω.trans hρ_prod.symm
  have hx_mono : Monotone x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have hstrict_x : x ⟨0, by decide⟩ < x ⟨1, by decide⟩ := by
    change (1 : ℝ≥0) < 3; exact_mod_cast (by norm_num : (1 : ℝ) < 3)
  have ht1_x : x ⟨0, by decide⟩ ≤ (2 : ℝ≥0) := by
    change (1 : ℝ≥0) ≤ 2; exact_mod_cast (by norm_num : (1 : ℝ) ≤ 2)
  have ht2_x : (2 : ℝ≥0) ≤ x ⟨1, by decide⟩ := by
    change (2 : ℝ≥0) ≤ 3; exact_mod_cast (by norm_num : (2 : ℝ) ≤ 3)
  have hbridge := (brownianBridge_unknown_endpoints hWm hW hf₀_meas hf₀_law hf₀W 0 1 hx_mono
    (k := 0) (by decide) hstrict_x (t := 2) ht1_x ht2_x
    hε_meas hε_gauss hfε_indep
    (pointwiseEstimate P f x ε 1) (pointwiseEstimate P f x ε 3) σ₁ σ₂ ρ
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hcv_f1 hcv_f3 hcc_f13).2
  have hc1 : ((x ⟨0, by decide⟩ : ℝ≥0) : ℝ) = 1 := NNReal.coe_one
  have hc2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_cast
  have hc3 : ((x ⟨1, by decide⟩ : ℝ≥0) : ℝ) = 3 := by change ((3 : ℝ≥0) : ℝ) = 3; norm_cast
  have htrue : condVar P (f 2) y =ᵐ[P]
      fun _ ↦ (((3 : ℝ) - 2) ^ 2 * σ₁ ^ 2 +
        2 * ((3 : ℝ) - 2) * (2 - 1) * ρ * σ₁ * σ₂ +
        (2 - 1) ^ 2 * σ₂ ^ 2) / ((3 : ℝ) - 1) ^ 2 +
        1 ^ 2 * ((3 : ℝ) - 2) * (2 - 1) / ((3 : ℝ) - 1) := by
    filter_upwards [hbridge] with ω hω
    have hω' : condVar P (f 2) y ω =
        ((((x ⟨1, by decide⟩ : ℝ≥0) : ℝ) - ((2 : ℝ≥0) : ℝ)) ^ 2 * σ₁ ^ 2 +
          2 * (((x ⟨1, by decide⟩ : ℝ≥0) : ℝ) - ((2 : ℝ≥0) : ℝ)) *
            (((2 : ℝ≥0) : ℝ) - ((x ⟨0, by decide⟩ : ℝ≥0) : ℝ)) * ρ * σ₁ * σ₂ +
          (((2 : ℝ≥0) : ℝ) - ((x ⟨0, by decide⟩ : ℝ≥0) : ℝ)) ^ 2 * σ₂ ^ 2) /
            (((x ⟨1, by decide⟩ : ℝ≥0) : ℝ) - ((x ⟨0, by decide⟩ : ℝ≥0) : ℝ)) ^ 2 +
          1 ^ 2 * (((x ⟨1, by decide⟩ : ℝ≥0) : ℝ) - ((2 : ℝ≥0) : ℝ)) *
            (((2 : ℝ≥0) : ℝ) - ((x ⟨0, by decide⟩ : ℝ≥0) : ℝ)) /
            (((x ⟨1, by decide⟩ : ℝ≥0) : ℝ) - ((x ⟨0, by decide⟩ : ℝ≥0) : ℝ)) := hω
    rw [hc1, hc2, hc3] at hω'
    exact hω'
  refine ⟨σ₁, σ₂, ρ, hσ₁_pos, hσ₂_pos, hρ_mem, hx_mono, rfl, rfl,
    hcv_f1, hcv_f3, hcc_f13, htrue, ?_⟩
  intro hbad
  obtain ⟨ω, h1, h2⟩ := (htrue.and hbad).exists
  exact bridge_algebraic_discrepancy hσ₁_sq hσ₂_sq hρ_prod (h1.symm.trans h2)

end Counterexamples

end Papers.arxiv_2404_00784
