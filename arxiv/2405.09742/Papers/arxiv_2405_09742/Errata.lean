module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Ashok Cutkosky, "Random
   Scaling and Momentum for Non-smooth Non-convex Optimization", arXiv:2405.09742 (v2),
   https://arxiv.org/abs/2405.09742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ZeroChainExt
public import Papers.arxiv_2405_09742.ExpScalingVariance
public import Papers.arxiv_2405_09742.LowerBound
public import Papers.arxiv_2405_09742.OMDAndSGDM
public import Papers.arxiv_2405_09742.SGDMConvergence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2405.09742v2`

This module formalizes explicit genuine-carrier counterexamples verifying each mathematical
statement discrepancy documented in `arXiv:2405.09742v2` (`Papers/arxiv-2405.09742/README.md`,
`## Formalization Notes`):
1. `erratum_preliminary_ftc_sign` (`preliminary.tex:13`): reversed left-hand difference
   `F(x) - F(y) = ∫_0^1 ⟨∇F(x + t(y - x)), y - x⟩ dt` in `Assumption \ref{as:optimization}` on
   the `1`-Lipschitz bounded-suboptimality objective `F(x) = 1 - cos(x_0)`.
2. `erratum_o2nc_variance_missing_expectation` (`o2nc.tex:150`, `appendix/design_proof.tex:14`):
   omitted outer expectation `𝔼_s` over the random trajectory on the right-hand side of
   `Lemma \ref{lem:variance-regularizer}` (`∑_{n=1}^N (12 / (1 - β)^2) ‖Δ_n‖^2`), addressed at
   `s = 0` (`48 < 1600 / 9`) under all standing assumptions on `F(x) = √(1 + x_0^2) - 1`.
3. `erratum_sgdm_bregman_sign` (`appendix/sgdm_proof.tex:10`): reversed inner-product argument
   `D_ψ(x, y) = ψ(x) - ψ(y) - ⟨∇ψ(y), y - x⟩` yielding `-3 / 2 < 0` on the squared Euclidean norm.
4. `erratum_ogd_explicit_ne_implicit` (`sgdm.tex:36`): non-equivalence between the explicit update
   `\eqref{eq:ogd-explicit}` and the implicit minimizer of `ogdImplicitObjective` in
   `Theorem \ref{thm:OGD-brief}` when `η_{t+1} ≠ η_t`.
5. `erratum_lower_bound_quantifier_order` & `erratum_lower_bound_quantifier_order_witness`
   (`lower.tex:17`): reversed quantifier order in `Corollary \ref{cor:lower-bound}`
   (`∃ F, ∀ alg` instead of `∀ alg, ∃ F`), addressed generally for every admissible `(F, gradEst)`
   and explicitly on a concrete `Optimization.RandFirstOrderAlg` witness via
   `Optimization.algQueryZero`.
6. `erratum_lower_bound_large_eps` (`lower.tex:17`): missing small-`ε` regime in
   `Corollary \ref{cor:lower-bound}`, addressed at `(FStar, c, ε, G) = (1, 1, 100, √10)` where
   every `G`-Lipschitz objective is automatically `(c, ε)`-stationary everywhere for every
   `Optimization.RandFirstOrderAlg` and `Optimization.algQueryZero`.

## Main declarations

- `erratum_preliminary_ftc_sign`
- `erratumO2NCStep`, `erratum_o2nc_variance_missing_expectation`
- `erratum_sgdm_bregman_sign`
- `erratum_ogd_explicit_ne_implicit`
- `erratum_lower_bound_quantifier_order`, `erratum_lower_bound_quantifier_order_witness`
- `erratum_lower_bound_large_eps`

## Source correspondence

- `preliminary.tex:13`, `o2nc.tex:150`, `appendix/design_proof.tex:14`,
  `appendix/sgdm_proof.tex:10`, `sgdm.tex:36`, `lower.tex:17`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2405_09742

private lemma norm_euclideanSpace_single_one {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp [EuclideanSpace.single, PiLp.norm_single]

private lemma hasFDerivAt_coord_comp {n : ℕ} (j : Fin n) {g g' : ℝ → ℝ}
    (hg : ∀ u : ℝ, HasDerivAt g (g' u) u) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ g (z j))
      (innerSL ℝ (g' (x j) • EuclideanSpace.single j (1 : ℝ))) x := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ g (z j))
      ((g' (x j)) • L) x :=
    (hg (x j)).comp_hasFDerivAt x L.hasFDerivAt
  have hL_eq : (g' (x j)) • L = innerSL ℝ (g' (x j) • EuclideanSpace.single j (1 : ℝ)) := by
    ext v
    rw [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left,
      EuclideanSpace.inner_single_left]
    simp [L]
  rwa [← hL_eq]

private lemma gradient_coord_comp {n : ℕ} (j : Fin n) {g g' : ℝ → ℝ}
    (hg : ∀ u : ℝ, HasDerivAt g (g' u) u) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ g (z j)) x =
      g' (x j) • EuclideanSpace.single j (1 : ℝ) := by
  have hfd := hasFDerivAt_coord_comp j hg x
  have htoDual :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (g' (x j) • EuclideanSpace.single j (1 : ℝ)) =
        innerSL ℝ (g' (x j) • EuclideanSpace.single j (1 : ℝ)) := by
    ext v
    simp [innerSL_apply_apply]
  rw [gradient, hfd.fderiv, ← htoDual, LinearIsometryEquiv.symm_apply_apply]

/-! ### Erratum 1: Line-integral FTC sign reversal (`preliminary.tex:13`) -/

section PreliminaryFTCSign

/-- **Counterexample to `preliminary.tex:13`:**
On `EuclideanSpace ℝ (Fin 1)`, `F(x) = 1 - Real.cos (x 0)` satisfies `Differentiable ℝ F`,
`IsLipschitzObjective 1 F`, and `HasBoundedSuboptimality F 0 0`
(`Assumption \ref{as:optimization}`), yet at `x = 0` and `y = EuclideanSpace.single 0 Real.pi`,
`F x - F y = -2`, whereas
`∫ t in (0 : ℝ)..1, ⟪gradient F (x + t • (y - x)), y - x⟫_ℝ = F y - F x = 2`. -/
theorem erratum_preliminary_ftc_sign :
    let E := EuclideanSpace ℝ (Fin 1)
    let F : E → ℝ := fun x ↦ 1 - Real.cos (x 0)
    let x : E := 0
    let y : E := EuclideanSpace.single 0 Real.pi
    Differentiable ℝ F ∧ IsLipschitzObjective 1 F ∧ HasBoundedSuboptimality F x 0 ∧
      F x - F y ≠ ∫ t in (0 : ℝ)..1, ⟪gradient F (x + t • (y - x)), y - x⟫_ℝ := by
  intro E F x y
  have hg : ∀ u : ℝ, HasDerivAt (fun r : ℝ ↦ 1 - Real.cos r) (Real.sin u) u := fun u ↦ by
    simpa using (Real.hasDerivAt_cos u).const_sub 1
  have hF_diff : Differentiable ℝ F := fun z ↦ (hasFDerivAt_coord_comp 0 hg z).differentiableAt
  have hF_lip : IsLipschitzObjective 1 F := by
    rw [isLipschitzObjective_iff_norm_gradient_le hF_diff]
    refine ⟨zero_le_one, fun z ↦ ?_⟩
    rw [show F = fun w : E ↦ (fun r : ℝ ↦ 1 - Real.cos r) (w 0) from rfl,
      gradient_coord_comp 0 hg z, norm_smul, norm_euclideanSpace_single_one, mul_one,
      Real.norm_eq_abs]
    exact Real.abs_sin_le_one (z 0)
  have hF_bdd : HasBoundedSuboptimality F x 0 := by
    rw [hasBoundedSuboptimality_def]
    intro z
    have hx0 : F x = 0 := by simp [F, x]
    have hcos : Real.cos (z 0) ≤ 1 := Real.cos_le_one (z 0)
    dsimp only [F] at hx0 ⊢
    linarith
  refine ⟨hF_diff, hF_lip, hF_bdd, ?_⟩
  have hftc := integral_gradient_line_eq_sub hF_diff hF_lip x y
  have hFx : F x = 0 := by simp [F, x]
  have hFy : F y = 2 := by
    simp [F, y, EuclideanSpace.single]
    norm_num
  rw [← hftc, hFx, hFy]
  norm_num

end PreliminaryFTCSign

/-! ### Erratum 2: Omitted trajectory expectation in `Lemma \ref{lem:variance-regularizer}`
(`o2nc.tex:150`) -/

section VarianceMissingExpectation

/-- Adaptive OCO step on `EuclideanSpace ℝ (Fin 2)` playing `e_0` at `t = 0` and
`if (hist 0) 0 ≠ 0 then 20 • e_1 else 0` at `t = 1`. -/
def erratumO2NCStep :
    (t : ℕ) → (Fin t → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => EuclideanSpace.single 0 1
  | 1, hist => (if hist 0 0 ≠ 0 then (20 : ℝ) else 0) • EuclideanSpace.single 1 1
  | _ + 2, _ => 0

private lemma measurable_erratumO2NCStep (t : ℕ) : Measurable (erratumO2NCStep t) := by
  match t with
  | 0 => exact measurable_const
  | 1 =>
      have hcoord : Measurable (fun hist : Fin 1 → EuclideanSpace ℝ (Fin 2) ↦ hist 0 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp (measurable_pi_apply 0)
      have hset : MeasurableSet {hist : Fin 1 → EuclideanSpace ℝ (Fin 2) | hist 0 0 ≠ 0} :=
        hcoord (measurableSet_singleton (0 : ℝ)).compl
      have hcoef : Measurable (fun hist : Fin 1 → EuclideanSpace ℝ (Fin 2) ↦
          if hist 0 0 ≠ 0 then (20 : ℝ) else 0) :=
        Measurable.ite hset measurable_const measurable_const
      exact hcoef.smul_const (EuclideanSpace.single 1 1)
  | _ + 2 => exact measurable_const

private lemma integral_pi_fin2_mul (f g : ℝ → ℝ) :
    ∫ s : Fin 2 → ℝ, f (s 0) * g (s 1)
      ∂(Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.expMeasure 1) =
      (∫ a : ℝ, f a ∂(ProbabilityTheory.expMeasure 1)) *
        (∫ b : ℝ, g b ∂(ProbabilityTheory.expMeasure 1)) := by
  let ν : Measure ℝ := ProbabilityTheory.expMeasure 1
  have hν : IsProbabilityMeasure ν := ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ _ : Fin 2, IsProbabilityMeasure ν := fun _ ↦ hν
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin 2 ↦ ν)
      (ν.prod (Measure.pi fun _ : Fin 1 ↦ ν)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ ν) (0 : Fin 2)
  let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he1 : MeasurePreserving e1 (Measure.pi fun _ : Fin 1 ↦ ν) ν :=
    measurePreserving_funUnique ν (Fin 1)
  let φ : (Fin (1 + 1) → ℝ) ≃ᵐ ℝ × ℝ := e.trans ((MeasurableEquiv.refl ℝ).prodCongr e1)
  have hprod : MeasurePreserving φ (Measure.pi fun _ : Fin 2 ↦ ν) (ν.prod ν) :=
    he.trans ((MeasurePreserving.id ν).prod he1)
  have hpoint : ∀ s : Fin 2 → ℝ, φ s = (s 0, s 1) := fun s ↦ by
    ext
    · change (e s).1 = s 0
      simp [e, MeasurableEquiv.piFinSuccAbove_apply]
    · change e1 (e s).2 = s 1
      simp [e, e1, MeasurableEquiv.piFinSuccAbove_apply]
      rfl
  have hcomp := hprod.integral_comp' (fun p : ℝ × ℝ ↦ f p.1 * g p.2)
  have hfun_eq : (fun s : Fin 2 → ℝ ↦ (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (φ s)) =
      fun s : Fin 2 → ℝ ↦ f (s 0) * g (s 1) := by
    ext s
    rw [hpoint]
  rw [hfun_eq] at hcomp
  rw [hcomp, integral_prod_mul]

/-- **Counterexample to `o2nc.tex:150` (`Lemma \ref{lem:variance-regularizer}`):**
On `EuclideanSpace ℝ (Fin 2)` with `F(x) = √(1 + x_0^2) - 1` (`1`-Lipschitz,
`HasBoundedSuboptimality F 0 0`, exact oracle `gradEst x _ := ∇F(x)` with `σ = 0`), `β = 1 / 2`,
`N = 2`, `Δ_0 = e_0`, and `Δ_1(s) = if (∇F(s_0 e_0))_0 ≠ 0 then 20 e_1 else 0`:
1. at `s = 0`, `Δ_1(0) = 0`, so the right-hand side of `lem:variance-regularizer` evaluates to `48`;
2. `0 < s 0` holds almost surely under `expMeasure 1`, so `Δ_1(s) = 20 e_1` almost surely and the
   expected variance sum on the left-hand side equals `1600 / 9 > 48`. -/
theorem erratum_o2nc_variance_missing_expectation :
    let E := EuclideanSpace ℝ (Fin 2)
    let F : E → ℝ := fun x ↦ Real.sqrt (1 + (x 0) ^ 2) - 1
    let gradEst : E → Unit → E := fun x _ ↦ gradient F x
    let μZ : Measure Unit := Measure.dirac ()
    let x₀ : E := 0
    let β : ℝ := 1 / 2
    let z : ℕ → Unit := fun _ ↦ ()
    let μS : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.expMeasure 1
    let sExt : (Fin 2 → ℝ) → ℕ → ℝ := fun s k ↦ if hk : k < 2 then s ⟨k, hk⟩ else 0
    Differentiable ℝ F ∧ IsLipschitzObjective 1 F ∧ HasBoundedSuboptimality F x₀ 0 ∧
      HasStochasticGradOracle F gradEst μZ 0 ∧ (∀ t : ℕ, Measurable (erratumO2NCStep t)) ∧
      expO2NCAction erratumO2NCStep gradEst x₀ (sExt 0) z 1 = 0 ∧
      (12 / (1 - β) ^ 2) *
          ∑ t ∈ Finset.range 2, ‖expO2NCAction erratumO2NCStep gradEst x₀ (sExt 0) z t‖ ^ 2 <
        ∑ n ∈ Finset.range 2,
          ∫ s : Fin 2 → ℝ,
            (∫ y : E, ‖y - expO2NCAvg erratumO2NCStep gradEst x₀ β (sExt s) z n‖ ^ 2
              ∂(expO2NCOutputDist
                (fun i ↦ expO2NCIterate erratumO2NCStep gradEst x₀ (sExt s) z (i + 1)) β n))
            ∂μS := by
  intro E F gradEst μZ x₀ β z μS sExt
  let g : ℝ → ℝ := fun u ↦ Real.sqrt (1 + u ^ 2) - 1
  let g' : ℝ → ℝ := fun u ↦ u / Real.sqrt (1 + u ^ 2)
  have hg : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦ by
    have hinner : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * u) u := by
      simpa using ((hasDerivAt_id u).pow 2).const_add 1
    have hsqrt : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 + r ^ 2))
        ((2 * u) / (2 * Real.sqrt (1 + u ^ 2))) u :=
      hinner.sqrt (by positivity)
    have hsub : HasDerivAt g ((2 * u) / (2 * Real.sqrt (1 + u ^ 2))) u := by
      simpa [g] using hsqrt.sub_const 1
    convert hsub using 1
    dsimp only [g']
    have hrt : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hrt.ne']
  have hF_diff : Differentiable ℝ F := fun x ↦ (hasFDerivAt_coord_comp 0 hg x).differentiableAt
  have hgrad_eq : ∀ x : E, gradient F x = g' (x 0) • EuclideanSpace.single 0 1 := fun x ↦
    gradient_coord_comp 0 hg x
  have hF_lip : IsLipschitzObjective 1 F := by
    rw [isLipschitzObjective_iff_norm_gradient_le hF_diff]
    refine ⟨zero_le_one, fun x ↦ ?_⟩
    rw [hgrad_eq x, norm_smul, norm_euclideanSpace_single_one, mul_one, Real.norm_eq_abs]
    dsimp only [g']
    have hrt_pos : 0 < Real.sqrt (1 + (x 0) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [abs_div, abs_of_pos hrt_pos, div_le_one hrt_pos]
    calc |x 0| = Real.sqrt ((x 0) ^ 2) := (Real.sqrt_sq_eq_abs (x 0)).symm
      _ ≤ Real.sqrt (1 + (x 0) ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hF_bdd : HasBoundedSuboptimality F x₀ 0 := by
    rw [hasBoundedSuboptimality_def]
    intro x
    have hx0 : F x₀ = 0 := by simp [F, x₀]
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (x 0) ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (x 0)])
    dsimp only [F] at hx0 ⊢
    linarith
  have horacle : HasStochasticGradOracle F gradEst μZ 0 := by
    rw [hasStochasticGradOracle_def]
    refine ⟨le_rfl, inferInstance, ?_, fun x ↦ integrable_dirac (by simp), fun x ↦ ?_,
      fun x ↦ integrable_dirac (by simp), fun x ↦ ?_⟩
    · exact (gradient_measurable_of_differentiable hF_diff).comp measurable_fst
    · simp [gradEst, μZ]
    · simp [gradEst, μZ]
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := norm_euclideanSpace_single_one 0
  have he₁_norm : ‖e₁‖ = 1 := norm_euclideanSpace_single_one 1
  have hact0 : ∀ s : Fin 2 → ℝ,
      expO2NCAction erratumO2NCStep gradEst x₀ (sExt s) z 0 = e₀ := fun s ↦ by
    rw [expO2NCAction_def]; rfl
  have hiter1 : ∀ s : Fin 2 → ℝ,
      expO2NCIterate erratumO2NCStep gradEst x₀ (sExt s) z 1 = (s 0) • e₀ := fun s ↦ by
    rw [expO2NCIterate_succ, expO2NCIterate_zero, hact0]
    simp [x₀, sExt, e₀, EuclideanSpace.single]
  have hgrad0_coord : ∀ s : Fin 2 → ℝ,
      expO2NCGrad erratumO2NCStep gradEst x₀ (sExt s) z 0 0 = g' (s 0) := fun s ↦ by
    rw [expO2NCGrad_def, hiter1]
    dsimp only [gradEst]
    rw [hgrad_eq]
    have hx : ((s 0 • e₀) : E) 0 = s 0 := by
      change (s 0 • (PiLp.single 2 (0 : Fin 2) (1 : ℝ) : E)) 0 = s 0
      rw [PiLp.smul_apply, PiLp.single_apply]
      simp
    rw [hx]
    change (g' (s 0) • (PiLp.single 2 (0 : Fin 2) (1 : ℝ) : E)) 0 = g' (s 0)
    rw [PiLp.smul_apply, PiLp.single_apply]
    simp
  have hact1_val : ∀ s : Fin 2 → ℝ,
      expO2NCAction erratumO2NCStep gradEst x₀ (sExt s) z 1 =
        (if g' (s 0) ≠ 0 then (20 : ℝ) else 0) • e₁ := fun s ↦ by
    rw [expO2NCAction_def]
    dsimp only [erratumO2NCStep]
    rw [expO2NCTrace_snd_apply]
    simp only [Fin.val_zero, hgrad0_coord s]
    rfl
  have hact1_zero : expO2NCAction erratumO2NCStep gradEst x₀ (sExt 0) z 1 = 0 := by
    rw [hact1_val 0]
    have hg0' : g' ((0 : Fin 2 → ℝ) 0) = 0 := by simp [g']
    rw [hg0']
    simp
  have hvar0 : ∀ s : Fin 2 → ℝ,
      (∫ y : E, ‖y - expO2NCAvg erratumO2NCStep gradEst x₀ β (sExt s) z 0‖ ^ 2
        ∂(expO2NCOutputDist (fun i ↦ expO2NCIterate erratumO2NCStep gradEst x₀ (sExt s) z (i + 1))
          β 0)) = 0 := fun s ↦ by
    rw [integral_expO2NCOutputDist _ (by norm_num) (by norm_num),
      expO2NCAvg_zero _ _ _ (by norm_num)]
    simp
  have hw10 : expO2NCWeight β 1 0 = 1 / 3 := by
    rw [expO2NCWeight_of_le β (by omega)]; dsimp only [β]; norm_num
  have hw11 : expO2NCWeight β 1 1 = 2 / 3 := by
    rw [expO2NCWeight_of_le β (by omega)]; dsimp only [β]; norm_num
  have hvar1_pos : ∀ s : Fin 2 → ℝ, 0 < s 0 →
      (∫ y : E, ‖y - expO2NCAvg erratumO2NCStep gradEst x₀ β (sExt s) z 1‖ ^ 2
        ∂(expO2NCOutputDist (fun i ↦ expO2NCIterate erratumO2NCStep gradEst x₀ (sExt s) z (i + 1))
          β 1)) = (800 / 9 : ℝ) * (s 1) ^ 2 := fun s hs0 ↦ by
    have hgne : g' (s 0) ≠ 0 := by
      dsimp only [g']
      exact div_ne_zero hs0.ne' (Real.sqrt_pos.mpr (by positivity)).ne'
    have hact1_s : expO2NCAction erratumO2NCStep gradEst x₀ (sExt s) z 1 = (20 : ℝ) • e₁ := by
      rw [hact1_val s, ite_eq_left hgne]
    have hiter2_s : expO2NCIterate erratumO2NCStep gradEst x₀ (sExt s) z 2 =
        (s 0) • e₀ + (20 * s 1) • e₁ := by
      rw [expO2NCIterate_succ, hiter1, hact1_s]
      have hs1 : sExt s 1 = s 1 := by simp [sExt]
      rw [hs1, smul_smul, mul_comm (s 1) 20]
    rw [integral_expO2NCOutputDist _ (by norm_num) (by norm_num), Finset.sum_range_succ,
      Finset.sum_range_one, hw10, hw11]
    have havg1 : expO2NCAvg erratumO2NCStep gradEst x₀ β (sExt s) z 1 =
        (s 0) • e₀ + ((40 / 3 : ℝ) * s 1) • e₁ := by
      rw [expO2NCAvg_def, Finset.sum_range_succ, Finset.sum_range_one, hw10, hw11,
        hiter1, hiter2_s, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      have h13 : (1 / 3 : ℝ) * s 0 + (2 / 3 : ℝ) * s 0 = s 0 := by ring
      rw [h13, smul_smul]
      have h23 : (2 / 3 : ℝ) * (20 * s 1) = (40 / 3 : ℝ) * s 1 := by ring
      rw [h23]
    rw [havg1, hiter1, hiter2_s]
    have hd1 : (s 0) • e₀ - ((s 0) • e₀ + ((40 / 3 : ℝ) * s 1) • e₁) =
        (-((40 / 3 : ℝ) * s 1)) • e₁ := by
      rw [neg_smul]; abel
    have hd2 : ((s 0) • e₀ + (20 * s 1) • e₁) -
        ((s 0) • e₀ + ((40 / 3 : ℝ) * s 1) • e₁) =
        ((20 / 3 : ℝ) * s 1) • e₁ := by
      have hsub : (20 * s 1) • e₁ - ((40 / 3 : ℝ) * s 1) • e₁ = ((20 / 3 : ℝ) * s 1) • e₁ := by
        rw [← sub_smul]; congr 1; ring
      calc ((s 0) • e₀ + (20 * s 1) • e₁) - ((s 0) • e₀ + ((40 / 3 : ℝ) * s 1) • e₁)
          = (20 * s 1) • e₁ - ((40 / 3 : ℝ) * s 1) • e₁ := by abel
        _ = ((20 / 3 : ℝ) * s 1) • e₁ := hsub
    rw [hd1, hd2, norm_smul, norm_smul, he₁_norm, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_one, mul_one, sq_abs, sq_abs, smul_eq_mul, smul_eq_mul]
    ring
  have hν : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ _ : Fin 2, IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) := fun _ ↦ hν
  have hae_pos : ∀ᵐ s : Fin 2 → ℝ ∂μS, 0 < s 0 :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ ProbabilityTheory.expMeasure (1 : ℝ)) 0)
      |>.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure 1)
  have hint_lhs :
      ∑ n ∈ Finset.range 2,
        ∫ s : Fin 2 → ℝ,
          (∫ y : E, ‖y - expO2NCAvg erratumO2NCStep gradEst x₀ β (sExt s) z n‖ ^ 2
            ∂(expO2NCOutputDist
              (fun i ↦ expO2NCIterate erratumO2NCStep gradEst x₀ (sExt s) z (i + 1)) β n))
          ∂μS = 1600 / 9 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp_rw [hvar0]
    rw [integral_zero, zero_add]
    have hae_eq :
        (fun s : Fin 2 → ℝ ↦
          ∫ y : E, ‖y - expO2NCAvg erratumO2NCStep gradEst x₀ β (sExt s) z 1‖ ^ 2
            ∂(expO2NCOutputDist
              (fun i ↦ expO2NCIterate erratumO2NCStep gradEst x₀ (sExt s) z (i + 1)) β 1)) =ᵐ[μS]
        fun s : Fin 2 → ℝ ↦ (800 / 9 : ℝ) * ((1 : ℝ) * (s 1) ^ 2) := by
      filter_upwards [hae_pos] with s hs0
      rw [hvar1_pos s hs0, one_mul]
    rw [integral_congr_ae hae_eq, integral_const_mul,
      integral_pi_fin2_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun b : ℝ ↦ b ^ 2),
      integral_const, probReal_univ, one_smul, integral_expMeasure_one_sq]
    norm_num
  have hrhs_val :
      (12 / (1 - β) ^ 2) *
          ∑ t ∈ Finset.range 2,
            ‖expO2NCAction erratumO2NCStep gradEst x₀ (sExt 0) z t‖ ^ 2 = 48 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hact0, hact1_zero, he₀_norm]
    dsimp only [β]
    norm_num
  refine ⟨hF_diff, hF_lip, hF_bdd, horacle, measurable_erratumO2NCStep, hact1_zero, ?_⟩
  rw [hint_lhs, hrhs_val]
  norm_num

end VarianceMissingExpectation

/-! ### Erratum 3: Bregman divergence inner-product sign (`appendix/sgdm_proof.tex:10`) -/

section BregmanSign

/-- **Counterexample to `appendix/sgdm_proof.tex:10`:**
For `ψ(x) = ‖x‖ ^ 2 / 2` on `EuclideanSpace ℝ (Fin 1)` at `x = 0` and
`y = EuclideanSpace.single 0 1`, the formula `ψ x - ψ y - ⟪gradient ψ y, y - x⟫_ℝ` evaluates to
`-3 / 2 < 0` (violating nonnegativity of Bregman divergence for convex potentials), whereas the
true `bregmanDivergence ψ x y = 1 / 2`. -/
theorem erratum_sgdm_bregman_sign :
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    ψ x - ψ y - ⟪gradient ψ y, y - x⟫_ℝ = -3 / 2 ∧
      ψ x - ψ y - ⟪gradient ψ y, y - x⟫_ℝ < 0 := by
  intro ψ x y
  have hψ_eq : ψ = fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    ext z; dsimp only [ψ]; ring
  have hfd : HasFDerivAt ψ (innerSL ℝ y) y := by
    rw [hψ_eq]
    exact hasFDerivAt_half_norm_sq y
  have hgrad : gradient ψ y = y := by
    have htoDual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) y = innerSL ℝ y := by
      ext v; simp [innerSL_apply_apply]
    rw [gradient, hfd.fderiv, ← htoDual, LinearIsometryEquiv.symm_apply_apply]
  have hy_norm : ‖y‖ = 1 := norm_euclideanSpace_single_one 0
  have hψx : ψ x = 0 := by simp [ψ, x]
  have hψy : ψ y = 1 / 2 := by simp [ψ, hy_norm]
  rw [hgrad, hψx, hψy]
  simp only [x, sub_zero, real_inner_self_eq_norm_sq, hy_norm]
  norm_num

end BregmanSign

/-! ### Statement Discrepancy 4: Explicit vs. implicit OGD update mismatch (`sgdm.tex:36`) -/

section OGDExplicitVsImplicit

/-- **Counterexample to `sgdm.tex:36`:**
When `ηCurr = 1`, `ηNext = 1 / 2`, `μNext = 0`, `ΔCurr = EuclideanSpace.single 0 1`, and
`gTilde = 0` on `EuclideanSpace ℝ (Fin 1)`, `ogdExplicitUpdate` produces `(1 / 2) • ΔCurr`, whereas
`ogdImplicitUpdate` produces `(1 / 3) • ΔCurr`, so `ogdExplicitUpdate` does not minimize
`ogdImplicitObjective`. -/
theorem erratum_ogd_explicit_ne_implicit :
    let ΔCurr : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    ogdExplicitUpdate 1 (1 / 2) 0 ΔCurr 0 ≠ ogdImplicitUpdate 1 (1 / 2) 0 ΔCurr 0 ∧
      ¬ IsMinOn (ogdImplicitObjective 1 (1 / 2) 0 ΔCurr 0) Set.univ
        (ogdExplicitUpdate 1 (1 / 2) 0 ΔCurr 0) := by
  intro ΔCurr
  have hne : ogdExplicitUpdate 1 (1 / 2) 0 ΔCurr 0 ≠ ogdImplicitUpdate 1 (1 / 2) 0 ΔCurr 0 := by
    intro hEq
    rw [ogdExplicitUpdate_def, ogdImplicitUpdate_def] at hEq
    simp only [smul_zero, sub_zero] at hEq
    have h1 : (1 + 1 * 0 + 1 * (1 / (1 / 2) - 1 / 1))⁻¹ = (1 / 2 : ℝ) := by norm_num
    have h2 : (1 + 1 * 0 + 2 * 1 * (1 / (1 / 2) - 1 / 1))⁻¹ = (1 / 3 : ℝ) := by norm_num
    rw [h1, h2] at hEq
    have hdiff : ((1 / 2 : ℝ) - (1 / 3 : ℝ)) • ΔCurr = 0 := by
      rw [sub_smul, hEq, sub_self]
    rcases smul_eq_zero.mp hdiff with hc | hΔ
    · norm_num at hc
    · have hnorm : ‖ΔCurr‖ = 1 := norm_euclideanSpace_single_one 0
      rw [hΔ, norm_zero] at hnorm
      norm_num at hnorm
  refine ⟨hne, fun hmin ↦ hne ?_⟩
  exact (isMinOn_ogdImplicitObjective_iff (by norm_num) (by norm_num) le_rfl ΔCurr 0
    (ogdExplicitUpdate 1 (1 / 2) 0 ΔCurr 0)).1 hmin

end OGDExplicitVsImplicit

/-! ### Erratum 5: Reversed quantifier order in `Corollary \ref{cor:lower-bound}`
(`lower.tex:17`) -/

section LowerBoundQuantifierOrder

private lemma measurable_ogdExplicitActionSeq_hist_errata
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (β : ℝ) (ηSeq μSeq : ℕ → ℝ) (t k : ℕ) :
    Measurable (fun hist : Fin t → E ↦
      ogdExplicitActionSeq ηSeq μSeq
        (fun j ↦ if hj : j < t then β ^ (-(j + 1 : ℤ)) • hist ⟨j, hj⟩ else 0) k) := by
  induction k with
  | zero =>
      simp only [ogdExplicitActionSeq_zero]
      exact measurable_const
  | succ k ih =>
      simp only [ogdExplicitActionSeq_succ, ogdExplicitUpdate_def]
      have hg : Measurable (fun hist : Fin t → E ↦
          if hj : k < t then β ^ (-(k + 1 : ℤ)) • hist ⟨k, hj⟩ else 0) := by
        by_cases hk : k < t
        · simp only [hk, ↓reduceDIte]
          exact (measurable_pi_apply (⟨k, hk⟩ : Fin t)).const_smul _
        · simp only [hk, ↓reduceDIte]
          exact measurable_const
      exact (ih.sub (hg.const_smul _)).const_smul _

private lemma measurable_ogdExplicitOCOStep_errata
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (β : ℝ) (ηSeq μSeq : ℕ → ℝ) (t : ℕ) :
    Measurable (ogdExplicitOCOStep (E := E) β ηSeq μSeq t) := by
  have heq : ogdExplicitOCOStep (E := E) β ηSeq μSeq t = fun hist : Fin t → E ↦
      ogdExplicitActionSeq ηSeq μSeq
        (fun k ↦ if hk : k < t then β ^ (-(k + 1 : ℤ)) • hist ⟨k, hk⟩ else 0) t :=
    funext fun hist ↦ ogdExplicitOCOStep_def β ηSeq μSeq t hist
  rw [heq]
  exact measurable_ogdExplicitActionSeq_hist_errata β ηSeq μSeq t t

/-- **Universal counterexample to the reversed quantifier order in `lower.tex:17`:**
If `Corollary \ref{cor:lower-bound}` placed `∀ alg` *inside* `∃ (F, gradEst, μZ)`, then for every
dimension `d`, every `(FStar, c, ε, G)` with `0 < FStar, c, ε`, `0 ≤ G`, every differentiable
`G`-Lipschitz bounded-suboptimality objective `F` on `EuclideanSpace ℝ (Fin d)`, every oracle map
`gradEst`, and every probability measure `μZ` on `Bool` (covering both `HasStochasticGradOracle`
and the `lower.tex:17` second-moment condition), there exists a `1`-query
`Optimization.RandFirstOrderAlg` (`alg : Optimization.RandFirstOrderAlg.{0, 0} ...`) whose
`Optimization.algQueryZero ... 1` output has probability `1` of `(c, 2 * ε)`-stationarity (not
`< 1 / 2`) and expected stationarity norm `≤ ε` (not `> ε`). -/
theorem erratum_lower_bound_quantifier_order
    {d : ℕ} {FStar c ε G : ℝ}
    (hFStar : 0 < FStar) (hc : 0 < c) (hε : 0 < ε)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (gradEst : EuclideanSpace ℝ (Fin d) → Bool → EuclideanSpace ℝ (Fin d))
    (μZ : Measure Bool) [IsProbabilityMeasure μZ]
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (hbdd : HasBoundedSuboptimality F 0 FStar) :
    ∃ alg : Optimization.RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)),
      let μAll : Measure (alg.Seed × (Fin 1 → Bool)) :=
        alg.seedMeasure.prod (Measure.pi fun _ : Fin 1 ↦ μZ)
      let zExt : (Fin 1 → Bool) → ℕ → Bool :=
        fun z k ↦ if hk : k < 1 then z ⟨k, hk⟩ else false
      μAll {q | IsCStationary F c (2 * ε)
        (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) 1)} = 1 ∧
        ∫ q : alg.Seed × (Fin 1 → Bool),
          stationarityNorm F c
            (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) 1) ∂μAll ≤ ε := by
  have hexStar : ∃ xStar : EuclideanSpace ℝ (Fin d), stationarityNorm F c xStar ≤ ε := by
    by_cases hG0 : G = 0
    · refine ⟨0, ?_⟩
      have hgn : ‖gradient F 0‖ ≤ 0 := hG0 ▸ hG.norm_gradient_le hF 0
      have hst := stationarityNorm_le_norm_gradient F hc.le 0
      linarith [hε]
    · have hG_pos : 0 < G := lt_of_le_of_ne hG.nonneg (Ne.symm hG0)
      let ε' : ℝ := ε / 2
      have hε' : 0 < ε' := half_pos hε
      let B1 : ℝ := (82 : ℝ) ^ 3 * (G + 0) ^ 3 / ε' ^ 3
      let B2 : ℝ := (82 : ℝ) ^ ((7 : ℝ) / 2) * FStar * (G + 0) ^ 2 * c ^ ((1 : ℝ) / 2) /
        ε' ^ ((7 : ℝ) / 2)
      let B3 : ℝ := (2 * FStar ^ ((4 : ℝ) / 7) * c ^ ((2 : ℝ) / 7) /
        (G + 0) ^ ((6 : ℝ) / 7)) ^ ((7 : ℝ) / 4)
      obtain ⟨N, hN_ge⟩ := exists_nat_ge (max 3 (max B1 (max B2 B3)))
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hN_ge
      have hN1 : 1 ≤ N := by
        have : (1 : ℝ) ≤ (N : ℝ) := by linarith
        exact_mod_cast this
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hN_term1 : B1 ≤ (N : ℝ) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge
      have hN_term2 : B2 ≤ (N : ℝ) :=
        ((le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hN_ge
      have hN_B3 : B3 ≤ (N : ℝ) :=
        ((le_max_right _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hN_ge
      have hα1 : (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 / 2 := by
        have hrp := Real.rpow_le_rpow (by norm_num) hN3 (show (0 : ℝ) ≤ 2 / 3 by norm_num)
        have h3_gt : (2 : ℝ) ^ ((3 : ℝ) / 2) < 3 := by
          have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 < 3 ^ 2 := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
            norm_num
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 : ℝ) / 2)]
        have h2pow : (2 : ℝ) ≤ (3 : ℝ) ^ ((2 : ℝ) / 3) := by
          have hr2 := Real.rpow_le_rpow (by positivity) h3_gt.le (show (0 : ℝ) ≤ 2 / 3 by norm_num)
          rw [← Real.rpow_mul (by norm_num)] at hr2
          simpa using hr2
        have h2N : (2 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := h2pow.trans hrp
        have hneg : (N : ℝ) ^ (-(2 : ℝ) / 3) = ((N : ℝ) ^ ((2 : ℝ) / 3))⁻¹ := by
          rw [show (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) by ring, Real.rpow_neg hN_pos.le]
        rw [hneg, one_div]
        exact inv_anti₀ zero_lt_two h2N
      have hα2 : FStar ^ ((4 : ℝ) / 7) * c ^ ((2 : ℝ) / 7) /
          ((G + 0) ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7)) ≤ 1 / 2 := by
        let M0 : ℝ := 2 * FStar ^ ((4 : ℝ) / 7) * c ^ ((2 : ℝ) / 7) / (G + 0) ^ ((6 : ℝ) / 7)
        have hM0_nn : 0 ≤ M0 := by dsimp only [M0]; positivity
        have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hM0_nn _) hN_B3
          (show (0 : ℝ) ≤ 4 / 7 by norm_num)
        change (M0 ^ ((7 : ℝ) / 4)) ^ ((4 : ℝ) / 7) ≤ (N : ℝ) ^ ((4 : ℝ) / 7) at hrp
        rw [← Real.rpow_mul hM0_nn, show ((7 : ℝ) / 4) * ((4 : ℝ) / 7) = 1 by norm_num,
          Real.rpow_one] at hrp
        have hN47 : 0 < (N : ℝ) ^ ((4 : ℝ) / 7) := Real.rpow_pos_of_pos hN_pos _
        have hG67 : 0 < (G + 0) ^ ((6 : ℝ) / 7) := by positivity
        dsimp only [M0] at hrp
        rw [div_le_iff₀ hG67] at hrp
        rw [div_le_div_iff₀ (mul_pos hG67 hN47) zero_lt_two]
        linarith
      have hα_le :
          max ((N : ℝ) ^ (-(2 : ℝ) / 3))
            (FStar ^ ((4 : ℝ) / 7) * c ^ ((2 : ℝ) / 7) /
              ((G + 0) ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7))) ≤ 1 / 2 :=
        max_le hα1 hα2
      let gradEst₀ : EuclideanSpace ℝ (Fin d) → Unit → EuclideanSpace ℝ (Fin d) :=
        fun x _ ↦ gradient F x
      let μZ₀ : Measure Unit := Measure.dirac ()
      have hor₀ : HasStochasticGradOracle F gradEst₀ μZ₀ 0 := by
        rw [hasStochasticGradOracle_def]
        refine ⟨le_rfl, inferInstance, ?_, fun _ ↦ integrable_dirac (by simp),
          fun _ ↦ by simp [gradEst₀, μZ₀],
          fun _ ↦ integrable_dirac (by simp),
          fun _ ↦ by simp [gradEst₀, μZ₀]⟩
        exact (gradient_measurable_of_differentiable hF).comp measurable_fst
      have hsgdm := sgdm_iteration_complexity gradEst₀ (0 : EuclideanSpace ℝ (Fin d)) μZ₀
        hN1 hc hε' hF hG hbdd hor₀ hN_term1 hN_term2 hα_le
      dsimp only at hsgdm
      let α : ℝ := max ((N : ℝ) ^ (-(2 : ℝ) / 3))
        (FStar ^ ((4 : ℝ) / 7) * c ^ ((2 : ℝ) / 7) /
          ((G + 0) ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7)))
      let β : ℝ := 1 - α
      let η : ℝ := 2 * FStar / ((G + 0) ^ 2 * N)
      let μ : ℝ := 24 * FStar * c / ((G + 0) * α ^ ((5 : ℝ) / 2) * N)
      let ocoStep := ogdExplicitOCOStep (E := EuclideanSpace ℝ (Fin d))
        β (fun t ↦ β ^ (t + 1) * η) (fun t ↦ β ^ (-(t + 1 : ℤ)) * μ)
      let μAll₀ : Measure ((Fin N → ℝ) × (Fin N → Unit) × Fin N) :=
        (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1).prod
          ((Measure.pi fun _ : Fin N ↦ μZ₀).prod (ProbabilityTheory.uniformFinMeasure N hN1))
      let sExt₀ : (Fin N → ℝ) → ℕ → ℝ := fun s k ↦ if hk : k < N then s ⟨k, hk⟩ else 0
      let zExt₀ : (Fin N → Unit) → ℕ → Unit :=
        fun z k ↦ if hk : k < N then z ⟨k, hk⟩ else Classical.arbitrary Unit
      have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
        ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
      have : ∀ _ : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
        fun _ ↦ inferInstance
      have : ∀ _ : Fin N, IsProbabilityMeasure μZ₀ := fun _ ↦ inferInstance
      have : IsProbabilityMeasure (ProbabilityTheory.uniformFinMeasure N hN1) := inferInstance
      have hgrad_m₀ : Measurable (Function.uncurry gradEst₀) :=
        (gradient_measurable_of_differentiable hF).comp measurable_fst
      have hj := measurable_expO2NC_joint ocoStep gradEst₀ 0
        (measurable_ogdExplicitOCOStep_errata β _ _) hgrad_m₀ N
      have hmeas_xBar : Measurable (fun ω : (Fin N → ℝ) × (Fin N → Unit) × Fin N ↦
          expO2NCAvg ocoStep gradEst₀ 0 β (sExt₀ ω.1) (zExt₀ ω.2.1) ω.2.2.1) := by
        have hfin : Measurable (fun p : ((Fin N → ℝ) × (Fin N → Unit)) × Fin N ↦
            expO2NCAvg ocoStep gradEst₀ 0 β (sExt₀ p.1.1) (zExt₀ p.1.2) p.2.1) := by
          refine measurable_from_prod_countable_left fun i : Fin N ↦ ?_
          simp_rw [expO2NCAvg_def]
          exact Finset.measurable_sum _ fun t _ ↦
            (hj (t + 1)).1.const_smul (expO2NCWeight β i.1 t)
        exact hfin.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
      have hint_stat : Integrable (fun ω : (Fin N → ℝ) × (Fin N → Unit) × Fin N ↦
          stationarityNorm F c
            (expO2NCAvg ocoStep gradEst₀ 0 β (sExt₀ ω.1) (zExt₀ ω.2.1) ω.2.2.1)) μAll₀ := by
        refine (integrable_const G).mono'
          ((measurable_stationarityNorm hF hG hc.le).comp hmeas_xBar).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (stationarityNorm_nonneg F hc.le _)]
        exact (stationarityNorm_le_norm_gradient F hc.le _).trans (hG.norm_gradient_le hF _)
      by_contra hno
      push Not at hno
      have hle_ε : ε ≤ ∫ ω, stationarityNorm F c
          (expO2NCAvg ocoStep gradEst₀ 0 β (sExt₀ ω.1) (zExt₀ ω.2.1) ω.2.2.1) ∂μAll₀ := by
        calc ε = ∫ _ω, ε ∂μAll₀ := by simp [Measure.real]
          _ ≤ ∫ ω, stationarityNorm F c
                (expO2NCAvg ocoStep gradEst₀ 0 β (sExt₀ ω.1) (zExt₀ ω.2.1) ω.2.2.1) ∂μAll₀ :=
              integral_mono (integrable_const ε) hint_stat fun ω ↦ (hno _).le
      change ∫ ω, stationarityNorm F c
          (expO2NCAvg ocoStep gradEst₀ 0 β (sExt₀ ω.1) (zExt₀ ω.2.1) ω.2.2.1) ∂μAll₀ ≤ ε / 2
        at hsgdm
      linarith
  rcases hexStar with ⟨xStar, hxStar⟩
  let alg : Optimization.RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)) :=
    { Seed := Unit
      seedMeasure := Measure.dirac ()
      isProbSeed := inferInstance
      step := fun _ _ _ ↦ xStar
      measurable_step := fun _ ↦ measurable_const }
  refine ⟨alg, ?_⟩
  intro μAll zExt
  have : ∀ _ : Fin 1, IsProbabilityMeasure μZ := fun _ ↦ inferInstance
  have : IsProbabilityMeasure μAll := inferInstance
  have hout : ∀ q : alg.Seed × (Fin 1 → Bool),
      Optimization.algQueryZero alg gradEst q.1 (zExt q.2) 1 = xStar :=
    fun _ ↦ by rw [Optimization.algQueryZero_succ]
  have hstat : IsCStationary F c (2 * ε) xStar := by
    rw [isCStationary_def]
    exact ⟨hc.le, by linarith⟩
  simp_rw [hout]
  refine ⟨?_, ?_⟩
  · rw [show { _q : alg.Seed × (Fin 1 → Bool) | IsCStationary F c (2 * ε) xStar } = Set.univ by
      ext _; exact iff_true_intro hstat, measure_univ]
  · simpa [Measure.real] using hxStar

/-- **Concrete witness for Statement Discrepancy 5 (`lower.tex:17`):**
At `(FStar, c, ε, G) = (2, 1, 1 / 1000000, 1)` on `EuclideanSpace ℝ (Fin 1)`, the objective
`F(x) = (1 / 1000) * Real.sin (x 0)` and exact oracle satisfy every hypothesis of
`lower_bound_cor` (both `HasStochasticGradOracle` and the `lower.tex:17` second-moment bound),
while the explicit `1`-query `Optimization.RandFirstOrderAlg` returning
`EuclideanSpace.single 0 (Real.pi / 2)` via `Optimization.algQueryZero ... 1` achieves
`(c, 2 * ε)`-stationarity with probability `1` and `𝔼[‖∇F(x_out)‖_c] = 0`. -/
theorem erratum_lower_bound_quantifier_order_witness :
    let FStar : ℝ := 2
    let c : ℝ := 1
    let ε : ℝ := 1 / 1000000
    let G : ℝ := 1
    let E := EuclideanSpace ℝ (Fin 1)
    let F : E → ℝ := fun x ↦ (1 / 1000 : ℝ) * Real.sin (x 0)
    let gradEst : E → Bool → E := fun x _ ↦ gradient F x
    let μZ : Measure Bool := Measure.dirac false
    0 < FStar ∧ 0 < c ∧ 0 < ε ∧
      Real.sqrt FStar * (c * ε) ^ ((1 : ℝ) / 4) ≤ G ∧
      (25000000 : ℝ) * ε ^ 2 ≤ FStar * Real.sqrt (c * ε) ∧
      Differentiable ℝ F ∧
      TauCeti.HasLipschitzGrad (Real.sqrt (c * ε)) F (gradient F) ∧
      IsLipschitzObjective G F ∧
      HasBoundedSuboptimality F 0 FStar ∧
      HasStochasticGradOracle F gradEst μZ G ∧
      (∀ x : E, ∫ b : Bool, ‖gradEst x b‖ ^ 2 ∂μZ ≤ 2 * G ^ 2) ∧
      ∃ alg : Optimization.RandFirstOrderAlg.{0, 0} E,
        let μAll : Measure (alg.Seed × (Fin 1 → Bool)) :=
          alg.seedMeasure.prod (Measure.pi fun _ : Fin 1 ↦ μZ)
        let zExt : (Fin 1 → Bool) → ℕ → Bool :=
          fun z k ↦ if hk : k < 1 then z ⟨k, hk⟩ else false
        μAll {q | IsCStationary F c (2 * ε)
          (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) 1)} = 1 ∧
          ∫ q : alg.Seed × (Fin 1 → Bool),
            stationarityNorm F c
              (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) 1) ∂μAll = 0 := by
  intro FStar c ε G E F gradEst μZ
  have hg : ∀ u : ℝ, HasDerivAt (fun r : ℝ ↦ (1 / 1000 : ℝ) * Real.sin r)
      ((1 / 1000 : ℝ) * Real.cos u) u := fun u ↦ by
    simpa using (Real.hasDerivAt_sin u).const_mul (1 / 1000 : ℝ)
  have hF_diff : Differentiable ℝ F := fun x ↦ (hasFDerivAt_coord_comp 0 hg x).differentiableAt
  have hgrad_eq : ∀ x : E,
      gradient F x = ((1 / 1000 : ℝ) * Real.cos (x 0)) • EuclideanSpace.single 0 1 := fun x ↦
    gradient_coord_comp 0 hg x
  have hsqrt_ce : Real.sqrt (c * ε) = 1 / 1000 := by
    dsimp only [c, ε]
    rw [one_mul, show (1 / 1000000 : ℝ) = (1 / 1000 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hH : TauCeti.HasLipschitzGrad (Real.sqrt (c * ε)) F (gradient F) := by
    rw [hsqrt_ce]
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hgrad_eq x]
      exact hasFDerivAt_coord_comp 0 hg x
    · rw [hgrad_eq x, hgrad_eq y, ← sub_smul, norm_smul, norm_euclideanSpace_single_one, mul_one,
        Real.norm_eq_abs]
      have hcos_lip : |Real.cos (x 0) - Real.cos (y 0)| ≤ |x 0 - y 0| := by
        simpa [Real.dist_eq, one_mul] using Real.lipschitzWith_cos.dist_le_mul (x 0) (y 0)
      have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
        calc |x 0 - y 0| = |(x - y) 0| := by rw [PiLp.sub_apply]
          _ = ‖(x - y) 0‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) (0 : Fin 1)
      have hsplit : (1 / 1000 : ℝ) * Real.cos (x 0) - (1 / 1000 : ℝ) * Real.cos (y 0) =
          (1 / 1000 : ℝ) * (Real.cos (x 0) - Real.cos (y 0)) := by ring
      rw [hsplit, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]
      exact mul_le_mul_of_nonneg_left (hcos_lip.trans hcoord) (by norm_num)
  have hF_lip : IsLipschitzObjective G F := by
    rw [isLipschitzObjective_iff_norm_gradient_le hF_diff]
    refine ⟨by dsimp only [G]; norm_num, fun x ↦ ?_⟩
    rw [hgrad_eq x, norm_smul, norm_euclideanSpace_single_one, mul_one, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]
    have h1 := Real.abs_cos_le_one (x 0)
    dsimp only [G]
    linarith
  have hF_bdd : HasBoundedSuboptimality F 0 FStar := by
    rw [hasBoundedSuboptimality_def]
    intro x
    have h0 : F 0 = 0 := by simp [F]
    have hsin : -1 ≤ Real.sin (x 0) := Real.neg_one_le_sin (x 0)
    dsimp only [F, FStar] at h0 ⊢
    linarith
  have horacle : HasStochasticGradOracle F gradEst μZ G := by
    rw [hasStochasticGradOracle_def]
    refine ⟨by dsimp only [G]; norm_num, inferInstance, ?_, fun _ ↦ integrable_dirac (by simp),
      fun _ ↦ by simp [gradEst, μZ], fun _ ↦ integrable_dirac (by simp),
      fun _ ↦ by dsimp only [G]; simp [gradEst, μZ]⟩
    exact (gradient_measurable_of_differentiable hF_diff).comp measurable_fst
  have h2nd : ∀ x : E, ∫ b : Bool, ‖gradEst x b‖ ^ 2 ∂μZ ≤ 2 * G ^ 2 := fun x ↦ by
    have hgn : ‖gradient F x‖ ≤ G := hF_lip.norm_gradient_le hF_diff x
    have hsq : ‖gradient F x‖ ^ 2 ≤ G ^ 2 := by
      have := norm_nonneg (gradient F x)
      nlinarith
    simp only [gradEst, μZ, integral_dirac]
    dsimp only [G] at hsq ⊢
    linarith
  have hG_cond : Real.sqrt FStar * (c * ε) ^ ((1 : ℝ) / 4) ≤ G := by
    have h14 : (c * ε) ^ ((1 : ℝ) / 4) ≤ 1 := by
      dsimp only [c, ε]
      rw [one_mul]
      exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have hF2 : Real.sqrt FStar * (c * ε) ^ ((1 : ℝ) / 4) ≤ Real.sqrt 2 * 1 := by
      dsimp only [FStar]
      exact mul_le_mul_of_nonneg_left h14 (Real.sqrt_nonneg _)
    have hlt2 : Real.sqrt 2 * (1 / 10) ≤ 1 := by
      have hsq : Real.sqrt 2 ≤ 3 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have h4val : (c * ε) ^ ((1 : ℝ) / 4) ≤ 1 / 10 := by
      dsimp only [c, ε]
      rw [one_mul, show (1 / 1000000 : ℝ) = (1 / 10 : ℝ) ^ (6 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]
      have h10 : (1 / 10 : ℝ) ^ ((6 : ℝ) * (1 / 4)) ≤ (1 / 10 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      simpa using h10
    have hsq2 : Real.sqrt FStar ≤ 3 / 2 := by
      dsimp only [FStar]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    dsimp only [G]
    calc Real.sqrt FStar * (c * ε) ^ ((1 : ℝ) / 4)
        ≤ (3 / 2) * (1 / 10) := mul_le_mul hsq2 h4val (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  have hreg : (25000000 : ℝ) * ε ^ 2 ≤ FStar * Real.sqrt (c * ε) := by
    rw [hsqrt_ce]
    dsimp only [FStar, ε]
    norm_num
  refine ⟨by dsimp only [FStar]; norm_num, by dsimp only [c]; norm_num,
    by dsimp only [ε]; norm_num, hG_cond, hreg, hF_diff, hH, hF_lip, hF_bdd, horacle, h2nd, ?_⟩
  let xStar : E := EuclideanSpace.single 0 (Real.pi / 2)
  let alg : Optimization.RandFirstOrderAlg.{0, 0} E :=
    { Seed := Unit
      seedMeasure := Measure.dirac ()
      isProbSeed := inferInstance
      step := fun _ _ _ ↦ xStar
      measurable_step := fun _ ↦ measurable_const }
  have hgrad_xStar : gradient F xStar = 0 := by
    rw [hgrad_eq xStar]
    have hx : xStar 0 = Real.pi / 2 := by simp [xStar, EuclideanSpace.single]
    rw [hx, Real.cos_pi_div_two, mul_zero, zero_smul]
  have hc_nn : 0 ≤ c := by dsimp only [c]; norm_num
  have hstat0 : stationarityNorm F c xStar = 0 := by
    have h1 := stationarityNorm_nonneg F hc_nn xStar
    have h2 := stationarityNorm_le_norm_gradient F hc_nn xStar
    rw [hgrad_xStar, norm_zero] at h2
    linarith
  refine ⟨alg, ?_⟩
  intro μAll zExt
  have : ∀ _ : Fin 1, IsProbabilityMeasure μZ := fun _ ↦ inferInstance
  have : IsProbabilityMeasure μAll := inferInstance
  have hout : ∀ q : alg.Seed × (Fin 1 → Bool),
      Optimization.algQueryZero alg gradEst q.1 (zExt q.2) 1 = xStar :=
    fun _ ↦ by rw [Optimization.algQueryZero_succ]
  simp_rw [hout]
  refine ⟨?_, ?_⟩
  · have hcs : IsCStationary F c (2 * ε) xStar := by
      rw [isCStationary_def]
      exact ⟨hc_nn, by rw [hstat0]; dsimp only [ε]; norm_num⟩
    rw [show { _q : alg.Seed × (Fin 1 → Bool) | IsCStationary F c (2 * ε) xStar } = Set.univ by
      ext _; exact iff_true_intro hcs, measure_univ]
  · simp [hstat0]

end LowerBoundQuantifierOrder

/-! ### Statement Discrepancy 6: Missing small-`ε` regime in `Corollary \ref{cor:lower-bound}`
(`lower.tex:17`) -/

section LowerBoundLargeEps

/-- **Counterexample to unguarded `Corollary \ref{cor:lower-bound}` (`lower.tex:17`) without a
small-`ε` regime:**
For `(FStar, c, ε, G) = (1, 1, 100, Real.sqrt 10)`, we have `0 < FStar, c, ε` and
`√FStar * (c * ε)^(1/4) = √10 ≤ G`. Yet for *every* dimension `d`, *every* query budget `K`
(including `K = 0`), *every* `Optimization.RandFirstOrderAlg` `alg`, *every* `G`-Lipschitz
differentiable objective `F`, and *every* measurable oracle `(gradEst, μZ)` (covering both
`HasStochasticGradOracle` and the `lower.tex:17` second-moment condition), every point has
`stationarityNorm F c x ≤ ‖∇F(x)‖ ≤ √10 < ε`, so `Optimization.algQueryZero alg gradEst ... K`
is `(c, 2 * ε)`-stationary with probability `1` and `𝔼[‖∇F(x_out)‖_c] < ε`. Moreover, these
hypotheses (including both `HasStochasticGradOracle` and `∫ b, ‖gradEst x b‖ ^ 2 ∂μZ ≤ 2 * G ^ 2`)
are jointly inhabited at `d = 1` by `F(x) = 1 - Real.cos (x 0)`. -/
theorem erratum_lower_bound_large_eps.{v} :
    let FStar : ℝ := 1
    let c : ℝ := 1
    let ε : ℝ := 100
    let G : ℝ := Real.sqrt 10
    0 < FStar ∧ 0 < c ∧ 0 < ε ∧ Real.sqrt FStar * (c * ε) ^ ((1 : ℝ) / 4) ≤ G ∧
      (∀ (d K : ℕ) (alg : Optimization.RandFirstOrderAlg.{0, v} (EuclideanSpace ℝ (Fin d)))
          (F : EuclideanSpace ℝ (Fin d) → ℝ)
          (gradEst : EuclideanSpace ℝ (Fin d) → Bool → EuclideanSpace ℝ (Fin d))
          (μZ : Measure Bool) [IsProbabilityMeasure μZ],
          Differentiable ℝ F →
          TauCeti.HasLipschitzGrad (Real.sqrt (c * ε)) F (gradient F) →
          IsLipschitzObjective G F →
          HasBoundedSuboptimality F 0 FStar →
          Measurable (Function.uncurry gradEst) →
          let μAll : Measure (alg.Seed × (Fin K → Bool)) :=
            alg.seedMeasure.prod (Measure.pi fun _ : Fin K ↦ μZ)
          let zExt : (Fin K → Bool) → ℕ → Bool :=
            fun z k ↦ if hk : k < K then z ⟨k, hk⟩ else false
          μAll {q | IsCStationary F c (2 * ε)
            (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K)} = 1 ∧
            ∫ q : alg.Seed × (Fin K → Bool),
              stationarityNorm F c
                (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K) ∂μAll < ε) ∧
      (∃ (F : EuclideanSpace ℝ (Fin 1) → ℝ)
          (gradEst : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1))
          (μZ : Measure Bool),
          Differentiable ℝ F ∧
          TauCeti.HasLipschitzGrad (Real.sqrt (c * ε)) F (gradient F) ∧
          IsLipschitzObjective G F ∧
          HasBoundedSuboptimality F 0 FStar ∧
          HasStochasticGradOracle F gradEst μZ G ∧
          (∀ x : EuclideanSpace ℝ (Fin 1),
            ∫ b : Bool, ‖gradEst x b‖ ^ 2 ∂μZ ≤ 2 * G ^ 2)) := by
  intro FStar c ε G
  have hc_pos : 0 < c := by dsimp only [c]; norm_num
  have hε_pos : 0 < ε := by dsimp only [ε]; norm_num
  have hG_cond : Real.sqrt FStar * (c * ε) ^ ((1 : ℝ) / 4) ≤ G := by
    dsimp only [FStar, c, ε, G]
    rw [Real.sqrt_one, one_mul, one_mul, show (100 : ℝ) = 10 ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast 10 2, ← Real.rpow_mul (by norm_num),
      show (2 : ℕ) * ((1 : ℝ) / 4) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hsqrt10_lt : G < ε := by
    dsimp only [G, ε]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by dsimp only [FStar]; norm_num, hc_pos, hε_pos, hG_cond, ?_, ?_⟩
  · intro d K alg F gradEst μZ hprobZ hF _ hG _ hgrad μAll zExt
    have : IsProbabilityMeasure alg.seedMeasure := alg.isProbSeed
    have : ∀ _ : Fin K, IsProbabilityMeasure μZ := fun _ ↦ hprobZ
    have : IsProbabilityMeasure μAll := inferInstance
    have hpt_le : ∀ x : EuclideanSpace ℝ (Fin d), stationarityNorm F c x ≤ G := fun x ↦
      (stationarityNorm_le_norm_gradient F hc_pos.le x).trans (hG.norm_gradient_le hF x)
    have hstat_all : ∀ x : EuclideanSpace ℝ (Fin d), IsCStationary F c (2 * ε) x := fun x ↦ by
      rw [isCStationary_def]
      exact ⟨hc_pos.le, by linarith [hpt_le x, hsqrt10_lt]⟩
    have hzExt_meas : Measurable zExt := Measurable.of_eval fun k ↦ by
      dsimp only [zExt]
      split_ifs with hk
      · exact measurable_pi_apply (⟨k, hk⟩ : Fin K)
      · exact measurable_const
    have hm_out : Measurable (fun q : alg.Seed × (Fin K → Bool) ↦
        Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K) :=
      (Optimization.measurable_algQueryZero alg hgrad K).comp
        (measurable_fst.prodMk (hzExt_meas.comp measurable_snd))
    have hint_stat : Integrable (fun q : alg.Seed × (Fin K → Bool) ↦
        stationarityNorm F c (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K)) μAll := by
      refine (integrable_const G).mono'
        ((measurable_stationarityNorm hF hG hc_pos.le).comp hm_out).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg (stationarityNorm_nonneg F hc_pos.le _)]
      exact hpt_le _
    refine ⟨?_, ?_⟩
    · rw [show {q : alg.Seed × (Fin K → Bool) |
          IsCStationary F c (2 * ε)
            (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K)} = Set.univ by
        ext _; exact iff_true_intro (hstat_all _), measure_univ]
    · calc ∫ q : alg.Seed × (Fin K → Bool),
            stationarityNorm F c
              (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K) ∂μAll
          ≤ ∫ _q : alg.Seed × (Fin K → Bool), G ∂μAll :=
            integral_mono hint_stat (integrable_const G) fun q ↦ hpt_le _
        _ = G := by simp [Measure.real]
        _ < ε := hsqrt10_lt
  · let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - Real.cos (x 0)
    let gradEst : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1) :=
      fun x _ ↦ gradient F x
    let μZ : Measure Bool := Measure.dirac false
    have hg : ∀ u : ℝ, HasDerivAt (fun r : ℝ ↦ 1 - Real.cos r) (Real.sin u) u := fun u ↦ by
      simpa using (Real.hasDerivAt_cos u).const_sub 1
    have hF_diff : Differentiable ℝ F := fun x ↦ (hasFDerivAt_coord_comp 0 hg x).differentiableAt
    have hgrad_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
        gradient F x = Real.sin (x 0) • EuclideanSpace.single 0 1 := fun x ↦
      gradient_coord_comp 0 hg x
    have hG_ge1 : (1 : ℝ) ≤ G := by
      dsimp only [G]
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hH : TauCeti.HasLipschitzGrad (Real.sqrt (c * ε)) F (gradient F) := by
      have hce : Real.sqrt (c * ε) = 10 := by
        dsimp only [c, ε]
        rw [one_mul, show (100 : ℝ) = 10 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hce]
      refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
      · rw [hgrad_eq x]
        exact hasFDerivAt_coord_comp 0 hg x
      · rw [hgrad_eq x, hgrad_eq y, ← sub_smul, norm_smul, norm_euclideanSpace_single_one, mul_one,
          Real.norm_eq_abs]
        have hsin_lip : |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0| := by
          simpa [Real.dist_eq, one_mul] using Real.lipschitzWith_sin.dist_le_mul (x 0) (y 0)
        have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
          calc |x 0 - y 0| = |(x - y) 0| := by rw [PiLp.sub_apply]
            _ = ‖(x - y) 0‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) (0 : Fin 1)
        exact (hsin_lip.trans hcoord).trans (by linarith [norm_nonneg (x - y)])
    have hF_lip : IsLipschitzObjective G F := by
      rw [isLipschitzObjective_iff_norm_gradient_le hF_diff]
      refine ⟨Real.sqrt_nonneg _, fun x ↦ ?_⟩
      rw [hgrad_eq x, norm_smul, norm_euclideanSpace_single_one, mul_one, Real.norm_eq_abs]
      exact (Real.abs_sin_le_one (x 0)).trans hG_ge1
    have hF_bdd : HasBoundedSuboptimality F 0 FStar := by
      rw [hasBoundedSuboptimality_def]
      intro x
      have h0 : F 0 = 0 := by simp [F]
      have hcos : Real.cos (x 0) ≤ 1 := Real.cos_le_one (x 0)
      dsimp only [F, FStar] at h0 ⊢
      linarith
    have horacle : HasStochasticGradOracle F gradEst μZ G := by
      rw [hasStochasticGradOracle_def]
      refine ⟨Real.sqrt_nonneg _, inferInstance, ?_, fun _ ↦ integrable_dirac (by simp),
        fun _ ↦ by simp [gradEst, μZ], fun _ ↦ integrable_dirac (by simp),
        fun _ ↦ by simp [gradEst, μZ, sq_nonneg]⟩
      exact (gradient_measurable_of_differentiable hF_diff).comp measurable_fst
    have h2nd : ∀ x : EuclideanSpace ℝ (Fin 1),
        ∫ b : Bool, ‖gradEst x b‖ ^ 2 ∂μZ ≤ 2 * G ^ 2 := fun x ↦
      (horacle.integral_norm_sq_le hF_diff hF_lip x).2.trans (by linarith [sq_nonneg G])
    exact ⟨F, gradEst, μZ, hF_diff, hH, hF_lip, hF_bdd, horacle, h2nd⟩

end LowerBoundLargeEps

end Papers.arxiv_2405_09742

end

end
