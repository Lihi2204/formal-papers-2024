module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haolin Zou, Arnab Auddy, Kamiar Rahnama Rad, Arian Maleki, "Theoretical Analysis of Leave-one-out
Cross Validation for Non-differentiable Penalties under High-dimensional Settings",
arXiv:2402.08543 (v1), https://arxiv.org/abs/2402.08543. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2402_08543.Defs
public import Papers.arxiv_2402_08543.ProbLemmas

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Moment Bounds for Loss Functions, Derivatives, and R-ERM Minimizers

This module formalizes Lemmas `lem:mean_dphi0` and `lem:assumption_a5` of Section 3.2 and
Appendix C of Zou, Auddy, Rahnama Rad, and Maleki (`arXiv:2402.08543v1`), together with the
measurability, independence, and product-integration helpers used in the `V₁`/`V₂` variance
analysis:

1. **Measurability and independence integral helpers**:
   `measurable_deriv_of_measurable_uncurry`, `indep_obs_subsetSigmaAlg`,
   `indep_test_subsetSigmaAlg`, `integrable_and_integral_comp_prod_le_of_indepFun`,
   `condExp_comp_ae_eq_integral_of_indep`.
2. **Polynomial-growth Gaussian moment bounds (`lem:mean_dphi0`)**:
   `phiMomentConst`, `phiMomentConst_def`, `phiMomentConst_pos`,
   `integrable_poly_pow_of_multivariateGaussian`, `sqrt_integral_pow_four_le_of_polyBound`,
   `sqrt_integral_sq_le_of_polyBound`, `sqrt_integral_phi_sq_le`, `sqrt_integral_deriv_phi_sq_le`,
   `sqrt_integral_deriv_phi_pow_four_le`, `exists_counterexample_mean_dphi0_missing_A5_params`.
3. **Estimator norm and loss-derivative moment bounds (`lem:assumption_a5`)**:
   `betaMomentConst`, `betaMomentConst_def`, `betaMomentConst_nonneg`, `ellDerivMomentConst`,
   `ellDerivMomentConst_def`, `ellDerivMomentConst_nonneg`,
   `integral_inv_p_norm_sq_rpow_le_subset`, `integral_inv_p_norm_sq_pow_le_subset`,
   `integral_inv_p_norm_sq_rpow_le`, `integral_inv_p_norm_sq_rpow_le_leaveOne`,
   `integral_inv_p_norm_sq_rpow_le_leaveTwo`, `integral_inv_p_norm_sq_pow_le`,
   `integral_inv_p_norm_sq_pow_le_leaveOne`, `integral_inv_p_norm_sq_pow_le_leaveTwo`,
   `integral_deriv_ell_pow_eight_le_subset`, `integral_deriv_ell_pow_eight_le_leaveOne`,
   `integral_deriv_ell_pow_eight_le_leaveTwo`,
   `exists_counterexample_assumption_a5_without_zero_mem`,
   `exists_counterexample_assumption_a5_without_r0_zero`.

## Main declarations

- `measurable_deriv_of_measurable_uncurry`
- `indep_obs_subsetSigmaAlg`
- `indep_test_subsetSigmaAlg`
- `integrable_and_integral_comp_prod_le_of_indepFun`
- `condExp_comp_ae_eq_integral_of_indep`
- `phiMomentConst`
- `integrable_poly_pow_of_multivariateGaussian`
- `sqrt_integral_pow_four_le_of_polyBound`
- `sqrt_integral_sq_le_of_polyBound`
- `sqrt_integral_phi_sq_le`
- `sqrt_integral_deriv_phi_sq_le`
- `sqrt_integral_deriv_phi_pow_four_le`
- `exists_counterexample_mean_dphi0_missing_A5_params`
- `betaMomentConst`
- `ellDerivMomentConst`
- `integral_inv_p_norm_sq_rpow_le_subset`
- `integral_inv_p_norm_sq_pow_le_subset`
- `integral_deriv_ell_pow_eight_le_subset`
- `integral_deriv_ell_pow_eight_le_leaveOne`
- `integral_deriv_ell_pow_eight_le_leaveTwo`
- `exists_counterexample_assumption_a5_without_zero_mem`
- `exists_counterexample_assumption_a5_without_r0_zero`

## Source correspondence

Corresponds to `Consistency_LO.tex` (`arXiv:2402.08543v1`):
- Section 3.2, `\label{lem:mean_dphi0}` (lines 699–725) and Appendix
  `\label{subsec:proof_mean_dphi0}` (lines 1575–1603).
- Section 3.2, `\label{lem:assumption_a5}` (lines 786–796) and Appendix `\label{subsec:assn_a5}`
  (lines 1604–1669).

## Formalization notes

1. In `\label{lem:mean_dphi0}` (line 700), `C_φ` is claimed to depend only on `{s, C_X}`,
   omitting dependence on the Assumption A5 constant `C` and the response moment bound `C_Y(4s)`
   used in the proof (lines 1576–1592); `exists_counterexample_mean_dphi0_missing_A5_params`
   exhibits a valid A1–A5 instance breaking any bound depending solely on `{s, C_X}`.
2. In `\label{lem:assumption_a5}` (lines 786–796 and 1618–1621), the proof relies on comparing
   the objective at the minimizer with its value at `0` (`h(β̂) ≤ h(0) = ∑ ℓ(y_j, 0)`), which
   implicitly requires both `0 ∈ Θ` and `r₀ 0 = 0`; neither condition is stated in A1 or A4.
   `exists_counterexample_assumption_a5_without_zero_mem` and
   `exists_counterexample_assumption_a5_without_r0_zero` show that both hypotheses are necessary.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace MatrixOrder Nat NNReal Topology

namespace Papers.arxiv_2402_08543

/-! ### 1. Measurability and Independence Integral Helpers -/

section Helpers

/-- If `f : ℝ → ℝ → ℝ` is jointly measurable and differentiable in its second variable for every
first argument, then `(y, z) ↦ deriv (f y) z` is jointly measurable. -/
theorem measurable_deriv_of_measurable_uncurry {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hf_diff : ∀ y : ℝ, Differentiable ℝ (f y)) :
    Measurable (Function.uncurry fun y z ↦ deriv (f y) z) := by
  let g : ℕ → ℝ × ℝ → ℝ := fun k p ↦
    ((k : ℝ) + 1) * (f p.1 (p.2 + ((k : ℝ) + 1)⁻¹) - f p.1 p.2)
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦ by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ f p.1 (p.2 + ((k : ℝ) + 1)⁻¹)) :=
      hf_meas.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))
    exact measurable_const.mul (h1.sub hf_meas)
  have hg_lim : Tendsto g atTop (𝓝 (Function.uncurry fun y z ↦ deriv (f y) z)) := by
    rw [tendsto_pi_nhds]
    rintro ⟨y, z⟩
    have hslope := (hf_diff y z).hasDerivAt.tendsto_slope_zero
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (tendsto_atTop_add_const_right atTop (1 : ℝ)
          tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      · exact Eventually.of_forall fun k ↦ inv_ne_zero (by positivity)
    refine (hslope.comp hinv).congr fun k ↦ ?_
    dsimp only [Function.comp_def, g, Function.uncurry_apply_pair, smul_eq_mul]
    rw [inv_inv]
  exact measurable_of_tendsto_metrizable hg_meas hg_lim

private lemma indep_elem_subsetSigmaAlg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hiid : iIndepFun (fun k : Option (Fin n) ↦
      Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) P)
    (hY₀ : Measurable Y₀) (hX₀ : Measurable X₀)
    (hY : ∀ j, Measurable (Y j)) (hX : ∀ j, Measurable (X j))
    (S : Finset (Fin n)) {k : Option (Fin n)} (hk : ∀ j ∈ S, some j ≠ k) :
    Indep (MeasurableSpace.comap (Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω))
      (fun j ω ↦ (Y j ω, X j ω))) inferInstance) (subsetSigmaAlg S Y X) P := by
  let obs : Option (Fin n) → Ω → ℝ × EuclideanSpace ℝ (Fin p) := fun m ↦
    Option.elim m (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))
  have hobs_meas : ∀ m, Measurable (obs m) := fun m ↦ by
    cases m with
    | none => exact hY₀.prodMk hX₀
    | some j => exact (hY j).prodMk (hX j)
  have hdisj : Disjoint ({k} : Set (Option (Fin n))) (some '' (S : Set (Fin n))) := by
    rw [Set.disjoint_singleton_left]
    rintro ⟨j, hj, hjk⟩
    exact hk j hj hjk
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hiid hobs_meas hdisj
  have hle1 : MeasurableSpace.comap (obs k) inferInstance ≤
      TauCeti.Probability.blockSigma obs {k} := by
    rw [← measurable_iff_comap_le]
    exact TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton k)
  have hle2 : subsetSigmaAlg S Y X ≤
      TauCeti.Probability.blockSigma obs (some '' (S : Set (Fin n))) := by
    have hmeas_S : Measurable[TauCeti.Probability.blockSigma obs (some '' (S : Set (Fin n)))]
        (fun ω (j : S) ↦ (Y j ω, X j ω)) := by
      let : MeasurableSpace Ω := TauCeti.Probability.blockSigma obs (some '' (S : Set (Fin n)))
      rw [measurable_pi_iff]
      intro j
      have hj : Measurable[TauCeti.Probability.blockSigma obs (some '' (S : Set (Fin n)))]
          (obs (some j.1)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_image_of_mem some j.2)
      exact hj
    rw [subsetSigmaAlg_def]
    exact hmeas_S.comap_le
  exact ProbabilityTheory.indep_of_indep_of_le hind hle1 hle2

/-- For an independent family `Option.elim · (Y₀, X₀) (fun j ↦ (Y j, X j))` and `i ∉ S`,
observation `(Y i, X i)` is independent of `subsetSigmaAlg S Y X`. -/
theorem indep_obs_subsetSigmaAlg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hiid : iIndepFun (fun k : Option (Fin n) ↦
      Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) P)
    (hY₀ : Measurable Y₀) (hX₀ : Measurable X₀)
    (hY : ∀ j, Measurable (Y j)) (hX : ∀ j, Measurable (X j))
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    Indep (MeasurableSpace.comap (fun ω ↦ (Y i ω, X i ω)) inferInstance)
      (subsetSigmaAlg S Y X) P :=
  indep_elem_subsetSigmaAlg hiid hY₀ hX₀ hY hX S (k := some i) fun j hj hji ↦ by
    rw [Option.some_injective _ hji] at hj
    exact hi hj

/-- For an independent family `Option.elim · (Y₀, X₀) (fun j ↦ (Y j, X j))`, the test
observation `(Y₀, X₀)` is independent of `subsetSigmaAlg S Y X` for any `S`. -/
theorem indep_test_subsetSigmaAlg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hiid : iIndepFun (fun k : Option (Fin n) ↦
      Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) P)
    (hY₀ : Measurable Y₀) (hX₀ : Measurable X₀)
    (hY : ∀ j, Measurable (Y j)) (hX : ∀ j, Measurable (X j))
    (S : Finset (Fin n)) :
    Indep (MeasurableSpace.comap (fun ω ↦ (Y₀ ω, X₀ ω)) inferInstance)
      (subsetSigmaAlg S Y X) P :=
  indep_elem_subsetSigmaAlg hiid hY₀ hX₀ hY hX S (k := none) fun _ _ h ↦ by cases h

/-- Product-disintegration integrability and integral upper bound for independent random
elements `W ⟂ᵢ[P] Z` and a nonnegative measurable function `g : α × γ → ℝ` whose conditional
expectation given `W = a` is bounded by `F a`. -/
theorem integrable_and_integral_comp_prod_le_of_indepFun
    {Ω α γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → α} {Z : Ω → γ}
    (hW : Measurable W) (hZ : Measurable Z) (hWZ : W ⟂ᵢ[P] Z)
    {g : α × γ → ℝ} {F : α → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hF_meas : Measurable F)
    (hg_bound : ∀ a, Integrable (fun c ↦ g (a, c)) (P.map Z) ∧
      ∫ c, g (a, c) ∂(P.map Z) ≤ F a)
    (hF_int : Integrable (fun ω ↦ F (W ω)) P) :
    Integrable (fun ω ↦ g (W ω, Z ω)) P ∧
      ∫ ω, g (W ω, Z ω) ∂P ≤ ∫ ω, F (W ω) ∂P := by
  have hprod_law : P.map (fun ω ↦ (W ω, Z ω)) = (P.map W).prod (P.map Z) :=
    hWZ.map_prod_eq_prod_map_map hW.aemeasurable hZ.aemeasurable
  have hF_map : Integrable F (P.map W) :=
    (integrable_map_measure hF_meas.aestronglyMeasurable hW.aemeasurable).mpr
      (by simpa [Function.comp_def] using hF_int)
  have hint_prod_right : Integrable (fun a ↦ ∫ c, ‖g (a, c)‖ ∂(P.map Z)) (P.map W) := by
    have heq : (fun a ↦ ∫ c, ‖g (a, c)‖ ∂(P.map Z)) = fun a ↦ ∫ c, g (a, c) ∂(P.map Z) := by
      ext a
      congr 1 with c
      exact Real.norm_of_nonneg (hg_nn (a, c))
    rw [heq]
    refine hF_map.mono' hg_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (Eventually.of_forall fun a ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun c ↦ hg_nn (a, c))]
    exact (hg_bound a).2
  have hg_prod : Integrable g ((P.map W).prod (P.map Z)) := by
    rw [MeasureTheory.integrable_prod_iff hg_meas.aestronglyMeasurable]
    exact ⟨Eventually.of_forall fun a ↦ (hg_bound a).1, hint_prod_right⟩
  have hg_int : Integrable (fun ω ↦ g (W ω, Z ω)) P := by
    change Integrable (g ∘ fun ω ↦ (W ω, Z ω)) P
    rw [← integrable_map_measure hg_meas.aestronglyMeasurable (hW.prodMk hZ).aemeasurable,
      hprod_law]
    exact hg_prod
  refine ⟨hg_int, ?_⟩
  have hcomp_eq : ∫ ω, g (W ω, Z ω) ∂P = ∫ x, g x ∂(P.map (fun ω ↦ (W ω, Z ω))) :=
    (integral_map (hW.prodMk hZ).aemeasurable hg_meas.aestronglyMeasurable).symm
  have hF_eq : ∫ ω, F (W ω) ∂P = ∫ a, F a ∂(P.map W) :=
    (integral_map hW.aemeasurable hF_meas.aestronglyMeasurable).symm
  rw [hcomp_eq, hprod_law, MeasureTheory.integral_prod g hg_prod, hF_eq]
  exact integral_mono hg_prod.integral_prod_left hF_map fun a ↦ (hg_bound a).2

/-- Freezing the `m`-measurable variable `W` in `P[fun ω ↦ g (W ω, Z ω) | m]` when `Z` is
independent of `m`. -/
theorem condExp_comp_ae_eq_integral_of_indep
    {Ω α γ : Type*} {m mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {W : Ω → α} {Z : Ω → γ}
    (hW : Measurable[m] W) (hZ : Measurable Z)
    (hindep : Indep (MeasurableSpace.comap Z inferInstance) m P) {g : α × γ → ℝ}
    (hg : Measurable g) (hint : Integrable (fun ω ↦ g (W ω, Z ω)) P) :
    P[fun ω ↦ g (W ω, Z ω) | m] =ᵐ[P] fun ω ↦ ∫ c, g (W ω, c) ∂(P.map Z) :=
  TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hm hW hZ hindep
    hg.stronglyMeasurable hint

end Helpers

/-! ### 2. Polynomial-Growth Gaussian Moment Bounds (`lem:mean_dphi0`) -/

section MeanDphi0

/-- Explicit constant `C_φ` for Lemma `lem:mean_dphi0` bounding the second and fourth moments of
functions satisfying a degree-`s` polynomial growth bound under Gaussian covariates. -/
def phiMomentConst (C : ℝ) (s : ℕ) (C_X C_Y4s : ℝ) : ℝ :=
  Real.sqrt (max (Real.sqrt (27 * C ^ 4 * (1 + max C_Y4s 0)))
    (Real.sqrt (27 * C ^ 4 * (((4 * s - 1 : ℕ)‼ : ℝ))) * (max C_X 0) ^ s) + 1)

/-- Definitional unfolding of `phiMomentConst`. -/
theorem phiMomentConst_def (C : ℝ) (s : ℕ) (C_X C_Y4s : ℝ) :
    phiMomentConst C s C_X C_Y4s =
      Real.sqrt (max (Real.sqrt (27 * C ^ 4 * (1 + max C_Y4s 0)))
        (Real.sqrt (27 * C ^ 4 * (((4 * s - 1 : ℕ)‼ : ℝ))) * (max C_X 0) ^ s) + 1) :=
  rfl

/-- Strict positivity of `phiMomentConst` for all arguments. -/
theorem phiMomentConst_pos (C : ℝ) (s : ℕ) (C_X C_Y4s : ℝ) :
    0 < phiMomentConst C s C_X C_Y4s := by
  rw [phiMomentConst_def]
  refine Real.sqrt_pos.mpr ?_
  have h1 : 0 ≤ Real.sqrt (27 * C ^ 4 * (1 + max C_Y4s 0)) := Real.sqrt_nonneg _
  linarith [le_max_left (Real.sqrt (27 * C ^ 4 * (1 + max C_Y4s 0)))
    (Real.sqrt (27 * C ^ 4 * (((4 * s - 1 : ℕ)‼ : ℝ))) * (max C_X 0) ^ s)]

private lemma add_three_pow_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (m : ℕ) :
    (a + b + c) ^ m ≤ 3 ^ m * (a ^ m + b ^ m + c ^ m) := by
  have hmax : a + b + c ≤ 3 * max a (max b c) := by
    linarith [le_max_left a (max b c),
      (le_max_left b c).trans (le_max_right a (max b c)),
      (le_max_right b c).trans (le_max_right a (max b c))]
  have hpow : (a + b + c) ^ m ≤ 3 ^ m * (max a (max b c)) ^ m := by
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hmax m
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total a (max b c) with hbc | hbc
  · rw [max_eq_right hbc]
    rcases le_total b c with hc' | hb'
    · rw [max_eq_right hc']; linarith [pow_nonneg ha m, pow_nonneg hb m]
    · rw [max_eq_left hb']; linarith [pow_nonneg ha m, pow_nonneg hc m]
  · rw [max_eq_left hbc]; linarith [pow_nonneg hb m, pow_nonneg hc m]

private lemma add_three_pow_four_le (a b c : ℝ) :
    (a + b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have hsq : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h4 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (c ^ 2 - a ^ 2)]
  calc (a + b + c) ^ 4
      = ((a + b + c) ^ 2) ^ 2 := by ring
    _ ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
    _ = 9 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by ring
    _ ≤ 9 * (3 * (a ^ 4 + b ^ 4 + c ^ 4)) := by gcongr
    _ = 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by ring

/-- Every natural power `|g Y₀ ⟪X₀, β⟫| ^ m` is integrable when `g` has polynomial growth of
degree `s`, `Y₀` has all finite moments, and `X₀` is multivariate Gaussian. -/
theorem integrable_poly_pow_of_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    {C : ℝ} {s : ℕ} {C_Y : ℕ → ℝ} {g : ℝ → ℝ → ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    (hg_bound : ∀ y z : ℝ, |g y z| ≤ C * (1 + |y| ^ s + |z| ^ s))
    (hY₀_meas : Measurable Y₀) (hY₀_mom : HasBoundedMoments P Y₀ C_Y)
    (hX₀ : HasLaw X₀ (multivariateGaussian μ S) P)
    (β : EuclideanSpace ℝ (Fin p)) (m : ℕ) :
    Integrable (fun ω ↦ |g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ| ^ m) P := by
  have : IsProbabilityMeasure P := hX₀.isProbabilityMeasure
  have hC : 0 ≤ C := by
    have := hg_bound 0 0; have : (0 : ℝ) < 1 + |(0 : ℝ)| ^ s + |(0 : ℝ)| ^ s := by positivity
    nlinarith [abs_nonneg (g 0 0)]
  have hdom : Integrable (fun ω ↦ (C * 3) ^ m *
      (1 + |Y₀ ω| ^ (s * m) + |⟪X₀ ω, β⟫_ℝ| ^ (s * m))) P :=
    (((integrable_const 1).add (hY₀_mom.integrable (s * m))).add
      (integrable_abs_inner_pow_of_hasLaw_multivariateGaussian hX₀ β (s * m))).const_mul _
  have hmeas_inner : AEMeasurable (fun ω ↦ ⟪X₀ ω, β⟫_ℝ) P :=
    (continuous_id.inner continuous_const).measurable.comp_aemeasurable hX₀.aemeasurable
  have hae : AEStronglyMeasurable (fun ω ↦ |g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ| ^ m) P :=
    ((continuous_abs.pow m).measurable.comp_aemeasurable
      (hg_meas.comp_aemeasurable (hY₀_meas.aemeasurable.prodMk hmeas_inner))).aestronglyMeasurable
  refine hdom.mono' hae (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)]
  have hpoly := pow_le_pow_left₀ (abs_nonneg _) (hg_bound (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) m
  have hsum := add_three_pow_le zero_le_one (pow_nonneg (abs_nonneg (Y₀ ω)) s)
    (pow_nonneg (abs_nonneg ⟪X₀ ω, β⟫_ℝ) s) m
  calc |g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ| ^ m
      ≤ C ^ m * (1 + |Y₀ ω| ^ s + |⟪X₀ ω, β⟫_ℝ| ^ s) ^ m := by simpa [mul_pow] using hpoly
    _ ≤ C ^ m * (3 ^ m * (1 ^ m + (|Y₀ ω| ^ s) ^ m + (|⟪X₀ ω, β⟫_ℝ| ^ s) ^ m)) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg hC m)
    _ = (C * 3) ^ m * (1 + |Y₀ ω| ^ (s * m) + |⟪X₀ ω, β⟫_ℝ| ^ (s * m)) := by
        simp only [one_pow, ← pow_mul, mul_pow]; ring

/-- Fourth-moment square-root bound for any jointly measurable function `g` satisfying a
polynomial growth bound of degree `s` under `Y₀` bounded moments and Gaussian `X₀`. -/
theorem sqrt_integral_pow_four_le_of_polyBound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} (hp : 1 ≤ p) {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {C_X C : ℝ} {s : ℕ} {C_Y : ℕ → ℝ}
    {g : ℝ → ℝ → ℝ} (hCX : 0 ≤ C_X)
    (hS_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, S.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hX₀ : HasLaw X₀ (multivariateGaussian 0 S) P) (hY₀_meas : Measurable Y₀)
    (hY₀_mom : HasBoundedMoments P Y₀ C_Y) (hg_meas : Measurable (Function.uncurry g))
    (hg_bound : ∀ y z : ℝ, |g y z| ≤ C * (1 + |y| ^ s + |z| ^ s))
    (β : EuclideanSpace ℝ (Fin p)) :
    Real.sqrt (∫ ω, (g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 4 ∂P) ≤
      (phiMomentConst C s C_X (C_Y (4 * s))) ^ 2 * (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s) := by
  have : IsProbabilityMeasure P := hX₀.isProbabilityMeasure
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hC : 0 ≤ C := by
    have := hg_bound 0 0; have : (0 : ℝ) < 1 + |(0 : ℝ)| ^ s + |(0 : ℝ)| ^ s := by positivity
    nlinarith [abs_nonneg (g 0 0)]
  have hint_g4 : Integrable (fun ω ↦ (g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 4) P :=
    (integrable_poly_pow_of_multivariateGaussian hg_meas hg_bound hY₀_meas hY₀_mom
      hX₀ β 4).congr (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs])
  have hint_1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := integrable_const 1
  have hint_Y : Integrable (fun ω ↦ |Y₀ ω| ^ (4 * s)) P := hY₀_mom.integrable (4 * s)
  have hint_X : Integrable (fun ω ↦ |⟪X₀ ω, β⟫_ℝ| ^ (4 * s)) P :=
    integrable_abs_inner_pow_of_hasLaw_multivariateGaussian hX₀ β (4 * s)
  have hint_rhs : Integrable (fun ω ↦
      27 * C ^ 4 * (1 + |Y₀ ω| ^ (4 * s) + |⟪X₀ ω, β⟫_ℝ| ^ (4 * s))) P :=
    ((hint_1.add hint_Y).add hint_X).const_mul (27 * C ^ 4)
  have hpt : ∀ ω, (g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 4 ≤
      27 * C ^ 4 * (1 + |Y₀ ω| ^ (4 * s) + |⟪X₀ ω, β⟫_ℝ| ^ (4 * s)) := fun ω ↦ by
    have h1 : (g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 4 = |g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ| ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hg_bound (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) 4
    have h3 := add_three_pow_four_le 1 (|Y₀ ω| ^ s) (|⟪X₀ ω, β⟫_ℝ| ^ s)
    calc (g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 4
        = |g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ| ^ 4 := h1
      _ ≤ C ^ 4 * (1 + |Y₀ ω| ^ s + |⟪X₀ ω, β⟫_ℝ| ^ s) ^ 4 := by simpa [mul_pow] using h2
      _ ≤ C ^ 4 * (27 * (1 ^ 4 + (|Y₀ ω| ^ s) ^ 4 + (|⟪X₀ ω, β⟫_ℝ| ^ s) ^ 4)) :=
          mul_le_mul_of_nonneg_left h3 (pow_nonneg hC 4)
      _ = 27 * C ^ 4 * (1 + |Y₀ ω| ^ (4 * s) + |⟪X₀ ω, β⟫_ℝ| ^ (4 * s)) := by
          simp only [one_pow, ← pow_mul, Nat.mul_comm s 4]; ring
  have hX_mom : ∫ ω, |⟪X₀ ω, β⟫_ℝ| ^ (4 * s) ∂P ≤
      ((4 * s - 1 : ℕ)‼ : ℝ) * C_X ^ (2 * s) * (((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s) ^ 2 := by
    have h := integral_inner_pow_two_mul_le_of_multivariateGaussian hp hS hCX hS_le hX₀ β (2 * s)
    rw [show 2 * (2 * s) = 4 * s by ring] at h
    refine h.trans_eq ?_
    rw [div_eq_mul_inv, mul_assoc C_X (p : ℝ)⁻¹ (‖β‖ ^ 2), mul_pow, pow_mul ((p : ℝ)⁻¹ * ‖β‖ ^ 2)]
    ring
  let A : ℝ := 27 * C ^ 4 * (1 + max (C_Y (4 * s)) 0)
  let B : ℝ := 27 * C ^ 4 * ((4 * s - 1 : ℕ)‼ : ℝ) * (max C_X 0) ^ (2 * s) *
    (((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s) ^ 2
  have hint_le : ∫ ω, (g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 4 ∂P ≤ A + B := by
    have hint_1Y : Integrable (fun ω ↦ 1 + |Y₀ ω| ^ (4 * s)) P := hint_1.add hint_Y
    have hY_mom : ∫ ω, |Y₀ ω| ^ (4 * s) ∂P ≤ max (C_Y (4 * s)) 0 :=
      (hY₀_mom.integral_le (4 * s)).trans (le_max_left _ _)
    calc ∫ ω, (g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 4 ∂P
        ≤ ∫ ω, 27 * C ^ 4 * (1 + |Y₀ ω| ^ (4 * s) + |⟪X₀ ω, β⟫_ℝ| ^ (4 * s)) ∂P :=
          integral_mono hint_g4 hint_rhs hpt
      _ = 27 * C ^ 4 * ((1 + ∫ ω, |Y₀ ω| ^ (4 * s) ∂P) + ∫ ω, |⟪X₀ ω, β⟫_ℝ| ^ (4 * s) ∂P) := by
          rw [integral_const_mul, integral_add hint_1Y hint_X,
            integral_add hint_1 hint_Y, integral_const, probReal_univ, smul_eq_mul, mul_one]
      _ ≤ 27 * C ^ 4 * ((1 + max (C_Y (4 * s)) 0) +
            ((4 * s - 1 : ℕ)‼ : ℝ) * C_X ^ (2 * s) * (((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s) ^ 2) := by
          gcongr
      _ = A + B := by dsimp only [A, B]; rw [max_eq_left hCX]; ring
  have hsqrt_add : Real.sqrt (A + B) ≤ Real.sqrt A + Real.sqrt B := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ A), Real.sq_sqrt (by positivity : 0 ≤ B),
      mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]
  have hsqrt_B : Real.sqrt B =
      Real.sqrt (27 * C ^ 4 * ((4 * s - 1 : ℕ)‼ : ℝ)) * (max C_X 0) ^ s *
        ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s := by
    have hBeq : B = (27 * C ^ 4 * ((4 * s - 1 : ℕ)‼ : ℝ)) *
        ((max C_X 0) ^ s * ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s) ^ 2 := by
      dsimp only [B]
      rw [mul_pow, show (2 * s : ℕ) = s * 2 from Nat.mul_comm 2 s, pow_mul]; ring
    rw [hBeq, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (mul_nonneg (pow_nonneg (le_max_right _ _) s)
        (pow_nonneg (mul_nonneg (inv_nonneg.mpr hp_pos.le) (sq_nonneg _)) s)), ← mul_assoc]
  let M : ℝ := max (Real.sqrt A)
    (Real.sqrt (27 * C ^ 4 * (((4 * s - 1 : ℕ)‼ : ℝ))) * (max C_X 0) ^ s)
  have hphi_sq : (phiMomentConst C s C_X (C_Y (4 * s))) ^ 2 = M + 1 := by
    rw [phiMomentConst_def]
    refine Real.sq_sqrt ?_
    linarith [Real.sqrt_nonneg A, le_max_left (Real.sqrt A)
      (Real.sqrt (27 * C ^ 4 * (((4 * s - 1 : ℕ)‼ : ℝ))) * (max C_X 0) ^ s)]
  have hu_nn : 0 ≤ ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s :=
    pow_nonneg (mul_nonneg (inv_nonneg.mpr hp_pos.le) (sq_nonneg _)) s
  calc Real.sqrt (∫ ω, (g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 4 ∂P)
      ≤ Real.sqrt (A + B) := Real.sqrt_le_sqrt hint_le
    _ ≤ Real.sqrt A + Real.sqrt B := hsqrt_add
    _ = Real.sqrt A + Real.sqrt (27 * C ^ 4 * ((4 * s - 1 : ℕ)‼ : ℝ)) * (max C_X 0) ^ s *
          ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s := by rw [hsqrt_B]
    _ ≤ M + M * ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s := by
        gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
    _ = M * (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s) := by ring
    _ ≤ (M + 1) * (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s) := by gcongr; linarith
    _ = (phiMomentConst C s C_X (C_Y (4 * s))) ^ 2 * (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s) := by
        rw [hphi_sq]

/-- Second-moment square-root bound for any jointly measurable function `g` satisfying a
polynomial growth bound of degree `s` under `Y₀` bounded moments and Gaussian `X₀`. -/
theorem sqrt_integral_sq_le_of_polyBound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} (hp : 1 ≤ p) {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {C_X C : ℝ} {s : ℕ} {C_Y : ℕ → ℝ}
    {g : ℝ → ℝ → ℝ} (hCX : 0 ≤ C_X)
    (hS_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, S.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hX₀ : HasLaw X₀ (multivariateGaussian 0 S) P) (hY₀_meas : Measurable Y₀)
    (hY₀_mom : HasBoundedMoments P Y₀ C_Y) (hg_meas : Measurable (Function.uncurry g))
    (hg_bound : ∀ y z : ℝ, |g y z| ≤ C * (1 + |y| ^ s + |z| ^ s))
    (β : EuclideanSpace ℝ (Fin p)) :
    Real.sqrt (∫ ω, (g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 2 ∂P) ≤
      phiMomentConst C s C_X (C_Y (4 * s)) *
        (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ ((s : ℝ) / 2)) := by
  have : IsProbabilityMeasure P := hX₀.isProbabilityMeasure
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hint_g2 : Integrable (fun ω ↦ (g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 2) P := by
    simpa only [sq_abs] using
      integrable_poly_pow_of_multivariateGaussian hg_meas hg_bound hY₀_meas hY₀_mom hX₀ β 2
  have hint_g4 : Integrable (fun ω ↦ ((g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 2) ^ 2) P :=
    (integrable_poly_pow_of_multivariateGaussian hg_meas hg_bound hY₀_meas hY₀_mom
      hX₀ β 4).congr (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs])
  have hjensen : (∫ ω, (g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 2 ∂P) ^ 2 ≤
      ∫ ω, (g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 4 ∂P := by
    have h := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
      (Eventually.of_forall fun ω ↦ sq_nonneg (g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ)) hint_g2 hint_g4
    simpa only [Function.comp_def, show ∀ ω, ((g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 2) ^ 2 =
      (g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 4 by intro ω; ring] using h
  have h4 := sqrt_integral_pow_four_le_of_polyBound hp hS hCX hS_le hX₀ hY₀_meas hY₀_mom
    hg_meas hg_bound β
  have hu_nn : 0 ≤ (p : ℝ)⁻¹ * ‖β‖ ^ 2 := mul_nonneg (inv_nonneg.mpr hp_pos.le) (sq_nonneg _)
  have hsqrt_1u : Real.sqrt (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s) ≤
      1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ ((s : ℝ) / 2) := by
    have hus_nn : 0 ≤ ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s := pow_nonneg hu_nn s
    have h1 : Real.sqrt (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s) ≤
        1 + Real.sqrt (((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hus_nn, Real.sqrt_nonneg (((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s)]
    have h2 : Real.sqrt (((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s) = ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ ((s : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu_nn]; congr 1; ring
    rwa [h2] at h1
  calc Real.sqrt (∫ ω, (g (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 2 ∂P)
      ≤ Real.sqrt ((phiMomentConst C s C_X (C_Y (4 * s))) ^ 2 *
          (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s)) :=
        Real.sqrt_le_sqrt ((Real.le_sqrt_of_sq_le hjensen).trans h4)
    _ = phiMomentConst C s C_X (C_Y (4 * s)) * Real.sqrt (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (phiMomentConst_pos _ _ _ _).le]
    _ ≤ phiMomentConst C s C_X (C_Y (4 * s)) * (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ ((s : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hsqrt_1u (phiMomentConst_pos _ _ _ _).le

/-- Lemma `lem:mean_dphi0` (part 1): second-moment bound for the evaluation loss `φ₀(β)`. -/
theorem sqrt_integral_phi_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} (hp : 1 ≤ p) {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {C_X C : ℝ} {s : ℕ} {C_Y : ℕ → ℝ}
    {phi : ℝ → ℝ → ℝ} (hCX : 0 ≤ C_X)
    (hS_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, S.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hX₀ : HasLaw X₀ (multivariateGaussian 0 S) P) (hY₀_meas : Measurable Y₀)
    (hY₀_mom : HasBoundedMoments P Y₀ C_Y) (hphi_meas : Measurable (Function.uncurry phi))
    (hphi_growth : IsPolyGrowthLoss C s phi) (β : EuclideanSpace ℝ (Fin p)) :
    Real.sqrt (∫ ω, (phi (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 2 ∂P) ≤
      phiMomentConst C s C_X (C_Y (4 * s)) *
        (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ ((s : ℝ) / 2)) :=
  sqrt_integral_sq_le_of_polyBound hp hS hCX hS_le hX₀ hY₀_meas hY₀_mom hphi_meas
    hphi_growth.abs_le β

/-- Lemma `lem:mean_dphi0` (part 2): second-moment bound for the derivative `∂_z φ₀(β)`. -/
theorem sqrt_integral_deriv_phi_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} (hp : 1 ≤ p) {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {C_X C : ℝ} {s : ℕ} {C_Y : ℕ → ℝ}
    {phi : ℝ → ℝ → ℝ} (hCX : 0 ≤ C_X)
    (hS_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, S.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hX₀ : HasLaw X₀ (multivariateGaussian 0 S) P) (hY₀_meas : Measurable Y₀)
    (hY₀_mom : HasBoundedMoments P Y₀ C_Y) (hphi_meas : Measurable (Function.uncurry phi))
    (hphi_growth : IsPolyGrowthLoss C s phi) (β : EuclideanSpace ℝ (Fin p)) :
    Real.sqrt (∫ ω, (deriv (phi (Y₀ ω)) ⟪X₀ ω, β⟫_ℝ) ^ 2 ∂P) ≤
      phiMomentConst C s C_X (C_Y (4 * s)) *
        (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ ((s : ℝ) / 2)) :=
  sqrt_integral_sq_le_of_polyBound hp hS hCX hS_le hX₀ hY₀_meas hY₀_mom
    (measurable_deriv_of_measurable_uncurry hphi_meas hphi_growth.differentiable)
    hphi_growth.abs_deriv_le β

/-- Lemma `lem:mean_dphi0` (part 3): fourth-moment bound for the derivative `∂_z φ₀(β)`. -/
theorem sqrt_integral_deriv_phi_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} (hp : 1 ≤ p) {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {C_X C : ℝ} {s : ℕ} {C_Y : ℕ → ℝ}
    {phi : ℝ → ℝ → ℝ} (hCX : 0 ≤ C_X)
    (hS_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, S.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hX₀ : HasLaw X₀ (multivariateGaussian 0 S) P) (hY₀_meas : Measurable Y₀)
    (hY₀_mom : HasBoundedMoments P Y₀ C_Y) (hphi_meas : Measurable (Function.uncurry phi))
    (hphi_growth : IsPolyGrowthLoss C s phi) (β : EuclideanSpace ℝ (Fin p)) :
    Real.sqrt (∫ ω, (deriv (phi (Y₀ ω)) ⟪X₀ ω, β⟫_ℝ) ^ 4 ∂P) ≤
      (phiMomentConst C s C_X (C_Y (4 * s))) ^ 2 * (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s) :=
  sqrt_integral_pow_four_le_of_polyBound hp hS hCX hS_le hX₀ hY₀_meas hY₀_mom
    (measurable_deriv_of_measurable_uncurry hphi_meas hphi_growth.differentiable)
    hphi_growth.abs_deriv_le β

private lemma hasDerivAt_sq_half (y z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (y - t) ^ 2 / 2) (z - y) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ y - t) (-1) z := (hasDerivAt_id z).const_sub y
  simpa using ((h1.pow 2).div_const 2).congr_deriv (by ring)

private lemma isPolyGrowthLoss_sq_half :
    IsPolyGrowthLoss 1 2 (fun y z : ℝ ↦ (y - z) ^ 2 / 2) := by
  refine ⟨zero_lt_one, fun y z ↦ by positivity, fun y ↦ ?_, fun y ↦ ?_, fun y z ↦ ?_⟩
  · have hdiff : Differentiable ℝ (fun z : ℝ ↦ (y - z) ^ 2 / 2) := by fun_prop
    refine Monotone.convexOn_univ_of_deriv hdiff fun z₁ z₂ hz ↦ ?_
    rw [(hasDerivAt_sq_half y z₁).deriv, (hasDerivAt_sq_half y z₂).deriv]
    linarith
  · have hdiff : Differentiable ℝ (fun z : ℝ ↦ (y - z) ^ 2 / 2) := by fun_prop
    have hd : deriv (fun t : ℝ ↦ (y - t) ^ 2 / 2) = fun z ↦ z - y :=
      funext fun z ↦ (hasDerivAt_sq_half y z).deriv
    exact ⟨hdiff, by rw [hd]; fun_prop⟩
  · have h1 : |(y - z) ^ 2 / 2| ≤ 1 * (1 + |y| ^ 2 + |z| ^ 2) := by
      rw [abs_of_nonneg (by positivity), one_mul]
      nlinarith [sq_nonneg (y + z), sq_abs y, sq_abs z]
    have h2 : |deriv (fun t : ℝ ↦ (y - t) ^ 2 / 2) z| ≤ 1 * (1 + |y| ^ 2 + |z| ^ 2) := by
      rw [(hasDerivAt_sq_half y z).deriv, one_mul]
      have habs : |z - y| ≤ |y| + |z| := by
        simpa [sub_eq_add_neg, add_comm] using abs_add_le z (-y)
      have hy : |y| ≤ (1 + |y| ^ 2) / 2 := by nlinarith [sq_nonneg (|y| - 1)]
      have hz : |z| ≤ (1 + |z| ^ 2) / 2 := by nlinarith [sq_nonneg (|z| - 1)]
      nlinarith [sq_nonneg |y|, sq_nonneg |z|]
    exact ⟨h1, h2⟩

/-- **Counterexample for `\label{lem:mean_dphi0}`**: `C_φ` cannot depend solely on
`{s, C_X}` independently of `C` and `C_Y` from Assumption A5. Taking `p = 1`, `S = 1`
(`c_X = C_X = 1`), `phi y z = (y - z)^2 / 2` (`C = 1`, `s = 2`), `Y₀ ≡ max |M| 0 + 2`,
and `β = 0` satisfies all standing assumptions while exceeding `M` and `M^2` in all three bounds. -/
theorem exists_counterexample_mean_dphi0_missing_A5_params :
    ∀ M : ℝ, ∃ (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (c_X C_X C : ℝ) (s : ℕ)
      (C_Y : ℕ → ℝ) (phi : ℝ → ℝ → ℝ)
      (Y₀ : EuclideanSpace ℝ (Fin p) → ℝ)
      (X₀ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (P : Measure (EuclideanSpace ℝ (Fin p)))
      (β : EuclideanSpace ℝ (Fin p)),
      IsProbabilityMeasure P ∧
      1 ≤ p ∧ 0 < c_X ∧ c_X ≤ C_X ∧ S.PosDef ∧
      (∀ v : EuclideanSpace ℝ (Fin p),
        (c_X / p) * ‖v‖ ^ 2 ≤ ⟪v, S.toEuclideanLin v⟫_ℝ ∧
        ⟪v, S.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2) ∧
      HasLaw X₀ (multivariateGaussian 0 S) P ∧
      Measurable Y₀ ∧ HasBoundedMoments P Y₀ C_Y ∧
      Measurable (Function.uncurry phi) ∧ IsPolyGrowthLoss C s phi ∧
      s = 2 ∧ C_X = 1 ∧
      M * (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ ((s : ℝ) / 2)) <
        Real.sqrt (∫ ω, (phi (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) ^ 2 ∂P) ∧
      M * (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ ((s : ℝ) / 2)) <
        Real.sqrt (∫ ω, (deriv (phi (Y₀ ω)) ⟪X₀ ω, β⟫_ℝ) ^ 2 ∂P) ∧
      M ^ 2 * (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s) <
        Real.sqrt (∫ ω, (deriv (phi (Y₀ ω)) ⟪X₀ ω, β⟫_ℝ) ^ 4 ∂P) := by
  intro M
  let y₀ : ℝ := max |M| 0 + 2
  have hy₀_pos : 0 < y₀ := by positivity
  have hy₀_ge2 : 2 ≤ y₀ := by dsimp only [y₀]; linarith [le_max_right |M| 0]
  have hy₀_gt_M : M < y₀ := by dsimp only [y₀]; linarith [le_abs_self M, le_max_left |M| 0]
  let S : Matrix (Fin 1) (Fin 1) ℝ := 1
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 S
  let phi : ℝ → ℝ → ℝ := fun y z ↦ (y - z) ^ 2 / 2
  let Y₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ y₀
  have hY₀_mom : HasBoundedMoments P Y₀ (fun m ↦ y₀ ^ m) := fun m ↦ by
    refine ⟨integrable_const (|y₀| ^ m), ?_⟩
    simp [Y₀, abs_of_pos hy₀_pos, probReal_univ]
  have hd0 : deriv (phi y₀) 0 = -y₀ := by
    simpa [phi] using (hasDerivAt_sq_half y₀ 0).deriv
  refine ⟨1, S, 1, 1, 1, 2, fun m ↦ y₀ ^ m, phi, Y₀, id, P, 0, inferInstance, le_rfl, zero_lt_one,
    le_rfl, Matrix.PosDef.one, fun v ↦ ?_, HasLaw.id, measurable_const, hY₀_mom, by fun_prop,
    isPolyGrowthLoss_sq_half, rfl, rfl, ?_, ?_, ?_⟩
  · rw [show ⟪v, S.toEuclideanLin v⟫_ℝ = ‖v‖ ^ 2 by simp [S]]; norm_num
  · have hint1 : Real.sqrt (∫ ω, (phi (Y₀ ω) ⟪id ω, (0 : EuclideanSpace ℝ (Fin 1))⟫_ℝ) ^ 2 ∂P) =
        y₀ ^ 2 / 2 := by
      simp only [inner_zero_right, phi, sub_zero, Y₀, integral_const, probReal_univ,
        smul_eq_mul, one_mul, Real.sqrt_sq (by positivity : 0 ≤ y₀ ^ 2 / 2)]
    rw [hint1]
    simp only [Nat.cast_one, inv_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, Nat.cast_ofNat, div_self, Real.zero_rpow one_ne_zero, add_zero, mul_one]
    nlinarith
  · have hint2 :
        Real.sqrt (∫ ω, (deriv (phi (Y₀ ω)) ⟪id ω, (0 : EuclideanSpace ℝ (Fin 1))⟫_ℝ) ^ 2 ∂P) =
          y₀ := by
      simp only [inner_zero_right, Y₀, hd0, neg_sq, integral_const, probReal_univ,
        smul_eq_mul, one_mul, Real.sqrt_sq hy₀_pos.le]
    rw [hint2]; simpa using hy₀_gt_M
  · have hint4 :
        Real.sqrt (∫ ω, (deriv (phi (Y₀ ω)) ⟪id ω, (0 : EuclideanSpace ℝ (Fin 1))⟫_ℝ) ^ 4 ∂P) =
          y₀ ^ 2 := by
      have hneg : (-y₀) ^ 4 = (y₀ ^ 2) ^ 2 := by ring
      simp only [inner_zero_right, Y₀, hd0, hneg, integral_const, probReal_univ,
        smul_eq_mul, one_mul, Real.sqrt_sq (sq_nonneg y₀)]
    rw [hint4]
    simp only [Nat.cast_one, inv_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, mul_one]
    have hM_lt_abs : |M| < y₀ := by dsimp only [y₀]; linarith [le_max_left |M| 0]
    nlinarith [sq_abs M, abs_nonneg M]

end MeanDphi0

/-! ### 3. Parameter-Norm and Loss-Derivative Moment Bounds (`lem:assumption_a5`) -/

section AssumptionA5

/-- Explicit moment bound constant `C_β(t)` for `𝔼[(p⁻¹ ‖β̂‖²) ^ t]` in Lemma
`lem:assumption_a5` part (a). -/
def betaMomentConst (γ₀ lam η C : ℝ) (s : ℕ) (C_Y : ℕ → ℝ) (t : ℝ) : ℝ :=
  rosenthalNonnegConst t * max γ₀ (γ₀ ^ t) * (lam * η)⁻¹ ^ t *
    max ((4 * C) ^ t * (1 + max (C_Y (s * Nat.ceil t)) 0))
        ((2 * C) ^ t * (1 + max (C_Y s) 0) ^ t)

/-- Definitional unfolding of `betaMomentConst`. -/
theorem betaMomentConst_def (γ₀ lam η C : ℝ) (s : ℕ) (C_Y : ℕ → ℝ) (t : ℝ) :
    betaMomentConst γ₀ lam η C s C_Y t =
      rosenthalNonnegConst t * max γ₀ (γ₀ ^ t) * (lam * η)⁻¹ ^ t *
        max ((4 * C) ^ t * (1 + max (C_Y (s * Nat.ceil t)) 0))
            ((2 * C) ^ t * (1 + max (C_Y s) 0) ^ t) :=
  rfl

/-- Nonnegativity of `betaMomentConst` under nonnegative parameters. -/
theorem betaMomentConst_nonneg {γ₀ lam η C : ℝ} {s : ℕ} (C_Y : ℕ → ℝ) (t : ℝ)
    (hγ₀ : 0 ≤ γ₀) (hlam : 0 ≤ lam) (hη : 0 ≤ η) (hC : 0 ≤ C) :
    0 ≤ betaMomentConst γ₀ lam η C s C_Y t := by
  rw [betaMomentConst_def]
  have h1 : 0 ≤ rosenthalNonnegConst t := (rosenthalNonnegConst_pos t).le
  have h2 : 0 ≤ max γ₀ (γ₀ ^ t) := le_trans hγ₀ (le_max_left _ _)
  have h3 : 0 ≤ (lam * η)⁻¹ ^ t := Real.rpow_nonneg (inv_nonneg.mpr (mul_nonneg hlam hη)) t
  have h4 : 0 ≤ max ((4 * C) ^ t * (1 + max (C_Y (s * Nat.ceil t)) 0))
      ((2 * C) ^ t * (1 + max (C_Y s) 0) ^ t) :=
    le_trans (mul_nonneg (Real.rpow_nonneg (by linarith) t)
      (by linarith [le_max_right (C_Y (s * Nat.ceil t)) 0])) (le_max_left _ _)
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4

/-- Explicit eighth-moment bound constant `C_ℓ` for `𝔼[(ℓ̇_i(β̂_S)) ^ 8]` in Lemma
`lem:assumption_a5` part (b). -/
def ellDerivMomentConst (γ₀ lam η C C_X : ℝ) (s : ℕ) (C_Y : ℕ → ℝ) : ℝ :=
  C ^ 8 * 3 ^ 7 *
    (1 + max (C_Y (8 * s)) 0 +
      (((8 * s - 1 : ℕ)‼ : ℝ)) * (max C_X 0) ^ (4 * s) *
        (if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y (4 * s)))

/-- Definitional unfolding of `ellDerivMomentConst`. -/
theorem ellDerivMomentConst_def (γ₀ lam η C C_X : ℝ) (s : ℕ) (C_Y : ℕ → ℝ) :
    ellDerivMomentConst γ₀ lam η C C_X s C_Y =
      C ^ 8 * 3 ^ 7 *
        (1 + max (C_Y (8 * s)) 0 +
          (((8 * s - 1 : ℕ)‼ : ℝ)) * (max C_X 0) ^ (4 * s) *
            (if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y (4 * s))) :=
  rfl

/-- Nonnegativity of `ellDerivMomentConst` under nonnegative parameters. -/
theorem ellDerivMomentConst_nonneg {γ₀ lam η C C_X : ℝ} {s : ℕ} (C_Y : ℕ → ℝ)
    (hγ₀ : 0 ≤ γ₀) (hlam : 0 ≤ lam) (hη : 0 ≤ η) (hC : 0 ≤ C) :
    0 ≤ ellDerivMomentConst γ₀ lam η C C_X s C_Y := by
  rw [ellDerivMomentConst_def]
  have hb : 0 ≤ if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y (4 * s) := by
    split_ifs
    · exact zero_le_one
    · exact betaMomentConst_nonneg C_Y _ hγ₀ hlam hη hC
  have hpos : 0 ≤ 1 + max (C_Y (8 * s)) 0 := by linarith [le_max_right (C_Y (8 * s)) 0]
  have hprod : 0 ≤ (((8 * s - 1 : ℕ)‼ : ℝ)) * (max C_X 0) ^ (4 * s) *
      (if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y (4 * s)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_max_right _ _) _)) hb
  exact mul_nonneg (by positivity) (add_nonneg hpos hprod)

private lemma rpow_le_one_add_rpow_of_le {a α β : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α) (hαβ : α ≤ β) :
    a ^ α ≤ 1 + a ^ β := by
  rcases le_or_gt a 1 with ha1 | ha1
  · linarith [Real.rpow_le_one ha ha1 hα, Real.rpow_nonneg ha β]
  · linarith [Real.rpow_le_rpow_of_exponent_le ha1.le hαβ]

private lemma two_add_rpow_le_four_rpow {u t : ℝ} (hu : 0 ≤ u) (ht : 1 ≤ t) :
    (2 + u) ^ t ≤ 2 ^ (t - 1) * (2 ^ t + u ^ t) := by
  lift u to ℝ≥0 using hu
  have h1 : ((2 + (u : ℝ)) ^ t) = (((2 : ℝ≥0) + u) ^ t : ℝ≥0) := by norm_cast
  have h2 := NNReal.rpow_add_le_mul_rpow_add_rpow (2 : ℝ≥0) u ht
  have h3 : (2 ^ (t - 1) * (2 ^ t + (u : ℝ) ^ t)) =
      ((2 : ℝ≥0) ^ (t - 1) * ((2 : ℝ≥0) ^ t + u ^ t) : ℝ≥0) := by norm_cast
  rw [h1, h3]; exact_mod_cast h2

private lemma two_pow_sub_one_mul_bound {t v : ℝ} (ht : 1 ≤ t) (hv : 0 ≤ v) :
    (2 : ℝ) ^ (t - 1) * ((2 : ℝ) ^ t + 1 + v) ≤ 4 ^ t * (1 + v) := by
  have h2t : (2 : ℝ) ≤ (2 : ℝ) ^ t := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ht
  have h1 : (2 : ℝ) ^ t + 1 + v ≤ (2 : ℝ) ^ t * (2 * (1 + v)) := by nlinarith
  have hexp : (2 : ℝ) ^ (t - 1) * ((2 : ℝ) ^ t * 2) = 4 ^ t := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    calc (2 : ℝ) ^ (t - 1) * ((2 : ℝ) ^ t * 2)
        = (2 : ℝ) ^ (t - 1) * (2 : ℝ) ^ (t + 1) := by rw [Real.rpow_add zero_lt_two, Real.rpow_one]
      _ = (2 : ℝ) ^ ((t - 1) + (t + 1)) := (Real.rpow_add zero_lt_two _ _).symm
      _ = (2 : ℝ) ^ (2 * t) := by ring_nf
  calc (2 : ℝ) ^ (t - 1) * ((2 : ℝ) ^ t + 1 + v)
      ≤ (2 : ℝ) ^ (t - 1) * ((2 : ℝ) ^ t * (2 * (1 + v))) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg zero_le_two _)
    _ = ((2 : ℝ) ^ (t - 1) * ((2 : ℝ) ^ t * 2)) * (1 + v) := by ring
    _ = 4 ^ t * (1 + v) := by rw [hexp]

private lemma rermMinimizerSubset_norm_sq_le {n p : ℕ} (S : Finset (Fin n))
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η C : ℝ} {s : ℕ}
    (y : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ₀ : 0 ∈ Θ)
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hr₀_zero : r₀ 0 = 0)
    (hℓ_cont : ∀ a, Continuous (ℓ a)) (hℓ_growth : IsPolyGrowthLoss C s ℓ) :
    ‖rermMinimizerSubset S Θ ℓ r₀ lam η y x‖ ^ 2 ≤
      (lam * η)⁻¹ * ∑ j : Fin n, C * (2 + |y j| ^ s) := by
  let βhat := rermMinimizerSubset S Θ ℓ r₀ lam η y x
  have hmin := rermMinimizerSubset_isMinOn S y x hΘ_closed hΘ_conv ⟨0, hΘ₀⟩
    hℓ_growth.convexOn hℓ_growth.nonneg hℓ_cont hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt hΘ₀
  have hlow : lam * η * ‖βhat‖ ^ 2 ≤ rermObjectiveSubset S ℓ r₀ lam η y x βhat := by
    rw [rermObjectiveSubset_def]
    have hs1 : 0 ≤ ∑ j ∈ S, ℓ (y j) ⟪x j, βhat⟫_ℝ :=
      Finset.sum_nonneg fun j _ ↦ hℓ_growth.nonneg _ _
    have hs2 : 0 ≤ lam * ((1 - η) * r₀ βhat) :=
      mul_nonneg hlam.le (mul_nonneg (sub_nonneg.mpr hη_lt.le) (hr₀_nn _))
    linarith
  have hobj0 : rermObjectiveSubset S ℓ r₀ lam η y x 0 = ∑ j ∈ S, ℓ (y j) 0 := by
    rw [rermObjectiveSubset_def]; simp [hr₀_zero]
  have hsum_le : ∑ j ∈ S, ℓ (y j) 0 ≤ ∑ j : Fin n, C * (2 + |y j| ^ s) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ ↦
      hℓ_growth.nonneg _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hgr := hℓ_growth.abs_le (y j) 0
    rw [abs_of_nonneg (hℓ_growth.nonneg _ _)] at hgr
    have h0s : |(0 : ℝ)| ^ s ≤ 1 := by rw [abs_zero]; cases s <;> simp
    nlinarith [hℓ_growth.pos]
  have hlamη : 0 < lam * η := mul_pos hlam hη_pos
  have hcomb := hlow.trans (hmin.trans (hobj0.le.trans hsum_le))
  calc ‖βhat‖ ^ 2
      = (lam * η)⁻¹ * (lam * η * ‖βhat‖ ^ 2) := by field_simp [hlamη.ne']
    _ ≤ (lam * η)⁻¹ * ∑ j : Fin n, C * (2 + |y j| ^ s) :=
        mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hlamη.le)

private lemma poly_two_add_rpow_pt_le {C y t : ℝ} {s : ℕ} (hC : 0 ≤ C) (ht : 1 ≤ t) :
    (C * (2 + |y| ^ s)) ^ t ≤
      C ^ t * 2 ^ (t - 1) * (2 ^ t + 1 + |y| ^ (s * Nat.ceil t)) := by
  have h2u : (2 + |y| ^ s) ^ t ≤ 2 ^ (t - 1) * (2 ^ t + (|y| ^ s) ^ t) :=
    two_add_rpow_le_four_rpow (pow_nonneg (abs_nonneg _) s) ht
  have hyt : (|y| ^ s) ^ t ≤ 1 + |y| ^ (s * Nat.ceil t) := by
    have h1 : (|y| ^ s) ^ t = |y| ^ ((s : ℝ) * t) := by
      rw [← Real.rpow_natCast (|y|) s, ← Real.rpow_mul (abs_nonneg _)]
    have h2 : |y| ^ (s * Nat.ceil t) = |y| ^ ((s : ℝ) * ((Nat.ceil t : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (|y|) (s * Nat.ceil t), Nat.cast_mul]
    rw [h1, h2]
    exact rpow_le_one_add_rpow_of_le (abs_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.le_ceil t) (Nat.cast_nonneg s))
  calc (C * (2 + |y| ^ s)) ^ t
      = C ^ t * (2 + |y| ^ s) ^ t := Real.mul_rpow hC (by positivity)
    _ ≤ C ^ t * (2 ^ (t - 1) * (2 ^ t + (|y| ^ s) ^ t)) :=
        mul_le_mul_of_nonneg_left h2u (Real.rpow_nonneg hC t)
    _ ≤ C ^ t * 2 ^ (t - 1) * (2 ^ t + 1 + |y| ^ (s * Nat.ceil t)) := by
        have hadd : 2 ^ t + (|y| ^ s) ^ t ≤ 2 ^ t + 1 + |y| ^ (s * Nat.ceil t) := by linarith
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hadd (Real.rpow_nonneg zero_le_two _))
          (Real.rpow_nonneg hC t)

/-- Lemma `lem:assumption_a5` part (a) for any subset `S : Finset (Fin n)` and real exponent
`t ≥ 1`: integrability and moment bound for `(p⁻¹ ‖β̂_S‖²) ^ t`. -/
theorem integral_inv_p_norm_sq_rpow_le_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} (hp : 1 ≤ p) (S : Finset (Fin n))
    {γ₀ lam η C : ℝ} {s : ℕ} {C_Y : ℕ → ℝ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {ℓ : ℝ → ℝ → ℝ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ₀ : 0 < γ₀) (hnp : (n : ℝ) / p ≤ γ₀) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ₀ : (0 : EuclideanSpace ℝ (Fin p)) ∈ Θ)
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hr₀_zero : r₀ 0 = 0)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) (hℓ_growth : IsPolyGrowthLoss C s ℓ)
    (hY_indep : iIndepFun Y P) (hY_meas : ∀ j, Measurable (Y j))
    (hX_meas : ∀ j, Measurable (X j)) (hY_mom : ∀ j, HasBoundedMoments P (Y j) C_Y)
    {t : ℝ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ ((p : ℝ)⁻¹ *
      ‖rermMinimizerSubset S Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)‖ ^ 2) ^ t) P ∧
    ∫ ω, ((p : ℝ)⁻¹ *
      ‖rermMinimizerSubset S Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)‖ ^ 2) ^ t ∂P ≤
        betaMomentConst γ₀ lam η C s C_Y t := by
  have : IsProbabilityMeasure P := hY_indep.isProbabilityMeasure
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp_ge1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have hC : 0 < C := hℓ_growth.pos
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hℓ_cont_y : ∀ a, Continuous (ℓ a) := fun a ↦ (hℓ_growth.differentiable a).continuous
  let βhat : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦
    rermMinimizerSubset S Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)
  have hβ_meas : Measurable βhat :=
    (measurable_rermMinimizerSubset_subsetSigmaAlg S Y X hΘ_closed hΘ_conv ⟨0, hΘ₀⟩
      hℓ_growth.convexOn hℓ_growth.nonneg hℓ_meas hℓ_cont_y hr₀_conv hr₀_nn hr₀_cont
      hlam hη_pos hη_lt).mono (subsetSigmaAlg_le S (fun j _ ↦ hY_meas j)
        (fun j _ ↦ hX_meas j)) le_rfl
  let Z : Fin n → Ω → ℝ := fun j ω ↦ C * (2 + |Y j ω| ^ s)
  have hZ_nn : ∀ j ω, 0 ≤ Z j ω := fun j ω ↦ by dsimp only [Z]; positivity
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ by have hy := hY_meas j; fun_prop
  have hZ_indep : iIndepFun Z P :=
    hY_indep.comp (fun _ y ↦ C * (2 + |y| ^ s)) fun _ ↦ by fun_prop
  have hdet_le : ∀ ω, ‖βhat ω‖ ^ 2 ≤ (lam * η)⁻¹ * ∑ j : Fin n, Z j ω := fun ω ↦
    rermMinimizerSubset_norm_sq_le S (fun j ↦ Y j ω) (fun j ↦ X j ω) hlam hη_pos hη_lt
      hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_cont_y hℓ_growth
  let k : ℕ := Nat.ceil t
  have h4C : C ^ t * 4 ^ t = (4 * C) ^ t := by
    rw [← Real.mul_rpow hC.le (by norm_num : (0 : ℝ) ≤ 4), mul_comm C 4]
  have hZ_int_t : ∀ j, Integrable (fun ω ↦ (Z j ω) ^ t) P := fun j ↦ by
    refine (((integrable_const 1).add ((hY_mom j).integrable (s * k))).const_mul
      ((4 * C) ^ t)).mono' ((hZ_meas j).pow_const t).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hZ_nn j ω) t)]
    have hcomb := two_pow_sub_one_mul_bound ht (pow_nonneg (abs_nonneg (Y j ω)) (s * k))
    calc (Z j ω) ^ t
        ≤ C ^ t * (2 ^ (t - 1) * (2 ^ t + 1 + |Y j ω| ^ (s * k))) := by
          simpa [mul_assoc] using poly_two_add_rpow_pt_le (y := Y j ω) (s := s) hC.le ht
      _ ≤ C ^ t * (4 ^ t * (1 + |Y j ω| ^ (s * k))) :=
          mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg hC.le t)
      _ = (4 * C) ^ t * (1 + |Y j ω| ^ (s * k)) := by rw [← mul_assoc, h4C]
  have hS_int : Integrable (fun ω ↦ (∑ j : Fin n, Z j ω) ^ t) P :=
    integrable_sum_rpow_of_nonneg ht hZ_nn hZ_meas hZ_int_t
  have hLHS_int : Integrable (fun ω ↦ ((p : ℝ)⁻¹ * ‖βhat ω‖ ^ 2) ^ t) P := by
    refine (hS_int.const_mul (((p : ℝ)⁻¹ * (lam * η)⁻¹) ^ t)).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hnn1 : 0 ≤ (p : ℝ)⁻¹ * ‖βhat ω‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn1 t), ← Real.mul_rpow (by positivity)
      (Finset.sum_nonneg fun j _ ↦ hZ_nn j ω), mul_assoc]
    exact Real.rpow_le_rpow hnn1 (mul_le_mul_of_nonneg_left (hdet_le ω) (inv_nonneg.mpr hp_pos.le))
      ht_pos.le
  refine ⟨hLHS_int, ?_⟩
  have hros := integral_sum_rpow_le_rosenthal ht hZ_indep hZ_nn hZ_meas hZ_int_t
  have hZ_int_1 : ∀ j, Integrable (Z j) P := fun j ↦
    ((integrable_const 2).add ((hY_mom j).integrable s)).const_mul C
  have hZ_first : ∀ j, ∫ ω, Z j ω ∂P ≤ 2 * C * (1 + max (C_Y s) 0) := fun j ↦ by
    have hpt : ∀ ω, Z j ω ≤ 2 * C * (1 + |Y j ω| ^ s) := fun ω ↦ by
      dsimp only [Z]; nlinarith [pow_nonneg (abs_nonneg (Y j ω)) s]
    have hint_rhs : Integrable (fun ω ↦ 2 * C * (1 + |Y j ω| ^ s)) P :=
      ((integrable_const 1).add ((hY_mom j).integrable s)).const_mul (2 * C)
    calc ∫ ω, Z j ω ∂P
        ≤ ∫ ω, 2 * C * (1 + |Y j ω| ^ s) ∂P := integral_mono (hZ_int_1 j) hint_rhs hpt
      _ = 2 * C * (1 + ∫ ω, |Y j ω| ^ s ∂P) := by
          rw [integral_const_mul, integral_add (integrable_const 1) ((hY_mom j).integrable s),
            integral_const, probReal_univ, smul_eq_mul, mul_one]
      _ ≤ 2 * C * (1 + max (C_Y s) 0) := by
          gcongr; exact ((hY_mom j).integral_le s).trans (le_max_left _ _)
  have hZ_t_bound : ∀ j, ∫ ω, (Z j ω) ^ t ∂P ≤
      (4 * C) ^ t * (1 + max (C_Y (s * k)) 0) := fun j ↦ by
    have hint_rhs : Integrable (fun ω ↦
        C ^ t * 2 ^ (t - 1) * (2 ^ t + 1 + |Y j ω| ^ (s * k))) P :=
      ((integrable_const _).add ((hY_mom j).integrable (s * k))).const_mul _
    calc ∫ ω, (Z j ω) ^ t ∂P
        ≤ ∫ ω, C ^ t * 2 ^ (t - 1) * (2 ^ t + 1 + |Y j ω| ^ (s * k)) ∂P :=
          integral_mono (hZ_int_t j) hint_rhs fun ω ↦
            poly_two_add_rpow_pt_le (y := Y j ω) (s := s) hC.le ht
      _ = C ^ t * (2 ^ (t - 1) * (2 ^ t + 1 + ∫ ω, |Y j ω| ^ (s * k) ∂P)) := by
          rw [integral_const_mul, integral_add (integrable_const _) ((hY_mom j).integrable (s * k)),
            integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
      _ ≤ C ^ t * (2 ^ (t - 1) * (2 ^ t + 1 + max (C_Y (s * k)) 0)) := by
          gcongr; exact ((hY_mom j).integral_le (s * k)).trans (le_max_left _ _)
      _ ≤ C ^ t * (4 ^ t * (1 + max (C_Y (s * k)) 0)) :=
          mul_le_mul_of_nonneg_left (two_pow_sub_one_mul_bound ht (le_max_right _ _))
            (Real.rpow_nonneg hC.le t)
      _ = (4 * C) ^ t * (1 + max (C_Y (s * k)) 0) := by rw [← mul_assoc, h4C]
  have hLHS_le_prod : ∫ ω, ((p : ℝ)⁻¹ * ‖βhat ω‖ ^ 2) ^ t ∂P ≤
      (p : ℝ)⁻¹ ^ t * (lam * η)⁻¹ ^ t * ∫ ω, (∑ j : Fin n, Z j ω) ^ t ∂P := by
    have hpt : ∀ ω, ((p : ℝ)⁻¹ * ‖βhat ω‖ ^ 2) ^ t ≤
        ((p : ℝ)⁻¹ ^ t * (lam * η)⁻¹ ^ t) * (∑ j : Fin n, Z j ω) ^ t := fun ω ↦ by
      have hsum_nn : 0 ≤ ∑ j : Fin n, Z j ω := Finset.sum_nonneg fun j _ ↦ hZ_nn j ω
      have hpt0 : (p : ℝ)⁻¹ * ‖βhat ω‖ ^ 2 ≤ ((p : ℝ)⁻¹ * (lam * η)⁻¹) * ∑ j : Fin n, Z j ω := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hdet_le ω) (inv_nonneg.mpr hp_pos.le)
      calc ((p : ℝ)⁻¹ * ‖βhat ω‖ ^ 2) ^ t
          ≤ (((p : ℝ)⁻¹ * (lam * η)⁻¹) * ∑ j : Fin n, Z j ω) ^ t :=
            Real.rpow_le_rpow (by positivity) hpt0 ht_pos.le
        _ = ((p : ℝ)⁻¹ ^ t * (lam * η)⁻¹ ^ t) * (∑ j : Fin n, Z j ω) ^ t := by
            rw [Real.mul_rpow (by positivity) hsum_nn,
              Real.mul_rpow (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr (mul_pos hlam hη_pos).le)]
    exact (integral_mono hLHS_int (hS_int.const_mul _) hpt).trans_eq (integral_const_mul _ _)
  have hsum_t_bound : (p : ℝ)⁻¹ ^ t * ∑ j : Fin n, ∫ ω, (Z j ω) ^ t ∂P ≤
      max γ₀ (γ₀ ^ t) * ((4 * C) ^ t * (1 + max (C_Y (s * k)) 0)) := by
    have hsum1 : ∑ j : Fin n, ∫ ω, (Z j ω) ^ t ∂P ≤
        (n : ℝ) * ((4 * C) ^ t * (1 + max (C_Y (s * k)) 0)) :=
      (Finset.sum_le_sum fun j _ ↦ hZ_t_bound j).trans_eq (by simp)
    have hinv_le : (p : ℝ)⁻¹ ^ t ≤ (p : ℝ)⁻¹ := by
      rw [Real.inv_rpow hp_pos.le]
      exact inv_anti₀ hp_pos (by simpa using Real.rpow_le_rpow_of_exponent_le hp_ge1 ht)
    have hn_inv : (p : ℝ)⁻¹ ^ t * (n : ℝ) ≤ max γ₀ (γ₀ ^ t) :=
      ((mul_le_mul_of_nonneg_right hinv_le (Nat.cast_nonneg n)).trans_eq
        (by rw [div_eq_mul_inv, mul_comm])).trans (hnp.trans (le_max_left _ _))
    have h4C_nn : 0 ≤ (4 * C) ^ t * (1 + max (C_Y (s * k)) 0) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) t) (by linarith [le_max_right (C_Y (s * k)) 0])
    calc (p : ℝ)⁻¹ ^ t * ∑ j : Fin n, ∫ ω, (Z j ω) ^ t ∂P
        ≤ ((p : ℝ)⁻¹ ^ t * (n : ℝ)) * ((4 * C) ^ t * (1 + max (C_Y (s * k)) 0)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hsum1 (Real.rpow_nonneg (inv_nonneg.mpr hp_pos.le) t)
      _ ≤ max γ₀ (γ₀ ^ t) * ((4 * C) ^ t * (1 + max (C_Y (s * k)) 0)) :=
          mul_le_mul_of_nonneg_right hn_inv h4C_nn
  have hsum_1_bound : (p : ℝ)⁻¹ ^ t * (∑ j : Fin n, ∫ ω, Z j ω ∂P) ^ t ≤
      max γ₀ (γ₀ ^ t) * ((2 * C) ^ t * (1 + max (C_Y s) 0) ^ t) := by
    have hsum1 : ∑ j : Fin n, ∫ ω, Z j ω ∂P ≤ (n : ℝ) * (2 * C * (1 + max (C_Y s) 0)) :=
      (Finset.sum_le_sum fun j _ ↦ hZ_first j).trans_eq (by simp)
    have hsum_nn : 0 ≤ ∑ j : Fin n, ∫ ω, Z j ω ∂P :=
      Finset.sum_nonneg fun j _ ↦ integral_nonneg (hZ_nn j)
    have h2C_nn : 0 ≤ 2 * C * (1 + max (C_Y s) 0) :=
      mul_nonneg (by linarith) (by linarith [le_max_right (C_Y s) 0])
    calc (p : ℝ)⁻¹ ^ t * (∑ j : Fin n, ∫ ω, Z j ω ∂P) ^ t
        = ((p : ℝ)⁻¹ * ∑ j : Fin n, ∫ ω, Z j ω ∂P) ^ t := by
          rw [Real.mul_rpow (inv_nonneg.mpr hp_pos.le) hsum_nn]
      _ ≤ ((n : ℝ) / p * (2 * C * (1 + max (C_Y s) 0))) ^ t := by
          refine Real.rpow_le_rpow (by positivity) ?_ ht_pos.le
          calc (p : ℝ)⁻¹ * ∑ j : Fin n, ∫ ω, Z j ω ∂P
              ≤ (p : ℝ)⁻¹ * ((n : ℝ) * (2 * C * (1 + max (C_Y s) 0))) := by gcongr
            _ = (n : ℝ) / p * (2 * C * (1 + max (C_Y s) 0)) := by rw [div_eq_mul_inv]; ring
      _ = ((n : ℝ) / p) ^ t * ((2 * C) ^ t * (1 + max (C_Y s) 0) ^ t) := by
          rw [Real.mul_rpow (div_nonneg (Nat.cast_nonneg n) hp_pos.le) h2C_nn,
            Real.mul_rpow (by linarith) (by linarith [le_max_right (C_Y s) 0])]
      _ ≤ max γ₀ (γ₀ ^ t) * ((2 * C) ^ t * (1 + max (C_Y s) 0) ^ t) := by
          gcongr; exact (Real.rpow_le_rpow (by positivity) hnp ht_pos.le).trans (le_max_right _ _)
  have hmax_combined : (p : ℝ)⁻¹ ^ t *
      max (∑ j : Fin n, ∫ ω, (Z j ω) ^ t ∂P) ((∑ j : Fin n, ∫ ω, Z j ω ∂P) ^ t) ≤
      max γ₀ (γ₀ ^ t) *
        max ((4 * C) ^ t * (1 + max (C_Y (s * k)) 0))
            ((2 * C) ^ t * (1 + max (C_Y s) 0) ^ t) := by
    rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg (inv_nonneg.mpr hp_pos.le) t),
      mul_max_of_nonneg _ _ (le_trans hγ₀.le (le_max_left _ _))]
    exact max_le (hsum_t_bound.trans (le_max_left _ _)) (hsum_1_bound.trans (le_max_right _ _))
  calc ∫ ω, ((p : ℝ)⁻¹ * ‖βhat ω‖ ^ 2) ^ t ∂P
      ≤ (p : ℝ)⁻¹ ^ t * (lam * η)⁻¹ ^ t * ∫ ω, (∑ j : Fin n, Z j ω) ^ t ∂P := hLHS_le_prod
    _ ≤ rosenthalNonnegConst t * ((p : ℝ)⁻¹ ^ t *
          max (∑ j : Fin n, ∫ ω, (Z j ω) ^ t ∂P) ((∑ j : Fin n, ∫ ω, Z j ω ∂P) ^ t)) *
          (lam * η)⁻¹ ^ t := by
        calc (p : ℝ)⁻¹ ^ t * (lam * η)⁻¹ ^ t * ∫ ω, (∑ j : Fin n, Z j ω) ^ t ∂P
            ≤ (p : ℝ)⁻¹ ^ t * (lam * η)⁻¹ ^ t * (rosenthalNonnegConst t *
                max (∑ j : Fin n, ∫ ω, (Z j ω) ^ t ∂P) ((∑ j : Fin n, ∫ ω, Z j ω ∂P) ^ t)) := by
              gcongr
          _ = _ := by ring
    _ ≤ rosenthalNonnegConst t * (max γ₀ (γ₀ ^ t) *
          max ((4 * C) ^ t * (1 + max (C_Y (s * k)) 0))
              ((2 * C) ^ t * (1 + max (C_Y s) 0) ^ t)) * (lam * η)⁻¹ ^ t := by
        gcongr; exact (rosenthalNonnegConst_pos t).le
    _ = betaMomentConst γ₀ lam η C s C_Y t := by rw [betaMomentConst_def]; ring

/-- Lemma `lem:assumption_a5` part (a) for any subset `S : Finset (Fin n)` and natural
exponent `m : ℕ`. -/
theorem integral_inv_p_norm_sq_pow_le_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} (hp : 1 ≤ p) (S : Finset (Fin n))
    {γ₀ lam η C : ℝ} {s : ℕ} {C_Y : ℕ → ℝ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {ℓ : ℝ → ℝ → ℝ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ₀ : 0 < γ₀) (hnp : (n : ℝ) / p ≤ γ₀) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ₀ : (0 : EuclideanSpace ℝ (Fin p)) ∈ Θ)
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hr₀_zero : r₀ 0 = 0)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) (hℓ_growth : IsPolyGrowthLoss C s ℓ)
    (hY_indep : iIndepFun Y P) (hY_meas : ∀ j, Measurable (Y j))
    (hX_meas : ∀ j, Measurable (X j)) (hY_mom : ∀ j, HasBoundedMoments P (Y j) C_Y)
    (m : ℕ) :
    Integrable (fun ω ↦ ((p : ℝ)⁻¹ *
      ‖rermMinimizerSubset S Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)‖ ^ 2) ^ m) P ∧
    ∫ ω, ((p : ℝ)⁻¹ *
      ‖rermMinimizerSubset S Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)‖ ^ 2) ^ m ∂P ≤
        if m = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y m := by
  have : IsProbabilityMeasure P := hY_indep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, ↓reduceIte]
    exact ⟨integrable_const 1, by simp [probReal_univ]⟩
  · simp only [hm.ne', ↓reduceIte]
    have hm_real : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    simpa only [Real.rpow_natCast] using
      integral_inv_p_norm_sq_rpow_le_subset hp S hγ₀ hnp hlam hη_pos hη_lt hΘ_closed hΘ_conv
        hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep hY_meas hX_meas
        hY_mom hm_real

section SubsetSpecializations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ} (hp : 1 ≤ p)
  {γ₀ lam η C : ℝ} {s : ℕ} {C_Y : ℕ → ℝ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
  {ℓ : ℝ → ℝ → ℝ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
  {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
  (hγ₀ : 0 < γ₀) (hnp : (n : ℝ) / p ≤ γ₀) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
  (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ₀ : (0 : EuclideanSpace ℝ (Fin p)) ∈ Θ)
  (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
  (hr₀_zero : r₀ 0 = 0) (hℓ_meas : Measurable (Function.uncurry ℓ))
  (hℓ_growth : IsPolyGrowthLoss C s ℓ) (hY_indep : iIndepFun Y P)
  (hY_meas : ∀ j, Measurable (Y j)) (hX_meas : ∀ j, Measurable (X j))
  (hY_mom : ∀ j, HasBoundedMoments P (Y j) C_Y)

include hp hγ₀ hnp hlam hη_pos hη_lt hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero
  hℓ_meas hℓ_growth hY_indep hY_meas hX_meas hY_mom

/-- Specialization of `integral_inv_p_norm_sq_rpow_le_subset` to `rermMinimizer`. -/
theorem integral_inv_p_norm_sq_rpow_le {t : ℝ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ ((p : ℝ)⁻¹ *
      ‖rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)‖ ^ 2) ^ t) P ∧
    ∫ ω, ((p : ℝ)⁻¹ *
      ‖rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)‖ ^ 2) ^ t ∂P ≤
        betaMomentConst γ₀ lam η C s C_Y t := by
  simpa only [rermMinimizer_eq_subset] using
    integral_inv_p_norm_sq_rpow_le_subset hp Finset.univ hγ₀ hnp hlam hη_pos hη_lt hΘ_closed
      hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep hY_meas hX_meas
      hY_mom ht

/-- Specialization of `integral_inv_p_norm_sq_rpow_le_subset` to `rermMinimizerLeaveOne i`. -/
theorem integral_inv_p_norm_sq_rpow_le_leaveOne (i : Fin n) {t : ℝ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ ((p : ℝ)⁻¹ *
      ‖rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)‖ ^ 2) ^ t) P ∧
    ∫ ω, ((p : ℝ)⁻¹ *
      ‖rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)‖ ^ 2) ^ t ∂P ≤
        betaMomentConst γ₀ lam η C s C_Y t := by
  simpa only [rermMinimizerLeaveOne_eq_subset] using
    integral_inv_p_norm_sq_rpow_le_subset hp (Finset.univ.erase i) hγ₀ hnp hlam hη_pos hη_lt
      hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep
      hY_meas hX_meas hY_mom ht

/-- Specialization of `integral_inv_p_norm_sq_rpow_le_subset` to `rermMinimizerLeaveTwo i j`. -/
theorem integral_inv_p_norm_sq_rpow_le_leaveTwo (i j : Fin n) {t : ℝ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ ((p : ℝ)⁻¹ *
      ‖rermMinimizerLeaveTwo i j Θ ℓ r₀ lam η (fun k ↦ Y k ω) (fun k ↦ X k ω)‖ ^ 2) ^ t) P ∧
    ∫ ω, ((p : ℝ)⁻¹ *
      ‖rermMinimizerLeaveTwo i j Θ ℓ r₀ lam η (fun k ↦ Y k ω) (fun k ↦ X k ω)‖ ^ 2) ^ t ∂P ≤
        betaMomentConst γ₀ lam η C s C_Y t := by
  simpa only [rermMinimizerLeaveTwo_eq_subset] using
    integral_inv_p_norm_sq_rpow_le_subset hp ((Finset.univ.erase i).erase j) hγ₀ hnp hlam hη_pos
      hη_lt hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep
      hY_meas hX_meas hY_mom ht

/-- Specialization of `integral_inv_p_norm_sq_pow_le_subset` to `rermMinimizer`. -/
theorem integral_inv_p_norm_sq_pow_le (m : ℕ) :
    Integrable (fun ω ↦ ((p : ℝ)⁻¹ *
      ‖rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)‖ ^ 2) ^ m) P ∧
    ∫ ω, ((p : ℝ)⁻¹ *
      ‖rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)‖ ^ 2) ^ m ∂P ≤
        if m = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y m := by
  simpa only [rermMinimizer_eq_subset] using
    integral_inv_p_norm_sq_pow_le_subset hp Finset.univ hγ₀ hnp hlam hη_pos hη_lt hΘ_closed
      hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep hY_meas hX_meas
      hY_mom m

/-- Specialization of `integral_inv_p_norm_sq_pow_le_subset` to `rermMinimizerLeaveOne i`. -/
theorem integral_inv_p_norm_sq_pow_le_leaveOne (i : Fin n) (m : ℕ) :
    Integrable (fun ω ↦ ((p : ℝ)⁻¹ *
      ‖rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)‖ ^ 2) ^ m) P ∧
    ∫ ω, ((p : ℝ)⁻¹ *
      ‖rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)‖ ^ 2) ^ m ∂P ≤
        if m = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y m := by
  simpa only [rermMinimizerLeaveOne_eq_subset] using
    integral_inv_p_norm_sq_pow_le_subset hp (Finset.univ.erase i) hγ₀ hnp hlam hη_pos hη_lt
      hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep
      hY_meas hX_meas hY_mom m

/-- Specialization of `integral_inv_p_norm_sq_pow_le_subset` to `rermMinimizerLeaveTwo i j`. -/
theorem integral_inv_p_norm_sq_pow_le_leaveTwo (i j : Fin n) (m : ℕ) :
    Integrable (fun ω ↦ ((p : ℝ)⁻¹ *
      ‖rermMinimizerLeaveTwo i j Θ ℓ r₀ lam η (fun k ↦ Y k ω) (fun k ↦ X k ω)‖ ^ 2) ^ m) P ∧
    ∫ ω, ((p : ℝ)⁻¹ *
      ‖rermMinimizerLeaveTwo i j Θ ℓ r₀ lam η (fun k ↦ Y k ω) (fun k ↦ X k ω)‖ ^ 2) ^ m ∂P ≤
        if m = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y m := by
  simpa only [rermMinimizerLeaveTwo_eq_subset] using
    integral_inv_p_norm_sq_pow_le_subset hp ((Finset.univ.erase i).erase j) hγ₀ hnp hlam hη_pos
      hη_lt hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep
      hY_meas hX_meas hY_mom m

end SubsetSpecializations

private lemma add_three_pow_eight_le (a b c : ℝ) :
    (a + b + c) ^ 8 ≤ 3 ^ 7 * (a ^ 8 + b ^ 8 + c ^ 8) := by
  have h8 : (a ^ 4 + b ^ 4 + c ^ 4) ^ 2 ≤ 3 * (a ^ 8 + b ^ 8 + c ^ 8) := by
    nlinarith [sq_nonneg (a ^ 4 - b ^ 4), sq_nonneg (b ^ 4 - c ^ 4), sq_nonneg (c ^ 4 - a ^ 4)]
  calc (a + b + c) ^ 8
      = ((a + b + c) ^ 4) ^ 2 := by ring
    _ ≤ (27 * (a ^ 4 + b ^ 4 + c ^ 4)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (add_three_pow_four_le a b c) 2
    _ = 3 ^ 6 * (a ^ 4 + b ^ 4 + c ^ 4) ^ 2 := by ring
    _ ≤ 3 ^ 6 * (3 * (a ^ 8 + b ^ 8 + c ^ 8)) := by gcongr
    _ = 3 ^ 7 * (a ^ 8 + b ^ 8 + c ^ 8) := by ring

section DerivMomentBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ} (hp : 1 ≤ p)
  {γ₀ lam η C C_X : ℝ} {s : ℕ} {C_Y : ℕ → ℝ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
  {ℓ : ℝ → ℝ → ℝ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
  {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
  {Cov : Matrix (Fin p) (Fin p) ℝ}
  (hγ₀ : 0 < γ₀) (hnp : (n : ℝ) / p ≤ γ₀) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
  (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ₀ : (0 : EuclideanSpace ℝ (Fin p)) ∈ Θ)
  (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
  (hr₀_zero : r₀ 0 = 0) (hℓ_meas : Measurable (Function.uncurry ℓ))
  (hℓ_growth : IsPolyGrowthLoss C s ℓ) (hY_indep : iIndepFun Y P)
  (hY_meas : ∀ j, Measurable (Y j)) (hX_meas : ∀ j, Measurable (X j))
  (hY_mom : ∀ j, HasBoundedMoments P (Y j) C_Y) (hCov_psd : Cov.PosSemidef) (hCX : 0 ≤ C_X)
  (hCov_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)

include hp hγ₀ hnp hlam hη_pos hη_lt hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero
  hℓ_meas hℓ_growth hY_indep hY_meas hX_meas hY_mom hCov_psd hCX hCov_le

/-- Lemma `lem:assumption_a5` part (b) for any subset `S : Finset (Fin n)` and observation `i`
such that `(Y i, X i)` is independent of `subsetSigmaAlg S Y X`. -/
theorem integral_deriv_ell_pow_eight_le_subset (S : Finset (Fin n)) (i : Fin n)
    (hX_law : HasLaw (X i) (multivariateGaussian 0 Cov) P)
    (hindep : Indep (MeasurableSpace.comap (fun ω ↦ (Y i ω, X i ω)) inferInstance)
      (subsetSigmaAlg S Y X) P) :
    Integrable (fun ω ↦ (deriv (ℓ (Y i ω))
      ⟪X i ω, rermMinimizerSubset S Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)⟫_ℝ) ^ 8) P ∧
    ∫ ω, (deriv (ℓ (Y i ω))
      ⟪X i ω, rermMinimizerSubset S Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)⟫_ℝ) ^ 8 ∂P ≤
        ellDerivMomentConst γ₀ lam η C C_X s C_Y := by
  have : IsProbabilityMeasure P := hY_indep.isProbabilityMeasure
  have hℓ_cont_y : ∀ a, Continuous (ℓ a) := fun a ↦ (hℓ_growth.differentiable a).continuous
  let βhat : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦
    rermMinimizerSubset S Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)
  have hβ_meas_S : Measurable[subsetSigmaAlg S Y X] βhat :=
    measurable_rermMinimizerSubset_subsetSigmaAlg S Y X hΘ_closed hΘ_conv ⟨0, hΘ₀⟩
      hℓ_growth.convexOn hℓ_growth.nonneg hℓ_meas hℓ_cont_y hr₀_conv hr₀_nn hr₀_cont
      hlam hη_pos hη_lt
  have hβ_meas : Measurable βhat :=
    hβ_meas_S.mono (subsetSigmaAlg_le S (fun j _ ↦ hY_meas j) (fun j _ ↦ hX_meas j)) le_rfl
  have hind_βX : βhat ⟂ᵢ[P] X i := by
    have hind_pair : βhat ⟂ᵢ[P] (fun ω ↦ (Y i ω, X i ω)) := by
      rw [IndepFun_iff_Indep]; exact indep_of_indep_of_le_left hindep.symm hβ_meas_S.comap_le
    exact hind_pair.comp measurable_id measurable_snd
  have hβ_pow := integral_inv_p_norm_sq_pow_le_subset hp S hγ₀ hnp hlam hη_pos hη_lt
    hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep
    hY_meas hX_meas hY_mom (4 * s)
  let F : EuclideanSpace ℝ (Fin p) → ℝ := fun β ↦
    (((8 * s - 1 : ℕ)‼ : ℝ)) * (max C_X 0) ^ (4 * s) * ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ (4 * s)
  let g : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) → ℝ :=
    fun q ↦ |⟪q.2, q.1⟫_ℝ| ^ (8 * s)
  have hF_meas : Measurable F := by fun_prop
  have hg_meas : Measurable g :=
    (continuous_abs.comp (continuous_snd.inner continuous_fst)).measurable.pow_const (8 * s)
  have hX_map_law : HasLaw id (multivariateGaussian 0 Cov) (P.map (X i)) :=
    ⟨aemeasurable_id, by simpa using hX_law.map_eq⟩
  have hg_cond : ∀ β, Integrable (fun x ↦ g (β, x)) (P.map (X i)) ∧
      ∫ x, g (β, x) ∂(P.map (X i)) ≤ F β := fun β ↦ by
    have hint_x := integrable_abs_inner_pow_of_hasLaw_multivariateGaussian hX_map_law β (8 * s)
    have hbd_x := integral_inner_pow_two_mul_le_of_multivariateGaussian hp hCov_psd hCX hCov_le
      hX_map_law β (4 * s)
    rw [show 2 * (4 * s) = 8 * s by ring] at hbd_x
    refine ⟨by simpa [g] using hint_x, hbd_x.trans_eq ?_⟩
    dsimp only [F]
    rw [max_eq_left hCX, div_eq_mul_inv, mul_assoc C_X (p : ℝ)⁻¹ (‖β‖ ^ 2), mul_pow]; ring
  have hinner_res := integrable_and_integral_comp_prod_le_of_indepFun hβ_meas (hX_meas i)
    hind_βX hg_meas (fun q ↦ pow_nonneg (abs_nonneg _) _) hF_meas hg_cond (hβ_pow.1.const_mul _)
  have hinner_bd : ∫ ω, |⟪X i ω, βhat ω⟫_ℝ| ^ (8 * s) ∂P ≤
      (((8 * s - 1 : ℕ)‼ : ℝ)) * (max C_X 0) ^ (4 * s) *
        (if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y (4 * s)) := by
    refine hinner_res.2.trans ?_
    rw [show ∫ ω, F (βhat ω) ∂P = (((8 * s - 1 : ℕ)‼ : ℝ)) * (max C_X 0) ^ (4 * s) *
      ∫ ω, ((p : ℝ)⁻¹ * ‖βhat ω‖ ^ 2) ^ (4 * s) ∂P from integral_const_mul _ _]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_max_right _ _) _))
    have h4s : (if 4 * s = 0 then (1 : ℝ) else betaMomentConst γ₀ lam η C s C_Y (4 * s)) =
        if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y (4 * s) := by simp
    simpa only [h4s, Nat.cast_mul, Nat.cast_ofNat] using hβ_pow.2
  have hlhs_meas : Measurable (fun ω ↦ (deriv (ℓ (Y i ω)) ⟪X i ω, βhat ω⟫_ℝ) ^ 8) :=
    ((measurable_deriv_of_measurable_uncurry hℓ_meas hℓ_growth.differentiable).comp
      ((hY_meas i).prodMk (continuous_inner.measurable.comp
        ((hX_meas i).prodMk hβ_meas)))).pow_const 8
  have hint_1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := integrable_const 1
  have hint_Y : Integrable (fun ω ↦ |Y i ω| ^ (8 * s)) P := (hY_mom i).integrable (8 * s)
  have hint_1Y : Integrable (fun ω ↦ 1 + |Y i ω| ^ (8 * s)) P := hint_1.add hint_Y
  have hint_rhs : Integrable (fun ω ↦
      C ^ 8 * 3 ^ 7 * (1 + |Y i ω| ^ (8 * s) + |⟪X i ω, βhat ω⟫_ℝ| ^ (8 * s))) P :=
    (hint_1Y.add hinner_res.1).const_mul (C ^ 8 * 3 ^ 7)
  have hpt : ∀ ω, (deriv (ℓ (Y i ω)) ⟪X i ω, βhat ω⟫_ℝ) ^ 8 ≤
      C ^ 8 * 3 ^ 7 * (1 + |Y i ω| ^ (8 * s) + |⟪X i ω, βhat ω⟫_ℝ| ^ (8 * s)) := fun ω ↦ by
    have h1 : (deriv (ℓ (Y i ω)) ⟪X i ω, βhat ω⟫_ℝ) ^ 8 =
        |deriv (ℓ (Y i ω)) ⟪X i ω, βhat ω⟫_ℝ| ^ 8 := by
      rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, pow_mul, sq_abs]
    have h2 := pow_le_pow_left₀ (abs_nonneg _)
      (hℓ_growth.abs_deriv_le (Y i ω) ⟪X i ω, βhat ω⟫_ℝ) 8
    have h3 := add_three_pow_eight_le 1 (|Y i ω| ^ s) (|⟪X i ω, βhat ω⟫_ℝ| ^ s)
    calc (deriv (ℓ (Y i ω)) ⟪X i ω, βhat ω⟫_ℝ) ^ 8
        = |deriv (ℓ (Y i ω)) ⟪X i ω, βhat ω⟫_ℝ| ^ 8 := h1
      _ ≤ C ^ 8 * (1 + |Y i ω| ^ s + |⟪X i ω, βhat ω⟫_ℝ| ^ s) ^ 8 := by simpa [mul_pow] using h2
      _ ≤ C ^ 8 * (3 ^ 7 * (1 ^ 8 + (|Y i ω| ^ s) ^ 8 + (|⟪X i ω, βhat ω⟫_ℝ| ^ s) ^ 8)) :=
          mul_le_mul_of_nonneg_left h3 (pow_nonneg hℓ_growth.pos.le 8)
      _ = C ^ 8 * 3 ^ 7 * (1 + |Y i ω| ^ (8 * s) + |⟪X i ω, βhat ω⟫_ℝ| ^ (8 * s)) := by
          simp only [one_pow, ← pow_mul, Nat.mul_comm s 8]; ring
  have hlhs_int : Integrable (fun ω ↦ (deriv (ℓ (Y i ω)) ⟪X i ω, βhat ω⟫_ℝ) ^ 8) P := by
    refine hint_rhs.mono' hlhs_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul]; positivity)]
    exact hpt ω
  refine ⟨hlhs_int, ?_⟩
  calc ∫ ω, (deriv (ℓ (Y i ω)) ⟪X i ω, βhat ω⟫_ℝ) ^ 8 ∂P
      ≤ ∫ ω, C ^ 8 * 3 ^ 7 * (1 + |Y i ω| ^ (8 * s) + |⟪X i ω, βhat ω⟫_ℝ| ^ (8 * s)) ∂P :=
        integral_mono hlhs_int hint_rhs hpt
    _ = C ^ 8 * 3 ^ 7 *
          (1 + ∫ ω, |Y i ω| ^ (8 * s) ∂P + ∫ ω, |⟪X i ω, βhat ω⟫_ℝ| ^ (8 * s) ∂P) := by
        rw [integral_const_mul, integral_add hint_1Y hinner_res.1,
          integral_add hint_1 hint_Y, integral_const, probReal_univ, smul_eq_mul, mul_one]
    _ ≤ C ^ 8 * 3 ^ 7 * (1 + max (C_Y (8 * s)) 0 +
          (((8 * s - 1 : ℕ)‼ : ℝ)) * (max C_X 0) ^ (4 * s) *
            (if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y (4 * s))) := by
        gcongr; exact ((hY_mom i).integral_le (8 * s)).trans (le_max_left _ _)
    _ = ellDerivMomentConst γ₀ lam η C C_X s C_Y := (ellDerivMomentConst_def _ _ _ _ _ _ _).symm

/-- Specialization of `integral_deriv_ell_pow_eight_le_subset` to `rermMinimizerLeaveOne i`. -/
theorem integral_deriv_ell_pow_eight_le_leaveOne (i : Fin n)
    (hX_law : HasLaw (X i) (multivariateGaussian 0 Cov) P)
    (hindep : Indep (MeasurableSpace.comap (fun ω ↦ (Y i ω, X i ω)) inferInstance)
      (leaveOneSigmaAlg i Y X) P) :
    Integrable (fun ω ↦ (deriv (ℓ (Y i ω))
      ⟪X i ω, rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)⟫_ℝ) ^ 8) P ∧
    ∫ ω, (deriv (ℓ (Y i ω))
      ⟪X i ω, rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)⟫_ℝ) ^ 8 ∂P ≤
        ellDerivMomentConst γ₀ lam η C C_X s C_Y := by
  rw [leaveOneSigmaAlg_def] at hindep
  simpa only [rermMinimizerLeaveOne_eq_subset] using
    integral_deriv_ell_pow_eight_le_subset hp hγ₀ hnp hlam hη_pos hη_lt hΘ_closed hΘ_conv hΘ₀
      hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep hY_meas hX_meas hY_mom
      hCov_psd hCX hCov_le (Finset.univ.erase i) i hX_law hindep

/-- Specialization of `integral_deriv_ell_pow_eight_le_subset` to `rermMinimizerLeaveTwo i j`
evaluated at observation `j`. -/
theorem integral_deriv_ell_pow_eight_le_leaveTwo (i j : Fin n)
    (hX_law : HasLaw (X j) (multivariateGaussian 0 Cov) P)
    (hindep : Indep (MeasurableSpace.comap (fun ω ↦ (Y j ω, X j ω)) inferInstance)
      (leaveTwoSigmaAlg i j Y X) P) :
    Integrable (fun ω ↦ (deriv (ℓ (Y j ω)) ⟪X j ω,
      rermMinimizerLeaveTwo i j Θ ℓ r₀ lam η (fun k ↦ Y k ω) (fun k ↦ X k ω)⟫_ℝ) ^ 8) P ∧
    ∫ ω, (deriv (ℓ (Y j ω)) ⟪X j ω,
      rermMinimizerLeaveTwo i j Θ ℓ r₀ lam η (fun k ↦ Y k ω) (fun k ↦ X k ω)⟫_ℝ) ^ 8 ∂P ≤
        ellDerivMomentConst γ₀ lam η C C_X s C_Y := by
  rw [leaveTwoSigmaAlg_def] at hindep
  simpa only [rermMinimizerLeaveTwo_eq_subset] using
    integral_deriv_ell_pow_eight_le_subset hp hγ₀ hnp hlam hη_pos hη_lt hΘ_closed hΘ_conv hΘ₀
      hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep hY_meas hX_meas hY_mom
      hCov_psd hCX hCov_le ((Finset.univ.erase i).erase j) j hX_law hindep

end DerivMomentBounds

private lemma half_id_posDef_and_quad :
    let Cov : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    Cov.PosDef ∧
      ∀ v : EuclideanSpace ℝ (Fin 2), ⟪v, Cov.toEuclideanLin v⟫_ℝ = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  let Cov : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  refine ⟨(Matrix.PosDef.one).smul (by norm_num : (0 : ℝ) < 1 / 2), fun v ↦ ?_⟩
  rw [show Cov.toEuclideanLin v = (1 / 2 : ℝ) • v by simp [Cov, map_smul],
    real_inner_smul_right, real_inner_self_eq_norm_sq]

private lemma norm_smul_single0 {R : ℝ} (hR : 0 ≤ R) :
    ‖R • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = R := by
  rw [norm_smul, Real.norm_of_nonneg hR, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]

private lemma twoDim_zero_Y_hasBoundedMoments (P : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure P] :
    HasBoundedMoments P (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) (fun _ ↦ 1) := fun m ↦
  ⟨integrable_const _, by cases m <;> simp [probReal_univ]⟩

/-- **Counterexample for `\label{lem:assumption_a5}` (omitted `0 ∈ Θ`)**: taking
`n = 1`, `p = 2`, `γ₀ = 1/2`, `lam = 1`, `η = 1/2`, `Cov = (1/2) • I`, `Y = 0` (`C_Y = 1`),
`r₀ = 0`, `ℓ y z = (y - z)^2 / 2` (`C = 1`, `s = 2`), and singleton `Θ = {(R, 0)}` (`0 ∉ Θ`)
satisfies all stated Assumptions A1–A5 while making `𝔼[p⁻¹ ‖β̂‖²] = R² / 2` arbitrarily large. -/
theorem exists_counterexample_assumption_a5_without_zero_mem :
    ∀ M : ℝ, ∃ (n p : ℕ) (γ₀ lam η C c_X C_X t : ℝ) (s : ℕ) (C_Y : ℕ → ℝ)
      (Θ : Set (EuclideanSpace ℝ (Fin p))) (ℓ : ℝ → ℝ → ℝ)
      (r₀ : EuclideanSpace ℝ (Fin p) → ℝ)
      (Cov : Matrix (Fin p) (Fin p) ℝ)
      (Y : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
      (X : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (P : Measure (EuclideanSpace ℝ (Fin p))),
      IsProbabilityMeasure P ∧
      1 ≤ n ∧ 1 ≤ p ∧ 0 < γ₀ ∧ (n : ℝ) / p ≤ γ₀ ∧
      0 < c_X ∧ c_X ≤ C_X ∧ Cov.PosDef ∧
      (∀ v : EuclideanSpace ℝ (Fin p),
        (c_X / p) * ‖v‖ ^ 2 ≤ ⟪v, Cov.toEuclideanLin v⟫_ℝ ∧
        ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2) ∧
      0 < lam ∧ 0 < η ∧ η < 1 ∧
      IsClosed Θ ∧ Convex ℝ Θ ∧ Θ.Nonempty ∧ (0 : EuclideanSpace ℝ (Fin p)) ∉ Θ ∧
      ConvexOn ℝ Set.univ r₀ ∧ (∀ β, 0 ≤ r₀ β) ∧ (∃ L, LipschitzWith L r₀) ∧ r₀ 0 = 0 ∧
      Continuous (Function.uncurry ℓ) ∧ IsPolyGrowthLoss C s ℓ ∧
      iIndepFun (fun j ω ↦ (Y j ω, X j ω)) P ∧
      (∀ j, Measurable (Y j) ∧ HasBoundedMoments P (Y j) C_Y) ∧
      (∀ j, HasLaw (X j) (multivariateGaussian 0 Cov) P) ∧
      γ₀ = 1 / 2 ∧ lam = 1 ∧ η = 1 / 2 ∧ C = 1 ∧ C_Y = (fun _ ↦ 1) ∧ s = 2 ∧ t = 1 ∧
      M < ∫ ω, ((p : ℝ)⁻¹ * ‖rermMinimizer Θ ℓ r₀ lam η
        (fun j ↦ Y j ω) (fun j ↦ X j ω)‖ ^ 2) ^ t ∂P := by
  intro M
  let R : ℝ := Real.sqrt (2 * (max M 0 + 1))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith [le_max_right M 0])
  let v₀ : EuclideanSpace ℝ (Fin 2) := R • EuclideanSpace.single 0 1
  have hv₀_norm : ‖v₀‖ = R := norm_smul_single0 hR_pos.le
  have hv₀_ne0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ ({v₀} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Set.mem_singleton_iff]
    rintro h0
    have hnorm0 : ‖v₀‖ = 0 := by rw [← h0, norm_zero]
    linarith [hv₀_norm, hR_pos]
  let Cov : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  obtain ⟨hCov_def, hCov_quad⟩ := half_id_posDef_and_quad
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 Cov
  let ℓ : ℝ → ℝ → ℝ := fun y z ↦ (y - z) ^ 2 / 2
  let r₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let Y : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
  let X : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ id
  refine ⟨1, 2, 1 / 2, 1, 1 / 2, 1, 1, 1, 1, 2, fun _ ↦ 1, {v₀}, ℓ, r₀, Cov, Y, X, P,
    inferInstance, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, hCov_def,
    fun v ↦ ?_, by norm_num, by norm_num, by norm_num, isClosed_singleton, convex_singleton v₀,
    Set.singleton_nonempty v₀, hv₀_ne0, convexOn_const 0 convex_univ, fun _ ↦ le_rfl,
    ⟨0, LipschitzWith.const 0⟩, rfl, by fun_prop, isPolyGrowthLoss_sq_half,
    iIndepFun.of_subsingleton, fun _ ↦ ⟨measurable_const, twoDim_zero_Y_hasBoundedMoments P⟩,
    fun _ ↦ HasLaw.id, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · rw [hCov_quad v]; norm_num
  · have hmem : ∀ ω, rermMinimizer ({v₀} : Set (EuclideanSpace ℝ (Fin 2))) ℓ r₀ 1 (1 / 2)
        (fun j ↦ Y j ω) (fun j ↦ X j ω) = v₀ := fun ω ↦
      Set.mem_singleton_iff.mp (rermMinimizer_mem (fun j ↦ Y j ω) (fun j ↦ X j ω)
        isClosed_singleton (convex_singleton v₀) (Set.singleton_nonempty v₀)
        isPolyGrowthLoss_sq_half.convexOn isPolyGrowthLoss_sq_half.nonneg
        (fun a ↦ (by fun_prop : Continuous (ℓ a))) (convexOn_const 0 convex_univ)
        (fun _ ↦ le_rfl) continuous_const (by norm_num) (by norm_num) (by norm_num))
    simp_rw [hmem, hv₀_norm, Real.rpow_one]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
      Real.sq_sqrt (by linarith [le_max_right M 0])]
    linarith [le_max_left M 0]

/-- **Counterexample for `\label{lem:assumption_a5}` (omitted `r₀ 0 = 0`)**: taking
`n = 1`, `p = 2`, `γ₀ = 1/2`, `lam = 1`, `η = 1/2`, `Cov = (1/2) • I`, `Y = 0` (`C_Y = 1`),
`Θ = ℝ²` (`0 ∈ Θ`), `ℓ = 0` (`C = 1`, `s = 2`), and `r₀(β) = 2 * R * |β 0 - R|` (`r₀ 0 ≠ 0`)
satisfies all stated Assumptions A1–A5 while fixing the minimizer at `(R, 0)` with
`p⁻¹ ‖β̂‖² = R² / 2` arbitrarily large. -/
theorem exists_counterexample_assumption_a5_without_r0_zero :
    ∀ M : ℝ, ∃ (n p : ℕ) (γ₀ lam η C c_X C_X t : ℝ) (s : ℕ) (C_Y : ℕ → ℝ)
      (Θ : Set (EuclideanSpace ℝ (Fin p))) (ℓ : ℝ → ℝ → ℝ)
      (r₀ : EuclideanSpace ℝ (Fin p) → ℝ)
      (Cov : Matrix (Fin p) (Fin p) ℝ)
      (Y : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
      (X : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (P : Measure (EuclideanSpace ℝ (Fin p))),
      IsProbabilityMeasure P ∧
      1 ≤ n ∧ 1 ≤ p ∧ 0 < γ₀ ∧ (n : ℝ) / p ≤ γ₀ ∧
      0 < c_X ∧ c_X ≤ C_X ∧ Cov.PosDef ∧
      (∀ v : EuclideanSpace ℝ (Fin p),
        (c_X / p) * ‖v‖ ^ 2 ≤ ⟪v, Cov.toEuclideanLin v⟫_ℝ ∧
        ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2) ∧
      0 < lam ∧ 0 < η ∧ η < 1 ∧
      IsClosed Θ ∧ Convex ℝ Θ ∧ (0 : EuclideanSpace ℝ (Fin p)) ∈ Θ ∧
      ConvexOn ℝ Set.univ r₀ ∧ (∀ β, 0 ≤ r₀ β) ∧ (∃ L, LipschitzWith L r₀) ∧ r₀ 0 ≠ 0 ∧
      Continuous (Function.uncurry ℓ) ∧ IsPolyGrowthLoss C s ℓ ∧
      iIndepFun (fun j ω ↦ (Y j ω, X j ω)) P ∧
      (∀ j, Measurable (Y j) ∧ HasBoundedMoments P (Y j) C_Y) ∧
      (∀ j, HasLaw (X j) (multivariateGaussian 0 Cov) P) ∧
      γ₀ = 1 / 2 ∧ lam = 1 ∧ η = 1 / 2 ∧ C = 1 ∧ C_Y = (fun _ ↦ 1) ∧ s = 2 ∧ t = 1 ∧
      M < ∫ ω, ((p : ℝ)⁻¹ * ‖rermMinimizer Θ ℓ r₀ lam η
        (fun j ↦ Y j ω) (fun j ↦ X j ω)‖ ^ 2) ^ t ∂P := by
  intro M
  let R : ℝ := Real.sqrt (2 * (max M 0 + 1))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith [le_max_right M 0])
  let v₀ : EuclideanSpace ℝ (Fin 2) := R • EuclideanSpace.single 0 1
  have hv₀_0 : v₀ 0 = R := by simp [v₀]
  have hv₀_norm : ‖v₀‖ = R := norm_smul_single0 hR_pos.le
  let r₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun β ↦ 2 * R * |β 0 - R|
  have hr₀_nn : ∀ β, 0 ≤ r₀ β := fun β ↦ mul_nonneg (by linarith) (abs_nonneg _)
  have hr₀_conv : ConvexOn ℝ Set.univ r₀ := by
    refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
    have hlin : (a • β₁ + b • β₂) 0 - R = a * (β₁ 0 - R) + b * (β₂ 0 - R) := by
      have : (a • β₁ + b • β₂) 0 = a * β₁ 0 + b * β₂ 0 := by simp [PiLp.add_apply, PiLp.smul_apply]
      nlinarith
    have habs : |(a • β₁ + b • β₂) 0 - R| ≤ a * |β₁ 0 - R| + b * |β₂ 0 - R| := by
      rw [hlin]
      simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * (β₁ 0 - R)) (b * (β₂ 0 - R))
    simpa only [r₀, smul_eq_mul, mul_add, ← mul_assoc, mul_left_comm (2 * R)] using
      mul_le_mul_of_nonneg_left habs (by linarith : 0 ≤ 2 * R)
  have hr₀_lip : LipschitzWith (2 * R).toNNReal r₀ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro β₁ β₂
    rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, dist_eq_norm]
    have h1 : |r₀ β₁ - r₀ β₂| = 2 * R * |(|β₁ 0 - R| - |β₂ 0 - R|)| := by
      dsimp only [r₀]; rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
    have h2 : |(|β₁ 0 - R| - |β₂ 0 - R|)| ≤ |β₁ 0 - β₂ 0| := by
      simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (β₁ 0 - R) (β₂ 0 - R)
    have h3 : |β₁ 0 - β₂ 0| ≤ ‖β₁ - β₂‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (β₁ - β₂) (0 : Fin 2))
    exact h1.le.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by linarith))
  have hr₀_ne0 : r₀ 0 ≠ 0 := by dsimp only [r₀]; simp [abs_of_pos hR_pos, hR_pos.ne']
  let Cov : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  obtain ⟨hCov_def, hCov_quad⟩ := half_id_posDef_and_quad
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 Cov
  let ℓ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hℓ_growth : IsPolyGrowthLoss 1 2 ℓ := by
    refine ⟨zero_lt_one, fun _ _ ↦ le_rfl, fun _ ↦ convexOn_const 0 convex_univ,
      fun _ ↦ ⟨differentiable_const 0, (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).congr
        fun z ↦ (deriv_const z 0).symm⟩, fun y z ↦ ?_⟩
    have hpos : (0 : ℝ) ≤ 1 * (1 + |y| ^ 2 + |z| ^ 2) := by positivity
    exact ⟨by simpa [ℓ] using hpos, by simpa [ℓ, deriv_const'] using hpos⟩
  let Y : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
  let X : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ id
  refine ⟨1, 2, 1 / 2, 1, 1 / 2, 1, 1, 1, 1, 2, fun _ ↦ 1, Set.univ, ℓ, r₀, Cov, Y, X, P,
    inferInstance, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, hCov_def,
    fun v ↦ ?_, by norm_num, by norm_num, by norm_num, isClosed_univ, convex_univ, Set.mem_univ 0,
    hr₀_conv, hr₀_nn, ⟨(2 * R).toNNReal, hr₀_lip⟩, hr₀_ne0, continuous_const, hℓ_growth,
    iIndepFun.of_subsingleton, fun _ ↦ ⟨measurable_const, twoDim_zero_Y_hasBoundedMoments P⟩,
    fun _ ↦ HasLaw.id, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · rw [hCov_quad v]; norm_num
  · have hmin : ∀ ω, rermMinimizer (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ℓ r₀ 1 (1 / 2)
        (fun j ↦ Y j ω) (fun j ↦ X j ω) = v₀ := fun ω ↦ by
      refine rermMinimizer_unique convex_univ hℓ_growth.convexOn hr₀_conv (by norm_num)
        (by norm_num) (by norm_num) (Set.mem_univ v₀) fun β _ ↦ ?_
      change rermObjective ℓ r₀ 1 (1 / 2) (fun j ↦ Y j ω) (fun j ↦ X j ω) v₀ ≤
        rermObjective ℓ r₀ 1 (1 / 2) (fun j ↦ Y j ω) (fun j ↦ X j ω) β
      simp only [rermObjective_def, rermObjectiveSubset_def, ℓ, Finset.sum_const_zero, zero_add]
      have hv₀_val : (1 : ℝ) * ((1 - 1 / 2 : ℝ) * r₀ v₀ + (1 / 2 : ℝ) * ‖v₀‖ ^ 2) =
          1 / 2 * R ^ 2 := by
        dsimp only [r₀]
        rw [hv₀_0, hv₀_norm, sub_self, abs_zero, mul_zero, mul_zero, zero_add, one_mul]
      have hβ_norm : (β 0) ^ 2 ≤ ‖β‖ ^ 2 := by
        have h0 : |β 0| ≤ ‖β‖ := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le β (0 : Fin 2))
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
      have hβ_val : 1 / 2 * R ^ 2 ≤
          (1 : ℝ) * ((1 - 1 / 2 : ℝ) * r₀ β + (1 / 2 : ℝ) * ‖β‖ ^ 2) := by
        have hr₀β : (1 - 1 / 2 : ℝ) * r₀ β = R * |β 0 - R| := by dsimp only [r₀]; ring
        rw [one_mul, hr₀β]
        rcases le_or_gt (β 0) R with hle | hgt
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; nlinarith [sq_nonneg (β 0 - R)]
        · have hpos : 0 ≤ R * |β 0 - R| := mul_nonneg hR_pos.le (abs_nonneg _)
          have hsq : R ^ 2 ≤ (β 0) ^ 2 := by nlinarith
          nlinarith
      linarith
    simp_rw [hmin, hv₀_norm, Real.rpow_one]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
      Real.sq_sqrt (by linarith [le_max_right M 0])]
    linarith [le_max_left M 0]

end AssumptionA5

end Papers.arxiv_2402_08543
