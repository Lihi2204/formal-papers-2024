module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haolin Zou, Arnab Auddy, Kamiar Rahnama Rad, Arian Maleki, "Theoretical Analysis of Leave-one-out
Cross Validation for Non-differentiable Penalties under High-dimensional Settings",
arXiv:2402.08543 (v1), https://arxiv.org/abs/2402.08543. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2402_08543.MomentBounds

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Second-Moment Bound for Leave-One-Out Risk Error Term $V_2$

This module formalizes the prediction risk local-Lipschitz properties and the $L^2$ bound on the
cross-validation error decomposition term $V_2$ from Section 3.2 (`\label{subsec:proof_main}`,
`\label{eq:v2:part2}`, `\label{eq:V2bd}`) of Zou, Auddy, Rahnama Rad, and Maleki
(`arXiv:2402.08543v1`):

1. **Convex-difference, conditional-$L^2$, and subset product-moment helpers**:
   - `Papers.«arxiv-2402.08543».abs_sub_le_add_abs_deriv_mul_of_convexOn`
   - `Papers.«arxiv-2402.08543».memLp_sub_condExp_and_integral_sq_le`
   - `Papers.«arxiv-2402.08543».integrable_polyBound_sq_of_indepFun`
   - `Papers.«arxiv-2402.08543».integrable_polyBound_pow_four_of_indepFun`
   - `Papers.«arxiv-2402.08543».integral_inner_pow_four_subset_le`
2. **Prediction risk and upper bound on $\mathbb{E}[V_2^2]$ (`\label{eq:V2bd}`)**:
   - `Papers.«arxiv-2402.08543».cv2Const`, `Papers.«arxiv-2402.08543».cv2Const_def`,
     `Papers.«arxiv-2402.08543».cv2Const_nonneg`
   - `Papers.«arxiv-2402.08543».predRisk`, `Papers.«arxiv-2402.08543».predRisk_def`
   - `Papers.«arxiv-2402.08543».abs_predRisk_sub_le`,
     `Papers.«arxiv-2402.08543».continuous_predRisk`
   - `Papers.«arxiv-2402.08543».memLp_cvTermV2_and_integral_sq_le`

## Main declarations

- `Papers.«arxiv-2402.08543».abs_sub_le_add_abs_deriv_mul_of_convexOn`
- `Papers.«arxiv-2402.08543».memLp_sub_condExp_and_integral_sq_le`
- `Papers.«arxiv-2402.08543».integrable_polyBound_sq_of_indepFun`
- `Papers.«arxiv-2402.08543».integrable_polyBound_pow_four_of_indepFun`
- `Papers.«arxiv-2402.08543».integral_inner_pow_four_subset_le`
- `Papers.«arxiv-2402.08543».cv2Const`
- `Papers.«arxiv-2402.08543».predRisk`
- `Papers.«arxiv-2402.08543».abs_predRisk_sub_le`
- `Papers.«arxiv-2402.08543».continuous_predRisk`
- `Papers.«arxiv-2402.08543».memLp_cvTermV2_and_integral_sq_le`

## Source correspondence

Corresponds to `Consistency_LO.tex` (`arXiv:2402.08543v1`):
- Section 3.2, `\label{subsec:proof_main}`, `\label{eq:v2:part2}`, `\label{eq:V2bd}`
  (lines 545–812): `cv2Const`, `predRisk`, `abs_predRisk_sub_le`, `continuous_predRisk`,
  `memLp_cvTermV2_and_integral_sq_le`.

## Formalization notes

1. For $p = 1$, the Gaussian eighth-norm moment satisfies $\mathbb{E}\|X_i\|^8 \le 105 C_X^4$
   rather than $24 C_X^4$ (which holds for $p \ge 2$; see `ProbLemmas.lean`), so `cv2Const`
   replaces $(24)^{1/4}$ by $(105)^{1/4}$ to hold uniformly for all $p \ge 1$, $n \ge 1$.
2. As documented in `MomentBounds.lean`, the moment constants $C_\phi$, $C_\beta$, and $C_\ell$
   additionally depend on the polynomial-growth constant $C$ from Assumption A5, and the
   estimator moment bounds require $0 \in \Theta$ and $r_0(0) = 0$.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace MatrixOrder NNReal ENNReal Topology

namespace Papers.arxiv_2402_08543

/-! ### 1. Convex-Difference, Conditional-$L^2$, and Subset Product-Moment Helpers -/

section Helpers

/-- Endpoint derivative bound for a differentiable convex function on `ℝ`:
`|f b - f a| ≤ (|deriv f a| + |deriv f b|) * |b - a|`. -/
theorem abs_sub_le_add_abs_deriv_mul_of_convexOn {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (a b : ℝ) :
    |f b - f a| ≤ (|deriv f a| + |deriv f b|) * |b - a| := by
  have hsub : ∀ x y : ℝ, f y - f x ≤ deriv f y * (y - x) := fun x y ↦ by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have hs := hf_conv.slope_le_deriv (Set.mem_univ x) (Set.mem_univ y) hlt (hf_diff y)
      rwa [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hs
    · simp
    · have hs := hf_conv.deriv_le_slope (Set.mem_univ y) (Set.mem_univ x) hgt (hf_diff y)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hs; linarith
  have h1 : f b - f a ≤ (|deriv f a| + |deriv f b|) * |b - a| :=
    (hsub a b).trans ((le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (deriv f a)]) (abs_nonneg _))))
  have h2 : f a - f b ≤ (|deriv f a| + |deriv f b|) * |b - a| :=
    (hsub b a).trans ((le_abs_self _).trans ((by rw [abs_mul, abs_sub_comm] :
      |deriv f a * (a - b)| = |deriv f a| * |b - a|).le.trans
      (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (deriv f b)]) (abs_nonneg _))))
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- Conditional-$L^2$ contraction: for `f ∈ L²(P)` on a probability space and a
sub-$\sigma$-algebra `m ≤ mΩ`, `f - P[f | m] ∈ L²(P)` and
`∫ ω, (f ω - P[f | m] ω) ^ 2 ∂P ≤ ∫ ω, (f ω) ^ 2 ∂P`. -/
theorem memLp_sub_condExp_and_integral_sq_le {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {f : Ω → ℝ} (hf : MemLp f 2 P) :
    MemLp (fun ω ↦ f ω - P[f | m] ω) 2 P ∧
      ∫ ω, (f ω - P[f | m] ω) ^ 2 ∂P ≤ ∫ ω, (f ω) ^ 2 ∂P := by
  have hce_L2 : MemLp (P[f | m]) 2 P := hf.condExp one_le_two
  refine ⟨hf.sub hce_L2, ?_⟩
  have hf_int : Integrable f P := hf.integrable one_le_two
  have hf2_int : Integrable (fun ω ↦ (f ω) ^ 2) P := hf.integrable_sq
  have hc2_int : Integrable (fun ω ↦ (P[f | m] ω) ^ 2) P := hce_L2.integrable_sq
  have hfc_int : Integrable (f * P[f | m]) P := hf.integrable_mul hce_L2
  have hpull : P[f * P[f | m] | m] =ᵐ[P] P[f | m] * P[f | m] :=
    condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hfc_int hf_int
  have hint_cross : ∫ ω, f ω * P[f | m] ω ∂P = ∫ ω, (P[f | m] ω) ^ 2 ∂P :=
    (integral_condExp hm).symm.trans ((integral_congr_ae hpull).trans
      (by congr 1 with ω; simp [sq]))
  have hfc_int' : Integrable (fun ω ↦ f ω * P[f | m] ω) P := hfc_int
  have hsub_int : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * (f ω * P[f | m] ω)) P :=
    hf2_int.sub (hfc_int'.const_mul 2)
  have hsq_exp : (fun ω ↦ (f ω - P[f | m] ω) ^ 2) =
      fun ω ↦ ((f ω) ^ 2 - 2 * (f ω * P[f | m] ω)) + (P[f | m] ω) ^ 2 := by ext ω; ring
  have hint_eq : ∫ ω, (f ω - P[f | m] ω) ^ 2 ∂P =
      ∫ ω, (f ω) ^ 2 ∂P - ∫ ω, (P[f | m] ω) ^ 2 ∂P := by
    rw [hsq_exp, integral_add hsub_int hc2_int,
      integral_sub hf2_int (hfc_int'.const_mul 2), integral_const_mul, hint_cross]; ring
  linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg (P[f | m] ω)]

private lemma map_prod_test_law_and_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} {Y_test : Ω → ℝ} {X_test : Ω → EuclideanSpace ℝ (Fin p)}
    {Cov : Matrix (Fin p) (Fin p) ℝ} {C_Y : ℕ → ℝ}
    (hY_test_meas : Measurable Y_test) (hX_test_meas : Measurable X_test)
    (hX_test_law : HasLaw X_test (multivariateGaussian 0 Cov) P)
    (hY_test_mom : HasBoundedMoments P Y_test C_Y) :
    HasLaw (Prod.snd : ℝ × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
        (multivariateGaussian 0 Cov) (P.map (fun ω ↦ (Y_test ω, X_test ω))) ∧
      HasBoundedMoments (P.map (fun ω ↦ (Y_test ω, X_test ω))) Prod.fst C_Y := by
  have hZ_meas : Measurable (fun ω ↦ (Y_test ω, X_test ω)) := hY_test_meas.prodMk hX_test_meas
  refine ⟨⟨measurable_snd.aemeasurable, ?_⟩, fun m ↦ ⟨?_, ?_⟩⟩
  · rw [Measure.map_map measurable_snd hZ_meas]; exact hX_test_law.map_eq
  · exact (integrable_map_measure (by fun_prop) hZ_meas.aemeasurable).mpr (hY_test_mom.integrable m)
  · rw [integral_map hZ_meas.aemeasurable (by fun_prop)]; exact hY_test_mom.integral_le m

/-- Second-moment integrability and bound for `g (Y_test ω) ⟪X_test ω, W ω⟫_ℝ` when `W` is
`subsetSigmaAlg S Y X`-measurable and `(Y_test, X_test)` is independent of
`subsetSigmaAlg S Y X`. -/
theorem integrable_polyBound_sq_of_indepFun {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {n p : ℕ} (hp : 1 ≤ p) {S : Finset (Fin n)}
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    {Y_test : Ω → ℝ} {X_test : Ω → EuclideanSpace ℝ (Fin p)}
    {Cov : Matrix (Fin p) (Fin p) ℝ} {C C_X B_s : ℝ} {s : ℕ} {C_Y : ℕ → ℝ}
    {g : ℝ → ℝ → ℝ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    (hm_le : subsetSigmaAlg S Y X ≤ mΩ) (hW_meas : Measurable[subsetSigmaAlg S Y X] W)
    (hW_int : Integrable (fun ω ↦ ((p : ℝ)⁻¹ * ‖W ω‖ ^ 2) ^ s) P)
    (hW_bd : ∫ ω, ((p : ℝ)⁻¹ * ‖W ω‖ ^ 2) ^ s ∂P ≤ B_s)
    (hY_test_meas : Measurable Y_test) (hX_test_meas : Measurable X_test)
    (hindep : Indep (MeasurableSpace.comap (fun ω ↦ (Y_test ω, X_test ω)) inferInstance)
      (subsetSigmaAlg S Y X) P)
    (hCov_psd : Cov.PosSemidef) (hCX : 0 ≤ C_X)
    (hCov_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hX_test_law : HasLaw X_test (multivariateGaussian 0 Cov) P)
    (hY_test_mom : HasBoundedMoments P Y_test C_Y)
    (hg_meas : Measurable (Function.uncurry g))
    (hg_bound : ∀ y z : ℝ, |g y z| ≤ C * (1 + |y| ^ s + |z| ^ s)) :
    Integrable (fun ω ↦ (g (Y_test ω) ⟪X_test ω, W ω⟫_ℝ) ^ 2) P ∧
      ∫ ω, (g (Y_test ω) ⟪X_test ω, W ω⟫_ℝ) ^ 2 ∂P ≤
        2 * (phiMomentConst C s C_X (C_Y (4 * s))) ^ 2 * (1 + B_s) := by
  have : IsProbabilityMeasure P := hX_test_law.isProbabilityMeasure
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let Z : Ω → ℝ × EuclideanSpace ℝ (Fin p) := fun ω ↦ (Y_test ω, X_test ω)
  have hWZ : W ⟂ᵢ[P] Z := by
    rw [IndepFun_iff_Indep]; exact indep_of_indep_of_le_left hindep.symm hW_meas.comap_le
  obtain ⟨hX_map, hY_map⟩ :=
    map_prod_test_law_and_moments hY_test_meas hX_test_meas hX_test_law hY_test_mom
  let G : EuclideanSpace ℝ (Fin p) × (ℝ × EuclideanSpace ℝ (Fin p)) → ℝ :=
    fun q ↦ (g q.2.1 ⟪q.2.2, q.1⟫_ℝ) ^ 2
  let c_phi : ℝ := phiMomentConst C s C_X (C_Y (4 * s))
  let F : EuclideanSpace ℝ (Fin p) → ℝ :=
    fun β ↦ 2 * c_phi ^ 2 * (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s)
  have hG_meas : Measurable G :=
    (hg_meas.comp ((measurable_fst.comp measurable_snd).prodMk (continuous_inner.measurable.comp
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))).pow_const 2
  have hG_cond : ∀ β, Integrable (fun c ↦ G (β, c)) (P.map Z) ∧
      ∫ c, G (β, c) ∂(P.map Z) ≤ F β := fun β ↦ by
    have hint_b : Integrable (fun c : ℝ × EuclideanSpace ℝ (Fin p) ↦ (g c.1 ⟪c.2, β⟫_ℝ) ^ 2)
        (P.map Z) := by
      simpa only [sq_abs] using integrable_poly_pow_of_multivariateGaussian hg_meas hg_bound
        measurable_fst hY_map hX_map β 2
    have hsqrt := sqrt_integral_sq_le_of_polyBound hp hCov_psd hCX hCov_le hX_map measurable_fst
      hY_map hg_meas hg_bound β
    have hsq_le : ∫ c, (g c.1 ⟪c.2, β⟫_ℝ) ^ 2 ∂(P.map Z) ≤
        (c_phi * (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ ((s : ℝ) / 2))) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
      rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at this
    have hu_nn : 0 ≤ (p : ℝ)⁻¹ * ‖β‖ ^ 2 := mul_nonneg (inv_nonneg.mpr hp_pos.le) (sq_nonneg _)
    have hrpow_sq : (((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ ((s : ℝ) / 2)) ^ 2 = ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu_nn,
        show (s : ℝ) / 2 * ((2 : ℕ) : ℝ) = (s : ℝ) by push_cast; ring, Real.rpow_natCast]
    have h1 : (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ ((s : ℝ) / 2)) ^ 2 ≤
        2 * (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s) := by
      rw [← hrpow_sq]; nlinarith [sq_nonneg (1 - ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ ((s : ℝ) / 2))]
    refine ⟨hint_b, hsq_le.trans ?_⟩
    dsimp only [F]; nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg c_phi)]
  have hres := integrable_and_integral_comp_prod_le_of_indepFun (hW_meas.mono hm_le le_rfl)
    (hY_test_meas.prodMk hX_test_meas) hWZ hG_meas (fun _ ↦ sq_nonneg _) (by fun_prop) hG_cond
    (((integrable_const 1).add hW_int).const_mul (2 * c_phi ^ 2))
  refine ⟨hres.1, hres.2.trans ?_⟩
  change ∫ ω, 2 * c_phi ^ 2 * (1 + ((p : ℝ)⁻¹ * ‖W ω‖ ^ 2) ^ s) ∂P ≤ _
  rw [integral_const_mul, integral_add (integrable_const 1) hW_int, integral_const, probReal_univ,
    smul_eq_mul, mul_one]
  gcongr

/-- Fourth-moment integrability and bound for `g (Y_test ω) ⟪X_test ω, W ω⟫_ℝ` when `W` is
`subsetSigmaAlg S Y X`-measurable and `(Y_test, X_test)` is independent of
`subsetSigmaAlg S Y X`. -/
theorem integrable_polyBound_pow_four_of_indepFun {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {n p : ℕ} (hp : 1 ≤ p) {S : Finset (Fin n)}
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    {Y_test : Ω → ℝ} {X_test : Ω → EuclideanSpace ℝ (Fin p)}
    {Cov : Matrix (Fin p) (Fin p) ℝ} {C C_X B_2s : ℝ} {s : ℕ} {C_Y : ℕ → ℝ}
    {g : ℝ → ℝ → ℝ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    (hm_le : subsetSigmaAlg S Y X ≤ mΩ) (hW_meas : Measurable[subsetSigmaAlg S Y X] W)
    (hW_int : Integrable (fun ω ↦ ((p : ℝ)⁻¹ * ‖W ω‖ ^ 2) ^ (2 * s)) P)
    (hW_bd : ∫ ω, ((p : ℝ)⁻¹ * ‖W ω‖ ^ 2) ^ (2 * s) ∂P ≤ B_2s)
    (hY_test_meas : Measurable Y_test) (hX_test_meas : Measurable X_test)
    (hindep : Indep (MeasurableSpace.comap (fun ω ↦ (Y_test ω, X_test ω)) inferInstance)
      (subsetSigmaAlg S Y X) P)
    (hCov_psd : Cov.PosSemidef) (hCX : 0 ≤ C_X)
    (hCov_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hX_test_law : HasLaw X_test (multivariateGaussian 0 Cov) P)
    (hY_test_mom : HasBoundedMoments P Y_test C_Y)
    (hg_meas : Measurable (Function.uncurry g))
    (hg_bound : ∀ y z : ℝ, |g y z| ≤ C * (1 + |y| ^ s + |z| ^ s)) :
    Integrable (fun ω ↦ (g (Y_test ω) ⟪X_test ω, W ω⟫_ℝ) ^ 4) P ∧
      ∫ ω, (g (Y_test ω) ⟪X_test ω, W ω⟫_ℝ) ^ 4 ∂P ≤
        2 * (phiMomentConst C s C_X (C_Y (4 * s))) ^ 4 * (1 + B_2s) := by
  have : IsProbabilityMeasure P := hX_test_law.isProbabilityMeasure
  let Z : Ω → ℝ × EuclideanSpace ℝ (Fin p) := fun ω ↦ (Y_test ω, X_test ω)
  have hWZ : W ⟂ᵢ[P] Z := by
    rw [IndepFun_iff_Indep]; exact indep_of_indep_of_le_left hindep.symm hW_meas.comap_le
  obtain ⟨hX_map, hY_map⟩ :=
    map_prod_test_law_and_moments hY_test_meas hX_test_meas hX_test_law hY_test_mom
  let G : EuclideanSpace ℝ (Fin p) × (ℝ × EuclideanSpace ℝ (Fin p)) → ℝ :=
    fun q ↦ (g q.2.1 ⟪q.2.2, q.1⟫_ℝ) ^ 4
  let c_phi : ℝ := phiMomentConst C s C_X (C_Y (4 * s))
  let F : EuclideanSpace ℝ (Fin p) → ℝ :=
    fun β ↦ 2 * c_phi ^ 4 * (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ (2 * s))
  have hG_meas : Measurable G :=
    (hg_meas.comp ((measurable_fst.comp measurable_snd).prodMk (continuous_inner.measurable.comp
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))).pow_const 4
  have hG_cond : ∀ β, Integrable (fun c ↦ G (β, c)) (P.map Z) ∧
      ∫ c, G (β, c) ∂(P.map Z) ≤ F β := fun β ↦ by
    have hint_b : Integrable (fun c : ℝ × EuclideanSpace ℝ (Fin p) ↦ (g c.1 ⟪c.2, β⟫_ℝ) ^ 4)
        (P.map Z) :=
      (integrable_poly_pow_of_multivariateGaussian hg_meas hg_bound measurable_fst hY_map
        hX_map β 4).congr (Eventually.of_forall fun c ↦ by
          dsimp only; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring)
    have hsqrt := sqrt_integral_pow_four_le_of_polyBound hp hCov_psd hCX hCov_le hX_map
      measurable_fst hY_map hg_meas hg_bound β
    have hsq_le : ∫ c, (g c.1 ⟪c.2, β⟫_ℝ) ^ 4 ∂(P.map Z) ≤
        (c_phi ^ 2 * (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s)) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
      rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)] at this
    have h1 : (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s) ^ 2 ≤ 2 * (1 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ (2 * s)) := by
      rw [Nat.mul_comm 2 s, pow_mul]; nlinarith [sq_nonneg (1 - ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ s)]
    refine ⟨hint_b, hsq_le.trans ?_⟩
    dsimp only [F]
    have hc4 : 0 ≤ c_phi ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hc4]
  have hres := integrable_and_integral_comp_prod_le_of_indepFun (hW_meas.mono hm_le le_rfl)
    (hY_test_meas.prodMk hX_test_meas) hWZ hG_meas (fun _ ↦ by positivity)
    (by fun_prop) hG_cond (((integrable_const 1).add hW_int).const_mul (2 * c_phi ^ 4))
  refine ⟨hres.1, hres.2.trans ?_⟩
  change ∫ ω, 2 * c_phi ^ 4 * (1 + ((p : ℝ)⁻¹ * ‖W ω‖ ^ 2) ^ (2 * s)) ∂P ≤ _
  rw [integral_const_mul, integral_add (integrable_const 1) hW_int, integral_const, probReal_univ,
    smul_eq_mul, mul_one]
  gcongr

/-- Fourth-moment projection bound for a `subsetSigmaAlg S Y X`-measurable random vector `V`
against an independent centered Gaussian vector `X_test ~ N(0, Cov)`:
`∫ ω, ⟪X_test ω, V ω⟫_ℝ ^ 4 ∂P ≤ 3 * (C_X / p) ^ 2 * ∫ ω, ‖V ω‖ ^ 4 ∂P`. -/
theorem integral_inner_pow_four_subset_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {n p : ℕ} (hp : 1 ≤ p) {S : Finset (Fin n)}
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    {X_test : Ω → EuclideanSpace ℝ (Fin p)} {Cov : Matrix (Fin p) (Fin p) ℝ} {C_X : ℝ}
    {V : Ω → EuclideanSpace ℝ (Fin p)}
    (hm_le : subsetSigmaAlg S Y X ≤ mΩ) (hV_meas : Measurable[subsetSigmaAlg S Y X] V)
    (hV_int : Integrable (fun ω ↦ ‖V ω‖ ^ 4) P) (hX_test_meas : Measurable X_test)
    (hindep : Indep (MeasurableSpace.comap X_test inferInstance) (subsetSigmaAlg S Y X) P)
    (hCov_psd : Cov.PosSemidef) (hCX : 0 ≤ C_X)
    (hCov_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hX_test_law : HasLaw X_test (multivariateGaussian 0 Cov) P) :
    Integrable (fun ω ↦ ⟪X_test ω, V ω⟫_ℝ ^ 4) P ∧
      ∫ ω, ⟪X_test ω, V ω⟫_ℝ ^ 4 ∂P ≤ 3 * (C_X / p) ^ 2 * ∫ ω, ‖V ω‖ ^ 4 ∂P := by
  have : IsProbabilityMeasure P := hX_test_law.isProbabilityMeasure
  have hVX : V ⟂ᵢ[P] X_test := by
    rw [IndepFun_iff_Indep]; exact indep_of_indep_of_le_left hindep.symm hV_meas.comap_le
  let G : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) → ℝ := fun q ↦ ⟪q.2, q.1⟫_ℝ ^ 4
  have hX_map : HasLaw (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (multivariateGaussian 0 Cov) (P.map X_test) :=
    ⟨aemeasurable_id, by simpa using hX_test_law.map_eq⟩
  have hG_cond : ∀ v, Integrable (fun x ↦ G (v, x)) (P.map X_test) ∧
      ∫ x, G (v, x) ∂(P.map X_test) ≤ 3 * (C_X / p) ^ 2 * ‖v‖ ^ 4 := fun v ↦ by
    have habs_eq : (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪x, v⟫_ℝ ^ 4) =
        fun x ↦ |⟪x, v⟫_ℝ| ^ (2 * 2) := by ext x; rw [pow_mul, sq_abs]; ring
    have hint_v : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ G (v, x)) (P.map X_test) := by
      dsimp only [G]; rw [habs_eq]
      exact integrable_abs_inner_pow_of_hasLaw_multivariateGaussian hX_map v 4
    have hbd := integral_inner_pow_two_mul_le_of_multivariateGaussian hp hCov_psd hCX hCov_le
      hX_map v 2
    have h3 : (((2 * 2 - 1 : ℕ).doubleFactorial : ℕ) : ℝ) = 3 := by norm_num
    exact ⟨hint_v, by dsimp only [G]; rw [habs_eq]; exact hbd.trans_eq (by rw [h3]; ring)⟩
  have hres := integrable_and_integral_comp_prod_le_of_indepFun (hV_meas.mono hm_le le_rfl)
    hX_test_meas hVX ((continuous_snd.inner continuous_fst).measurable.pow_const 4)
    (fun _ ↦ by positivity) (by fun_prop) hG_cond (hV_int.const_mul _)
  exact ⟨hres.1, hres.2.trans_eq (integral_const_mul (3 * (C_X / p) ^ 2) _)⟩

/-- Cauchy-Schwarz inequality in square-root integral form for nonnegative `L²(P)` functions. -/
theorem integral_mul_le_sqrt_mul_sqrt_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, f ω * g ω ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hof2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall hf_nn) (Eventually.of_forall hg_nn)
    (by rwa [hof2] : MemLp f (ENNReal.ofReal 2) P)
    (by rwa [hof2] : MemLp g (ENNReal.ofReal 2) P)
  exact hcs.trans_eq (by simp only [Real.rpow_two, ← Real.sqrt_eq_rpow])

/-- Finite sums of `Lᵖ(P)` functions belong to `Lᵖ(P)`. -/
theorem memLp_finsetSum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      refine ((hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).ae_eq (Eventually.of_forall fun ω ↦ ?_)
      exact (Finset.sum_insert (f := fun i ↦ f i ω) ha).symm

/-- Transfer of response independence, Gaussian covariate laws, and response moment bounds from an
i.i.d. sample `(Y₀, X₀), (Y₁, X₁), …, (Yₙ, Xₙ)`. -/
theorem iid_transfer_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ}
    {Cov : Matrix (Fin p) (Fin p) ℝ} {C_Y : ℕ → ℝ}
    {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hiid : iIndepFun (fun k : Option (Fin n) ↦
      Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) P)
    (hident : ∀ j, IdentDistrib (fun ω ↦ (Y j ω, X j ω)) (fun ω ↦ (Y₀ ω, X₀ ω)) P P)
    (hX₀_law : HasLaw X₀ (multivariateGaussian 0 Cov) P)
    (hY₀_mom : HasBoundedMoments P Y₀ C_Y) :
    iIndepFun Y P ∧
      (∀ j, HasLaw (X j) (multivariateGaussian 0 Cov) P) ∧
      (∀ j, HasBoundedMoments P (Y j) C_Y) := by
  refine ⟨(hiid.precomp (Option.some_injective (Fin n))).comp (fun _ ↦ Prod.fst)
    (fun _ ↦ measurable_fst), fun j ↦ ((hident j).comp measurable_snd).symm.hasLaw hX₀_law,
    fun j m ↦ ?_⟩
  have hidY : IdentDistrib (fun ω ↦ |Y j ω| ^ m) (fun ω ↦ |Y₀ ω| ^ m) P P :=
    (hident j).comp ((continuous_abs.pow m).measurable.comp measurable_fst)
  exact ⟨hidY.symm.integrable_snd (hY₀_mom.integrable m),
    hidY.integral_eq.le.trans (hY₀_mom.integral_le m)⟩

/-- Cauchy-Schwarz fourth-moment bound on `(|deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ| * ‖X_obs ω‖) ^ 2`
combining an eighth-moment loss-derivative bound with the Gaussian eighth-norm bound. -/
theorem dl_norm_pow_four_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    (hp : 1 ≤ p) {C C_X c_ell : ℝ} {s : ℕ} {ℓ : ℝ → ℝ → ℝ} {Cov : Matrix (Fin p) (Fin p) ℝ}
    {Y_obs : Ω → ℝ} {X_obs : Ω → EuclideanSpace ℝ (Fin p)} {W : Ω → EuclideanSpace ℝ (Fin p)}
    (hc_ell_nn : 0 ≤ c_ell) (hCX : 0 ≤ C_X) (hCov_psd : Cov.PosSemidef)
    (hCov_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) (hℓ_growth : IsPolyGrowthLoss C s ℓ)
    (hY_obs_meas : Measurable Y_obs) (hX_obs_meas : Measurable X_obs) (hW_meas : Measurable W)
    (hX_obs_law : HasLaw X_obs (multivariateGaussian 0 Cov) P)
    (hdl8_int : Integrable (fun ω ↦ (deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ) ^ 8) P)
    (hdl8_bd : ∫ ω, (deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ) ^ 8 ∂P ≤ c_ell) :
    MemLp (fun ω ↦ (|deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ| * ‖X_obs ω‖) ^ 2) 2 P ∧
      Real.sqrt (∫ ω, ((|deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ| * ‖X_obs ω‖) ^ 2) ^ 2 ∂P) ≤
        c_ell ^ ((1 : ℝ) / 4) * (105 : ℝ) ^ ((1 : ℝ) / 4) * C_X := by
  have : IsProbabilityMeasure P := hX_obs_law.isProbabilityMeasure
  have hX8_int : Integrable (fun ω ↦ ‖X_obs ω‖ ^ 8) P :=
    integrable_norm_pow_of_hasLaw_multivariateGaussian hX_obs_law 8
  have hX8_bd : ∫ ω, ‖X_obs ω‖ ^ 8 ∂P ≤ 105 * C_X ^ 4 :=
    integral_norm_pow_eight_le_of_multivariateGaussian_pos hp hCov_psd hCX hCov_le hX_obs_law
  let dl4 : Ω → ℝ := fun ω ↦ (deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ) ^ 4
  let x4 : Ω → ℝ := fun ω ↦ ‖X_obs ω‖ ^ 4
  have hdl_base : Measurable (fun ω ↦ deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ) :=
    (measurable_deriv_of_measurable_uncurry hℓ_meas hℓ_growth.differentiable).comp
      (hY_obs_meas.prodMk (continuous_inner.measurable.comp (hX_obs_meas.prodMk hW_meas)))
  have hdl4_L2 : MemLp dl4 2 P :=
    (memLp_two_iff_integrable_sq (hdl_base.pow_const 4).aestronglyMeasurable).mpr
      (hdl8_int.congr (Eventually.of_forall fun ω ↦ by dsimp only [dl4]; ring))
  have hx4_meas : Measurable x4 := (continuous_norm.measurable.comp hX_obs_meas).pow_const 4
  have hx4_L2 : MemLp x4 2 P :=
    (memLp_two_iff_integrable_sq hx4_meas.aestronglyMeasurable).mpr
      (hX8_int.congr (Eventually.of_forall fun ω ↦ by dsimp only [x4]; ring))
  have hL4_eq : ∀ ω, ((|deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ| * ‖X_obs ω‖) ^ 2) ^ 2 =
      dl4 ω * x4 ω := fun ω ↦ by
    dsimp only [dl4, x4]
    have habs4 : |deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ| ^ 4 =
        (deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
    calc ((|deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ| * ‖X_obs ω‖) ^ 2) ^ 2
        = |deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ| ^ 4 * ‖X_obs ω‖ ^ 4 := by ring
      _ = (deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ) ^ 4 * ‖X_obs ω‖ ^ 4 := by rw [habs4]
  have hL2_meas : Measurable (fun ω ↦ (|deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ| * ‖X_obs ω‖) ^ 2) :=
    ((continuous_abs.measurable.comp hdl_base).mul
      (continuous_norm.measurable.comp hX_obs_meas)).pow_const 2
  have hL2_L2 : MemLp (fun ω ↦ (|deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ| * ‖X_obs ω‖) ^ 2) 2 P :=
    (memLp_two_iff_integrable_sq hL2_meas.aestronglyMeasurable).mpr
      ((hdl4_L2.integrable_mul hx4_L2).congr (Eventually.of_forall fun ω ↦ (hL4_eq ω).symm))
  refine ⟨hL2_L2, ?_⟩
  have hcs := integral_mul_le_sqrt_mul_sqrt_of_nonneg
    (fun _ ↦ by dsimp only [dl4]; positivity) (fun _ ↦ by dsimp only [x4]; positivity)
    hdl4_L2 hx4_L2
  have hdl8_eq : (∫ ω, dl4 ω ^ 2 ∂P) = ∫ ω, (deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ) ^ 8 ∂P := by
    congr 1 with ω; dsimp only [dl4]; ring
  have hx8_eq : (∫ ω, x4 ω ^ 2 ∂P) = ∫ ω, ‖X_obs ω‖ ^ 8 ∂P := by
    congr 1 with ω; dsimp only [x4]; ring
  rw [hdl8_eq, hx8_eq] at hcs
  have hL4_bd : ∫ ω, ((|deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ| * ‖X_obs ω‖) ^ 2) ^ 2 ∂P ≤
      Real.sqrt c_ell * Real.sqrt (105 * C_X ^ 4) := by
    rw [show (∫ ω, ((|deriv (ℓ (Y_obs ω)) ⟪X_obs ω, W ω⟫_ℝ| * ‖X_obs ω‖) ^ 2) ^ 2 ∂P) =
      ∫ ω, dl4 ω * x4 ω ∂P by congr 1 with ω; exact hL4_eq ω]
    exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hdl8_bd) (Real.sqrt_le_sqrt hX8_bd)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h1 : Real.sqrt (Real.sqrt c_ell) = c_ell ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hc_ell_nn]; norm_num
  have h2 : Real.sqrt (Real.sqrt (105 * C_X ^ 4)) = (105 : ℝ) ^ ((1 : ℝ) / 4) * C_X := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 105),
      show C_X ^ 4 = (C_X ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg C_X),
      Real.sqrt_mul (Real.sqrt_nonneg 105), Real.sqrt_sq hCX,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 105)]; norm_num
  exact (Real.sqrt_le_sqrt hL4_bd).trans_eq
    (by rw [Real.sqrt_mul (Real.sqrt_nonneg _), h1, h2]; ring)

/-- Numerical upper bound `(105 : ℝ) ^ (1 / 4) ≤ 10 / 3`. -/
theorem fourth_root_105_le : (105 : ℝ) ^ ((1 : ℝ) / 4) ≤ 10 / 3 := by
  have hpos : (0 : ℝ) ≤ 10 / 3 := by norm_num
  rw [← Real.rpow_le_rpow_iff (by positivity) hpos (by norm_num : (0 : ℝ) < 4),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 105)]
  norm_num

end Helpers

/-! ### 2. Prediction Risk and Upper Bound on $\mathbb{E}[V_2^2]$ (`\label{eq:V2bd}`) -/

section V2Bound

/-- Explicit constant `C_{v2}` in `\label{eq:V2bd}` bounding `n * 𝔼[V_2^2]`. -/
def cv2Const (γ₀ lam η C C_X : ℝ) (s : ℕ) (C_Y : ℕ → ℝ) : ℝ :=
  40 * (phiMomentConst C s C_X (C_Y (4 * s))) ^ 2 * (max C_X 0) ^ 2 *
    (ellDerivMomentConst γ₀ lam η C C_X s C_Y) ^ ((1 : ℝ) / 4) * max γ₀ 0 *
    Real.sqrt (1 + (if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y (2 * s))) /
    (min (2 * lam * η) 1) ^ 2

/-- Definitional unfolding of `cv2Const`. -/
theorem cv2Const_def (γ₀ lam η C C_X : ℝ) (s : ℕ) (C_Y : ℕ → ℝ) :
    cv2Const γ₀ lam η C C_X s C_Y =
      40 * (phiMomentConst C s C_X (C_Y (4 * s))) ^ 2 * (max C_X 0) ^ 2 *
        (ellDerivMomentConst γ₀ lam η C C_X s C_Y) ^ ((1 : ℝ) / 4) * max γ₀ 0 *
        Real.sqrt (1 + (if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y (2 * s))) /
        (min (2 * lam * η) 1) ^ 2 :=
  rfl

/-- Nonnegativity of `cv2Const` under nonnegative parameters. -/
theorem cv2Const_nonneg {γ₀ lam η C C_X : ℝ} {s : ℕ} (C_Y : ℕ → ℝ)
    (hγ₀ : 0 ≤ γ₀) (hlam : 0 ≤ lam) (hη : 0 ≤ η) (hC : 0 ≤ C) :
    0 ≤ cv2Const γ₀ lam η C C_X s C_Y := by
  rw [cv2Const_def]
  have hell_nn := ellDerivMomentConst_nonneg (C_X := C_X) (s := s) C_Y hγ₀ hlam hη hC
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (sq_nonneg _)) (Real.rpow_nonneg hell_nn _)) (le_max_right _ _)) (Real.sqrt_nonneg _))
    (sq_nonneg _)

/-- Population out-of-sample prediction risk `β ↦ ∫ ω, φ (Y₀ ω) ⟪X₀ ω, β⟫_ℝ ∂P`. -/
def predRisk {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω) (φ : ℝ → ℝ → ℝ)
    (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∫ ω, φ (Y₀ ω) ⟪X₀ ω, β⟫_ℝ ∂P

/-- Definitional unfolding of `predRisk`. -/
theorem predRisk_def {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω) (φ : ℝ → ℝ → ℝ)
    (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) :
    predRisk P φ Y₀ X₀ β = ∫ ω, φ (Y₀ ω) ⟪X₀ ω, β⟫_ℝ ∂P :=
  rfl

/-- Local Lipschitz bound on `predRisk` (`\label{eq:v2:part2}`): for any `β₁, β₂ ∈ ℝ^p`,
`|predRisk P φ Y₀ X₀ β₁ - predRisk P φ Y₀ X₀ β₂| ≤ C_φ * (2 + (p⁻¹ ‖β₁‖²)^(s/2) +
  (p⁻¹ ‖β₂‖²)^(s/2)) * √(C_X / p) * ‖β₁ - β₂‖`. -/
theorem abs_predRisk_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ} (hp : 1 ≤ p)
    {Cov : Matrix (Fin p) (Fin p) ℝ} {C C_X : ℝ} {s : ℕ} {C_Y : ℕ → ℝ} {φ : ℝ → ℝ → ℝ}
    {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    (hCov_psd : Cov.PosSemidef) (hCX : 0 ≤ C_X)
    (hCov_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hX₀_law : HasLaw X₀ (multivariateGaussian 0 Cov) P)
    (hY₀_meas : Measurable Y₀) (hY₀_mom : HasBoundedMoments P Y₀ C_Y)
    (hφ_meas : Measurable (Function.uncurry φ)) (hφ_growth : IsPolyGrowthLoss C s φ)
    (β₁ β₂ : EuclideanSpace ℝ (Fin p)) :
    |predRisk P φ Y₀ X₀ β₁ - predRisk P φ Y₀ X₀ β₂| ≤
      phiMomentConst C s C_X (C_Y (4 * s)) *
        (2 + ((p : ℝ)⁻¹ * ‖β₁‖ ^ 2) ^ ((s : ℝ) / 2) +
          ((p : ℝ)⁻¹ * ‖β₂‖ ^ 2) ^ ((s : ℝ) / 2)) *
        Real.sqrt (C_X / p) * ‖β₁ - β₂‖ := by
  have : IsProbabilityMeasure P := hX₀_law.isProbabilityMeasure
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hint_φ : ∀ β, Integrable (fun ω ↦ φ (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) P := fun β ↦ by
    have habs := integrable_poly_pow_of_multivariateGaussian hφ_meas hφ_growth.abs_le
      hY₀_meas hY₀_mom hX₀_law β 1
    have hae : AEStronglyMeasurable (fun ω ↦ φ (Y₀ ω) ⟪X₀ ω, β⟫_ℝ) P :=
      (hφ_meas.comp_aemeasurable (hY₀_meas.aemeasurable.prodMk
        ((continuous_id.inner continuous_const).measurable.comp_aemeasurable
          hX₀_law.aemeasurable))).aestronglyMeasurable
    exact (integrable_norm_iff hae).mp (by simpa only [pow_one, Real.norm_eq_abs] using habs)
  have hd_meas : Measurable (Function.uncurry fun y z ↦ deriv (φ y) z) :=
    measurable_deriv_of_measurable_uncurry hφ_meas hφ_growth.differentiable
  have hd_L2 : ∀ β, MemLp (fun ω ↦ |deriv (φ (Y₀ ω)) ⟪X₀ ω, β⟫_ℝ|) 2 P := fun β ↦ by
    have hae : AEStronglyMeasurable (fun ω ↦ |deriv (φ (Y₀ ω)) ⟪X₀ ω, β⟫_ℝ|) P :=
      (continuous_abs.measurable.comp_aemeasurable
        (hd_meas.comp_aemeasurable (hY₀_meas.aemeasurable.prodMk
          ((continuous_id.inner continuous_const).measurable.comp_aemeasurable
            hX₀_law.aemeasurable)))).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hae).mpr
      (integrable_poly_pow_of_multivariateGaussian hd_meas hφ_growth.abs_deriv_le
        hY₀_meas hY₀_mom hX₀_law β 2)
  let D : Ω → ℝ := fun ω ↦ |deriv (φ (Y₀ ω)) ⟪X₀ ω, β₁⟫_ℝ| + |deriv (φ (Y₀ ω)) ⟪X₀ ω, β₂⟫_ℝ|
  let G : Ω → ℝ := fun ω ↦ |⟪X₀ ω, β₁ - β₂⟫_ℝ|
  have hD_L2 : MemLp D 2 P := (hd_L2 β₁).add (hd_L2 β₂)
  have hG_L2 : MemLp G 2 P := by
    have hae : AEStronglyMeasurable G P :=
      (continuous_abs.comp (continuous_id.inner continuous_const)).measurable.comp_aemeasurable
        hX₀_law.aemeasurable |>.aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hae).mpr
      (integrable_abs_inner_pow_of_hasLaw_multivariateGaussian hX₀_law (β₁ - β₂) 2)
  have hpt : ∀ ω, |φ (Y₀ ω) ⟪X₀ ω, β₁⟫_ℝ - φ (Y₀ ω) ⟪X₀ ω, β₂⟫_ℝ| ≤ D ω * G ω := fun ω ↦ by
    have h := abs_sub_le_add_abs_deriv_mul_of_convexOn (hφ_growth.convexOn (Y₀ ω))
      (hφ_growth.differentiable (Y₀ ω)) ⟪X₀ ω, β₂⟫_ℝ ⟪X₀ ω, β₁⟫_ℝ
    rw [← inner_sub_right] at h
    simpa only [D, G, add_comm |deriv (φ (Y₀ ω)) ⟪X₀ ω, β₂⟫_ℝ|] using h
  have hstep1 : |predRisk P φ Y₀ X₀ β₁ - predRisk P φ Y₀ X₀ β₂| ≤ ∫ ω, D ω * G ω ∂P := by
    rw [predRisk_def, predRisk_def, ← integral_sub (hint_φ β₁) (hint_φ β₂)]
    exact (abs_integral_le_integral_abs (f := fun ω ↦
      φ (Y₀ ω) ⟪X₀ ω, β₁⟫_ℝ - φ (Y₀ ω) ⟪X₀ ω, β₂⟫_ℝ)).trans
      (integral_mono ((hint_φ β₁).sub (hint_φ β₂)).abs (hD_L2.integrable_mul hG_L2) hpt)
  have hcs := integral_mul_le_sqrt_mul_sqrt_of_nonneg
    (fun ω ↦ by dsimp only [D]; positivity) (fun _ ↦ abs_nonneg _) hD_L2 hG_L2
  let c_phi : ℝ := phiMomentConst C s C_X (C_Y (4 * s))
  have hc_phi_pos : 0 < c_phi := phiMomentConst_pos _ _ _ _
  have hD_sqrt : Real.sqrt (∫ ω, D ω ^ 2 ∂P) ≤
      c_phi * (2 + ((p : ℝ)⁻¹ * ‖β₁‖ ^ 2) ^ ((s : ℝ) / 2) +
        ((p : ℝ)⁻¹ * ‖β₂‖ ^ 2) ^ ((s : ℝ) / 2)) := by
    let d₁ : Ω → ℝ := fun ω ↦ |deriv (φ (Y₀ ω)) ⟪X₀ ω, β₁⟫_ℝ|
    let d₂ : Ω → ℝ := fun ω ↦ |deriv (φ (Y₀ ω)) ⟪X₀ ω, β₂⟫_ℝ|
    have hd₁_int : Integrable (fun ω ↦ d₁ ω ^ 2) P := (hd_L2 β₁).integrable_sq
    have hd₂_int : Integrable (fun ω ↦ d₂ ω ^ 2) P := (hd_L2 β₂).integrable_sq
    have hd₁d₂_int : Integrable (fun ω ↦ d₁ ω * d₂ ω) P := (hd_L2 β₁).integrable_mul (hd_L2 β₂)
    have hd₁2_int : Integrable (fun ω ↦ d₁ ω ^ 2 + 2 * (d₁ ω * d₂ ω)) P :=
      hd₁_int.add (hd₁d₂_int.const_mul 2)
    have hcs_d := integral_mul_le_sqrt_mul_sqrt_of_nonneg
      (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (hd_L2 β₁) (hd_L2 β₂)
    have hexp : ∫ ω, D ω ^ 2 ∂P =
        ∫ ω, d₁ ω ^ 2 ∂P + 2 * ∫ ω, d₁ ω * d₂ ω ∂P + ∫ ω, d₂ ω ^ 2 ∂P := by
      calc ∫ ω, D ω ^ 2 ∂P
          = ∫ ω, ((d₁ ω ^ 2 + 2 * (d₁ ω * d₂ ω)) + d₂ ω ^ 2) ∂P := by
              congr 1 with ω; dsimp only [D, d₁, d₂]; ring
        _ = ∫ ω, d₁ ω ^ 2 ∂P + 2 * ∫ ω, d₁ ω * d₂ ω ∂P + ∫ ω, d₂ ω ^ 2 ∂P := by
              rw [integral_add hd₁2_int hd₂_int,
                integral_add hd₁_int (hd₁d₂_int.const_mul 2), integral_const_mul]
    have hmink_sq : ∫ ω, D ω ^ 2 ∂P ≤
        (Real.sqrt (∫ ω, d₁ ω ^ 2 ∂P) + Real.sqrt (∫ ω, d₂ ω ^ 2 ∂P)) ^ 2 := by
      rw [hexp]
      have hs1 := Real.sq_sqrt (integral_nonneg (μ := P) fun ω ↦ sq_nonneg (d₁ ω))
      have hs2 := Real.sq_sqrt (integral_nonneg (μ := P) fun ω ↦ sq_nonneg (d₂ ω))
      nlinarith
    have hmink : Real.sqrt (∫ ω, D ω ^ 2 ∂P) ≤
        Real.sqrt (∫ ω, (deriv (φ (Y₀ ω)) ⟪X₀ ω, β₁⟫_ℝ) ^ 2 ∂P) +
          Real.sqrt (∫ ω, (deriv (φ (Y₀ ω)) ⟪X₀ ω, β₂⟫_ℝ) ^ 2 ∂P) := by
      have h1 : ∫ ω, d₁ ω ^ 2 ∂P = ∫ ω, (deriv (φ (Y₀ ω)) ⟪X₀ ω, β₁⟫_ℝ) ^ 2 ∂P := by
        congr 1 with ω; exact sq_abs _
      have h2 : ∫ ω, d₂ ω ^ 2 ∂P = ∫ ω, (deriv (φ (Y₀ ω)) ⟪X₀ ω, β₂⟫_ℝ) ^ 2 ∂P := by
        congr 1 with ω; exact sq_abs _
      rw [← h1, ← h2]
      exact (Real.sqrt_le_sqrt hmink_sq).trans_eq
        (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have hb₁ := sqrt_integral_deriv_phi_sq_le hp hCov_psd hCX hCov_le hX₀_law hY₀_meas hY₀_mom
      hφ_meas hφ_growth β₁
    have hb₂ := sqrt_integral_deriv_phi_sq_le hp hCov_psd hCX hCov_le hX₀_law hY₀_meas hY₀_mom
      hφ_meas hφ_growth β₂
    linarith [hmink.trans (add_le_add hb₁ hb₂)]
  have hG_sqrt : Real.sqrt (∫ ω, G ω ^ 2 ∂P) ≤ Real.sqrt (C_X / p) * ‖β₁ - β₂‖ := by
    have hmom := integral_inner_pow_two_mul_le_of_multivariateGaussian hp hCov_psd hCX hCov_le
      hX₀_law (β₁ - β₂) 1
    have h1 : (((2 * 1 - 1 : ℕ).doubleFactorial : ℕ) : ℝ) = 1 := by norm_num
    exact (Real.sqrt_le_sqrt (hmom.trans_eq (by rw [h1, one_mul, pow_one]))).trans_eq
      (by rw [Real.sqrt_mul (div_nonneg hCX hp_pos.le), Real.sqrt_sq (norm_nonneg _)])
  have hsum_nn : 0 ≤ c_phi * (2 + ((p : ℝ)⁻¹ * ‖β₁‖ ^ 2) ^ ((s : ℝ) / 2) +
      ((p : ℝ)⁻¹ * ‖β₂‖ ^ 2) ^ ((s : ℝ) / 2)) :=
    mul_nonneg hc_phi_pos.le (by
      linarith [Real.rpow_nonneg (by positivity : 0 ≤ (p : ℝ)⁻¹ * ‖β₁‖ ^ 2) ((s : ℝ) / 2),
        Real.rpow_nonneg (by positivity : 0 ≤ (p : ℝ)⁻¹ * ‖β₂‖ ^ 2) ((s : ℝ) / 2)])
  exact hstep1.trans (hcs.trans ((mul_le_mul hD_sqrt hG_sqrt (Real.sqrt_nonneg _)
    hsum_nn).trans_eq (by ring)))

/-- Continuity of `predRisk P φ Y₀ X₀` on `EuclideanSpace ℝ (Fin p)`. -/
theorem continuous_predRisk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ} (hp : 1 ≤ p)
    {Cov : Matrix (Fin p) (Fin p) ℝ} {C C_X : ℝ} {s : ℕ} {C_Y : ℕ → ℝ} {φ : ℝ → ℝ → ℝ}
    {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    (hCov_psd : Cov.PosSemidef) (hCX : 0 ≤ C_X)
    (hCov_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hX₀_law : HasLaw X₀ (multivariateGaussian 0 Cov) P)
    (hY₀_meas : Measurable Y₀) (hY₀_mom : HasBoundedMoments P Y₀ C_Y)
    (hφ_meas : Measurable (Function.uncurry φ)) (hφ_growth : IsPolyGrowthLoss C s φ) :
    Continuous (predRisk P φ Y₀ X₀) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [continuous_iff_continuousAt]
  intro β₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let u₀ : ℝ := ((p : ℝ)⁻¹ * (‖β₀‖ + 1) ^ 2) ^ ((s : ℝ) / 2)
  have hu₀_nn : 0 ≤ u₀ := Real.rpow_nonneg (by positivity) _
  have hc_nn : 0 ≤ phiMomentConst C s C_X (C_Y (4 * s)) := (phiMomentConst_pos _ _ _ _).le
  let K : ℝ := phiMomentConst C s C_X (C_Y (4 * s)) * (3 + 2 * u₀) * Real.sqrt (C_X / p) + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ phiMomentConst C s C_X (C_Y (4 * s)) * (3 + 2 * u₀) * Real.sqrt (C_X / p) :=
      mul_nonneg (mul_nonneg hc_nn (by linarith)) (Real.sqrt_nonneg _)
    dsimp only [K]; linarith
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK_pos), fun β hβ ↦ ?_⟩
  rw [dist_eq_norm] at hβ
  have hnorm_lt1 : ‖β - β₀‖ < 1 := hβ.trans_le (min_le_left _ _)
  have hnorm_lt_div : ‖β - β₀‖ < ε / K := hβ.trans_le (min_le_right _ _)
  have hβ_le : ‖β‖ ≤ ‖β₀‖ + 1 := by linarith [norm_sub_norm_le β β₀]
  have hrpow_le : ∀ u : EuclideanSpace ℝ (Fin p), ‖u‖ ≤ ‖β₀‖ + 1 →
      ((p : ℝ)⁻¹ * ‖u‖ ^ 2) ^ ((s : ℝ) / 2) ≤ u₀ := fun u hu ↦
    Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu 2) (inv_nonneg.mpr hp_pos.le))
      (by positivity)
  have hlip := abs_predRisk_sub_le hp hCov_psd hCX hCov_le hX₀_law hY₀_meas hY₀_mom
    hφ_meas hφ_growth β β₀
  have hsum_le : 2 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ ((s : ℝ) / 2) +
      ((p : ℝ)⁻¹ * ‖β₀‖ ^ 2) ^ ((s : ℝ) / 2) ≤ 3 + 2 * u₀ := by
    linarith [hrpow_le β hβ_le, hrpow_le β₀ (by linarith)]
  have hcoeff_le : phiMomentConst C s C_X (C_Y (4 * s)) *
      (2 + ((p : ℝ)⁻¹ * ‖β‖ ^ 2) ^ ((s : ℝ) / 2) +
        ((p : ℝ)⁻¹ * ‖β₀‖ ^ 2) ^ ((s : ℝ) / 2)) * Real.sqrt (C_X / p) ≤ K := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hc_nn)
      (Real.sqrt_nonneg (C_X / p))
    dsimp only [K]; linarith
  rw [Real.dist_eq]
  exact (hlip.trans (mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _))).trans_lt
    ((mul_lt_mul_of_pos_left hnorm_lt_div hK_pos).trans_eq (mul_div_cancel₀ ε hK_pos.ne'))

private lemma two_add_rpow_rpow_pow_four_le {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (s : ℕ) :
    (2 + u₁ ^ ((s : ℝ) / 2) + u₂ ^ ((s : ℝ) / 2)) ^ 4 ≤
      64 * (2 + u₁ ^ (2 * s) + u₂ ^ (2 * s)) := by
  let v₁ : ℝ := u₁ ^ ((s : ℝ) / 2)
  let v₂ : ℝ := u₂ ^ ((s : ℝ) / 2)
  have hv4 : ∀ u : ℝ, 0 ≤ u → (u ^ ((s : ℝ) / 2)) ^ 4 = u ^ (2 * s) := fun u hu ↦ by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hu,
      show (s : ℝ) / 2 * ((4 : ℕ) : ℝ) = ((2 * s : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hstep1 : (2 + v₁ + v₂) ^ 2 ≤ 4 * (2 + v₁ ^ 2 + v₂ ^ 2) := by
    nlinarith [sq_nonneg (v₁ - v₂), sq_nonneg (1 - v₁), sq_nonneg (1 - v₂)]
  have hstep2 : (2 + v₁ ^ 2 + v₂ ^ 2) ^ 2 ≤ 4 * (2 + v₁ ^ 4 + v₂ ^ 4) := by
    nlinarith [sq_nonneg (v₁ ^ 2 - v₂ ^ 2), sq_nonneg (1 - v₁ ^ 2), sq_nonneg (1 - v₂ ^ 2)]
  calc (2 + v₁ + v₂) ^ 4
      = ((2 + v₁ + v₂) ^ 2) ^ 2 := by ring
    _ ≤ (4 * (2 + v₁ ^ 2 + v₂ ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hstep1 2
    _ = 16 * (2 + v₁ ^ 2 + v₂ ^ 2) ^ 2 := by ring
    _ ≤ 16 * (4 * (2 + v₁ ^ 4 + v₂ ^ 4)) := by gcongr
    _ = 64 * (2 + u₁ ^ (2 * s) + u₂ ^ (2 * s)) := by rw [hv4 u₁ hu₁, hv4 u₂ hu₂]; ring

/-- Upper bound on `𝔼[V_2^2]` (`\label{eq:V2bd}`): under Assumptions A1–A5 with `0 ∈ Θ` and
`r₀ 0 = 0`, `cvTermV2` belongs to `L²(P)` and satisfies
`∫ ω, (cvTermV2 P φ Y₀ X₀ Y X β̂ β̂_{/·} ω) ^ 2 ∂P ≤ cv2Const γ₀ lam η C C_X s C_Y / n`. -/
theorem memLp_cvTermV2_and_integral_sq_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {γ₀ lam η C C_X : ℝ} {s : ℕ} {C_Y : ℕ → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ φ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {Cov : Matrix (Fin p) (Fin p) ℝ}
    {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ₀ : 0 < γ₀) (hnp : (n : ℝ) / p ≤ γ₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ₀ : (0 : EuclideanSpace ℝ (Fin p)) ∈ Θ)
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hr₀_zero : r₀ 0 = 0)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) (hℓ_growth : IsPolyGrowthLoss C s ℓ)
    (hφ_meas : Measurable (Function.uncurry φ)) (hφ_growth : IsPolyGrowthLoss C s φ)
    (hCov_psd : Cov.PosSemidef) (hCX : 0 ≤ C_X)
    (hCov_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hiid : iIndepFun (fun k : Option (Fin n) ↦
      Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) P)
    (hY₀_meas : Measurable Y₀) (hX₀_meas : Measurable X₀)
    (hY_meas : ∀ j, Measurable (Y j)) (hX_meas : ∀ j, Measurable (X j))
    (hident : ∀ j, IdentDistrib (fun ω ↦ (Y j ω, X j ω)) (fun ω ↦ (Y₀ ω, X₀ ω)) P P)
    (hX₀_law : HasLaw X₀ (multivariateGaussian 0 Cov) P)
    (hY₀_mom : HasBoundedMoments P Y₀ C_Y) :
    MemLp (cvTermV2 P φ Y₀ X₀ Y X
      (fun ω ↦ rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω))
      (fun i ω ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω))) 2 P ∧
    ∫ ω, (cvTermV2 P φ Y₀ X₀ Y X
      (fun ω ↦ rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω))
      (fun i ω ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η
        (fun j ↦ Y j ω) (fun j ↦ X j ω)) ω) ^ 2 ∂P ≤
      cv2Const γ₀ lam η C C_X s C_Y / n := by
  have : IsProbabilityMeasure P := hX₀_law.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  obtain ⟨hY_indep, hX_law, hY_mom⟩ := iid_transfer_props hiid hident hX₀_law hY₀_mom
  let βHat : Ω → EuclideanSpace ℝ (Fin p) :=
    fun ω ↦ rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)
  let βLO : Fin n → Ω → EuclideanSpace ℝ (Fin p) :=
    fun i ω ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)
  have hℓ_cont_y : ∀ a, Continuous (ℓ a) := fun a ↦ (hℓ_growth.differentiable a).continuous
  have hm_data : dataSigmaAlg Y X ≤ mΩ := by
    rw [dataSigmaAlg_def]
    exact subsetSigmaAlg_le Finset.univ (fun j _ ↦ hY_meas j) (fun j _ ↦ hX_meas j)
  have hm_lo : ∀ i, leaveOneSigmaAlg i Y X ≤ mΩ := fun i ↦ by
    rw [leaveOneSigmaAlg_def]
    exact subsetSigmaAlg_le (Finset.univ.erase i) (fun j _ ↦ hY_meas j) (fun j _ ↦ hX_meas j)
  have hβHat_meas_D : Measurable[dataSigmaAlg Y X] βHat :=
    measurable_rermMinimizer_dataSigmaAlg Y X hΘ_closed hΘ_conv ⟨0, hΘ₀⟩
      hℓ_growth.convexOn hℓ_growth.nonneg hℓ_meas hℓ_cont_y hr₀_conv hr₀_nn hr₀_cont
      hlam hη_pos hη_lt
  have hβHat_meas : Measurable βHat := hβHat_meas_D.mono hm_data le_rfl
  have hβLO_meas_lo : ∀ i, Measurable[leaveOneSigmaAlg i Y X] (βLO i) := fun i ↦
    measurable_rermMinimizerLeaveOne_leaveOneSigmaAlg i Y X hΘ_closed hΘ_conv ⟨0, hΘ₀⟩
      hℓ_growth.convexOn hℓ_growth.nonneg hℓ_meas hℓ_cont_y hr₀_conv hr₀_nn hr₀_cont
      hlam hη_pos hη_lt
  have hβLO_meas : ∀ i, Measurable (βLO i) := fun i ↦ (hβLO_meas_lo i).mono (hm_lo i) le_rfl
  let Z₀ : Ω → ℝ × EuclideanSpace ℝ (Fin p) := fun ω ↦ (Y₀ ω, X₀ ω)
  let Z : Fin n → Ω → ℝ × EuclideanSpace ℝ (Fin p) := fun i ω ↦ (Y i ω, X i ω)
  have hZ₀_meas : Measurable Z₀ := hY₀_meas.prodMk hX₀_meas
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ (hY_meas i).prodMk (hX_meas i)
  let Gφ : EuclideanSpace ℝ (Fin p) × (ℝ × EuclideanSpace ℝ (Fin p)) → ℝ :=
    fun q ↦ φ q.2.1 ⟪q.2.2, q.1⟫_ℝ
  have hGφ_meas : Measurable Gφ :=
    hφ_meas.comp ((measurable_fst.comp measurable_snd).prodMk (continuous_inner.measurable.comp
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))
  have hR_eq_map : ∀ β, predRisk P φ Y₀ X₀ β = ∫ c, Gφ (β, c) ∂(P.map Z₀) := fun β ↦ by
    have hmeas_b : Measurable (fun c : ℝ × EuclideanSpace ℝ (Fin p) ↦ Gφ (β, c)) :=
      hGφ_meas.comp (measurable_const.prodMk measurable_id)
    rw [predRisk_def, integral_map hZ₀_meas.aemeasurable hmeas_b.aestronglyMeasurable]
  have hOO_ae : outOfSampleRisk P φ Y₀ X₀ Y X βHat =ᵐ[P] fun ω ↦ predRisk P φ Y₀ X₀ (βHat ω) := by
    have hm_sub : subsetSigmaAlg Finset.univ Y X ≤ mΩ := hm_data
    have hW_sub : Measurable[subsetSigmaAlg Finset.univ Y X] βHat := hβHat_meas_D
    have hind₀ := indep_test_subsetSigmaAlg hiid hY₀_meas hX₀_meas hY_meas hX_meas Finset.univ
    have hβ_mom_s := integral_inv_p_norm_sq_pow_le hp hγ₀ hnp hlam hη_pos hη_lt hΘ_closed hΘ_conv
      hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep hY_meas hX_meas hY_mom s
    have hsq_int := (integrable_polyBound_sq_of_indepFun hp hm_sub hW_sub hβ_mom_s.1 hβ_mom_s.2
      hY₀_meas hX₀_meas hind₀ hCov_psd hCX hCov_le hX₀_law hY₀_mom hφ_meas hφ_growth.abs_le).1
    have hL2 : MemLp (fun ω ↦ Gφ (βHat ω, Z₀ ω)) 2 P :=
      (memLp_two_iff_integrable_sq
        (hGφ_meas.comp (hβHat_meas.prodMk hZ₀_meas)).aestronglyMeasurable).mpr hsq_int
    have hind₀_D : Indep (MeasurableSpace.comap Z₀ inferInstance) (dataSigmaAlg Y X) P := by
      rwa [dataSigmaAlg_def]
    exact (condExp_comp_ae_eq_integral_of_indep hm_data hβHat_meas_D hZ₀_meas hind₀_D
      hGφ_meas (hL2.integrable one_le_two)).mono fun ω hω ↦ by
      rw [outOfSampleRisk_def]; exact hω.trans (hR_eq_map (βHat ω)).symm
  have hLO_ae : ∀ i,
      (P[fun ω' ↦ φ (Y i ω') ⟪X i ω', βLO i ω'⟫_ℝ | leaveOneSigmaAlg i Y X]) =ᵐ[P]
        fun ω ↦ predRisk P φ Y₀ X₀ (βLO i ω) := fun i ↦ by
    have hm_sub : subsetSigmaAlg (Finset.univ.erase i) Y X ≤ mΩ := by
      have := hm_lo i; rwa [leaveOneSigmaAlg_def] at this
    have hW_sub : Measurable[subsetSigmaAlg (Finset.univ.erase i) Y X] (βLO i) := by
      have := hβLO_meas_lo i; rwa [leaveOneSigmaAlg_def] at this
    have hind_sub := indep_obs_subsetSigmaAlg hiid hY₀_meas hX₀_meas hY_meas hX_meas
      (Finset.notMem_erase i Finset.univ)
    have hβ_mom_s := integral_inv_p_norm_sq_pow_le_leaveOne hp hγ₀ hnp hlam hη_pos hη_lt
      hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep
      hY_meas hX_meas hY_mom i s
    have hsq_int := (integrable_polyBound_sq_of_indepFun hp hm_sub hW_sub hβ_mom_s.1 hβ_mom_s.2
      (hY_meas i) (hX_meas i) hind_sub hCov_psd hCX hCov_le (hX_law i) (hY_mom i) hφ_meas
      hφ_growth.abs_le).1
    have hL2 : MemLp (fun ω ↦ Gφ (βLO i ω, Z i ω)) 2 P :=
      (memLp_two_iff_integrable_sq
        (hGφ_meas.comp ((hβLO_meas i).prodMk (hZ_meas i))).aestronglyMeasurable).mpr hsq_int
    have hind_i : Indep (MeasurableSpace.comap (Z i) inferInstance) (leaveOneSigmaAlg i Y X) P := by
      rwa [leaveOneSigmaAlg_def]
    exact (condExp_comp_ae_eq_integral_of_indep (hm_lo i) (hβLO_meas_lo i) (hZ_meas i)
      hind_i hGφ_meas (hL2.integrable one_le_two)).mono fun ω hω ↦ by
      dsimp only at hω ⊢; rw [hω, (hident i).map_eq, ← hR_eq_map]
  let Δ : Fin n → Ω → ℝ := fun i ω ↦ predRisk P φ Y₀ X₀ (βLO i ω) - predRisk P φ Y₀ X₀ (βHat ω)
  have hR_cont := continuous_predRisk hp hCov_psd hCX hCov_le hX₀_law hY₀_meas hY₀_mom
    hφ_meas hφ_growth
  have hΔ_meas : ∀ i, Measurable (Δ i) := fun i ↦
    (hR_cont.measurable.comp (hβLO_meas i)).sub (hR_cont.measurable.comp hβHat_meas)
  have hV2_ae : cvTermV2 P φ Y₀ X₀ Y X βHat βLO =ᵐ[P]
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Δ i ω := by
    filter_upwards [ae_all_iff.mpr hLO_ae, hOO_ae] with ω h1 h2
    rw [cvTermV2_def, h2]; dsimp only [Δ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, inv_mul_cancel_left₀ hn_pos.ne']
    congr 2; exact Finset.sum_congr rfl fun i _ ↦ h1 i
  let c_phi : ℝ := phiMomentConst C s C_X (C_Y (4 * s))
  have hc_phi_pos : 0 < c_phi := phiMomentConst_pos _ _ _ _
  let m_lam : ℝ := min (2 * lam * η) 1
  have hm_lam_pos : 0 < m_lam := lt_min (by positivity) zero_lt_one
  let B2s : ℝ := if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y (2 * s)
  have hB2s_eq : (if 2 * s = 0 then (1 : ℝ) else betaMomentConst γ₀ lam η C s C_Y (2 * s : ℕ)) =
      B2s := by dsimp only [B2s]; simp [Nat.cast_mul]
  have hΔ_bound : ∀ i, MemLp (Δ i) 2 P ∧
      ∫ ω, (Δ i ω) ^ 2 ∂P ≤ cv2Const γ₀ lam η C C_X s C_Y / n := fun i ↦ by
    let U₁ : Ω → ℝ := fun ω ↦ (p : ℝ)⁻¹ * ‖βLO i ω‖ ^ 2
    let U₂ : Ω → ℝ := fun ω ↦ (p : ℝ)⁻¹ * ‖βHat ω‖ ^ 2
    let A : Ω → ℝ := fun ω ↦ 2 + U₁ ω ^ ((s : ℝ) / 2) + U₂ ω ^ ((s : ℝ) / 2)
    let L_i : Ω → ℝ := fun ω ↦ |deriv (ℓ (Y i ω)) ⟪X i ω, βLO i ω⟫_ℝ| * ‖X i ω‖
    have hA_nn : ∀ ω, 0 ≤ A ω := fun ω ↦ by
      have h1 : 0 ≤ U₁ ω ^ ((s : ℝ) / 2) := Real.rpow_nonneg (by dsimp only [U₁]; positivity) _
      have h2 : 0 ≤ U₂ ω ^ ((s : ℝ) / 2) := Real.rpow_nonneg (by dsimp only [U₂]; positivity) _
      dsimp only [A]; linarith
    have hpt_sq : ∀ ω, (Δ i ω) ^ 2 ≤
        (c_phi ^ 2 * (C_X / p) / m_lam ^ 2) * (A ω ^ 2 * L_i ω ^ 2) := fun ω ↦ by
      have hlip := abs_predRisk_sub_le hp hCov_psd hCX hCov_le hX₀_law hY₀_meas hY₀_mom
        hφ_meas hφ_growth (βLO i ω) (βHat ω)
      have hstab := norm_rermMinimizer_sub_leaveOne_le_min i (fun j ↦ Y j ω) (fun j ↦ X j ω)
        hΘ_closed hΘ_conv ⟨0, hΘ₀⟩ hℓ_growth.convexOn hℓ_growth.nonneg hℓ_cont_y
        (hℓ_growth.differentiable (Y i ω)) hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt
      rw [norm_sub_rev] at hstab
      have hpt_abs : |Δ i ω| ≤ (c_phi * Real.sqrt (C_X / p) / m_lam) * A ω * L_i ω :=
        (hlip.trans (mul_le_mul_of_nonneg_left hstab (mul_nonneg (mul_nonneg hc_phi_pos.le
          (hA_nn ω)) (Real.sqrt_nonneg _)))).trans_eq (by ring)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hpt_abs 2
      rw [sq_abs] at hsq
      exact hsq.trans_eq (by
        have hsq_cx := Real.sq_sqrt (div_nonneg hCX hp_pos.le)
        calc ((c_phi * Real.sqrt (C_X / p) / m_lam) * A ω * L_i ω) ^ 2
            = c_phi ^ 2 * (Real.sqrt (C_X / p)) ^ 2 / m_lam ^ 2 * (A ω ^ 2 * L_i ω ^ 2) := by ring
          _ = (c_phi ^ 2 * (C_X / p) / m_lam ^ 2) * (A ω ^ 2 * L_i ω ^ 2) := by rw [hsq_cx])
    have hU₁_mom := integral_inv_p_norm_sq_pow_le_leaveOne hp hγ₀ hnp hlam hη_pos hη_lt
      hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep
      hY_meas hX_meas hY_mom i (2 * s)
    have hU₂_mom := integral_inv_p_norm_sq_pow_le hp hγ₀ hnp hlam hη_pos hη_lt
      hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep
      hY_meas hX_meas hY_mom (2 * s)
    rw [hB2s_eq] at hU₁_mom hU₂_mom
    have hU₁_int : Integrable (fun ω ↦ U₁ ω ^ (2 * s)) P := hU₁_mom.1
    have hU₂_int : Integrable (fun ω ↦ U₂ ω ^ (2 * s)) P := hU₂_mom.1
    have hA_meas : Measurable A := by
      have h1 : Measurable U₁ := by fun_prop
      have h2 : Measurable U₂ := by fun_prop
      exact (measurable_const.add (h1.pow_const _)).add (h2.pow_const _)
    have h2U₁_int : Integrable (fun ω ↦ 2 + U₁ ω ^ (2 * s)) P := (integrable_const 2).add hU₁_int
    have hA4_dom : Integrable (fun ω ↦ 64 * ((2 + U₁ ω ^ (2 * s)) + U₂ ω ^ (2 * s))) P :=
      (h2U₁_int.add hU₂_int).const_mul 64
    have hA4_pt : ∀ ω, A ω ^ 4 ≤ 64 * ((2 + U₁ ω ^ (2 * s)) + U₂ ω ^ (2 * s)) := fun ω ↦
      two_add_rpow_rpow_pow_four_le (by dsimp only [U₁]; positivity)
        (by dsimp only [U₂]; positivity) s
    have hA4_int : Integrable (fun ω ↦ A ω ^ 4) P :=
      hA4_dom.mono' (hA_meas.pow_const 4).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hA4_pt ω)
    have hA2_L2 : MemLp (fun ω ↦ A ω ^ 2) 2 P :=
      (memLp_two_iff_integrable_sq (hA_meas.pow_const 2).aestronglyMeasurable).mpr
        (hA4_int.congr (Eventually.of_forall fun ω ↦ by dsimp only; ring))
    have hA4_bd : ∫ ω, A ω ^ 4 ∂P ≤ 128 * (1 + B2s) := by
      calc ∫ ω, A ω ^ 4 ∂P
          ≤ ∫ ω, 64 * ((2 + U₁ ω ^ (2 * s)) + U₂ ω ^ (2 * s)) ∂P :=
            integral_mono hA4_int hA4_dom hA4_pt
        _ = 64 * ((2 + ∫ ω, U₁ ω ^ (2 * s) ∂P) + ∫ ω, U₂ ω ^ (2 * s) ∂P) := by
            rw [integral_const_mul, integral_add h2U₁_int hU₂_int,
              integral_add (integrable_const 2) hU₁_int, integral_const, probReal_univ,
              smul_eq_mul, one_mul]
        _ ≤ 64 * ((2 + B2s) + B2s) := by linarith [hU₁_mom.2, hU₂_mom.2]
        _ = 128 * (1 + B2s) := by ring
    have hind_i : Indep (MeasurableSpace.comap (Z i) inferInstance) (leaveOneSigmaAlg i Y X) P := by
      rw [leaveOneSigmaAlg_def]
      exact indep_obs_subsetSigmaAlg hiid hY₀_meas hX₀_meas hY_meas hX_meas
        (Finset.notMem_erase i Finset.univ)
    have hdl8 := integral_deriv_ell_pow_eight_le_leaveOne hp hγ₀ hnp hlam hη_pos hη_lt
      hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep
      hY_meas hX_meas hY_mom hCov_psd hCX hCov_le i (hX_law i) hind_i
    let c_ell : ℝ := ellDerivMomentConst γ₀ lam η C C_X s C_Y
    have hc_ell_nn : 0 ≤ c_ell :=
      ellDerivMomentConst_nonneg C_Y hγ₀.le hlam.le hη_pos.le hℓ_growth.pos.le
    obtain ⟨hL2_L2, hsqrt_L4⟩ := dl_norm_pow_four_bound hp hc_ell_nn hCX hCov_psd hCov_le
      hℓ_meas hℓ_growth (hY_meas i) (hX_meas i) (hβLO_meas i) (hX_law i) hdl8.1 hdl8.2
    have hprod_int : Integrable (fun ω ↦ A ω ^ 2 * L_i ω ^ 2) P := hA2_L2.integrable_mul hL2_L2
    have hΔ2_int : Integrable (fun ω ↦ (Δ i ω) ^ 2) P :=
      (hprod_int.const_mul (c_phi ^ 2 * (C_X / p) / m_lam ^ 2)).mono'
        ((hΔ_meas i).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_sq ω)
    refine ⟨(memLp_two_iff_integrable_sq (hΔ_meas i).aestronglyMeasurable).mpr hΔ2_int, ?_⟩
    have hcs1 := integral_mul_le_sqrt_mul_sqrt_of_nonneg
      (fun ω ↦ sq_nonneg (A ω)) (fun ω ↦ sq_nonneg (L_i ω)) hA2_L2 hL2_L2
    rw [show (∫ ω, (A ω ^ 2) ^ 2 ∂P) = ∫ ω, A ω ^ 4 ∂P by congr 1 with ω; ring] at hcs1
    have hnum_const : Real.sqrt 128 * (105 : ℝ) ^ ((1 : ℝ) / 4) ≤ 40 := by
      have h128 : Real.sqrt 128 ≤ 12 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
      exact (mul_le_mul h128 fourth_root_105_le (by positivity) (by norm_num)).trans_eq
        (by norm_num)
    have hsqrt_A4 : Real.sqrt (∫ ω, A ω ^ 4 ∂P) ≤ Real.sqrt 128 * Real.sqrt (1 + B2s) :=
      (Real.sqrt_le_sqrt hA4_bd).trans_eq (Real.sqrt_mul (by norm_num) _)
    have hprod_bd : ∫ ω, A ω ^ 2 * L_i ω ^ 2 ∂P ≤
        40 * c_ell ^ ((1 : ℝ) / 4) * C_X * Real.sqrt (1 + B2s) := by
      calc ∫ ω, A ω ^ 2 * L_i ω ^ 2 ∂P
          ≤ (Real.sqrt 128 * Real.sqrt (1 + B2s)) *
              (c_ell ^ ((1 : ℝ) / 4) * (105 : ℝ) ^ ((1 : ℝ) / 4) * C_X) :=
            hcs1.trans (mul_le_mul hsqrt_A4 hsqrt_L4 (Real.sqrt_nonneg _) (by positivity))
        _ = (Real.sqrt 128 * (105 : ℝ) ^ ((1 : ℝ) / 4)) *
              (c_ell ^ ((1 : ℝ) / 4) * C_X * Real.sqrt (1 + B2s)) := by ring
        _ ≤ 40 * c_ell ^ ((1 : ℝ) / 4) * C_X * Real.sqrt (1 + B2s) :=
            (mul_le_mul_of_nonneg_right hnum_const (by positivity)).trans_eq (by ring)
    have hp_inv_le : (p : ℝ)⁻¹ ≤ γ₀ / n := by
      rw [le_div_iff₀ hn_pos, mul_comm, ← div_eq_mul_inv]; exact hnp
    calc ∫ ω, (Δ i ω) ^ 2 ∂P
        ≤ (c_phi ^ 2 * C_X / m_lam ^ 2) * (p : ℝ)⁻¹ * ∫ ω, A ω ^ 2 * L_i ω ^ 2 ∂P :=
          (integral_mono hΔ2_int (hprod_int.const_mul _) hpt_sq).trans_eq
            (by rw [integral_const_mul, div_eq_mul_inv C_X]; ring)
      _ ≤ (c_phi ^ 2 * C_X / m_lam ^ 2) * (γ₀ / n) *
            (40 * c_ell ^ ((1 : ℝ) / 4) * C_X * Real.sqrt (1 + B2s)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp_inv_le (by positivity)) hprod_bd
            (integral_nonneg fun ω ↦ by positivity) (by positivity)
      _ = cv2Const γ₀ lam η C C_X s C_Y / n := by
          rw [cv2Const_def, max_eq_left hCX, max_eq_left hγ₀.le]
          dsimp only [c_phi, c_ell, B2s, m_lam]; ring
  have havg_L2 : MemLp (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Δ i ω) 2 P :=
    (memLp_finsetSum Finset.univ fun i _ ↦ (hΔ_bound i).1).const_mul (n : ℝ)⁻¹
  refine ⟨havg_L2.ae_eq hV2_ae.symm, ?_⟩
  have hpt_avg : ∀ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, Δ i ω) ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Δ i ω) ^ 2 := fun ω ↦ by
    have hcs_fin : (∑ i : Fin n, Δ i ω) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (Δ i ω) ^ 2 := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n ↦ Δ i ω)
    calc ((n : ℝ)⁻¹ * ∑ i : Fin n, Δ i ω) ^ 2
        ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ∑ i : Fin n, (Δ i ω) ^ 2) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs_fin (sq_nonneg _)
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (Δ i ω) ^ 2 := by
          rw [sq, mul_assoc, inv_mul_cancel_left₀ hn_pos.ne']
  have hrhs_avg_int : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (Δ i ω) ^ 2) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hΔ_bound i).1.integrable_sq).const_mul _
  calc ∫ ω, (cvTermV2 P φ Y₀ X₀ Y X βHat βLO ω) ^ 2 ∂P
      = ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, Δ i ω) ^ 2 ∂P :=
        integral_congr_ae (hV2_ae.mono fun ω hω ↦ congrArg (· ^ 2) hω)
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (Δ i ω) ^ 2 ∂P :=
        (integral_mono havg_L2.integrable_sq hrhs_avg_int hpt_avg).trans_eq
          (by rw [integral_const_mul, integral_finsetSum Finset.univ
            fun i _ ↦ (hΔ_bound i).1.integrable_sq])
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (cv2Const γ₀ lam η C C_X s C_Y / n) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hΔ_bound i).2)
          (inv_nonneg.mpr hn_pos.le)
    _ = cv2Const γ₀ lam η C C_X s C_Y / n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hn_pos.ne']

end V2Bound

end Papers.arxiv_2402_08543
