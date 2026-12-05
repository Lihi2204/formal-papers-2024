/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Camper, "A Szeg\H{o} Limit Theorem
   for Radially-Compressed Toeplitz Operators", arXiv:2412.00612v1,
   https://arxiv.org/abs/2412.00612. Original paper copyright (c) 2024 Trevor Camper, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Papers.arxiv_2412_00612.AngularTraceLimit

/-!
# Szegő Limit Theorem and Spectral Density (Weyl Law) for Radially-Compressed Toeplitz Operators

This module proves the main theorem of `arXiv:2412.00612v1` (`Theorem 3.4`) and its spectral density
corollary (`Corollary 3.5`):

1. `tendsto_normalized_trace_hermitianMatrixCfc_compressedToeplitz`: for a bounded measurable real
   symbol `σ` on `𝔻(0, R)` with radial limit `σ̃` (and under `w.HasMomentRatioLimit`), for every
   continuous test function `ψ : ℝ → ℂ` on `[inf σ, sup σ]`,
   `(N + 1)⁻¹ tr(ψ(P_N T_σ P_N)) → ∫_0^{2π} ψ(σ̃(θ)) dθ/(2π)` as `N → ∞`.
2. `tendsto_spectralDensity_compressedToeplitz_Ioo` and `_Icc`: the spectral counting ratio
   `(N + 1)⁻¹ #{0 ≤ j ≤ N : α < λ_j^N(σ) < β}` (and `≤` when endpoints satisfy the same
   zero-measure condition) converges to `(haarAddCircle (T := 2 * π)).real {θ | α < σ̃ θ < β}`
   whenever `a ≤ α < β ≤ b` with `α > 0` or `β < 0` and
   `|(σ̃)⁻¹({α, β})| = 0`.

## Main declarations

- `Papers.arxiv_2412_00612.RadialMomentWeight`
  `.tendsto_normalized_trace_hermitianMatrixCfc_compressedToeplitz`: Theorem 3.4.
- `Papers.arxiv_2412_00612.RadialMomentWeight`
  `.tendsto_normalized_trace_hermitianMatrixCfc_compressedToeplitz_of_ne_top`: Theorem 3.4 in the
  finite-radius case `R < ∞` without assuming `HasMomentRatioLimit` separately.
- `Papers.arxiv_2412_00612.RadialMomentWeight.tendsto_spectralDensity_compressedToeplitz_Ioo`:
  Corollary 3.5 of `arXiv:2412.00612v1` (open interval `(α, β)`).
- `Papers.arxiv_2412_00612.RadialMomentWeight.tendsto_spectralDensity_compressedToeplitz_Icc`:
  closed-interval variant `[α, β]` under the endpoint zero-measure hypothesis.

## Source correspondence

- `main.tex` (`arXiv:2412.00612v1`, Section 3: Theorem 3.4 lines
  469–491 and Corollary 3.5 lines 493–513).

## Formalization notes

- In `Corollary 3.5` (`main.tex` line 494), the hypothesis `α > 0` or `β < 0` is used in the proof
  only through `0 ∉ [α, β]` (for continuous cutoffs bounded by `(max |α| |β|)⁻¹`); in fact the
  statement holds for arbitrary `α < β` using cutoffs bounded by `1`. We prove the stronger form
  without restricting `α, β` to `(inf σ, sup σ)` or assuming `0 ∉ [α, β]`.
- In `Theorem 3.4` (`main.tex` line 470), `σ : ℂ → ℝ` is assumed to take values in `[a, b]` on
  `𝔻(0, R)` so that `σ̃ ∈ [a, b]` a.e. and `spec(P_N T_σ P_N) ⊆ [a, b]`.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real Topology InnerProductSpace ComplexConjugate

open AddCircle Filter MeasureTheory Set Matrix

namespace Papers.arxiv_2412_00612

local instance instFactTwoPiPos'''' : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private lemma exists_complex_polynomial_near_of_continuousOn {a b : ℝ} (_hab : a ≤ b)
    {ψ : ℝ → ℂ} (hψ : ContinuousOn ψ (Icc a b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, ∀ x ∈ Icc a b, ‖p.eval (x : ℂ) - ψ x‖ < ε := by
  have hre : ContinuousOn (fun x : ℝ ↦ (ψ x).re) (Icc a b) :=
    Complex.continuous_re.comp_continuousOn hψ
  have him : ContinuousOn (fun x : ℝ ↦ (ψ x).im) (Icc a b) :=
    Complex.continuous_im.comp_continuousOn hψ
  obtain ⟨p₁, hp₁⟩ := exists_polynomial_near_of_continuousOn a b (fun x ↦ (ψ x).re) hre (ε / 2)
    (half_pos hε)
  obtain ⟨p₂, hp₂⟩ := exists_polynomial_near_of_continuousOn a b (fun x ↦ (ψ x).im) him (ε / 2)
    (half_pos hε)
  refine ⟨p₁.map Complex.ofRealHom + Polynomial.C Complex.I * p₂.map Complex.ofRealHom,
    fun x hx ↦ ?_⟩
  have hev : (p₁.map Complex.ofRealHom + Polynomial.C Complex.I * p₂.map Complex.ofRealHom).eval
      (x : ℂ) = (((Polynomial.eval (x : ℝ) p₁ : ℝ) : ℂ) +
        Complex.I * ((Polynomial.eval (x : ℝ) p₂ : ℝ) : ℂ)) := by
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, Polynomial.eval_map,
      show (x : ℂ) = Complex.ofRealHom x from rfl,
      Polynomial.eval₂_hom, Polynomial.eval₂_hom, Complex.ofRealHom_eq_coe,
      Complex.ofRealHom_eq_coe]
  rw [hev]
  have hψx : ψ x = ((ψ x).re : ℂ) + Complex.I * ((ψ x).im : ℂ) := by
    apply Complex.ext <;> simp
  calc
    ‖(((Polynomial.eval (x : ℝ) p₁ : ℝ) : ℂ) +
        Complex.I * ((Polynomial.eval (x : ℝ) p₂ : ℝ) : ℂ)) - ψ x‖
        = ‖(((Polynomial.eval x p₁ - (ψ x).re : ℝ) : ℂ) +
            Complex.I * ((Polynomial.eval x p₂ - (ψ x).im : ℝ) : ℂ))‖ := by
          conv_lhs => rw [hψx]
          congr 1; push_cast; ring
    _ ≤ ‖((Polynomial.eval x p₁ - (ψ x).re : ℝ) : ℂ)‖ +
          ‖Complex.I * ((Polynomial.eval x p₂ - (ψ x).im : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |Polynomial.eval x p₁ - (ψ x).re| + |Polynomial.eval x p₂ - (ψ x).im| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    _ < ε / 2 + ε / 2 := add_lt_add (hp₁ x hx) (hp₂ x hx)
    _ = ε := add_halves ε

private lemma integrable_complex_ofReal_comp_bounded {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℂ} (B : ℝ)
    (hf : Measurable f) (hbdd : ∀ x : X, ‖f x‖ ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable (max B 0)
    (ae_of_all _ fun x ↦ le_trans (hbdd x) (le_max_left B 0))

namespace RadialMomentWeight

variable (w : RadialMomentWeight)

private lemma hasRadialLimit_radialExtend_ae_eq {σ : ℂ → ℝ} {σtilde : AddCircle (2 * π) → ℝ}
    {M : ℝ} (hσ_meas : Measurable σ) (hσtilde_meas : Measurable σtilde)
    (hσ_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → |σ z| ≤ M)
    (hσtilde_bdd : ∀ θ : AddCircle (2 * π), |σtilde θ| ≤ M)
    (hlim : HasRadialLimit w.radius σ σtilde) (k : ℕ) :
    Tendsto (fun N : ℕ ↦
      ((N + 1 : ℝ)⁻¹) • Matrix.trace ((w.compressedToeplitzMatrix σ N) ^ k) -
      ((N + 1 : ℝ)⁻¹) • Matrix.trace ((w.compressedToeplitzMatrix (radialExtend σtilde) N) ^ k))
      atTop (𝓝 0) := by
  by_cases hk : k = 0
  · subst hk
    simp
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hσtilde_bdd 0)
  have hL1 : Tendsto (fun r : ℝ ↦
      ∫ θ : AddCircle (2 * π), |σ (polarEval r θ) - σtilde θ| ∂(haarAddCircle (T := 2 * π)))
      (radialFilter w.radius) (𝓝 0) :=
    tendsto_angular_L1_diff_zero w.radius_pos hσ_meas hσtilde_meas hσ_bdd hσtilde_bdd hlim
  let diffSlice : ℝ → ℂ := fun r ↦
    ((∫ θ : AddCircle (2 * π), |σ (polarEval r θ) - σtilde θ|
      ∂(haarAddCircle (T := 2 * π)) : ℝ) : ℂ)
  have hpolar_prod_meas : Measurable (fun p : ℝ × AddCircle (2 * π) ↦ polarEval p.1 p.2) :=
    (measurable_fst.complex_ofReal).mul
      ((continuous_subtype_val.comp continuous_toCircle).measurable.comp measurable_snd)
  have hdiff_meas : Measurable diffSlice := by
    refine Complex.measurable_ofReal.comp ?_
    refine StronglyMeasurable.measurable ?_
    exact StronglyMeasurable.integral_prod_right'
      (f := fun p : ℝ × AddCircle (2 * π) ↦ |σ (polarEval p.1 p.2) - σtilde p.2|)
      (((hσ_meas.comp hpolar_prod_meas).sub (hσtilde_meas.comp measurable_snd)).norm
        |>.stronglyMeasurable)
  have hdiff_bdd : ∀ r ∈ radialSet w.radius, ‖diffSlice r‖ ≤ M + M := fun r hr ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    calc
      ∫ θ : AddCircle (2 * π), |σ (polarEval r θ) - σtilde θ| ∂(haarAddCircle (T := 2 * π))
          ≤ ∫ _ : AddCircle (2 * π), (M + M) ∂(haarAddCircle (T := 2 * π)) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (integrable_const _) (ae_of_all _ fun θ ↦ ?_)
            have hnorm : ‖polarEval r θ‖ = r := norm_polarEval hr.1.le θ
            calc
              |σ (polarEval r θ) - σtilde θ|
                  ≤ |σ (polarEval r θ)| + |σtilde θ| := abs_sub _ _
              _ ≤ M + M := add_le_add (hσ_bdd _ (by rw [hnorm]; exact hr.2)) (hσtilde_bdd θ)
      _ = M + M := by simp
  have hdiff_lim : Tendsto diffSlice (radialFilter w.radius) (𝓝 0) := by
    have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hL1
    rw [Complex.ofReal_zero] at hcomp
    exact hcomp
  have hces := w.tendsto_cesaro_integral_radialProbMeasure
    hdiff_meas.aestronglyMeasurable hdiff_bdd hdiff_lim
  let C_const : ℝ := (k : ℝ) * M ^ (k - 1)
  have hC_nonneg : 0 ≤ C_const := mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hM_nonneg _)
  have hbound : Tendsto (fun N : ℕ ↦
      C_const * ‖((N + 1 : ℝ)⁻¹) •
        ∑ n ∈ Finset.range (N + 1), ∫ r, diffSlice r ∂(w.radialProbMeasure n)‖)
      atTop (𝓝 0) := by
    simpa using (hces.norm.const_mul C_const)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
  have hN1_pos : (0 : ℝ) < N + 1 := by positivity
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN1_pos.le)]
  have hlem32 := w.norm_trace_compressedToeplitzMatrix_pow_sub_le hM_nonneg
    hσ_meas (measurable_radialExtend hσtilde_meas)
    hσ_bdd (fun z _ ↦ hσtilde_bdd _) N k
  have h_polar : ∀ n : ℕ,
      (∫ z : ℂ, |σ z - radialExtend σtilde z| *
          (‖z‖ ^ (2 * n) / w.moment (2 * n + 1)) ∂w.diskMeasure) =
      (∫ r, diffSlice r ∂(w.radialProbMeasure n)).re := by
    intro n
    have hint_z : Integrable (fun z : ℂ ↦ |σ z - radialExtend σtilde z| *
        (‖z‖ ^ (2 * n) / w.moment (2 * n + 1))) w.diskMeasure := by
      simp_rw [← w.norm_monomialFun_sq n]
      refine Integrable.bdd_mul (c := M + M) (w.integrable_norm_monomialFun_sq n)
        (hσ_meas.sub (measurable_radialExtend hσtilde_meas)).norm.aestronglyMeasurable ?_
      filter_upwards [w.ae_lt_radius_diskMeasure] with z hz
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact le_trans (abs_sub _ _) (add_le_add (hσ_bdd z hz) (hσtilde_bdd _))
    rw [w.integral_diskMeasure_eq_polar hint_z, w.integral_radialProbMeasure n]
    have hcongr : EqOn
        (fun r : ℝ ↦ (r * w.density r) • ∫ θ : AddCircle (2 * π),
          |σ (polarEval r θ) - radialExtend σtilde (polarEval r θ)| *
            (‖polarEval r θ‖ ^ (2 * n) / w.moment (2 * n + 1))
          ∂(haarAddCircle (T := 2 * π)))
        (fun r : ℝ ↦ (w.radialProbDensity n r • diffSlice r).re) (radialSet w.radius) := by
      intro r hr
      have h_in : ∀ θ : AddCircle (2 * π),
          |σ (polarEval r θ) - radialExtend σtilde (polarEval r θ)| *
            (‖polarEval r θ‖ ^ (2 * n) / w.moment (2 * n + 1)) =
          (r ^ (2 * n) / w.moment (2 * n + 1)) * |σ (polarEval r θ) - σtilde θ| := by
        intro θ
        rw [radialExtend_polarEval hr.1 θ σtilde, norm_polarEval hr.1.le, mul_comm]
      simp_rw [h_in, integral_const_mul, smul_eq_mul, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, radialProbDensity_def]
      dsimp only [diffSlice]
      rw [Complex.ofReal_re, show r ^ (2 * n + 1) = r * r ^ (2 * n) by ring]
      ring
    rw [setIntegral_congr_fun (measurableSet_radialSet w.radius) hcongr]
    have hint_dens : IntegrableOn (fun r : ℝ ↦ w.radialProbDensity n r • diffSlice r)
        (radialSet w.radius) volume := by
      have hm : IntegrableOn (fun r : ℝ ↦ diffSlice r * (w.radialProbDensity n r : ℂ))
          (radialSet w.radius) volume :=
        Integrable.bdd_mul (c := M + M) (w.integrableOn_radialProbDensity n).ofReal
          hdiff_meas.aestronglyMeasurable
          (ae_restrict_of_forall_mem (measurableSet_radialSet w.radius) fun r hr ↦ hdiff_bdd r hr)
      refine hm.congr_fun (fun r _ ↦ ?_) (measurableSet_radialSet w.radius)
      rw [Complex.real_smul, mul_comm]
    exact integral_re hint_dens
  have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range (N + 1),
      ∫ z : ℂ, |σ z - radialExtend σtilde z| *
        (‖z‖ ^ (2 * n) / w.moment (2 * n + 1)) ∂w.diskMeasure :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (abs_nonneg _) (div_nonneg (pow_nonneg (norm_nonneg _) _) (w.moment_pos _).le)
  have hsum_re : (∑ n ∈ Finset.range (N + 1),
      (∫ r, diffSlice r ∂(w.radialProbMeasure n)).re) =
      (∑ n ∈ Finset.range (N + 1), ∫ r, diffSlice r ∂(w.radialProbMeasure n)).re := by
    simp [Complex.re_sum]
  have hre_le : (∑ n ∈ Finset.range (N + 1),
      ∫ z : ℂ, |σ z - radialExtend σtilde z| *
        (‖z‖ ^ (2 * n) / w.moment (2 * n + 1)) ∂w.diskMeasure) =
      ((∑ n ∈ Finset.range (N + 1), ∫ r, diffSlice r ∂(w.radialProbMeasure n)).re) := by
    simp_rw [h_polar, hsum_re]
  calc
    (N + 1 : ℝ)⁻¹ * ‖Matrix.trace ((w.compressedToeplitzMatrix σ N) ^ k) -
        Matrix.trace ((w.compressedToeplitzMatrix (radialExtend σtilde) N) ^ k)‖
        ≤ (N + 1 : ℝ)⁻¹ * (C_const *
            ∑ n ∈ Finset.range (N + 1),
              ∫ z : ℂ, |σ z - radialExtend σtilde z| *
                (‖z‖ ^ (2 * n) / w.moment (2 * n + 1)) ∂w.diskMeasure) :=
          mul_le_mul_of_nonneg_left hlem32 (inv_nonneg.mpr hN1_pos.le)
    _ = C_const * ((N + 1 : ℝ)⁻¹ *
          ((∑ n ∈ Finset.range (N + 1),
            ∫ r, diffSlice r ∂(w.radialProbMeasure n)).re)) := by
          rw [hre_le]; ring
    _ ≤ C_const * ((N + 1 : ℝ)⁻¹ *
          ‖∑ n ∈ Finset.range (N + 1), ∫ r, diffSlice r ∂(w.radialProbMeasure n)‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_nonneg
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN1_pos.le)
          exact Complex.re_le_norm _
    _ = C_const * ‖((N + 1 : ℝ)⁻¹) •
          ∑ n ∈ Finset.range (N + 1), ∫ r, diffSlice r ∂(w.radialProbMeasure n)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN1_pos.le)]

private lemma tendsto_normalized_trace_compressedToeplitzMatrix_pow
    (hmom : w.HasMomentRatioLimit)
    {σ : ℂ → ℝ} {σtilde : AddCircle (2 * π) → ℝ} {M : ℝ}
    (hσ_meas : Measurable σ) (hσtilde_meas : Measurable σtilde)
    (hσ_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → |σ z| ≤ M)
    (hσtilde_bdd : ∀ θ : AddCircle (2 * π), |σtilde θ| ≤ M)
    (hlim : HasRadialLimit w.radius σ σtilde) (k : ℕ) :
    Tendsto (fun N : ℕ ↦
      ((N + 1 : ℝ)⁻¹) • Matrix.trace ((w.compressedToeplitzMatrix σ N) ^ k))
      atTop
      (𝓝 (∫ θ : AddCircle (2 * π), (σtilde θ : ℂ) ^ k ∂(haarAddCircle (T := 2 * π)))) := by
  have hdiff := w.hasRadialLimit_radialExtend_ae_eq hσ_meas hσtilde_meas hσ_bdd hσtilde_bdd hlim k
  have hang := w.tendsto_normalized_trace_compressedToeplitzMatrix_radialExtend_pow
    hmom hσtilde_meas hσtilde_bdd k
  simpa using hdiff.add hang

private lemma tendsto_normalized_trace_compressedToeplitzMatrix_poly
    (hmom : w.HasMomentRatioLimit)
    {σ : ℂ → ℝ} {σtilde : AddCircle (2 * π) → ℝ} {M : ℝ}
    (hσ_meas : Measurable σ) (hσtilde_meas : Measurable σtilde)
    (hσ_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → |σ z| ≤ M)
    (hσtilde_bdd : ∀ θ : AddCircle (2 * π), |σtilde θ| ≤ M)
    (hlim : HasRadialLimit w.radius σ σtilde) (p : Polynomial ℂ) :
    Tendsto (fun N : ℕ ↦
      ((N + 1 : ℝ)⁻¹) • Matrix.trace
        (hermitianMatrixCfc (w.isHermitian_compressedToeplitzMatrix σ N)
          (fun r ↦ p.eval (r : ℂ))))
      atTop
      (𝓝 (∫ θ : AddCircle (2 * π), p.eval (σtilde θ : ℂ) ∂(haarAddCircle (T := 2 * π)))) := by
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hσtilde_bdd 0)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hp_int : Integrable (fun θ : AddCircle (2 * π) ↦ p.eval (σtilde θ : ℂ))
        (haarAddCircle (T := 2 * π)) := by
      let B : ℝ := ∑ k ∈ p.support, ‖p.coeff k‖ * (max M 1) ^ k
      refine integrable_complex_ofReal_comp_bounded B ?_ (fun θ ↦ ?_)
      · exact p.continuous.measurable.comp (Complex.measurable_ofReal.comp hσtilde_meas)
      · rw [Polynomial.eval_eq_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (le_trans (hσtilde_bdd θ) (le_max_left M 1)) k)
          (norm_nonneg _)
    have hq_int : Integrable (fun θ : AddCircle (2 * π) ↦ q.eval (σtilde θ : ℂ))
        (haarAddCircle (T := 2 * π)) := by
      let B : ℝ := ∑ k ∈ q.support, ‖q.coeff k‖ * (max M 1) ^ k
      refine integrable_complex_ofReal_comp_bounded B ?_ (fun θ ↦ ?_)
      · exact q.continuous.measurable.comp (Complex.measurable_ofReal.comp hσtilde_meas)
      · rw [Polynomial.eval_eq_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (le_trans (hσtilde_bdd θ) (le_max_left M 1)) k)
          (norm_nonneg _)
    simp_rw [Polynomial.eval_add, hermitianMatrixCfc_add, Matrix.trace_add, smul_add]
    rw [integral_add hp_int hq_int]
    exact hp.add hq
  | monomial k c =>
    simp_rw [Polynomial.eval_monomial, hermitianMatrixCfc_smul, hermitianMatrixCfc_pow,
      Matrix.trace_smul, smul_comm ((_ : ℝ)⁻¹) c, integral_const_mul]
    exact (w.tendsto_normalized_trace_compressedToeplitzMatrix_pow hmom hσ_meas hσtilde_meas
      hσ_bdd hσtilde_bdd hlim k).const_mul c

/-- Theorem 3.4 of `arXiv:2412.00612`: for a radial moment weight `w` satisfying
`HasMomentRatioLimit`, a measurable symbol `σ : ℂ → ℝ` satisfying `a ≤ σ z ≤ b` on `𝔻(0, R)` with
radial limit `σ̃ : AddCircle (2 * π) → ℝ`, and any `ψ : ℝ → ℂ` continuous on `[a, b]`,
`lim_{N → ∞} (N + 1)⁻¹ tr(ψ(P_N T_σ P_N)) = ∫_0^{2π} ψ(σ̃(θ)) dθ/(2π)`. -/
theorem tendsto_normalized_trace_hermitianMatrixCfc_compressedToeplitz
    (hmom : w.HasMomentRatioLimit)
    {σ : ℂ → ℝ} {σtilde : AddCircle (2 * π) → ℝ} {a b : ℝ}
    (hσ_meas : Measurable σ) (hσtilde_meas : Measurable σtilde)
    (hσ_Icc : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → σ z ∈ Icc a b)
    (hσtilde_Icc : ∀ θ : AddCircle (2 * π), σtilde θ ∈ Icc a b)
    (hlim : HasRadialLimit w.radius σ σtilde)
    {ψ : ℝ → ℂ} (hψ : ContinuousOn ψ (Icc a b)) :
    Tendsto (fun N : ℕ ↦
      ((N + 1 : ℝ)⁻¹) • Matrix.trace
        (hermitianMatrixCfc (w.isHermitian_compressedToeplitzMatrix σ N) ψ))
      atTop
      (𝓝 (∫ θ : AddCircle (2 * π), ψ (σtilde θ) ∂(haarAddCircle (T := 2 * π)))) := by
  have hab : a ≤ b := (hσtilde_Icc 0).1.trans (hσtilde_Icc 0).2
  let M : ℝ := max |a| |b|
  have hσ_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → |σ z| ≤ M := fun z hz ↦ by
    obtain ⟨ha, hb⟩ := hσ_Icc z hz
    exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  have hσtilde_bdd : ∀ θ : AddCircle (2 * π), |σtilde θ| ≤ M := fun θ ↦ by
    obtain ⟨ha, hb⟩ := hσtilde_Icc θ
    exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  have hψ_bdd : ∃ C : ℝ, ∀ x ∈ Icc a b, ‖ψ x‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
    exact ⟨C, hC⟩
  obtain ⟨Cψ, hCψ⟩ := hψ_bdd
  have hψ_meas : Measurable (fun θ : AddCircle (2 * π) ↦ ψ (σtilde θ)) := by
    let clamp : ℝ → ℝ := fun x ↦ max a (min b x)
    have hclamp_mem : ∀ x : ℝ, clamp x ∈ Icc a b := fun x ↦
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have hψ_cont : Continuous (ψ ∘ clamp) := hψ.comp_continuous hclamp_cont hclamp_mem
    have heq : (fun θ : AddCircle (2 * π) ↦ ψ (σtilde θ)) =
        fun θ ↦ (ψ ∘ clamp) (σtilde θ) := by
      ext θ
      have hθ := hσtilde_Icc θ
      simp [clamp, min_eq_right hθ.2, max_eq_right hθ.1]
    rw [heq]
    exact hψ_cont.measurable.comp hσtilde_meas
  have hψ_int : Integrable (fun θ : AddCircle (2 * π) ↦ ψ (σtilde θ))
      (haarAddCircle (T := 2 * π)) :=
    integrable_complex_ofReal_comp_bounded Cψ hψ_meas fun θ ↦ hCψ _ (hσtilde_Icc θ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_complex_polynomial_near_of_continuousOn hab hψ (ε / 3) (by positivity)
  have hp_lim := w.tendsto_normalized_trace_compressedToeplitzMatrix_poly hmom
    hσ_meas hσtilde_meas hσ_bdd hσtilde_bdd hlim p
  rw [Metric.tendsto_atTop] at hp_lim
  obtain ⟨N₀, hN₀⟩ := hp_lim (ε / 3) (by positivity)
  let intP : ℂ := ∫ θ : AddCircle (2 * π), p.eval (σtilde θ : ℂ) ∂(haarAddCircle (T := 2 * π))
  let intΨ : ℂ := ∫ θ : AddCircle (2 * π), ψ (σtilde θ) ∂(haarAddCircle (T := 2 * π))
  have hp_int : Integrable (fun θ : AddCircle (2 * π) ↦ p.eval (σtilde θ : ℂ))
      (haarAddCircle (T := 2 * π)) := by
    refine integrable_complex_ofReal_comp_bounded (ε / 3 + Cψ)
      (p.continuous.measurable.comp (Complex.measurable_ofReal.comp hσtilde_meas)) fun θ ↦ ?_
    calc
      ‖p.eval (σtilde θ : ℂ)‖
          ≤ ‖p.eval (σtilde θ : ℂ) - ψ (σtilde θ)‖ + ‖ψ (σtilde θ)‖ := norm_le_norm_sub_add _ _
      _ ≤ ε / 3 + Cψ := add_le_add (hp _ (hσtilde_Icc θ)).le (hCψ _ (hσtilde_Icc θ))
  have hint_diff : ‖intP - intΨ‖ ≤ ε / 3 := by
    dsimp only [intP, intΨ]
    rw [← integral_sub hp_int hψ_int]
    calc
      ‖∫ θ : AddCircle (2 * π), (p.eval (σtilde θ : ℂ) - ψ (σtilde θ))
          ∂(haarAddCircle (T := 2 * π))‖
          ≤ ∫ θ : AddCircle (2 * π), ‖p.eval (σtilde θ : ℂ) - ψ (σtilde θ)‖
              ∂(haarAddCircle (T := 2 * π)) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : AddCircle (2 * π), (ε / 3) ∂(haarAddCircle (T := 2 * π)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const _) (ae_of_all _ fun θ ↦ (hp _ (hσtilde_Icc θ)).le)
      _ = ε / 3 := by simp
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN1_pos : (0 : ℝ) < N + 1 := by positivity
  let hA := w.isHermitian_compressedToeplitzMatrix σ N
  let trΨ : ℂ := ((N + 1 : ℝ)⁻¹) • Matrix.trace (hermitianMatrixCfc hA ψ)
  let trP : ℂ := ((N + 1 : ℝ)⁻¹) • Matrix.trace (hermitianMatrixCfc hA (fun r ↦ p.eval (r : ℂ)))
  have hmat_diff : ‖trΨ - trP‖ ≤ ε / 3 := by
    dsimp only [trΨ, trP]
    rw [← smul_sub, ← Matrix.trace_sub, ← hermitianMatrixCfc_sub,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN1_pos.le)]
    have hlem33 := norm_trace_hermitianMatrixCfc_le_of_bdd hA
      (fun r ↦ ψ r - p.eval (r : ℂ)) (B := ε / 3) fun i ↦ by
        have heig := w.eigenvalues_compressedToeplitzMatrix_mem_Icc hσ_meas hσ_Icc N i
        rw [norm_sub_rev]
        exact (hp (hA.eigenvalues i) heig).le
    rw [Fintype.card_fin] at hlem33
    calc
      (N + 1 : ℝ)⁻¹ * ‖Matrix.trace (hermitianMatrixCfc hA (fun r ↦ ψ r - p.eval (r : ℂ)))‖
          ≤ (N + 1 : ℝ)⁻¹ * (((N + 1 : ℕ) : ℝ) * (ε / 3)) :=
            mul_le_mul_of_nonneg_left hlem33 (inv_nonneg.mpr hN1_pos.le)
      _ = ε / 3 := by
            push_cast
            rw [← mul_assoc, inv_mul_cancel₀ hN1_pos.ne', one_mul]
  rw [dist_eq_norm]
  change ‖trΨ - intΨ‖ < ε
  calc
    ‖trΨ - intΨ‖ ≤ ‖trΨ - trP‖ + ‖trP - intΨ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖trΨ - trP‖ + (‖trP - intP‖ + ‖intP - intΨ‖) :=
        add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
    _ < ε / 3 + (ε / 3 + ε / 3) := by
        refine add_lt_add_of_le_of_lt hmat_diff ?_
        exact add_lt_add_of_lt_of_le (by simpa [dist_eq_norm, trP, intP] using hN₀ N hN) hint_diff
    _ = ε := by ring

/-- Theorem 3.4 of `arXiv:2412.00612` in the finite-radius case `R < ∞`, where
`HasMomentRatioLimit` holds automatically by Proposition 2.2 (Part 2). -/
theorem tendsto_normalized_trace_hermitianMatrixCfc_compressedToeplitz_of_ne_top
    (htop : w.radius ≠ ⊤)
    {σ : ℂ → ℝ} {σtilde : AddCircle (2 * π) → ℝ} {a b : ℝ}
    (hσ_meas : Measurable σ) (hσtilde_meas : Measurable σtilde)
    (hσ_Icc : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → σ z ∈ Icc a b)
    (hσtilde_Icc : ∀ θ : AddCircle (2 * π), σtilde θ ∈ Icc a b)
    (hlim : HasRadialLimit w.radius σ σtilde)
    {ψ : ℝ → ℂ} (hψ : ContinuousOn ψ (Icc a b)) :
    Tendsto (fun N : ℕ ↦
      ((N + 1 : ℝ)⁻¹) • Matrix.trace
        (hermitianMatrixCfc (w.isHermitian_compressedToeplitzMatrix σ N) ψ))
      atTop
      (𝓝 (∫ θ : AddCircle (2 * π), ψ (σtilde θ) ∂(haarAddCircle (T := 2 * π)))) :=
  w.tendsto_normalized_trace_hermitianMatrixCfc_compressedToeplitz
    (w.hasMomentRatioLimit_of_ne_top htop) hσ_meas hσtilde_meas hσ_Icc hσtilde_Icc hlim hψ

private def upperTent (x₀ δ x : ℝ) : ℝ :=
  if x ≤ x₀ - δ then 0
  else if x ≤ x₀ then (x - (x₀ - δ)) / δ
  else 1

private def lowerTent (x₀ δ x : ℝ) : ℝ :=
  if x ≤ x₀ then 0
  else if x ≤ x₀ + δ then (x - x₀) / δ
  else 1

private def bumpUpper (α β δ x : ℝ) : ℝ :=
  min (upperTent α δ x) (upperTent (-β) δ (-x))

private def bumpLower (α β δ x : ℝ) : ℝ :=
  min (lowerTent α δ x) (lowerTent (-β) δ (-x))

private lemma continuous_upperTent {x₀ δ : ℝ} (hδ : 0 < δ) : Continuous (upperTent x₀ δ) := by
  have heq : upperTent x₀ δ = fun x : ℝ ↦ max 0 (min 1 ((x - (x₀ - δ)) / δ)) := by
    ext x
    unfold upperTent
    split_ifs with h1 h2
    · have : (x - (x₀ - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      rw [min_eq_right (le_trans this zero_le_one), max_eq_left this]
    · have h0 : 0 ≤ (x - (x₀ - δ)) / δ := div_nonneg (by linarith) hδ.le
      have hle1 : (x - (x₀ - δ)) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
      rw [min_eq_right hle1, max_eq_right h0]
    · have h1' : 1 ≤ (x - (x₀ - δ)) / δ := (one_le_div hδ).mpr (by linarith)
      rw [min_eq_left h1', max_eq_right zero_le_one]
  rw [heq]
  fun_prop

private lemma continuous_lowerTent {x₀ δ : ℝ} (hδ : 0 < δ) : Continuous (lowerTent x₀ δ) := by
  have heq : lowerTent x₀ δ = fun x : ℝ ↦ max 0 (min 1 ((x - x₀) / δ)) := by
    ext x
    unfold lowerTent
    split_ifs with h1 h2
    · have : (x - x₀) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      rw [min_eq_right (le_trans this zero_le_one), max_eq_left this]
    · have h0 : 0 ≤ (x - x₀) / δ := div_nonneg (by linarith) hδ.le
      have hle1 : (x - x₀) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
      rw [min_eq_right hle1, max_eq_right h0]
    · have h1' : 1 ≤ (x - x₀) / δ := (one_le_div hδ).mpr (by linarith)
      rw [min_eq_left h1', max_eq_right zero_le_one]
  rw [heq]
  fun_prop

private lemma continuous_bumpUpper {α β δ : ℝ} (hδ : 0 < δ) : Continuous (bumpUpper α β δ) :=
  (continuous_upperTent hδ).min ((continuous_upperTent hδ).comp continuous_neg)

private lemma continuous_bumpLower {α β δ : ℝ} (hδ : 0 < δ) : Continuous (bumpLower α β δ) :=
  (continuous_lowerTent hδ).min ((continuous_lowerTent hδ).comp continuous_neg)

private lemma bumpLower_bounds {α β δ : ℝ} (hδ : 0 < δ) (_hαβ : α + 2 * δ < β) (x : ℝ) :
    0 ≤ bumpLower α β δ x ∧
    bumpLower α β δ x ≤ (Ioo α β).indicator (1 : ℝ → ℝ) x ∧
    bumpLower α β δ x ≤ (Icc α β).indicator (1 : ℝ → ℝ) x := by
  have hu1 : ∀ t, 0 ≤ lowerTent α δ t ∧ lowerTent α δ t ≤ 1 := fun t ↦ by
    unfold lowerTent; split_ifs with h1 h2
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨div_nonneg (by linarith) hδ.le, (div_le_one hδ).mpr (by linarith)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hu2 : ∀ t, 0 ≤ lowerTent (-β) δ (-t) ∧ lowerTent (-β) δ (-t) ≤ 1 := fun t ↦ by
    unfold lowerTent; split_ifs with h1 h2
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨div_nonneg (by linarith) hδ.le, (div_le_one hδ).mpr (by linarith)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hnonneg : 0 ≤ bumpLower α β δ x := le_min (hu1 x).1 (hu2 x).1
  have hle1 : bumpLower α β δ x ≤ 1 := le_trans (min_le_left _ _) (hu1 x).2
  have hind : bumpLower α β δ x ≤ (Ioo α β).indicator (1 : ℝ → ℝ) x := by
    by_cases hx : x ∈ Ioo α β
    · rw [indicator_of_mem hx]; exact hle1
    · rw [indicator_of_notMem hx]
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
      rcases hx with hxa | hbx
      · have h0 : lowerTent α δ x = 0 := by unfold lowerTent; simp [hxa]
        exact le_trans (min_le_left _ _) h0.le
      · have h0 : lowerTent (-β) δ (-x) = 0 := by unfold lowerTent; simp [neg_le_neg hbx]
        exact le_trans (min_le_right _ _) h0.le
  refine ⟨hnonneg, hind, le_trans hind (indicator_le_indicator_of_subset Ioo_subset_Icc_self
    (fun _ ↦ zero_le_one) x)⟩

private lemma bumpUpper_bounds {α β δ : ℝ} (hδ : 0 < δ) (_hαβ : α < β) (x : ℝ) :
    (Icc α β).indicator (1 : ℝ → ℝ) x ≤ bumpUpper α β δ x ∧
    (Ioo α β).indicator (1 : ℝ → ℝ) x ≤ bumpUpper α β δ x ∧
    bumpUpper α β δ x ≤ 1 := by
  have hu1 : ∀ t, 0 ≤ upperTent α δ t ∧ upperTent α δ t ≤ 1 := fun t ↦ by
    unfold upperTent; split_ifs with h1 h2
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨div_nonneg (by linarith) hδ.le, (div_le_one hδ).mpr (by linarith)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hu2 : ∀ t, 0 ≤ upperTent (-β) δ (-t) ∧ upperTent (-β) δ (-t) ≤ 1 := fun t ↦ by
    unfold upperTent; split_ifs with h1 h2
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨div_nonneg (by linarith) hδ.le, (div_le_one hδ).mpr (by linarith)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hle1 : bumpUpper α β δ x ≤ 1 := le_trans (min_le_left _ _) (hu1 x).2
  have hnonneg : 0 ≤ bumpUpper α β δ x := le_min (hu1 x).1 (hu2 x).1
  have hind : (Icc α β).indicator (1 : ℝ → ℝ) x ≤ bumpUpper α β δ x := by
    by_cases hx : x ∈ Icc α β
    · rw [indicator_of_mem hx]
      have h1 : upperTent α δ x = 1 := by
        unfold upperTent; split_ifs with h1 h2
        · linarith [hx.1]
        · have hxa : x = α := le_antisymm h2 hx.1
          subst hxa; simp [div_self hδ.ne']
        · rfl
      have h2 : upperTent (-β) δ (-x) = 1 := by
        unfold upperTent; split_ifs with h1 h2
        · linarith [hx.2]
        · have hxb : x = β := le_antisymm hx.2 (by linarith)
          subst hxb; simp [div_self hδ.ne']
        · rfl
      simp [bumpUpper, h1, h2]
    · rw [indicator_of_notMem hx]
      exact hnonneg
  exact ⟨hind, le_trans (indicator_le_indicator_of_subset Ioo_subset_Icc_self
    (fun _ ↦ zero_le_one) x) hind, hle1⟩

private lemma bumpUpper_sub_bumpLower_le {α β δ : ℝ} (hδ : 0 < δ) (hαβ : α + 2 * δ < β) (x : ℝ) :
    bumpUpper α β δ x - bumpLower α β δ x ≤
      (Icc (α - δ) (α + δ)).indicator (1 : ℝ → ℝ) x +
      (Icc (β - δ) (β + δ)).indicator (1 : ℝ → ℝ) x := by
  have hbL := bumpLower_bounds hδ hαβ x
  have hbU := bumpUpper_bounds hδ (show α < β by linarith) x
  have hdiff_le1 : bumpUpper α β δ x - bumpLower α β δ x ≤ 1 := by linarith [hbU.2.2, hbL.1]
  have hrhs_nonneg : 0 ≤ (Icc (α - δ) (α + δ)).indicator (1 : ℝ → ℝ) x +
      (Icc (β - δ) (β + δ)).indicator (1 : ℝ → ℝ) x :=
    add_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  by_cases h1 : x ∈ Icc (α - δ) (α + δ)
  · rw [indicator_of_mem h1]; simp only [Pi.one_apply]
    linarith [indicator_nonneg (s := Icc (β - δ) (β + δ))
      (f := (1 : ℝ → ℝ)) (fun _ _ ↦ zero_le_one) x]
  by_cases h2 : x ∈ Icc (β - δ) (β + δ)
  · rw [indicator_of_mem h2]; simp only [Pi.one_apply]
    linarith [indicator_nonneg (s := Icc (α - δ) (α + δ))
      (f := (1 : ℝ → ℝ)) (fun _ _ ↦ zero_le_one) x]
  have hzero : bumpUpper α β δ x - bumpLower α β δ x ≤ 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at h1 h2
    rcases h1 with hlt_a | hgt_a
    · have hu0 : upperTent α δ x = 0 := by unfold upperTent; simp [hlt_a.le]
      have hbu0 : bumpUpper α β δ x ≤ 0 := le_trans (min_le_left _ _) hu0.le
      linarith [hbL.1]
    · rcases h2 with hlt_b | hgt_b
      · have hl1 : lowerTent α δ x = 1 := by
          unfold lowerTent; split_ifs with ha hb <;> linarith
        have hl2 : lowerTent (-β) δ (-x) = 1 := by
          unfold lowerTent; split_ifs with ha hb <;> linarith
        have hbl1 : bumpLower α β δ x = 1 := by simp [bumpLower, hl1, hl2]
        linarith [hbU.2.2]
      · have hu0 : upperTent (-β) δ (-x) = 0 := by
          unfold upperTent; simp [show -x ≤ -β - δ by linarith]
        have hbu0 : bumpUpper α β δ x ≤ 0 := le_trans (min_le_right _ _) hu0.le
        linarith [hbL.1]
  exact le_trans hzero hrhs_nonneg

private lemma spectralDensity_aux
    (hmom : w.HasMomentRatioLimit)
    {σ : ℂ → ℝ} {σtilde : AddCircle (2 * π) → ℝ} {a b α β : ℝ}
    (hσ_meas : Measurable σ) (hσtilde_meas : Measurable σtilde)
    (hσ_Icc : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → σ z ∈ Icc a b)
    (hσtilde_Icc : ∀ θ : AddCircle (2 * π), σtilde θ ∈ Icc a b)
    (hlim : HasRadialLimit w.radius σ σtilde)
    (hαβ : α < β)
    (hnull_α : (haarAddCircle (T := 2 * π)).real {θ : AddCircle (2 * π) | σtilde θ = α} = 0)
    (hnull_β : (haarAddCircle (T := 2 * π)).real {θ : AddCircle (2 * π) | σtilde θ = β} = 0) :
    Tendsto (fun N : ℕ ↦
      ((Finset.univ.filter fun j : Fin (N + 1) ↦
        α < (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ∧
        (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j < β).card : ℝ) /
      ((N : ℝ) + 1))
      atTop
      (𝓝 ((haarAddCircle (T := 2 * π)).real
        {θ : AddCircle (2 * π) | α < σtilde θ ∧ σtilde θ < β})) ∧
    Tendsto (fun N : ℕ ↦
      ((Finset.univ.filter fun j : Fin (N + 1) ↦
        α ≤ (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ∧
        (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ≤ β).card : ℝ) /
      ((N : ℝ) + 1))
      atTop
      (𝓝 ((haarAddCircle (T := 2 * π)).real
        {θ : AddCircle (2 * π) | α ≤ σtilde θ ∧ σtilde θ ≤ β})) := by
  let μ := haarAddCircle (T := 2 * π)
  let S_open : Set (AddCircle (2 * π)) := {θ | α < σtilde θ ∧ σtilde θ < β}
  let S_closed : Set (AddCircle (2 * π)) := {θ | α ≤ σtilde θ ∧ σtilde θ ≤ β}
  have hS_open_meas : MeasurableSet S_open :=
    (measurableSet_lt measurable_const hσtilde_meas).inter
      (measurableSet_lt hσtilde_meas measurable_const)
  have hS_closed_meas : MeasurableSet S_closed :=
    (measurableSet_le measurable_const hσtilde_meas).inter
      (measurableSet_le hσtilde_meas measurable_const)
  have hnull_closed : μ.real S_closed = μ.real S_open := by
    have hsub : S_open ⊆ S_closed := fun θ h ↦ ⟨h.1.le, h.2.le⟩
    have hdiff_sub : S_closed \ S_open ⊆ {θ | σtilde θ = α} ∪ {θ | σtilde θ = β} := by
      intro θ hθ
      rcases hθ with ⟨⟨h1, h2⟩, hnot⟩
      by_cases ha : σtilde θ = α
      · exact Or.inl ha
      · right
        have hlt1 : α < σtilde θ := lt_of_le_of_ne h1 (Ne.symm ha)
        by_contra hb
        exact hnot ⟨hlt1, lt_of_le_of_ne h2 hb⟩
    have hzero_diff : μ.real (S_closed \ S_open) = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      calc
        μ.real (S_closed \ S_open)
            ≤ μ.real ({θ | σtilde θ = α} ∪ {θ | σtilde θ = β}) :=
              measureReal_mono hdiff_sub
        _ ≤ μ.real {θ | σtilde θ = α} + μ.real {θ | σtilde θ = β} := measureReal_union_le _ _
        _ = 0 := by rw [hnull_α, hnull_β, add_zero]
    have hdiff_eq := measureReal_sdiff hsub hS_open_meas (measure_ne_top μ S_closed)
    linarith
  have hnull_band : ∀ γ : ℝ,
      μ.real {θ : AddCircle (2 * π) | σtilde θ = γ} = 0 →
      Tendsto (fun k : ℕ ↦
        μ.real {θ : AddCircle (2 * π) |
          γ - 1 / ((k : ℝ) + 1) ≤ σtilde θ ∧ σtilde θ ≤ γ + 1 / ((k : ℝ) + 1)})
        atTop (𝓝 0) := by
    intro γ hγ
    let A : ℕ → Set (AddCircle (2 * π)) := fun k ↦
      {θ | γ - 1 / ((k : ℝ) + 1) ≤ σtilde θ ∧ σtilde θ ≤ γ + 1 / ((k : ℝ) + 1)}
    have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
      (measurableSet_le measurable_const hσtilde_meas).inter
        (measurableSet_le hσtilde_meas measurable_const)
    have hA_anti : Antitone A := fun m n hmn θ hθ ↦ by
      have hk : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
        gcongr
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hA_inter : ⋂ k : ℕ, A k = {θ | σtilde θ = γ} := by
      ext θ
      simp only [mem_iInter, A, mem_ofPred_eq]
      constructor
      · intro h
        have hle : σtilde θ ≤ γ := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          linarith [(h k).2]
        have hge : γ ≤ σtilde θ := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          linarith [(h k).1]
        exact le_antisymm hle hge
      · intro h k
        have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
        exact ⟨by linarith, by linarith⟩
    have hten := tendsto_measure_iInter_atTop (fun k ↦ (hA_meas k).nullMeasurableSet)
      hA_anti ⟨0, measure_ne_top μ _⟩
    rw [hA_inter] at hten
    have hten_real : Tendsto (fun k : ℕ ↦ (μ (A k)).toReal) atTop
        (𝓝 (μ {θ | σtilde θ = γ}).toReal) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hten
    have hγ' : (μ {θ | σtilde θ = γ}).toReal = 0 := hγ
    rw [hγ'] at hten_real
    exact hten_real
  have hkey : ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      μ.real S_open - ε ≤
        ((Finset.univ.filter fun j : Fin (N + 1) ↦
          α < (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ∧
          (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j < β).card : ℝ) /
        ((N : ℝ) + 1) ∧
      ((Finset.univ.filter fun j : Fin (N + 1) ↦
          α ≤ (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ∧
          (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ≤ β).card : ℝ) /
        ((N : ℝ) + 1) ≤
        μ.real S_closed + ε := by
    intro ε hε
    have hband_a := (Metric.tendsto_atTop.mp (hnull_band α hnull_α)) (ε / 4) (by positivity)
    have hband_b := (Metric.tendsto_atTop.mp (hnull_band β hnull_β)) (ε / 4) (by positivity)
    obtain ⟨ka, hka⟩ := hband_a
    obtain ⟨kb, hkb⟩ := hband_b
    obtain ⟨kc, hkc⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (β - α) / 4 by linarith)
    let k : ℕ := max (max ka kb) kc
    let δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < (β - α) / 4 := by
      have h1 : δ ≤ 1 / ((kc : ℝ) + 1) := by
        dsimp [δ]
        gcongr
        exact le_max_right _ _
      exact lt_of_le_of_lt h1 hkc
    have hαβ_δ : α + 2 * δ < β := by linarith
    have hband_a_small : μ.real {θ | α - δ ≤ σtilde θ ∧ σtilde θ ≤ α + δ} < ε / 4 := by
      have hsub : {θ : AddCircle (2 * π) | α - δ ≤ σtilde θ ∧ σtilde θ ≤ α + δ} ⊆
          {θ | α - 1 / ((ka : ℝ) + 1) ≤ σtilde θ ∧ σtilde θ ≤ α + 1 / ((ka : ℝ) + 1)} := by
        intro θ hθ
        have hle : δ ≤ 1 / ((ka : ℝ) + 1) := by
          dsimp [δ]
          gcongr
          exact le_trans (le_max_left _ _) (le_max_left _ _)
        exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have h0 := hka ka le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h0
      exact lt_of_le_of_lt (measureReal_mono hsub) h0
    have hband_b_small : μ.real {θ | β - δ ≤ σtilde θ ∧ σtilde θ ≤ β + δ} < ε / 4 := by
      have hsub : {θ : AddCircle (2 * π) | β - δ ≤ σtilde θ ∧ σtilde θ ≤ β + δ} ⊆
          {θ | β - 1 / ((kb : ℝ) + 1) ≤ σtilde θ ∧ σtilde θ ≤ β + 1 / ((kb : ℝ) + 1)} := by
        intro θ hθ
        have hle : δ ≤ 1 / ((kb : ℝ) + 1) := by
          dsimp [δ]
          gcongr
          exact le_trans (le_max_right _ _) (le_max_left _ _)
        exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have h0 := hkb kb le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h0
      exact lt_of_le_of_lt (measureReal_mono hsub) h0
    have hlimL := w.tendsto_normalized_trace_hermitianMatrixCfc_compressedToeplitz hmom
      hσ_meas hσtilde_meas hσ_Icc hσtilde_Icc hlim
      (ψ := fun x ↦ (bumpLower α β δ x : ℂ))
      (Complex.continuous_ofReal.comp (continuous_bumpLower hδ_pos)).continuousOn
    have hlimU := w.tendsto_normalized_trace_hermitianMatrixCfc_compressedToeplitz hmom
      hσ_meas hσtilde_meas hσ_Icc hσtilde_Icc hlim
      (ψ := fun x ↦ (bumpUpper α β δ x : ℂ))
      (Complex.continuous_ofReal.comp (continuous_bumpUpper hδ_pos)).continuousOn
    rw [Metric.tendsto_atTop] at hlimL hlimU
    obtain ⟨NL, hNL⟩ := hlimL (ε / 2) (half_pos hε)
    obtain ⟨NU, hNU⟩ := hlimU (ε / 2) (half_pos hε)
    refine ⟨max NL NU, fun N hN ↦ ?_⟩
    have hNL_N := hNL N (le_trans (le_max_left _ _) hN)
    have hNU_N := hNU N (le_trans (le_max_right _ _) hN)
    have hN1_pos : (0 : ℝ) < N + 1 := by positivity
    let hA := w.isHermitian_compressedToeplitzMatrix σ N
    have htrL_re : (((N + 1 : ℝ)⁻¹) • Matrix.trace
          (hermitianMatrixCfc hA (fun x ↦ (bumpLower α β δ x : ℂ)))).re =
        (∑ j : Fin (N + 1), bumpLower α β δ (hA.eigenvalues j)) / ((N : ℝ) + 1) := by
      rw [trace_hermitianMatrixCfc, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      simp only [Complex.ofReal_re]
      ring
    have htrU_re : (((N + 1 : ℝ)⁻¹) • Matrix.trace
          (hermitianMatrixCfc hA (fun x ↦ (bumpUpper α β δ x : ℂ)))).re =
        (∑ j : Fin (N + 1), bumpUpper α β δ (hA.eigenvalues j)) / ((N : ℝ) + 1) := by
      rw [trace_hermitianMatrixCfc, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      simp only [Complex.ofReal_re]
      ring
    have hintL_re : (∫ θ : AddCircle (2 * π), (bumpLower α β δ (σtilde θ) : ℂ) ∂μ).re =
        ∫ θ : AddCircle (2 * π), bumpLower α β δ (σtilde θ) ∂μ := by
      rw [integral_complex_ofReal, Complex.ofReal_re]
    have hintU_re : (∫ θ : AddCircle (2 * π), (bumpUpper α β δ (σtilde θ) : ℂ) ∂μ).re =
        ∫ θ : AddCircle (2 * π), bumpUpper α β δ (σtilde θ) ∂μ := by
      rw [integral_complex_ofReal, Complex.ofReal_re]
    have hL_close : |(∑ j : Fin (N + 1), bumpLower α β δ (hA.eigenvalues j)) / ((N : ℝ) + 1) -
        ∫ θ : AddCircle (2 * π), bumpLower α β δ (σtilde θ) ∂μ| < ε / 2 := by
      have h1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) (by simpa [dist_eq_norm] using hNL_N)
      rw [Complex.sub_re] at h1
      have h1' : |(((N + 1 : ℝ)⁻¹) • Matrix.trace
          (hermitianMatrixCfc hA (fun x ↦ (bumpLower α β δ x : ℂ)))).re -
          (∫ θ : AddCircle (2 * π), (bumpLower α β δ (σtilde θ) : ℂ) ∂μ).re| < ε / 2 := by
        simpa [Complex.real_smul] using h1
      rwa [htrL_re, hintL_re] at h1'
    have hU_close : |(∑ j : Fin (N + 1), bumpUpper α β δ (hA.eigenvalues j)) / ((N : ℝ) + 1) -
        ∫ θ : AddCircle (2 * π), bumpUpper α β δ (σtilde θ) ∂μ| < ε / 2 := by
      have h1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) (by simpa [dist_eq_norm] using hNU_N)
      rw [Complex.sub_re] at h1
      have h1' : |(((N + 1 : ℝ)⁻¹) • Matrix.trace
          (hermitianMatrixCfc hA (fun x ↦ (bumpUpper α β δ x : ℂ)))).re -
          (∫ θ : AddCircle (2 * π), (bumpUpper α β δ (σtilde θ) : ℂ) ∂μ).re| < ε / 2 := by
        simpa [Complex.real_smul] using h1
      rwa [htrU_re, hintU_re] at h1'
    have hL_int : Integrable (fun θ : AddCircle (2 * π) ↦ bumpLower α β δ (σtilde θ)) μ :=
      Integrable.of_bound
        ((continuous_bumpLower hδ_pos).measurable.comp hσtilde_meas).aestronglyMeasurable 1
        (ae_of_all _ fun θ ↦ by
          have hb := bumpLower_bounds hδ_pos hαβ_δ (σtilde θ)
          rw [Real.norm_of_nonneg hb.1]
          exact le_trans hb.2.1 (by by_cases h : σtilde θ ∈ Ioo α β <;> simp [h]))
    have hU_int : Integrable (fun θ : AddCircle (2 * π) ↦ bumpUpper α β δ (σtilde θ)) μ :=
      Integrable.of_bound
        ((continuous_bumpUpper hδ_pos).measurable.comp hσtilde_meas).aestronglyMeasurable 1
        (ae_of_all _ fun θ ↦ by
          have hb := bumpUpper_bounds hδ_pos hαβ (σtilde θ)
          have hnn : 0 ≤ bumpUpper α β δ (σtilde θ) :=
            le_trans (indicator_nonneg (fun _ _ ↦ zero_le_one) _) hb.1
          rw [Real.norm_of_nonneg hnn]
          exact hb.2.2)
    have hS_open_eq : μ.real S_open = ∫ θ : AddCircle (2 * π),
        (Ioo α β).indicator (1 : ℝ → ℝ) (σtilde θ) ∂μ := by
      rw [← integral_indicator_one hS_open_meas]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      by_cases hθ : θ ∈ S_open
      · have hmem : σtilde θ ∈ Ioo α β := hθ
        simp [hθ, hmem]
      · have hnot : σtilde θ ∉ Ioo α β := hθ
        simp [hθ, hnot]
    have hS_closed_eq : μ.real S_closed = ∫ θ : AddCircle (2 * π),
        (Icc α β).indicator (1 : ℝ → ℝ) (σtilde θ) ∂μ := by
      rw [← integral_indicator_one hS_closed_meas]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      by_cases hθ : θ ∈ S_closed
      · have hmem : σtilde θ ∈ Icc α β := hθ
        simp [hθ, hmem]
      · have hnot : σtilde θ ∉ Icc α β := hθ
        simp [hθ, hnot]
    have hBa_meas : MeasurableSet {θ : AddCircle (2 * π) | α - δ ≤ σtilde θ ∧ σtilde θ ≤ α + δ} :=
      (measurableSet_le measurable_const hσtilde_meas).inter
        (measurableSet_le hσtilde_meas measurable_const)
    have hBb_meas : MeasurableSet {θ : AddCircle (2 * π) | β - δ ≤ σtilde θ ∧ σtilde θ ≤ β + δ} :=
      (measurableSet_le measurable_const hσtilde_meas).inter
        (measurableSet_le hσtilde_meas measurable_const)
    have hBa_eq : (fun θ : AddCircle (2 * π) ↦
        (Icc (α - δ) (α + δ)).indicator (1 : ℝ → ℝ) (σtilde θ)) =
        ({θ : AddCircle (2 * π) | α - δ ≤ σtilde θ ∧ σtilde θ ≤ α + δ}.indicator
          (1 : AddCircle (2 * π) → ℝ)) := by
      ext θ
      by_cases hθ : α - δ ≤ σtilde θ ∧ σtilde θ ≤ α + δ
      · rw [indicator_of_mem (show σtilde θ ∈ Icc (α - δ) (α + δ) from hθ),
          indicator_of_mem (show θ ∈ {θ | α - δ ≤ σtilde θ ∧ σtilde θ ≤ α + δ} from hθ)]
        rfl
      · rw [indicator_of_notMem (show σtilde θ ∉ Icc (α - δ) (α + δ) from hθ),
          indicator_of_notMem (show θ ∉ {θ | α - δ ≤ σtilde θ ∧ σtilde θ ≤ α + δ} from hθ)]
    have hBb_eq : (fun θ : AddCircle (2 * π) ↦
        (Icc (β - δ) (β + δ)).indicator (1 : ℝ → ℝ) (σtilde θ)) =
        ({θ : AddCircle (2 * π) | β - δ ≤ σtilde θ ∧ σtilde θ ≤ β + δ}.indicator
          (1 : AddCircle (2 * π) → ℝ)) := by
      ext θ
      by_cases hθ : β - δ ≤ σtilde θ ∧ σtilde θ ≤ β + δ
      · rw [indicator_of_mem (show σtilde θ ∈ Icc (β - δ) (β + δ) from hθ),
          indicator_of_mem (show θ ∈ {θ | β - δ ≤ σtilde θ ∧ σtilde θ ≤ β + δ} from hθ)]
        rfl
      · rw [indicator_of_notMem (show σtilde θ ∉ Icc (β - δ) (β + δ) from hθ),
          indicator_of_notMem (show θ ∉ {θ | β - δ ≤ σtilde θ ∧ σtilde θ ≤ β + δ} from hθ)]
    have hBa_int : Integrable (fun θ : AddCircle (2 * π) ↦
        (Icc (α - δ) (α + δ)).indicator (1 : ℝ → ℝ) (σtilde θ)) μ := by
      rw [hBa_eq]
      exact (integrableOn_const (by simp)).integrable_indicator hBa_meas
    have hBb_int : Integrable (fun θ : AddCircle (2 * π) ↦
        (Icc (β - δ) (β + δ)).indicator (1 : ℝ → ℝ) (σtilde θ)) μ := by
      rw [hBb_eq]
      exact (integrableOn_const (by simp)).integrable_indicator hBb_meas
    have h_diff_int : ∫ θ : AddCircle (2 * π),
        (bumpUpper α β δ (σtilde θ) - bumpLower α β δ (σtilde θ)) ∂μ < ε / 2 := by
      calc
        ∫ θ : AddCircle (2 * π),
            (bumpUpper α β δ (σtilde θ) - bumpLower α β δ (σtilde θ)) ∂μ
            ≤ ∫ θ : AddCircle (2 * π),
                ((Icc (α - δ) (α + δ)).indicator (1 : ℝ → ℝ) (σtilde θ) +
                (Icc (β - δ) (β + δ)).indicator (1 : ℝ → ℝ) (σtilde θ)) ∂μ :=
              integral_mono (hU_int.sub hL_int) (hBa_int.add hBb_int)
                (fun θ ↦ bumpUpper_sub_bumpLower_le hδ_pos hαβ_δ (σtilde θ))
        _ = μ.real {θ | α - δ ≤ σtilde θ ∧ σtilde θ ≤ α + δ} +
              μ.real {θ | β - δ ≤ σtilde θ ∧ σtilde θ ≤ β + δ} := by
              rw [integral_add hBa_int hBb_int, hBa_eq, hBb_eq,
                integral_indicator_one hBa_meas, integral_indicator_one hBb_meas]
        _ < ε / 4 + ε / 4 := add_lt_add hband_a_small hband_b_small
        _ = ε / 2 := by ring
    have h_int_L_ge : μ.real S_open - ε / 2 <
        ∫ θ : AddCircle (2 * π), bumpLower α β δ (σtilde θ) ∂μ := by
      have hS_open_int : Integrable (fun θ : AddCircle (2 * π) ↦
          (Ioo α β).indicator (1 : ℝ → ℝ) (σtilde θ)) μ := by
        have h1 : Integrable (S_open.indicator (1 : AddCircle (2 * π) → ℝ)) μ :=
          (integrableOn_const (by simp)).integrable_indicator hS_open_meas
        refine h1.congr (ae_of_all _ fun θ ↦ ?_)
        by_cases hθ : θ ∈ S_open
        · have hmem : σtilde θ ∈ Ioo α β := hθ
          simp [hθ, hmem]
        · have hnot : σtilde θ ∉ Ioo α β := hθ
          simp [hθ, hnot]
      have hle_U : μ.real S_open ≤ ∫ θ : AddCircle (2 * π), bumpUpper α β δ (σtilde θ) ∂μ := by
        rw [hS_open_eq]
        exact integral_mono hS_open_int hU_int
          fun θ ↦ (bumpUpper_bounds hδ_pos hαβ (σtilde θ)).2.1
      rw [integral_sub hU_int hL_int] at h_diff_int
      linarith
    have h_int_U_le : ∫ θ : AddCircle (2 * π), bumpUpper α β δ (σtilde θ) ∂μ <
        μ.real S_closed + ε / 2 := by
      have hS_closed_int : Integrable (fun θ : AddCircle (2 * π) ↦
          (Icc α β).indicator (1 : ℝ → ℝ) (σtilde θ)) μ := by
        have h1 : Integrable (S_closed.indicator (1 : AddCircle (2 * π) → ℝ)) μ :=
          (integrableOn_const (by simp)).integrable_indicator hS_closed_meas
        refine h1.congr (ae_of_all _ fun θ ↦ ?_)
        by_cases hθ : θ ∈ S_closed
        · have hmem : σtilde θ ∈ Icc α β := hθ
          simp [hθ, hmem]
        · have hnot : σtilde θ ∉ Icc α β := hθ
          simp [hθ, hnot]
      have hge_L : ∫ θ : AddCircle (2 * π), bumpLower α β δ (σtilde θ) ∂μ ≤ μ.real S_closed := by
        rw [hS_closed_eq]
        exact integral_mono hL_int hS_closed_int
          fun θ ↦ (bumpLower_bounds hδ_pos hαβ_δ (σtilde θ)).2.2
      rw [integral_sub hU_int hL_int] at h_diff_int
      linarith
    have hsum_L_le_open :
        (∑ j : Fin (N + 1), bumpLower α β δ (hA.eigenvalues j)) / ((N : ℝ) + 1) ≤
          ((Finset.univ.filter fun j : Fin (N + 1) ↦
            α < hA.eigenvalues j ∧ hA.eigenvalues j < β).card : ℝ) / ((N : ℝ) + 1) := by
      refine div_le_div_of_nonneg_right ?_ hN1_pos.le
      have : ((Finset.univ.filter fun j : Fin (N + 1) ↦
            α < hA.eigenvalues j ∧ hA.eigenvalues j < β).card : ℝ) =
          ∑ j : Fin (N + 1), (Ioo α β).indicator (1 : ℝ → ℝ) (hA.eigenvalues j) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : α < hA.eigenvalues j ∧ hA.eigenvalues j < β
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim,
            indicator_of_mem (show hA.eigenvalues j ∈ Ioo α β from hj),
            Pi.one_apply, Nat.cast_one]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim,
            indicator_of_notMem (show hA.eigenvalues j ∉ Ioo α β from hj),
            Nat.cast_zero]
      rw [this]
      exact Finset.sum_le_sum fun j _ ↦ (bumpLower_bounds hδ_pos hαβ_δ (hA.eigenvalues j)).2.1
    have hsum_closed_le_U :
        ((Finset.univ.filter fun j : Fin (N + 1) ↦
            α ≤ hA.eigenvalues j ∧ hA.eigenvalues j ≤ β).card : ℝ) / ((N : ℝ) + 1) ≤
          (∑ j : Fin (N + 1), bumpUpper α β δ (hA.eigenvalues j)) / ((N : ℝ) + 1) := by
      refine div_le_div_of_nonneg_right ?_ hN1_pos.le
      have : ((Finset.univ.filter fun j : Fin (N + 1) ↦
            α ≤ hA.eigenvalues j ∧ hA.eigenvalues j ≤ β).card : ℝ) =
          ∑ j : Fin (N + 1), (Icc α β).indicator (1 : ℝ → ℝ) (hA.eigenvalues j) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : α ≤ hA.eigenvalues j ∧ hA.eigenvalues j ≤ β
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim,
            indicator_of_mem (show hA.eigenvalues j ∈ Icc α β from hj),
            Pi.one_apply, Nat.cast_one]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim,
            indicator_of_notMem (show hA.eigenvalues j ∉ Icc α β from hj),
            Nat.cast_zero]
      rw [this]
      exact Finset.sum_le_sum fun j _ ↦ (bumpUpper_bounds hδ_pos hαβ (hA.eigenvalues j)).1
    have hL_ge := (abs_lt.mp hL_close).1
    have hU_le := (abs_lt.mp hU_close).2
    refine ⟨?_, ?_⟩
    · linarith
    · linarith
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hkey (ε / 2) (half_pos hε)
    refine ⟨N₁, fun N hN ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hN₁ N hN
    have hle_closed :
        ((Finset.univ.filter fun j : Fin (N + 1) ↦
          α < (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ∧
          (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j < β).card : ℝ) /
        ((N : ℝ) + 1) ≤
        ((Finset.univ.filter fun j : Fin (N + 1) ↦
          α ≤ (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ∧
          (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ≤ β).card : ℝ) /
        ((N : ℝ) + 1) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact Nat.cast_le.mpr (Finset.card_le_card fun j hj ↦ by
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, hj.2.1.le, hj.2.2.le⟩)
    rw [Real.dist_eq, abs_lt]
    rw [hnull_closed] at h2
    exact ⟨by linarith, by linarith⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hkey (ε / 2) (half_pos hε)
    refine ⟨N₁, fun N hN ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hN₁ N hN
    have hge_open :
        ((Finset.univ.filter fun j : Fin (N + 1) ↦
          α < (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ∧
          (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j < β).card : ℝ) /
        ((N : ℝ) + 1) ≤
        ((Finset.univ.filter fun j : Fin (N + 1) ↦
          α ≤ (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ∧
          (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ≤ β).card : ℝ) /
        ((N : ℝ) + 1) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact Nat.cast_le.mpr (Finset.card_le_card fun j hj ↦ by
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, hj.2.1.le, hj.2.2.le⟩)
    rw [Real.dist_eq, abs_lt]
    rw [← hnull_closed] at h1
    exact ⟨by linarith, by linarith⟩

/-- Corollary 3.5 of `arXiv:2412.00612`: spectral density (Weyl law) on open intervals `(α, β)`
for a radially-compressed Toeplitz operator with bounded measurable symbol `σ : ℂ → ℝ` having
radial limit `σ̃` (assuming `|(σ̃)⁻¹({α, β})| = 0` and `α < β`; holds even without restricting
`α, β` to `(inf σ, sup σ)` or requiring `0 ∉ [α, β]`). -/
theorem tendsto_spectralDensity_compressedToeplitz_Ioo
    (hmom : w.HasMomentRatioLimit)
    {σ : ℂ → ℝ} {σtilde : AddCircle (2 * π) → ℝ} {a b α β : ℝ}
    (hσ_meas : Measurable σ) (hσtilde_meas : Measurable σtilde)
    (hσ_Icc : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → σ z ∈ Icc a b)
    (hσtilde_Icc : ∀ θ : AddCircle (2 * π), σtilde θ ∈ Icc a b)
    (hlim : HasRadialLimit w.radius σ σtilde)
    (hαβ : α < β)
    (hnull_α : (haarAddCircle (T := 2 * π)).real {θ : AddCircle (2 * π) | σtilde θ = α} = 0)
    (hnull_β : (haarAddCircle (T := 2 * π)).real {θ : AddCircle (2 * π) | σtilde θ = β} = 0) :
    Tendsto (fun N : ℕ ↦
      ((Finset.univ.filter fun j : Fin (N + 1) ↦
        α < (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ∧
        (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j < β).card : ℝ) /
      ((N : ℝ) + 1))
      atTop
      (𝓝 ((haarAddCircle (T := 2 * π)).real
        {θ : AddCircle (2 * π) | α < σtilde θ ∧ σtilde θ < β})) :=
  (w.spectralDensity_aux hmom hσ_meas hσtilde_meas hσ_Icc hσtilde_Icc hlim hαβ
    hnull_α hnull_β).1

/-- Closed-interval spectral density formula `[α, β]` under the endpoint zero-measure condition
`(haarAddCircle (T := 2 * π)).real {θ | σtilde θ = α} = 0` and `= β`. -/
theorem tendsto_spectralDensity_compressedToeplitz_Icc
    (hmom : w.HasMomentRatioLimit)
    {σ : ℂ → ℝ} {σtilde : AddCircle (2 * π) → ℝ} {a b α β : ℝ}
    (hσ_meas : Measurable σ) (hσtilde_meas : Measurable σtilde)
    (hσ_Icc : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → σ z ∈ Icc a b)
    (hσtilde_Icc : ∀ θ : AddCircle (2 * π), σtilde θ ∈ Icc a b)
    (hlim : HasRadialLimit w.radius σ σtilde)
    (hαβ : α < β)
    (hnull_α : (haarAddCircle (T := 2 * π)).real {θ : AddCircle (2 * π) | σtilde θ = α} = 0)
    (hnull_β : (haarAddCircle (T := 2 * π)).real {θ : AddCircle (2 * π) | σtilde θ = β} = 0) :
    Tendsto (fun N : ℕ ↦
      ((Finset.univ.filter fun j : Fin (N + 1) ↦
        α ≤ (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ∧
        (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ≤ β).card : ℝ) /
      ((N : ℝ) + 1))
      atTop
      (𝓝 ((haarAddCircle (T := 2 * π)).real
        {θ : AddCircle (2 * π) | α ≤ σtilde θ ∧ σtilde θ ≤ β})) :=
  (w.spectralDensity_aux hmom hσ_meas hσtilde_meas hσ_Icc hσtilde_Icc hlim hαβ
    hnull_α hnull_β).2

end RadialMomentWeight

end Papers.arxiv_2412_00612
