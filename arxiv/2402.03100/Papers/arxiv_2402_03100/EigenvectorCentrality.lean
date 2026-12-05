module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Bezborodov, Tyll Krueger, Cornelia
   Pokalyuk, Piotr Szymański, Aurélien Velleret, "Inter-city infections and the role of size
   heterogeneity in containment strategies", arXiv:2402.03100 (v1),
   https://arxiv.org/abs/2402.03100v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03100.Defs
public import Papers.arxiv_2402_03100.SpectralAnalysis

/-!
# Eigenvector Centrality, Log-Linearity, and Threshold Invariance

This module formalizes the city-size eigenvector centrality decomposition `h_0 = f_O + f_I`,
log-linear scaling slopes under proportional containment `(P)` and uniform containment `(U)`, and
exact invariance of eigenvectors, quasi-stationary eigenmeasures, and centrality profiles under
positive containment-threshold and `k_B` rescalings for `arXiv:2402.03100v1`.

## Main declarations

* `Papers.arxiv_2402_03100.centralityOutside`, `Papers.arxiv_2402_03100.centralityInside`
* `Papers.arxiv_2402_03100.leadingEigenfunction_eq_centralityOutside_add_centralityInside`
* `Papers.arxiv_2402_03100.centrality_log_linear_proportionalThreshold`
* `Papers.arxiv_2402_03100.centrality_log_linear_uniformThreshold`
* `Papers.arxiv_2402_03100.centrality_invariant_proportionalThreshold`
* `Papers.arxiv_2402_03100.centrality_invariant_uniformThreshold`

## Source correspondence

* `arXiv:2402.03100v1`, `JTB_Supplementary_material.tex`: `\label{sec_eig_cent}`, `\label{hAhB}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_03100

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal Topology

noncomputable section

private lemma ae_pos_of_Iic_zero' {β : Measure ℝ} (hβ : β (Set.Iic 0) = 0) : ∀ᵐ y ∂β, 0 < y := by
  rw [ae_iff]; convert hβ using 2; ext y; exact not_lt

private lemma rpow_div_self_pos' {x : ℝ} (hx : 0 < x) (c a : ℝ) :
    c / x * x ^ a = c * x ^ (a - 1) := by
  conv_lhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add hx, Real.rpow_one]
  field_simp [hx.ne']

private lemma integral_pos_on_Ioi' {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) {w : ℝ → ℝ} (hw : ∀ y > 0, 0 < w y) (hi : Integrable w β) :
    0 < ∫ y, w y ∂β := by
  rw [integral_pos_iff_support_of_nonneg_ae
    ((ae_pos_of_Iic_zero' hβ).mono fun y hy ↦ (hw y hy).le) hi]
  have hs : (Function.support w : Set ℝ) =ᵐ[β] Set.univ :=
    ae_eq_univ.mpr ((ae_pos_of_Iic_zero' hβ).mono fun y hy ↦ Function.mem_support.mpr (hw y hy).ne')
  rw [measure_congr hs, measure_univ]; exact zero_lt_one

private lemma cityMoment_pos' {β : Measure ℝ} [IsProbabilityMeasure β] (hβ : β (Set.Iic 0) = 0)
    {γ : ℝ} (hγ : Integrable (fun y ↦ y ^ γ) β) : 0 < cityMoment β γ := by
  rw [cityMoment_def]; exact integral_pos_on_Ioi' hβ (fun _ hy ↦ Real.rpow_pos_of_pos hy γ) hγ

private lemma isProb_fwdMeasure' {β : Measure ℝ} [IsProbabilityMeasure β] (hβ : β (Set.Iic 0) = 0)
    {a b : ℝ} (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (m : InfectionMode) : IsProbabilityMeasure (fwdMeasure β a b m) := by
  have hp : ∀ {γ : ℝ}, Integrable (fun y ↦ y ^ γ) β → IsProbabilityMeasure (β.powerBias γ) :=
    fun hγ ↦ by
      have hZ := Measure.lintegral_powerBiasWeight_eq_of_integrable
        ((ae_pos_of_Iic_zero' hβ).mono fun _ hy ↦ hy.le) hγ
      exact Measure.isProbabilityMeasure_powerBias
        (by rw [hZ, ← cityMoment_def]; exact ENNReal.ofReal_pos.mpr (cityMoment_pos' hβ hγ))
        (by rw [hZ]; exact ENNReal.ofReal_ne_top)
  cases m
  · rw [fwdMeasure_inside, fwdInsideMeasure_def]; exact hp hb
  · rw [fwdMeasure_outside, fwdOutsideMeasure_def]; exact hp ha

private lemma fwdMeasure_Iic_zero' {β : Measure ℝ} (hβ : β (Set.Iic 0) = 0) (a b : ℝ)
    (m : InfectionMode) : fwdMeasure β a b m (Set.Iic 0) = 0 := by
  cases m <;> simp [fwdMeasure_inside, fwdMeasure_outside, fwdInsideMeasure_def,
    fwdOutsideMeasure_def, Measure.powerBias_def, Measure.weighted_absolutelyContinuous hβ]

/-- Outside eigenvector centrality component `f_O(x) = (h_0^O / \lambda_0) K_O(x)`. -/
def centralityOutside (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ) (x : ℝ) : ℝ :=
  (h0Vec (transmissionMatrix K ν) .outside / dominantEigenvalue (transmissionMatrix K ν)) *
    K .outside x

@[simp] lemma centralityOutside_apply (K : InfectionMode → ℝ → ℝ)
    (ν : InfectionMode → Measure ℝ) (x : ℝ) : centralityOutside K ν x =
      (h0Vec (transmissionMatrix K ν) .outside / dominantEigenvalue (transmissionMatrix K ν)) *
        K .outside x := by rfl

/-- Inside eigenvector centrality component `f_I(x) = (h_0^I / \lambda_0) K_I(x)`. -/
def centralityInside (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ) (x : ℝ) : ℝ :=
  (h0Vec (transmissionMatrix K ν) .inside / dominantEigenvalue (transmissionMatrix K ν)) *
    K .inside x

@[simp] lemma centralityInside_apply (K : InfectionMode → ℝ → ℝ)
    (ν : InfectionMode → Measure ℝ) (x : ℝ) : centralityInside K ν x =
      (h0Vec (transmissionMatrix K ν) .inside / dominantEigenvalue (transmissionMatrix K ν)) *
        K .inside x := by rfl

/-- Additive decomposition `h_0(x) = f_O(x) + f_I(x)` of eigenvector centrality. -/
theorem leadingEigenfunction_eq_centralityOutside_add_centralityInside
    (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ) (x : ℝ) :
    leadingEigenfunction K ν x = centralityOutside K ν x + centralityInside K ν x := by
  simp only [leadingEigenfunction_apply, centralityOutside_apply, centralityInside_apply]; ring

private lemma centrality_log_linear_of_rpow {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) {kB : ℝ} (hkB : 0 < kB) {L : ℝ → ℝ} (hL : ∀ y > 0, 0 < L y)
    {a b sO sI : ℝ} (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (hab : Integrable (fun y ↦ L y * y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ L y * y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ L y * y ^ (2 * a - 1)) β) {x : ℝ} (hx : 0 < x)
    (hKO : fwdRate kB L a b β .outside x = fwdRate kB L a b β .outside 1 * x ^ sO)
    (hKI : fwdRate kB L a b β .inside x = fwdRate kB L a b β .inside 1 * x ^ sI) :
    let K := fwdRate kB L a b β; let ν := fwdMeasure β a b
    0 < centralityOutside K ν x ∧ 0 < centralityInside K ν x ∧
      Real.log (centralityOutside K ν x) = Real.log (centralityOutside K ν 1) + sO * Real.log x ∧
      Real.log (centralityInside K ν x) = Real.log (centralityInside K ν 1) + sI * Real.log x := by
  let K := fwdRate kB L a b β; let ν := fwdMeasure β a b
  have hW := transmissionMatrix_fwd_pos hβ hkB hL ha hb hab h2b h2a
  have hdiag := (transmissionMatrix_fwd_entries hβ kB L a b ha hb hab h2b h2a).2.2.2.1
  rcases h0Vec_spec hdiag (hW .inside .outside) (hW .outside .inside) with ⟨hh_pos, -, -⟩
  have hdom_pos := (dominantEigenvalue_pos_and_spectralRadius hW hdiag).1
  have hcO : 0 < centralityOutside K ν 1 := by
    simp only [centralityOutside_apply, K, fwdRate_outside, fwdOutsideRate_apply, Real.one_rpow,
      mul_one]
    exact mul_pos (div_pos (hh_pos .outside) hdom_pos)
      (mul_pos (mul_pos hkB (hL 1 zero_lt_one)) (cityMoment_pos' hβ ha))
  have hcI : 0 < centralityInside K ν 1 := by
    simp only [centralityInside_apply, K, fwdRate_inside, fwdInsideRate_apply, div_one,
      Real.one_rpow, mul_one]
    exact mul_pos (div_pos (hh_pos .inside) hdom_pos)
      (mul_pos (mul_pos hkB (hL 1 zero_lt_one)) (cityMoment_pos' hβ hb))
  have hOx : centralityOutside K ν x = centralityOutside K ν 1 * x ^ sO := by
    simp only [centralityOutside_apply, K, hKO]; ring
  have hIx : centralityInside K ν x = centralityInside K ν 1 * x ^ sI := by
    simp only [centralityInside_apply, K, hKI]; ring
  exact ⟨by rw [hOx]; exact mul_pos hcO (Real.rpow_pos_of_pos hx _),
    by rw [hIx]; exact mul_pos hcI (Real.rpow_pos_of_pos hx _),
    by rw [hOx, Real.log_mul hcO.ne' (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx],
    by rw [hIx, Real.log_mul hcI.ne' (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx]⟩

/-- Log-linearity of `centralityOutside` (slope `1 + b`) and `centralityInside` (slope `a`) in
`Real.log x` on `x > 0` under `proportionalThreshold pVee`. -/
theorem centrality_log_linear_proportionalThreshold {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) {kB pVee : ℝ} (hkB : 0 < kB) (hpVee : 0 < pVee) {a b : ℝ}
    (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (hab : Integrable (fun y ↦ proportionalThreshold pVee y * y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ proportionalThreshold pVee y * y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ proportionalThreshold pVee y * y ^ (2 * a - 1)) β) {x : ℝ}
    (hx : 0 < x) : let K := fwdRate kB (proportionalThreshold pVee) a b β; let ν := fwdMeasure β a b
    0 < centralityOutside K ν x ∧ 0 < centralityInside K ν x ∧
      Real.log (centralityOutside K ν x) =
        Real.log (centralityOutside K ν 1) + (1 + b) * Real.log x ∧
      Real.log (centralityInside K ν x) = Real.log (centralityInside K ν 1) + a * Real.log x :=
  centrality_log_linear_of_rpow (L := proportionalThreshold pVee) hβ hkB
    (fun _ hy ↦ by rw [proportionalThreshold_apply]; exact mul_pos hpVee hy) ha hb hab h2b h2a hx
    (by simp only [fwdRate_outside, fwdOutsideRate_apply, proportionalThreshold_apply, mul_one,
          Real.one_rpow, Real.rpow_add hx, Real.rpow_one]; ring)
    (by simp only [fwdRate_inside, fwdInsideRate_apply, proportionalThreshold_apply, mul_one,
          div_one, Real.one_rpow, mul_div_cancel_right₀ pVee hx.ne']; ring)

/-- Log-linearity of `centralityOutside` (slope `b`) and `centralityInside` (slope `a - 1`) in
`Real.log x` on `x > 0` under `uniformThreshold lVee`. -/
theorem centrality_log_linear_uniformThreshold {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) {kB lVee : ℝ} (hkB : 0 < kB) (hlVee : 0 < lVee) {a b : ℝ}
    (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (hab : Integrable (fun y ↦ uniformThreshold lVee y * y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ uniformThreshold lVee y * y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ uniformThreshold lVee y * y ^ (2 * a - 1)) β) {x : ℝ}
    (hx : 0 < x) : let K := fwdRate kB (uniformThreshold lVee) a b β; let ν := fwdMeasure β a b
    0 < centralityOutside K ν x ∧ 0 < centralityInside K ν x ∧
      Real.log (centralityOutside K ν x) = Real.log (centralityOutside K ν 1) + b * Real.log x ∧
      Real.log (centralityInside K ν x) =
        Real.log (centralityInside K ν 1) + (a - 1) * Real.log x :=
  centrality_log_linear_of_rpow (L := uniformThreshold lVee) hβ hkB
    (fun _ _ ↦ by rw [uniformThreshold_apply]; exact hlVee) ha hb hab h2b h2a hx
    (by simp only [fwdRate_outside, fwdOutsideRate_apply, uniformThreshold_apply,
          Real.one_rpow, mul_one]; ring)
    (by simp only [fwdRate_inside, fwdInsideRate_apply, uniformThreshold_apply, div_one,
          Real.one_rpow, mul_one, mul_assoc kB (lVee / x) (x ^ a), rpow_div_self_pos' hx lVee a]
        ring)

private def SpectralCentralityEq (K₁ K₂ : InfectionMode → ℝ → ℝ)
    (ν : InfectionMode → Measure ℝ) : Prop :=
  h0Vec (transmissionMatrix K₁ ν) = h0Vec (transmissionMatrix K₂ ν) ∧
    q0Vec (transmissionMatrix K₁ ν) = q0Vec (transmissionMatrix K₂ ν) ∧
    leadingEigenmeasure K₁ ν = leadingEigenmeasure K₂ ν ∧
    centralityOutside K₁ ν = centralityOutside K₂ ν ∧
    centralityInside K₁ ν = centralityInside K₂ ν ∧
    leadingEigenfunction K₁ ν = leadingEigenfunction K₂ ν

private lemma centrality_invariant_smul_threshold {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) (a b : ℝ) (L₀ : ℝ → ℝ) (hL₀ : ∀ y > 0, 0 < L₀ y)
    (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (hab : Integrable (fun y ↦ L₀ y * y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ L₀ y * y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ L₀ y * y ^ (2 * a - 1)) β)
    {kB₁ c₁ kB₂ c₂ : ℝ} (hkB₁ : 0 < kB₁) (hc₁ : 0 < c₁) (hkB₂ : 0 < kB₂) (hc₂ : 0 < c₂) :
    let K₁ := fwdRate kB₁ (fun x ↦ c₁ * L₀ x) a b β
    let K₂ := fwdRate kB₂ (fun x ↦ c₂ * L₀ x) a b β; let ν := fwdMeasure β a b
    IsProbabilityMeasure (leadingEigenmeasure K₁ ν) ∧
      (∀ x > 0, 0 < centralityOutside K₁ ν x ∧ 0 < centralityInside K₁ ν x) ∧
      SpectralCentralityEq K₁ K₂ ν := by
  let K₀ := fwdRate 1 L₀ a b β; let ν := fwdMeasure β a b; let W := transmissionMatrix K₀ ν
  let K₁ := fwdRate kB₁ (fun x ↦ c₁ * L₀ x) a b β
  let L₁ : ℝ → ℝ := fun x ↦ c₁ * L₀ x
  have hL₁ : ∀ y > 0, 0 < L₁ y := fun y hy ↦ mul_pos hc₁ (hL₀ y hy)
  have hab₁ : Integrable (fun y ↦ L₁ y * y ^ (a + b)) β := by
    simpa [L₁, mul_assoc] using hab.const_mul c₁
  have h2b₁ : Integrable (fun y ↦ L₁ y * y ^ (1 + 2 * b)) β := by
    simpa [L₁, mul_assoc] using h2b.const_mul c₁
  have h2a₁ : Integrable (fun y ↦ L₁ y * y ^ (2 * a - 1)) β := by
    simpa [L₁, mul_assoc] using h2a.const_mul c₁
  have : ∀ m, IsProbabilityMeasure (ν m) := isProb_fwdMeasure' hβ ha hb
  have hKi₁ := integrable_fwdRate_fwdMeasure hβ kB₁ ha hb hab₁ h2b₁ h2a₁
  have hW₁ := transmissionMatrix_fwd_pos hβ hkB₁ hL₁ ha hb hab₁ h2b₁ h2a₁
  have hdiag₁ := (transmissionMatrix_fwd_entries hβ kB₁ L₁ a b ha hb hab₁ h2b₁ h2a₁).2.2.2.1
  have hKp₁ : ∀ {y : ℝ}, 0 < y → ∀ m, 0 < K₁ m y := fun {y} hy m ↦ by
    dsimp only [K₁]; cases m
    · rw [fwdRate_inside, fwdInsideRate_apply]
      exact mul_pos (mul_pos (mul_pos hkB₁ (div_pos (hL₁ y hy) hy))
        (Real.rpow_pos_of_pos hy a)) (cityMoment_pos' hβ hb)
    · rw [fwdRate_outside, fwdOutsideRate_apply]
      exact mul_pos (mul_pos (mul_pos hkB₁ (hL₁ y hy))
        (Real.rpow_pos_of_pos hy b)) (cityMoment_pos' hβ ha)
  have hprob₁ : IsProbabilityMeasure (leadingEigenmeasure K₁ ν) :=
    (leadingEigenmeasure_spec (fun m₁ m₂ ↦ (ae_pos_of_Iic_zero'
      (fwdMeasure_Iic_zero' hβ a b m₁)).mono fun _ hy ↦ (hKp₁ hy m₂).le) hKi₁ hW₁ hdiag₁).1
  have hpos₁ : ∀ x > 0, 0 < centralityOutside K₁ ν x ∧ 0 < centralityInside K₁ ν x := fun x hx ↦ by
    rcases h0Vec_spec hdiag₁ (hW₁ .inside .outside) (hW₁ .outside .inside) with ⟨hh_pos, -, -⟩
    have hdom_pos := (dominantEigenvalue_pos_and_spectralRadius hW₁ hdiag₁).1
    exact ⟨mul_pos (div_pos (hh_pos .outside) hdom_pos) (hKp₁ hx .outside),
      mul_pos (div_pos (hh_pos .inside) hdom_pos) (hKp₁ hx .inside)⟩
  have smul_eq : ∀ {kB c : ℝ}, 0 < kB → 0 < c →
      SpectralCentralityEq (fwdRate kB (fun x ↦ c * L₀ x) a b β) K₀ ν := by
    intro kB c hkB hc; let s := kB * c; have hs : 0 < s := mul_pos hkB hc
    have hK : fwdRate kB (fun x ↦ c * L₀ x) a b β = fun m x ↦ s * K₀ m x := by
      ext m x; dsimp only [K₀, s]; cases m <;> simp only [fwdRate_inside, fwdRate_outside,
        fwdInsideRate_apply, fwdOutsideRate_apply, one_mul, mul_div_assoc] <;> ring
    have hW' : transmissionMatrix (fun m x ↦ s * K₀ m x) ν = s • W := by
      ext m₁ m₂; simp [W, transmissionMatrix_apply, integral_const_mul]
    have hdom' : dominantEigenvalue (s • W) = s * dominantEigenvalue W := by
      rw [dominantEigenvalue_def, dominantEigenvalue_def]
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [show (s * W .inside .inside - s * W .outside .outside) ^ 2 / 4 +
          s * W .inside .outside * (s * W .outside .inside) =
          s ^ 2 * ((W .inside .inside - W .outside .outside) ^ 2 / 4 +
            W .inside .outside * W .outside .inside) by ring,
        Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]; ring
    have hss := (Real.sqrt_pos.mpr hs).ne'
    have hh0 : h0Vec (s • W) = h0Vec W := by
      ext m; cases m <;> simp only [h0Vec_inside, h0Vec_outside, Matrix.smul_apply, smul_eq_mul,
        Real.sqrt_mul hs.le, ← mul_add]
      · rw [show 2 * (Real.sqrt s * Real.sqrt (W .outside .inside)) =
          Real.sqrt s * (2 * Real.sqrt (W .outside .inside)) by ring, mul_div_mul_left _ _ hss]
      · rw [show 2 * (Real.sqrt s * Real.sqrt (W .inside .outside)) =
          Real.sqrt s * (2 * Real.sqrt (W .inside .outside)) by ring, mul_div_mul_left _ _ hss]
    have hq0 : q0Vec (s • W) = q0Vec W := by
      ext m; cases m <;> simp only [q0Vec_inside, q0Vec_outside, Matrix.smul_apply, smul_eq_mul,
        Real.sqrt_mul hs.le, ← mul_add, mul_div_mul_left _ _ hss]
    have hcO : centralityOutside (fun m x ↦ s * K₀ m x) ν = centralityOutside K₀ ν := by
      ext x; simp only [centralityOutside_apply, hW', hh0, hdom']
      rw [show (h0Vec W .outside / (s * dominantEigenvalue W)) * (s * K₀ .outside x) =
          (s * (h0Vec W .outside * K₀ .outside x)) / (s * dominantEigenvalue W) by ring,
        mul_div_mul_left _ _ hs.ne', div_mul_eq_mul_div]
    have hcI : centralityInside (fun m x ↦ s * K₀ m x) ν = centralityInside K₀ ν := by
      ext x; simp only [centralityInside_apply, hW', hh0, hdom']
      rw [show (h0Vec W .inside / (s * dominantEigenvalue W)) * (s * K₀ .inside x) =
          (s * (h0Vec W .inside * K₀ .inside x)) / (s * dominantEigenvalue W) by ring,
        mul_div_mul_left _ _ hs.ne', div_mul_eq_mul_div]
    rw [hK]; exact ⟨by rw [hW', hh0], by rw [hW', hq0],
      by rw [leadingEigenmeasure_def, leadingEigenmeasure_def, hW', hq0], hcO, hcI,
      funext fun x ↦ by rw [leadingEigenfunction_eq_centralityOutside_add_centralityInside,
        leadingEigenfunction_eq_centralityOutside_add_centralityInside, hcO, hcI]⟩
  rcases smul_eq hkB₁ hc₁ with ⟨h1a, h1b, h1c, h1d, h1e, h1f⟩
  rcases smul_eq hkB₂ hc₂ with ⟨h2a, h2b, h2c, h2d, h2e, h2f⟩
  exact ⟨hprob₁, hpos₁, h1a.trans h2a.symm, h1b.trans h2b.symm, h1c.trans h2c.symm,
    h1d.trans h2d.symm, h1e.trans h2e.symm, h1f.trans h2f.symm⟩

/-- Threshold and transmission-scale invariance of eigenvectors, eigenmeasure, and centrality under
`proportionalThreshold`. -/
theorem centrality_invariant_proportionalThreshold {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) (a b : ℝ) {kB₁ pVee₁ kB₂ pVee₂ : ℝ} (hkB₁ : 0 < kB₁)
    (hpVee₁ : 0 < pVee₁) (hkB₂ : 0 < kB₂) (hpVee₂ : 0 < pVee₂)
    (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (h1ab : Integrable (fun y ↦ y ^ (1 + a + b)) β)
    (h2b : Integrable (fun y ↦ y ^ (2 + 2 * b)) β) (h2a : Integrable (fun y ↦ y ^ (2 * a)) β) :
    let K₁ := fwdRate kB₁ (proportionalThreshold pVee₁) a b β
    let K₂ := fwdRate kB₂ (proportionalThreshold pVee₂) a b β; let ν := fwdMeasure β a b
    IsProbabilityMeasure (leadingEigenmeasure K₁ ν) ∧
      (∀ x > 0, 0 < centralityOutside K₁ ν x ∧ 0 < centralityInside K₁ ν x) ∧
      h0Vec (transmissionMatrix K₁ ν) = h0Vec (transmissionMatrix K₂ ν) ∧
      q0Vec (transmissionMatrix K₁ ν) = q0Vec (transmissionMatrix K₂ ν) ∧
      leadingEigenmeasure K₁ ν = leadingEigenmeasure K₂ ν ∧
      centralityOutside K₁ ν = centralityOutside K₂ ν ∧
      centralityInside K₁ ν = centralityInside K₂ ν ∧
      leadingEigenfunction K₁ ν = leadingEigenfunction K₂ ν := by
  have hL : ∀ {u v : ℝ}, 1 + u = v → Integrable (fun y ↦ y ^ v) β →
      Integrable (fun y ↦ y * y ^ u) β := fun {u v} huv hv ↦
    hv.congr ((ae_pos_of_Iic_zero' hβ).mono fun y hy ↦ by
      dsimp only; rw [← huv, Real.rpow_add hy, Real.rpow_one])
  simpa only [SpectralCentralityEq, proportionalThreshold_def] using
    centrality_invariant_smul_threshold hβ a b (fun x ↦ x) (fun _ hy ↦ hy) ha hb
      (hL (by ring) h1ab) (hL (by ring) h2b) (hL (by ring) h2a) hkB₁ hpVee₁ hkB₂ hpVee₂

/-- Threshold and transmission-scale invariance of eigenvectors, eigenmeasure, and centrality under
`uniformThreshold`. -/
theorem centrality_invariant_uniformThreshold {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) (a b : ℝ) {kB₁ lVee₁ kB₂ lVee₂ : ℝ} (hkB₁ : 0 < kB₁)
    (hlVee₁ : 0 < lVee₁) (hkB₂ : 0 < kB₂) (hlVee₂ : 0 < lVee₂)
    (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (hab : Integrable (fun y ↦ y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ y ^ (2 * a - 1)) β) :
    let K₁ := fwdRate kB₁ (uniformThreshold lVee₁) a b β
    let K₂ := fwdRate kB₂ (uniformThreshold lVee₂) a b β; let ν := fwdMeasure β a b
    IsProbabilityMeasure (leadingEigenmeasure K₁ ν) ∧
      (∀ x > 0, 0 < centralityOutside K₁ ν x ∧ 0 < centralityInside K₁ ν x) ∧
      h0Vec (transmissionMatrix K₁ ν) = h0Vec (transmissionMatrix K₂ ν) ∧
      q0Vec (transmissionMatrix K₁ ν) = q0Vec (transmissionMatrix K₂ ν) ∧
      leadingEigenmeasure K₁ ν = leadingEigenmeasure K₂ ν ∧
      centralityOutside K₁ ν = centralityOutside K₂ ν ∧
      centralityInside K₁ ν = centralityInside K₂ ν ∧
      leadingEigenfunction K₁ ν = leadingEigenfunction K₂ ν := by
  simpa only [SpectralCentralityEq, uniformThreshold_def, mul_one] using
    centrality_invariant_smul_threshold hβ a b (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) ha hb
      (by simpa using hab) (by simpa using h2b) (by simpa using h2a) hkB₁ hlVee₁ hkB₂ hlVee₂

end

end Papers.arxiv_2402_03100
