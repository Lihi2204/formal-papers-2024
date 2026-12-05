module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.T1Asymptotics

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# Cross-Term and Remainder Negligibility for `T_{n,1}` (`lem:mainterm`, `lem:epilson`)

Formalizes Lemma B.3 (`lem:mainterm`), establishing that
`(1 / σ_{n,1}) ∑_{j=1}^p (Σ̃_{jj} - 1)(ℓ_j + Δ_j) →_P 0` via exact expectation formulas and the
four variance bounds (`eq:maintermvaraince1`–`eq:maintermvaraince4`), and Lemma B.2 (`lem:epilson`),
establishing `(1 / σ_{n,1}) ∑_{j=1}^p ε_j (ℓ_j + Δ_j) →_P 0`, under standard Lean axioms.

## Main declarations

* `etaCoord`, `etaCoord_def`, `etaCoord_apply`, `measurable_etaCoord`: Taylor remainder `η_j`
  in `ε_j = -2(Σ̃_{jj} - 1) + η_j` (`eqn:etadef`).
* `tendstoInProbZero_sum_diag_dev_mul_ell_add_delta`: Lemma B.3 (`lem:mainterm`).
* `tendstoInProbZero_sum_varepsCoord_mul_ell_add_delta`: Lemma B.2 (`lem:epilson`).

## Source correspondence

Formalizes Lemma B.3 (`lem:mainterm`, equations `eq:maintermvaraince1`–`eq:maintermvaraince4`,
`eq:var1`) and Lemma B.2 (`lem:epilson`, equations `eqn:etadef`, `eq:4thcentralmomentofsigmatilde`)
in `JASA_resubmit.tex` (`arXiv:2408.05514`).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

/-! ### 1. Remainder `etaCoord` (`eqn:etadef`) and Elementary `L²` Cauchy–Schwarz -/

section EtaDef

/-- Second-order Taylor remainder `η_j = ε_j + 2(Σ̃_{jj} - 1)` (`eqn:etadef`). -/
def etaCoord (n : ℕ) {p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) : ℝ :=
  varepsCoord n x j + 2 * (sampleCovFirst x j j - 1)

theorem etaCoord_def (n : ℕ) {p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    etaCoord n x j = varepsCoord n x j + 2 * (sampleCovFirst x j j - 1) := by rfl

@[simp, grind =]
theorem etaCoord_apply (n : ℕ) {p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    etaCoord n x j = varepsCoord n x j + 2 * (sampleCovFirst x j j - 1) := by rfl

@[fun_prop]
theorem measurable_etaCoord (n p : ℕ) (j : Fin p) :
    Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ etaCoord n x j) := by
  simp_rw [etaCoord_def]
  have hcov : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ sampleCovFirst x j j) :=
    (Matrix.measurable_iff.mp measurable_sampleCovFirst) j j
  exact (measurable_varepsCoord n p j).add (measurable_const.mul (hcov.sub measurable_const))

private lemma integral_abs_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ)
    (hfg : Integrable (fun ω ↦ |f ω * g ω|) μ) :
    ∫ ω, |f ω * g ω| ∂μ ≤ √(∫ ω, f ω ^ 2 ∂μ) * √(∫ ω, g ω ^ 2 ∂μ) := by
  set A := ∫ ω, f ω ^ 2 ∂μ
  set B := ∫ ω, g ω ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (t : ℝ) (ht : 0 < t) : ∫ ω, |f ω * g ω| ∂μ ≤ (t / 2) * A + (2 * t)⁻¹ * B := by
    have hpt (ω : Ω) : |f ω * g ω| ≤ (t / 2) * f ω ^ 2 + (2 * t)⁻¹ * g ω ^ 2 := by
      have h0 : 0 ≤ (√t * |f ω| - (√t)⁻¹ * |g ω|) ^ 2 := sq_nonneg _
      have hsq : √t ^ 2 = t := Real.sq_sqrt ht.le
      have hsq' : (√t)⁻¹ ^ 2 = t⁻¹ := by rw [inv_pow, hsq]
      have hmul : √t * (√t)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
      rw [abs_mul]
      have hexp : (√t * |f ω| - (√t)⁻¹ * |g ω|) ^ 2 =
          t * f ω ^ 2 - 2 * (|f ω| * |g ω|) + t⁻¹ * g ω ^ 2 := by
        calc (√t * |f ω| - (√t)⁻¹ * |g ω|) ^ 2
            = (√t ^ 2) * (|f ω| ^ 2) - 2 * ((√t * (√t)⁻¹) * (|f ω| * |g ω|)) +
                ((√t)⁻¹ ^ 2) * (|g ω| ^ 2) := by ring
          _ = t * f ω ^ 2 - 2 * (|f ω| * |g ω|) + t⁻¹ * g ω ^ 2 := by
                rw [hsq, hsq', hmul, one_mul, sq_abs, sq_abs]
      rw [hexp] at h0
      have hinv : (2 * t)⁻¹ = t⁻¹ / 2 := by field_simp [ht.ne']
      rw [hinv]; linarith
    have hint : Integrable (fun ω ↦ (t / 2) * f ω ^ 2 + (2 * t)⁻¹ * g ω ^ 2) μ :=
      (hf2.const_mul _).add (hg2.const_mul _)
    refine (integral_mono hfg hint hpt).trans_eq ?_
    rw [integral_add (hf2.const_mul _) (hg2.const_mul _), integral_const_mul, integral_const_mul]
  by_cases hA0 : A = 0
  · rw [hA0, Real.sqrt_zero, zero_mul]
    by_contra hlt
    push Not at hlt
    set c := ∫ ω, |f ω * g ω| ∂μ
    have ht_pos : 0 < (B + 1) / c := div_pos (by linarith) hlt
    have hq := hquad ((B + 1) / c) ht_pos
    rw [hA0, mul_zero, zero_add] at hq
    have : (2 * ((B + 1) / c))⁻¹ * B < c := by
      have heq : (2 * ((B + 1) / c))⁻¹ * B = c * (B / (2 * (B + 1))) := by
        field_simp [hlt.ne', (show (0 : ℝ) < B + 1 by linarith).ne']
      rw [heq]
      have hlt1 : B / (2 * (B + 1)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    linarith
  · by_cases hB0 : B = 0
    · rw [hB0, Real.sqrt_zero, mul_zero]
      by_contra hlt
      push Not at hlt
      set c := ∫ ω, |f ω * g ω| ∂μ
      have ht_pos : 0 < c / (A + 1) := div_pos hlt (by linarith)
      have hq := hquad (c / (A + 1)) ht_pos
      rw [hB0, mul_zero, add_zero] at hq
      have : (c / (A + 1)) / 2 * A < c := by
        have heq : (c / (A + 1)) / 2 * A = c * (A / (2 * (A + 1))) := by
          field_simp [(show (0 : ℝ) < A + 1 by linarith).ne']
        rw [heq]
        have hlt1 : A / (2 * (A + 1)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        nlinarith
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hq := hquad (√B / √A) (div_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hA_pos))
      refine hq.trans_eq ?_
      have hAsq : √A * √A = A := Real.mul_self_sqrt hA
      have hBsq : √B * √B = B := Real.mul_self_sqrt hB
      field_simp [(Real.sqrt_pos.mpr hA_pos).ne', (Real.sqrt_pos.mpr hB_pos).ne']
      nlinarith

end EtaDef

/-! ### 2. Lemma B.3 (`lem:mainterm`): Expectation and Variance Bounds -/

section LemmaMaintermProof

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

private lemma integral_centered_prod_iid {ι Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace E] {X : ι → Ω → E}
    (hind : iIndepFun X μ) {i₀ : ι} (hident : ∀ i, IdentDistrib (X i) (X i₀) μ μ)
    (s : Finset ι) {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp (fun ω ↦ f (X i₀ ω)) 2 μ) (hg2 : MemLp (fun ω ↦ g (X i₀ ω)) 2 μ)
    (hf0 : ∫ ω, f (X i₀ ω) ∂μ = 0) :
    ∫ ω, (∑ i ∈ s, f (X i ω)) * (∑ i ∈ s, g (X i ω)) ∂μ =
      (s.card : ℝ) * ∫ ω, f (X i₀ ω) * g (X i₀ ω) ∂μ := by
  classical
  have hint_ij (i j : ι) : Integrable (fun ω ↦ f (X i ω) * g (X j ω)) μ := by
    have hfi : MemLp (fun ω ↦ f (X i ω)) 2 μ := ((hident i).comp hf).memLp_iff.mpr hf2
    have hgj : MemLp (fun ω ↦ g (X j ω)) 2 μ := ((hident j).comp hg).memLp_iff.mpr hg2
    exact hfi.integrable_mul hgj
  have hexp (ω : Ω) : (∑ i ∈ s, f (X i ω)) * (∑ j ∈ s, g (X j ω)) =
      ∑ i ∈ s, ∑ j ∈ s, f (X i ω) * g (X j ω) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [MeasureTheory.integral_finsetSum s fun i _ ↦
    MeasureTheory.integrable_finsetSum s fun j _ ↦ hint_ij i j]
  have hrow (i : ι) (hi : i ∈ s) :
      ∫ ω, (∑ j ∈ s, f (X i ω) * g (X j ω)) ∂μ = ∫ ω, f (X i₀ ω) * g (X i₀ ω) ∂μ := by
    rw [MeasureTheory.integral_finsetSum s fun j _ ↦ hint_ij i j,
      Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hni ↦ absurd hi hni)]
    · exact ((hident i).comp (hf.mul hg)).integral_eq
    · have hind_ij : (fun ω ↦ f (X i ω)) ⟂ᵢ[μ] (fun ω ↦ g (X j ω)) :=
        (hind.indepFun hji.symm).comp hf hg
      have hf_int : Integrable (fun ω ↦ f (X i ω)) μ :=
        (((hident i).comp hf).memLp_iff.mpr hf2).integrable one_le_two
      have hg_int : Integrable (fun ω ↦ g (X j ω)) μ :=
        (((hident j).comp hg).memLp_iff.mpr hg2).integrable one_le_two
      have hmul := hind_ij.integral_mul_eq_mul_integral hf_int.aestronglyMeasurable
        hg_int.aestronglyMeasurable
      have hfi : ∫ x, f (X i x) ∂μ = 0 := ((hident i).comp hf).integral_eq.trans hf0
      change ∫ ω, f (X i ω) * g (X j ω) ∂μ = 0
      rw [show (fun ω ↦ f (X i ω) * g (X j ω)) = (fun ω ↦ f (X i ω)) * (fun ω ↦ g (X j ω)) from rfl,
        hmul, hfi, zero_mul]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]

private lemma integral_centered_cube_iid {ι Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace E] {X : ι → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ) {i₀ : ι}
    (hident : ∀ i, IdentDistrib (X i) (X i₀) μ μ) (s : Finset ι) {f : E → ℝ} (hf : Measurable f)
    (hf4 : MemLp (fun ω ↦ f (X i₀ ω)) 4 μ) (hf0 : ∫ ω, f (X i₀ ω) ∂μ = 0) :
    ∫ ω, (∑ i ∈ s, f (X i ω)) ^ 3 ∂μ = (s.card : ℝ) * ∫ ω, f (X i₀ ω) ^ 3 ∂μ := by
  classical
  have hf_mem (i : ι) : MemLp (fun ω ↦ f (X i ω)) 4 μ := ((hident i).comp hf).memLp_iff.mpr hf4
  have hint3 (i₁ i₂ i₃ : ι) : Integrable (fun ω ↦ f (X i₁ ω) * f (X i₂ ω) * f (X i₃ ω)) μ := by
    have h12 : MemLp (fun ω ↦ f (X i₁ ω) * f (X i₂ ω)) 2 μ :=
      memLp_two_mul_of_memLp_four (hf_mem i₁) (hf_mem i₂)
    exact h12.integrable_mul ((hf_mem i₃).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
  have hexp (ω : Ω) : (∑ i ∈ s, f (X i ω)) ^ 3 =
      ∑ i₁ ∈ s, ∑ i₂ ∈ s, ∑ i₃ ∈ s, f (X i₁ ω) * f (X i₂ ω) * f (X i₃ ω) := by
    rw [pow_three, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₃ _ ↦ by ring
  simp_rw [hexp]
  rw [MeasureTheory.integral_finsetSum s fun i₁ _ ↦
    MeasureTheory.integrable_finsetSum s fun i₂ _ ↦
      MeasureTheory.integrable_finsetSum s fun i₃ _ ↦ hint3 i₁ i₂ i₃]
  have hzero (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) :
      ∫ ω, f (X a ω) * (f (X b ω) * f (X c ω)) ∂μ = 0 := by
    let S₁ : Finset ι := {a}
    let S₂ : Finset ι := {b, c}
    have hdisj : Disjoint S₁ S₂ := by simp [S₁, S₂, hab, hac]
    have hi : (fun ω ↦ f (X a ω)) ⟂ᵢ[μ] (fun ω ↦ f (X b ω) * f (X c ω)) := by
      let ja : S₁ := ⟨a, by simp [S₁]⟩
      let jb : S₂ := ⟨b, by simp [S₂]⟩
      let jc : S₂ := ⟨c, by simp [S₂]⟩
      exact (hind.indepFun_finset₀ S₁ S₂ hdisj hX).comp (hf.comp (measurable_pi_apply ja))
        ((hf.comp (measurable_pi_apply jb)).mul (hf.comp (measurable_pi_apply jc)))
    have hfa := (hf_mem a).aestronglyMeasurable
    have hbc := (memLp_two_mul_of_memLp_four (hf_mem b) (hf_mem c)).aestronglyMeasurable
    have hmul := hi.integral_mul_eq_mul_integral hfa hbc
    have hfa0 : ∫ x, f (X a x) ∂μ = 0 := ((hident a).comp hf).integral_eq.trans hf0
    rw [show (fun ω ↦ f (X a ω) * (f (X b ω) * f (X c ω))) =
        (fun ω ↦ f (X a ω)) * (fun ω ↦ f (X b ω) * f (X c ω)) from rfl,
      hmul, hfa0, zero_mul]
  have houter (i₁ : ι) (hi₁ : i₁ ∈ s) :
      ∫ ω, (∑ i₂ ∈ s, ∑ i₃ ∈ s, f (X i₁ ω) * f (X i₂ ω) * f (X i₃ ω)) ∂μ =
        ∫ ω, f (X i₀ ω) ^ 3 ∂μ := by
    rw [MeasureTheory.integral_finsetSum s fun i₂ _ ↦
      MeasureTheory.integrable_finsetSum s fun i₃ _ ↦ hint3 i₁ i₂ i₃]
    rw [Finset.sum_eq_single i₁ (fun i₂ _ h21 ↦ ?_) (fun hni ↦ absurd hi₁ hni)]
    · rw [MeasureTheory.integral_finsetSum s fun i₃ _ ↦ hint3 i₁ i₁ i₃]
      rw [Finset.sum_eq_single i₁ (fun i₃ _ h31 ↦ ?_) (fun hni ↦ absurd hi₁ hni)]
      · have h3 : (fun ω ↦ f (X i₁ ω) * f (X i₁ ω) * f (X i₁ ω)) = fun ω ↦ f (X i₁ ω) ^ 3 :=
          funext fun _ ↦ by ring
        rw [h3]; exact ((hident i₁).comp (hf.pow_const 3)).integral_eq
      · have hcomm : (fun ω ↦ f (X i₁ ω) * f (X i₁ ω) * f (X i₃ ω)) =
            fun ω ↦ f (X i₃ ω) * (f (X i₁ ω) * f (X i₁ ω)) := funext fun _ ↦ by ring
        rw [hcomm]; exact hzero i₃ i₁ i₁ h31 h31
    · rw [MeasureTheory.integral_finsetSum s fun i₃ _ ↦ hint3 i₁ i₂ i₃]
      refine Finset.sum_eq_zero fun i₃ _ ↦ ?_
      rcases eq_or_ne i₃ i₂ with rfl | h32
      · have hcomm : (fun ω ↦ f (X i₁ ω) * f (X i₃ ω) * f (X i₃ ω)) =
            fun ω ↦ f (X i₁ ω) * (f (X i₃ ω) * f (X i₃ ω)) := funext fun _ ↦ by ring
        rw [hcomm]; exact hzero i₁ i₃ i₃ h21.symm h21.symm
      · have hcomm : (fun ω ↦ f (X i₁ ω) * f (X i₂ ω) * f (X i₃ ω)) =
            fun ω ↦ f (X i₂ ω) * (f (X i₁ ω) * f (X i₃ ω)) := funext fun _ ↦ by ring
        rw [hcomm]; exact hzero i₂ i₁ i₃ h21 (Ne.symm h32)
  rw [Finset.sum_congr rfl houter, Finset.sum_const, nsmul_eq_mul]

private lemma integral_diag_dev_mul_ell_add_delta (h : IsEllipticalNullArray n p P S u ξ τ)
    (hdiag : ∀ k j, S k j j = 1) (k : ℕ) (j : Fin (p k)) :
    let m : ℝ := ((n k / 2 : ℕ) : ℝ)
    let r₂ := ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2
    let r₃ := ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3
    ∫ ω, (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) *
      (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
        deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j) ∂P k =
      (5 * r₃ - 7 * r₂ + 2) / m - (15 * r₃ - 9 * r₂ + 2) / m ^ 2 := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
  let m : ℝ := ((n k / 2 : ℕ) : ℝ)
  have h2 := two_n_pos h k
  have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
  let r₂ := ellipticalRatio (P k) (p k) (ξ k i₀) 2
  let r₃ := ellipticalRatio (P k) (p k) (ξ k i₀) 3
  let Y : EuclideanSpace ℝ (Fin (p k)) → ℝ := fun x ↦ x j ^ 2 - 1
  let Z : EuclideanSpace ℝ (Fin (p k)) → ℝ := fun x ↦ x j ^ 4 - 3 * r₂
  have hY_meas : Measurable Y := ((EuclideanSpace.proj j).continuous.pow 2).measurable.sub
    measurable_const
  have hZ_meas : Measurable Z := ((EuclideanSpace.proj j).continuous.pow 4).measurable.sub
    measurable_const
  have hY4 : MemLp (fun ω ↦ Y (obsVec S u ξ k i₀ ω)) 4 (P k) :=
    (memLp_obsVec_coord_pow_t1 h k i₀ j (d := 2) (m := 4) (by decide) (by decide)).sub
      (memLp_const 1)
  have hZ2 : MemLp (fun ω ↦ Z (obsVec S u ξ k i₀ ω)) 2 (P k) :=
    (memLp_obsVec_coord_pow_t1 h k i₀ j (d := 4) (m := 2) (by decide) (by decide)).sub
      (memLp_const _)
  have hY0 : ∫ ω, Y (obsVec S u ξ k i₀ ω) ∂P k = 0 := by
    change ∫ ω, (obsVec S u ξ k i₀ ω j ^ 2 - 1) ∂P k = 0
    rw [integral_sub (integrable_obsVec_coord_even_pow h k i₀ j le_rfl (by decide))
      (integrable_const _), integral_obsVec_coord_sq h k i₀ j, hdiag k j,
      integral_const, probReal_univ, one_smul, sub_self]
  have hx4 : ∫ ω, obsVec S u ξ k i₀ ω j ^ 4 ∂P k = 3 * r₂ := by
    rw [integral_obsVec_coord_pow_four h k i₀ j, hdiag k j, one_pow, mul_one]
  have hx6 : ∫ ω, obsVec S u ξ k i₀ ω j ^ 6 ∂P k = 15 * r₃ := by
    rw [integral_obsVec_coord_pow_six h k i₀ j, hdiag k j, one_pow, mul_one]
  have hix2 : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 2) (P k) :=
    integrable_obsVec_coord_even_pow h k i₀ j (m := 1) le_rfl (by decide)
  have hix4 : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 4) (P k) :=
    integrable_obsVec_coord_even_pow h k i₀ j (m := 2) (by decide) (by decide)
  have hix6 : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 6) (P k) :=
    integrable_obsVec_coord_even_pow h k i₀ j (m := 3) (by decide) (by decide)
  have hYZ : ∫ ω, Y (obsVec S u ξ k i₀ ω) * Z (obsVec S u ξ k i₀ ω) ∂P k = 15 * r₃ - 3 * r₂ := by
    have heq : (fun ω ↦ Y (obsVec S u ξ k i₀ ω) * Z (obsVec S u ξ k i₀ ω)) =
        fun ω ↦ obsVec S u ξ k i₀ ω j ^ 6 - 3 * r₂ * obsVec S u ξ k i₀ ω j ^ 2 -
          obsVec S u ξ k i₀ ω j ^ 4 + 3 * r₂ := funext fun _ ↦ by dsimp only [Y, Z]; ring
    have ha : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 6 -
        3 * r₂ * obsVec S u ξ k i₀ ω j ^ 2) (P k) := hix6.sub (hix2.const_mul _)
    have hb : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 6 -
        3 * r₂ * obsVec S u ξ k i₀ ω j ^ 2 - obsVec S u ξ k i₀ ω j ^ 4) (P k) := ha.sub hix4
    rw [heq, integral_add hb (integrable_const _), integral_sub ha hix4,
      integral_sub hix6 (hix2.const_mul _), integral_const_mul, hx6, hx4,
      integral_obsVec_coord_sq h k i₀ j, hdiag k j, integral_const, probReal_univ, one_smul]; ring
  have hY2 : ∫ ω, Y (obsVec S u ξ k i₀ ω) * Y (obsVec S u ξ k i₀ ω) ∂P k = 3 * r₂ - 1 := by
    have heq : (fun ω ↦ Y (obsVec S u ξ k i₀ ω) * Y (obsVec S u ξ k i₀ ω)) =
        fun ω ↦ obsVec S u ξ k i₀ ω j ^ 4 - 2 * obsVec S u ξ k i₀ ω j ^ 2 + 1 :=
      funext fun _ ↦ by dsimp only [Y]; ring
    have ha : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 4 -
        2 * obsVec S u ξ k i₀ ω j ^ 2) (P k) := hix4.sub (hix2.const_mul _)
    rw [heq, integral_add ha (integrable_const _), integral_sub hix4 (hix2.const_mul _),
      integral_const_mul, hx4, integral_obsVec_coord_sq h k i₀ j, hdiag k j,
      integral_const, probReal_univ, one_smul]; ring
  have hY3 : ∫ ω, Y (obsVec S u ξ k i₀ ω) ^ 3 ∂P k = 15 * r₃ - 9 * r₂ + 2 := by
    have heq : (fun ω ↦ Y (obsVec S u ξ k i₀ ω) ^ 3) =
        fun ω ↦ obsVec S u ξ k i₀ ω j ^ 6 - 3 * obsVec S u ξ k i₀ ω j ^ 4 +
          3 * obsVec S u ξ k i₀ ω j ^ 2 - 1 := funext fun _ ↦ by dsimp only [Y]; ring
    have ha : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 6 -
        3 * obsVec S u ξ k i₀ ω j ^ 4) (P k) := hix6.sub (hix4.const_mul _)
    have hb : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 6 -
        3 * obsVec S u ξ k i₀ ω j ^ 4 + 3 * obsVec S u ξ k i₀ ω j ^ 2) (P k) :=
      ha.add (hix2.const_mul _)
    rw [heq, integral_sub hb (integrable_const _), integral_add ha (hix2.const_mul _),
      integral_sub hix6 (hix4.const_mul _), integral_const_mul, integral_const_mul, hx6, hx4,
      integral_obsVec_coord_sq h k i₀ j, hdiag k j, integral_const, probReal_univ, one_smul]; ring
  let SY : Ω k → ℝ := fun ω ↦ ∑ i ∈ firstHalf (n k), Y (obsVec S u ξ k i ω)
  let SZ : Ω k → ℝ := fun ω ↦ ∑ i ∈ firstHalf (n k), Z (obsVec S u ξ k i ω)
  have hSY4 : MemLp SY 4 (P k) := MeasureTheory.memLp_finsetSum _ fun i _ ↦
    ((h.identDistrib_obsVec k i).comp hY_meas).memLp_iff.mpr hY4
  have hSZ2 : MemLp SZ 2 (P k) := MeasureTheory.memLp_finsetSum _ fun i _ ↦
    ((h.identDistrib_obsVec k i).comp hZ_meas).memLp_iff.mpr hZ2
  have hSY0 : ∫ ω, SY ω ∂P k = 0 := by
    have hint_i (i : Fin (n k)) : Integrable (fun ω ↦ Y (obsVec S u ξ k i ω)) (P k) :=
      (((h.identDistrib_obsVec k i).comp hY_meas).memLp_iff.mpr hY4).integrable (by norm_num)
    dsimp only [SY]
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_i i]
    exact Finset.sum_eq_zero fun i _ ↦
      ((h.identDistrib_obsVec k i).comp hY_meas).integral_eq.trans hY0
  have hpt (ω : Ω k) : (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) *
      (ellCoord (P k) (obsVec S u ξ k i₀) (sampleArr S u ξ k ω) j +
        deltaCoord (P k) (obsVec S u ξ k i₀) (sampleArr S u ξ k ω) j) =
      ((1 / 3 : ℝ) * m⁻¹ ^ 2) * (SY ω * SZ ω) + (-2 * m⁻¹ ^ 2) * (SY ω * SY ω) +
        (-m⁻¹ ^ 3) * (SY ω ^ 3) + ((r₂ - 1) * m⁻¹) * SY ω := by
    have hdev : sampleCovFirst (sampleArr S u ξ k ω) j j - 1 = m⁻¹ * SY ω := by
      have hm_ne : ((n k / 2 : ℕ) : ℝ) ≠ 0 := hm_pos.ne'
      simp only [sampleCovFirst_apply, sampleArr_apply, SY, Y, m, ← sq, Finset.sum_sub_distrib,
        Finset.sum_const, firstHalf_card, nsmul_eq_mul]
      field_simp [hm_ne]
    rw [ellCoord_def, deltaCoord_def, hx4]
    simp only [sampleArr_apply]
    change (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) *
      (((1 / 3 : ℝ) * m⁻¹) * ∑ i ∈ firstHalf (n k),
          (obsVec S u ξ k i ω j ^ 4 - 3 * r₂) -
        2 * (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) +
        (-(sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2 + 3 * r₂ / 3 - 1)) = _
    rw [hdev]; change (m⁻¹ * SY ω) * (((1 / 3 : ℝ) * m⁻¹) * SZ ω - 2 * (m⁻¹ * SY ω) +
      (-(m⁻¹ * SY ω) ^ 2 + 3 * r₂ / 3 - 1)) = _
    ring
  have hSY2 : MemLp SY 2 (P k) := hSY4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have h1_int : Integrable (fun ω ↦ SY ω * SZ ω) (P k) := hSY2.integrable_mul hSZ2
  have h2_int : Integrable (fun ω ↦ SY ω * SY ω) (P k) := hSY2.integrable_mul hSY2
  have h3_int : Integrable (fun ω ↦ SY ω ^ 3) (P k) := by
    have hsq : MemLp (fun ω ↦ SY ω * SY ω) 2 (P k) := memLp_two_mul_of_memLp_four hSY4 hSY4
    exact (hsq.integrable_mul hSY2).congr (Eventually.of_forall fun _ ↦ by dsimp; ring)
  have h4_int : Integrable SY (P k) := hSY4.integrable (by norm_num)
  have h_int_eq : ∫ ω, (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) *
      (ellCoord (P k) (obsVec S u ξ k i₀) (sampleArr S u ξ k ω) j +
        deltaCoord (P k) (obsVec S u ξ k i₀) (sampleArr S u ξ k ω) j) ∂P k =
      ∫ ω, (((1 / 3 : ℝ) * m⁻¹ ^ 2) * (SY ω * SZ ω) + (-2 * m⁻¹ ^ 2) * (SY ω * SY ω) +
        (-m⁻¹ ^ 3) * (SY ω ^ 3) + ((r₂ - 1) * m⁻¹) * SY ω) ∂P k :=
    integral_congr_ae (Eventually.of_forall hpt)
  rw [h_int_eq,
    integral_add (((h1_int.const_mul _).fun_add (h2_int.const_mul _)).fun_add (h3_int.const_mul _))
      (h4_int.const_mul _),
    integral_add ((h1_int.const_mul _).fun_add (h2_int.const_mul _)) (h3_int.const_mul _),
    integral_add (h1_int.const_mul _) (h2_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hSY0, mul_zero,
    add_zero]
  have hY2m : MemLp (fun ω ↦ Y (obsVec S u ξ k i₀ ω)) 2 (P k) :=
    hY4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hI1 := integral_centered_prod_iid (h.iIndepFun_obsVec k) (h.identDistrib_obsVec k)
    (firstHalf (n k)) hY_meas hZ_meas hY2m hZ2 hY0
  have hI2 := integral_centered_prod_iid (h.iIndepFun_obsVec k) (h.identDistrib_obsVec k)
    (firstHalf (n k)) hY_meas hY_meas hY2m hY2m hY0
  have hI3 := integral_centered_cube_iid (h.aemeasurable_obsVec k) (h.iIndepFun_obsVec k)
    (h.identDistrib_obsVec k) (firstHalf (n k)) hY_meas hY4 hY0
  rw [firstHalf_card] at hI1 hI2 hI3
  change ((1 / 3 : ℝ) * m⁻¹ ^ 2) * (∫ ω, SY ω * SZ ω ∂P k) +
      (-2 * m⁻¹ ^ 2) * (∫ ω, SY ω * SY ω ∂P k) + (-m⁻¹ ^ 3) * (∫ ω, SY ω ^ 3 ∂P k) = _
  rw [hI1, hI2, hI3, hYZ, hY2, hY3]
  dsimp only [m] at *
  field_simp [hm_pos.ne']; ring

private lemma tendsto_mean_sum_diag_dev_mul_ell_add_delta (h : IsEllipticalNullArray n p P S u ξ τ)
    (hdiag : ∀ k j, S k j j = 1) :
    Tendsto (fun k ↦ (∫ ω, (∑ j : Fin (p k),
        (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) *
          (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
            deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j)) ∂P k) /
      √(sigmaSq1 (S k))) atTop (𝓝 0) := by
  obtain ⟨_, _, c₂, hc₂, hp_ev⟩ := firstHalf_card_asymp_ratio h
  have hr2 := tendsto_ellipticalRatio_one h 2 (by decide)
  have hr3 := tendsto_ellipticalRatio_one h 3 (by decide)
  have hm_inf : Tendsto (fun k ↦ ((n k / 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by
      obtain ⟨a, ha⟩ := h.n_even k; exact le_of_eq (by simp [ha, ← two_mul]))
      ((tendsto_natCast_atTop_atTop.comp h.n_tendsto).atTop_div_const two_pos)
  have h1_lim : Tendsto (fun k ↦
      |5 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
        7 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 + 2| * (2 * c₂)) atTop (𝓝 0) := by
    have h0 := (((hr3.const_mul 5).sub (hr2.const_mul 7)).add
      (tendsto_const_nhds (x := (2 : ℝ)))).abs.mul_const (2 * c₂)
    norm_num at h0; exact h0
  have h2_lim : Tendsto (fun k ↦
      |15 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
        9 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 + 2| * (2 * c₂) *
        ((n k / 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    have h0 := ((((hr3.const_mul 15).sub (hr2.const_mul 9)).add
      (tendsto_const_nhds (x := (2 : ℝ)))).abs.mul_const (2 * c₂)).mul
        (tendsto_inv_atTop_zero.comp hm_inf)
    norm_num at h0; exact h0
  have htot := (h1_lim.add h2_lim).div_const √(8 / 3 : ℝ)
  simp only [add_zero, zero_div] at htot
  refine squeeze_zero_norm' ?_ htot
  filter_upwards [hp_ev] with k ⟨hm_pos, hratio_le⟩
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hsig_lb : √(8 / 3 : ℝ) ≤ √(sigmaSq1 (S k)) :=
    Real.sqrt_le_sqrt (eight_div_three_le_sigmaSq1 (h.p_pos k) (S k))
  have hsig_pos : 0 < √(sigmaSq1 (S k)) := lt_of_lt_of_le (by positivity) hsig_lb
  have hint_j (j : Fin (p k)) : Integrable (fun ω ↦
      (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) *
        (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
          deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j)) (P k) :=
    ((memLp_sampleCovFirst_diag_sub_one h k j).mono_exponent
      (by norm_num : (2 : ℝ≥0∞) ≤ 8)).integrable_mul
      ((memLp_ell_add_delta_coord h k j).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
  rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  simp_rw [integral_diag_dev_mul_ell_add_delta h hdiag k]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.norm_eq_abs,
    abs_div, abs_of_pos hsig_pos]
  refine div_le_div₀ (by positivity) ?_ (by positivity) hsig_lb
  set r₂ := ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2
  set r₃ := ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3
  set m : ℝ := ((n k / 2 : ℕ) : ℝ)
  have hpm_nn : 0 ≤ (p k : ℝ) / m := div_nonneg (Nat.cast_nonneg _) hm_pos.le
  rw [show (p k : ℝ) * ((5 * r₃ - 7 * r₂ + 2) / m - (15 * r₃ - 9 * r₂ + 2) / m ^ 2) =
      (5 * r₃ - 7 * r₂ + 2) * ((p k : ℝ) / m) -
        (15 * r₃ - 9 * r₂ + 2) * ((p k : ℝ) / m) * m⁻¹ by field_simp [hm_pos.ne']]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hpm_nn]
    exact mul_le_mul_of_nonneg_left hratio_le (abs_nonneg _)
  · rw [abs_mul, abs_mul, abs_of_nonneg hpm_nn, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_le (abs_nonneg _))
      (inv_nonneg.mpr hm_pos.le)
where
  firstHalf_card_asymp_ratio (h : IsEllipticalNullArray n p P S u ξ τ) :
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ k in atTop,
        0 < ((n k / 2 : ℕ) : ℝ) ∧ (p k : ℝ) / ((n k / 2 : ℕ) : ℝ) ≤ 2 * c₂ := by
    obtain ⟨c₁, hc₁, c₂, hc₂, hp_ev⟩ := h.p_asymp_n
    refine ⟨c₁, hc₁, c₂, hc₂, hp_ev.mono fun k hk ↦ ?_⟩
    obtain ⟨a, ha⟩ := h.n_even k
    have hn_pos := h.n_pos k
    have hm_pos : (0 : ℝ) < ((n k / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2m : (n k : ℝ) = 2 * ((n k / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n k = 2 * (n k / 2))
    refine ⟨hm_pos, (div_le_iff₀ hm_pos).mpr ?_⟩
    nlinarith [hk.2, h2m]

private lemma tendsto_var_mainterm_part1 (h : IsEllipticalNullArray n p P S u ξ τ)
    (hdiag : ∀ k j, S k j j = 1) :
    Tendsto (fun k ↦ Var[fun ω ↦ ∑ j : Fin (p k),
        (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) *
          (((1 / 3 : ℝ) * ((n k / 2 : ℕ) : ℝ)⁻¹) * ∑ i ∈ firstHalf (n k),
            (obsVec S u ξ k i ω j ^ 4 -
              ∫ ω', obsVec S u ξ k ⟨0, h.n_pos k⟩ ω' j ^ 4 ∂P k)); P k] / sigmaSq1 (S k))
      atTop (𝓝 0) := by
  let A₀ : ∀ k, Fin (p k) → EuclideanSpace ℝ (Fin (p k)) → ℝ := fun _ j x ↦ x j ^ 2 - 1
  let B₀ : ∀ k, Fin (p k) → EuclideanSpace ℝ (Fin (p k)) → ℝ := fun k j x ↦
    x j ^ 4 - 3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2
  obtain ⟨hA_meas, hA_mem4, hA_mean0, MA, hMA, hAM_ev⟩ := obsVec_A0_props h hdiag
  have hB_meas : ∀ k j, Measurable (B₀ k j) := fun k j ↦
    ((EuclideanSpace.proj j).continuous.pow 4).measurable.sub measurable_const
  have hB_mem4 : ∀ k j, MemLp (fun ω ↦ B₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω)) 4 (P k) := by
    intro k j
    have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
    exact (memLp_obsVec_coord_pow_t1 h k ⟨0, h.n_pos k⟩ j (d := 4) (m := 4) (by decide)
      le_rfl).sub (memLp_const _)
  have hB_mean0 : ∀ k j, ∫ ω, B₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) ∂P k = 0 := by
    intro k j
    have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
    change ∫ ω, (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j ^ 4 -
      3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) ∂P k = 0
    have hint4 : Integrable (fun ω ↦ obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j ^ 4) (P k) :=
      integrable_obsVec_coord_even_pow h k ⟨0, h.n_pos k⟩ j (m := 2) (by decide) (by decide)
    rw [integral_sub hint4 (integrable_const _),
      integral_obsVec_coord_pow_four h k ⟨0, h.n_pos k⟩ j,
      hdiag k j, one_pow, mul_one, integral_const, probReal_univ, one_smul, sub_self]
  obtain ⟨Cₘ, hCₘ, hmom_ev⟩ := exists_obsVec_coord_even_moment_bound h hdiag
  have hr2 := tendsto_ellipticalRatio_one h 2 (by decide)
  have hr3 := tendsto_ellipticalRatio_one h 3 (by decide)
  have hr4 := tendsto_ellipticalRatio_one h 4 (by decide)
  let M : ℝ := max MA (8 * (Cₘ + (3 * 2) ^ 4))
  have hM : 0 ≤ M := le_trans hMA.le (le_max_left _ _)
  have hM_ev : ∀ᶠ k in atTop, ∀ j : Fin (p k),
      ∫ ω, B₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) ^ 4 ∂P k ≤ M ∧
        ∫ ω, A₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) ^ 4 ∂P k ≤ M := by
    filter_upwards [hAM_ev, hmom_ev, hr2.eventually (Metric.ball_mem_nhds 1 one_pos)] with
      k hkA hkm hr2b j
    refine ⟨?_, (hkA j).trans (le_max_left _ _)⟩
    have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
    let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
    have hr2_le2 : ellipticalRatio (P k) (p k) (ξ k i₀) 2 ≤ 2 := by
      rw [Real.dist_eq] at hr2b; linarith [(abs_lt.mp hr2b).2]
    have hr2_nn : 0 ≤ ellipticalRatio (P k) (p k) (ξ k i₀) 2 := ellipticalRatio_nonneg _ _ _ _
    have hint16 := integrable_obsVec_coord_even_pow h k i₀ j (m := 8) (by decide) le_rfl
    have hB4_int : Integrable (fun ω ↦ B₀ k j (obsVec S u ξ k i₀ ω) ^ 4) (P k) :=
      ((hB_mem4 k j).integrable_norm_pow (by decide)).mono'
        ((hB_mem4 k j).aestronglyMeasurable.pow 4)
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs])
    have hpt (ω : Ω k) : B₀ k j (obsVec S u ξ k i₀ ω) ^ 4 ≤
        8 * (obsVec S u ξ k i₀ ω j ^ (2 * 8) + (3 * 2 : ℝ) ^ 4) := by
      dsimp only [B₀]
      have h1 := sub_pow_four_le (obsVec S u ξ k i₀ ω j ^ 4)
        (3 * ellipticalRatio (P k) (p k) (ξ k i₀) 2)
      have hpow : (obsVec S u ξ k i₀ ω j ^ 4) ^ 4 = obsVec S u ξ k i₀ ω j ^ (2 * 8) := by ring
      have hc4 : (3 * ellipticalRatio (P k) (p k) (ξ k i₀) 2) ^ 4 ≤ (3 * 2 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      linarith
    refine ((integral_mono hB4_int ((hint16.add (integrable_const _)).const_mul 8) hpt).trans
      ?_).trans (le_max_right _ _)
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hint16 (integrable_const _), integral_const,
      probReal_univ, one_smul]
    linarith [hkm 8 (by decide) le_rfl i₀ j]
  let r₂ := fun k ↦ ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2
  let r₃ := fun k ↦ ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3
  let r₄ := fun k ↦ ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4
  let a : ℕ → ℝ := fun k ↦
    (96 * r₄ k * (2 * r₂ k + |r₂ k - 1|) + 18 * r₂ k * |r₄ k - r₂ k ^ 2|) +
      (144 * r₃ k ^ 2 + 72 * r₃ k * |r₃ k - r₂ k|)
  let b : ℕ → ℝ := fun k ↦
    9 * |r₄ k - r₂ k ^ 2| * |r₂ k - 1| + 9 * (r₃ k - r₂ k) ^ 2
  have ha_lim : Tendsto a atTop (𝓝 336) := by
    have hlim : Tendsto a atTop (𝓝 ((96 * 1 * (2 * 1 + |1 - 1|) + 18 * 1 * |1 - 1 ^ 2|) +
        (144 * 1 ^ 2 + 72 * 1 * |1 - 1|))) :=
      ((((hr4.const_mul 96).mul ((hr2.const_mul 2).add ((hr2.sub tendsto_const_nhds).abs))).add
        ((hr2.const_mul 18).mul ((hr4.sub (hr2.pow 2)).abs))).add
        (((hr3.pow 2).const_mul 144).add ((hr3.const_mul 72).mul ((hr3.sub hr2).abs))))
    norm_num at hlim; exact hlim
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have hlim : Tendsto b atTop (𝓝 (9 * |1 - 1 ^ 2| * |1 - 1| + 9 * (1 - 1) ^ 2)) :=
      (((hr4.sub (hr2.pow 2)).abs.const_mul 9).mul (hr2.sub tendsto_const_nhds).abs).add
        (((hr3.sub hr2).pow 2).const_mul 9)
    norm_num at hlim; exact hlim
  have ha_bdd : ∃ A : ℝ, ∀ᶠ k in atTop, |a k| ≤ A :=
    ⟨337, (ha_lim.eventually (Metric.ball_mem_nhds 336 one_pos)).mono fun k hk ↦ by
      rw [Real.dist_eq] at hk
      have htri := abs_sub_abs_le_abs_sub (a k) 336
      norm_num at htri; linarith⟩
  have hcov_ev : ∀ᶠ k in atTop, ∀ j l : Fin (p k),
      |cov[fun ω ↦ B₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω),
          fun ω ↦ B₀ k l (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω); P k] *
        cov[fun ω ↦ A₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω),
          fun ω ↦ A₀ k l (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω); P k]| +
      |cov[fun ω ↦ B₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω),
          fun ω ↦ A₀ k l (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω); P k] *
        cov[fun ω ↦ A₀ k j (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω),
          fun ω ↦ B₀ k l (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω); P k]| ≤
      |a k| * corrMatrix (S k) j l ^ 2 + |b k| := Eventually.of_forall fun k j l ↦ by
    have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
    let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
    have hm2_j : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 2) (P k) :=
      integrable_obsVec_coord_even_pow h k i₀ j (m := 1) le_rfl (by decide)
    have hm2_l : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω l ^ 2) (P k) :=
      integrable_obsVec_coord_even_pow h k i₀ l (m := 1) le_rfl (by decide)
    have hm4_j : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 4) (P k) :=
      integrable_obsVec_coord_even_pow h k i₀ j (m := 2) (by decide) (by decide)
    have hm4_l : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω l ^ 4) (P k) :=
      integrable_obsVec_coord_even_pow h k i₀ l (m := 2) (by decide) (by decide)
    have hR := corrMatrix_eq_self_of_diag_one (hdiag k)
    have hR2_le : corrMatrix (S k) j l ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _)
        (abs_corrMatrix_le_one (h.sigma_posSemidef k) (h.sigma_diag_pos k) j l) 2).trans_eq
        (one_pow 2)
    have hR4_le : corrMatrix (S k) j l ^ 4 ≤ corrMatrix (S k) j l ^ 2 := by
      have : corrMatrix (S k) j l ^ 4 =
          corrMatrix (S k) j l ^ 2 * corrMatrix (S k) j l ^ 2 := by ring
      rw [this]; exact mul_le_of_le_one_right (sq_nonneg _) hR2_le
    have hr2_nn : 0 ≤ r₂ k := ellipticalRatio_nonneg _ _ _ _
    have hr3_nn : 0 ≤ r₃ k := ellipticalRatio_nonneg _ _ _ _
    have hr4_nn : 0 ≤ r₄ k := ellipticalRatio_nonneg _ _ _ _
    have hBB : |cov[fun ω ↦ B₀ k j (obsVec S u ξ k i₀ ω),
        fun ω ↦ B₀ k l (obsVec S u ξ k i₀ ω); P k]| ≤
        96 * r₄ k * corrMatrix (S k) j l ^ 2 + 9 * |r₄ k - r₂ k ^ 2| := by
      change |cov[fun ω ↦ obsVec S u ξ k i₀ ω j ^ 4 - 3 * r₂ k,
        fun ω ↦ obsVec S u ξ k i₀ ω l ^ 4 - 3 * r₂ k; P k]| ≤ _
      rw [covariance_sub_const_left hm4_j, covariance_sub_const_right hm4_l,
        cov_obsVec_pow_four_pow_four h k i₀ j l, hdiag k j, hdiag k l, hR]
      rw [hR] at hR4_le
      have heq : ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 *
          (72 * 1 * 1 * S k j l ^ 2 + 24 * S k j l ^ 4) +
          9 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2) * 1 ^ 2 * 1 ^ 2 =
          (24 * r₄ k * S k j l ^ 4 + 72 * r₄ k * S k j l ^ 2) + 9 * (r₄ k - r₂ k ^ 2) := by
        dsimp only [r₂, r₄]; ring
      rw [heq]
      have htri := abs_add_le (24 * r₄ k * S k j l ^ 4 + 72 * r₄ k * S k j l ^ 2)
        (9 * (r₄ k - r₂ k ^ 2))
      rw [abs_of_nonneg (by positivity : 0 ≤ 24 * r₄ k * S k j l ^ 4 + 72 * r₄ k * S k j l ^ 2),
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)] at htri
      nlinarith [mul_nonneg (by positivity : 0 ≤ 24 * r₄ k) (sub_nonneg.mpr hR4_le)]
    have hAA : |cov[fun ω ↦ A₀ k j (obsVec S u ξ k i₀ ω),
        fun ω ↦ A₀ k l (obsVec S u ξ k i₀ ω); P k]| ≤
        2 * r₂ k * corrMatrix (S k) j l ^ 2 + |r₂ k - 1| := by
      change |cov[fun ω ↦ obsVec S u ξ k i₀ ω j ^ 2 - 1,
        fun ω ↦ obsVec S u ξ k i₀ ω l ^ 2 - 1; P k]| ≤ _
      rw [covariance_sub_const_left hm2_j, covariance_sub_const_right hm2_l,
        cov_obsVec_sq_sq h k i₀ j l, hdiag k j, hdiag k l, hR]
      have heq : 2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 * S k j l ^ 2 +
          (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1) * 1 * 1 =
          2 * r₂ k * S k j l ^ 2 + (r₂ k - 1) := by dsimp only [r₂]; ring
      rw [heq]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_of_nonneg (by positivity)]
    have hBA : |cov[fun ω ↦ B₀ k j (obsVec S u ξ k i₀ ω),
        fun ω ↦ A₀ k l (obsVec S u ξ k i₀ ω); P k]| ≤
        12 * r₃ k * corrMatrix (S k) j l ^ 2 + 3 * |r₃ k - r₂ k| := by
      change |cov[fun ω ↦ obsVec S u ξ k i₀ ω j ^ 4 - 3 * r₂ k,
        fun ω ↦ obsVec S u ξ k i₀ ω l ^ 2 - 1; P k]| ≤ _
      rw [covariance_sub_const_left hm4_j, covariance_sub_const_right hm2_l,
        covariance_comm, cov_obsVec_sq_pow_four h k i₀ j l, hdiag k j, hdiag k l, hR]
      have heq : 12 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 * 1 * S k j l ^ 2 +
          3 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) * 1 ^ 2 * 1 =
          12 * r₃ k * S k j l ^ 2 + 3 * (r₃ k - r₂ k) := by dsimp only [r₂, r₃]; ring
      rw [heq]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hAB : |cov[fun ω ↦ A₀ k j (obsVec S u ξ k i₀ ω),
        fun ω ↦ B₀ k l (obsVec S u ξ k i₀ ω); P k]| ≤
        12 * r₃ k * corrMatrix (S k) j l ^ 2 + 3 * |r₃ k - r₂ k| := by
      change |cov[fun ω ↦ obsVec S u ξ k i₀ ω j ^ 2 - 1,
        fun ω ↦ obsVec S u ξ k i₀ ω l ^ 4 - 3 * r₂ k; P k]| ≤ _
      rw [covariance_sub_const_left hm2_j, covariance_sub_const_right hm4_l,
        cov_obsVec_sq_pow_four h k i₀ l j, hdiag k j, hdiag k l, hR,
        (h.sigma_posSemidef k).isHermitian.isSymm.apply l j]
      have heq : 12 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 * 1 * S k l j ^ 2 +
          3 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) * 1 ^ 2 * 1 =
          12 * r₃ k * S k l j ^ 2 + 3 * (r₃ k - r₂ k) := by dsimp only [r₂, r₃]; ring
      rw [heq]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [abs_mul, abs_mul]
    have hp1 : |cov[fun ω ↦ B₀ k j (obsVec S u ξ k i₀ ω),
          fun ω ↦ B₀ k l (obsVec S u ξ k i₀ ω); P k]| *
        |cov[fun ω ↦ A₀ k j (obsVec S u ξ k i₀ ω),
          fun ω ↦ A₀ k l (obsVec S u ξ k i₀ ω); P k]| ≤
        (96 * r₄ k * (2 * r₂ k + |r₂ k - 1|) + 18 * r₂ k * |r₄ k - r₂ k ^ 2|) *
          corrMatrix (S k) j l ^ 2 + 9 * |r₄ k - r₂ k ^ 2| * |r₂ k - 1| := by
      have hmul := mul_le_mul hBB hAA (abs_nonneg _) (by positivity)
      nlinarith [mul_nonneg (by positivity : 0 ≤ 96 * r₄ k * (2 * r₂ k)) (sub_nonneg.mpr hR4_le)]
    have hp2 : |cov[fun ω ↦ B₀ k j (obsVec S u ξ k i₀ ω),
          fun ω ↦ A₀ k l (obsVec S u ξ k i₀ ω); P k]| *
        |cov[fun ω ↦ A₀ k j (obsVec S u ξ k i₀ ω),
          fun ω ↦ B₀ k l (obsVec S u ξ k i₀ ω); P k]| ≤
        (144 * r₃ k ^ 2 + 72 * r₃ k * |r₃ k - r₂ k|) * corrMatrix (S k) j l ^ 2 +
          9 * (r₃ k - r₂ k) ^ 2 := by
      have hmul := mul_le_mul hBA hAB (abs_nonneg _) (by positivity)
      have hsq : |r₃ k - r₂ k| * |r₃ k - r₂ k| = (r₃ k - r₂ k) ^ 2 := by rw [← sq, sq_abs]
      nlinarith [mul_nonneg (by positivity : 0 ≤ 144 * r₃ k ^ 2) (sub_nonneg.mpr hR4_le)]
    have ha_nn : 0 ≤ a k := by dsimp only [a]; positivity
    have hb_nn : 0 ≤ b k := by dsimp only [b]; positivity
    rw [abs_of_nonneg ha_nn, abs_of_nonneg hb_nn]
    dsimp only [a, b]; linarith
  have htot := tendsto_inv_half_pow_four_mul_var_sum_mul_div_sigmaSq1 h B₀ A₀ hB_meas hA_meas
    hB_mem4 hA_mem4 hB_mean0 hA_mean0 (by norm_num : (0 : ℝ) ≤ 1 / 9) hM hM_ev ha_bdd hb_lim
    hcov_ev
  refine htot.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  have hm_pos : 0 < n k / 2 := by obtain ⟨a, ha⟩ := h.n_even k; have := h.n_pos k; omega
  have hm_ne : ((n k / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hrew : (fun ω ↦ ∑ j : Fin (p k),
      (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) *
        (((1 / 3 : ℝ) * ((n k / 2 : ℕ) : ℝ)⁻¹) * ∑ i ∈ firstHalf (n k),
          (obsVec S u ξ k i ω j ^ 4 -
            ∫ ω', obsVec S u ξ k ⟨0, h.n_pos k⟩ ω' j ^ 4 ∂P k))) =
      fun ω ↦ ((1 / 3 : ℝ) * ((n k / 2 : ℕ) : ℝ)⁻¹ ^ 2) * ∑ j : Fin (p k),
        (∑ i₁ ∈ firstHalf (n k), B₀ k j (obsVec S u ξ k i₁ ω)) *
          (∑ i₂ ∈ firstHalf (n k), A₀ k j (obsVec S u ξ k i₂ ω)) := funext fun ω ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hx4 : ∫ ω', obsVec S u ξ k ⟨0, h.n_pos k⟩ ω' j ^ 4 ∂P k =
        3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 := by
      rw [integral_obsVec_coord_pow_four h k ⟨0, h.n_pos k⟩ j, hdiag k j, one_pow, mul_one]
    have hdev : sampleCovFirst (sampleArr S u ξ k ω) j j - 1 =
        ((n k / 2 : ℕ) : ℝ)⁻¹ * ∑ i ∈ firstHalf (n k), A₀ k j (obsVec S u ξ k i ω) := by
      simp only [sampleCovFirst_apply, sampleArr_apply, A₀, ← sq, Finset.sum_sub_distrib,
        Finset.sum_const, firstHalf_card, nsmul_eq_mul]; field_simp [hm_ne]
    rw [hdev, hx4]; change (((n k / 2 : ℕ) : ℝ)⁻¹ * ∑ i ∈ firstHalf (n k), A₀ k j _) *
      (((1 / 3 : ℝ) * ((n k / 2 : ℕ) : ℝ)⁻¹) * ∑ i ∈ firstHalf (n k), B₀ k j _) = _
    ring
  rw [hrew, variance_const_mul]
  congr 1; ring

private lemma tendsto_var_mainterm_part3 (h : IsEllipticalNullArray n p P S u ξ τ)
    (hdiag : ∀ k j, S k j j = 1) :
    Tendsto (fun k ↦ Var[fun ω ↦ ∑ j : Fin (p k),
      (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 3; P k] / sigmaSq1 (S k))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hros_ev⟩ := exists_eLpNorm_sampleCovFirst_diag_sub_one_le h hdiag
  obtain ⟨_, _, c₂, hc₂, hp_ev⟩ := h.p_asymp_n
  have hlim : Tendsto (fun k ↦ (3 / 8 * c₂ ^ 2 * C ^ 6) * (n k : ℝ)⁻¹) atTop (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp h.n_tendsto)).const_mul (3 / 8 * c₂ ^ 2 * C ^ 6)
    simpa only [Function.comp_def, mul_zero] using h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ div_nonneg (variance_nonneg _ _) (sigmaSq1_nonneg _)) ?_
  filter_upwards [hros_ev, hp_ev] with k hk_ros hk_p
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
  have hsig_lb : (8 / 3 : ℝ) ≤ sigmaSq1 (S k) := eight_div_three_le_sigmaSq1 (h.p_pos k) (S k)
  have h6_j (j : Fin (p k)) : Integrable (fun ω ↦
      (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 6) (P k) ∧
      ∫ ω, (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 6 ∂P k ≤ C ^ 6 / (n k : ℝ) ^ 3 := by
    have h6 := integrable_even_pow_and_eq_eLpNorm (m := 3) (by decide) (by decide)
      (memLp_sampleCovFirst_diag_sub_one h k j)
    refine ⟨h6.1, h6.2.le.trans ?_⟩
    have hle := hk_ros 6 (by norm_num) j
    calc (eLpNorm (fun ω ↦ sampleCovFirst (sampleArr S u ξ k ω) j j - 1) 6 (P k)).toReal ^ 6
        ≤ (C / √(n k : ℝ)) ^ 6 := pow_le_pow_left₀ ENNReal.toReal_nonneg hle 6
      _ = C ^ 6 / (n k : ℝ) ^ 3 := by
          rw [div_pow, show √(n k : ℝ) ^ 6 = (√(n k : ℝ) ^ 2) ^ 3 by ring, Real.sq_sqrt hn_pos.le]
  have hmem2 : MemLp (fun ω ↦ ∑ j : Fin (p k),
      (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 3) 2 (P k) :=
    MeasureTheory.memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_two_iff_integrable_sq
        ((memLp_sampleCovFirst_diag_sub_one h k j).aestronglyMeasurable.pow 3)).mpr
        ((h6_j j).1.congr (Eventually.of_forall fun _ ↦ by
          change _ = ((sampleCovFirst _ j j - 1) ^ 3) ^ 2; ring))
  have hvar_le : Var[fun ω ↦ ∑ j : Fin (p k),
      (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 3; P k] ≤
      (p k : ℝ) ^ 2 * (C ^ 6 / (n k : ℝ) ^ 3) := by
    have hsub : Var[fun ω ↦ ∑ j : Fin (p k),
        (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 3; P k] ≤
        ∫ ω, (∑ j : Fin (p k), (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 3) ^ 2 ∂P k := by
      have hv := variance_eq_sub hmem2
      simp only [Pi.pow_apply] at hv
      linarith [sq_nonneg (∫ ω, ∑ j : Fin (p k),
        (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 3 ∂P k)]
    refine hsub.trans ?_
    have hsq_int : Integrable (fun ω ↦ (∑ j : Fin (p k),
        (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 3) ^ 2) (P k) :=
      (memLp_two_iff_integrable_sq hmem2.aestronglyMeasurable).mp hmem2
    have hpt (ω : Ω k) : (∑ j : Fin (p k),
        (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 3) ^ 2 ≤
        (p k : ℝ) * ∑ j : Fin (p k), (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 6 := by
      refine (sum_sq_le_card_mul_sum_sq _).trans_eq ?_
      congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    refine (integral_mono hsq_int ((MeasureTheory.integrable_finsetSum _ fun j _ ↦
      (h6_j j).1).const_mul _) hpt).trans ?_
    rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun j _ ↦ (h6_j j).1]
    have hsum : ∑ j : Fin (p k),
        ∫ ω, (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 6 ∂P k ≤
        (p k : ℝ) * (C ^ 6 / (n k : ℝ) ^ 3) :=
      (Finset.sum_le_sum fun j _ ↦ (h6_j j).2).trans_eq (by simp [nsmul_eq_mul])
    nlinarith [Nat.cast_nonneg (α := ℝ) (p k)]
  refine (div_le_div₀ (by positivity) hvar_le (by norm_num) hsig_lb).trans ?_
  have hp_sq : (p k : ℝ) ^ 2 ≤ c₂ ^ 2 * (n k : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_p.2 2; rwa [mul_pow] at this
  calc (p k : ℝ) ^ 2 * (C ^ 6 / (n k : ℝ) ^ 3) / (8 / 3)
      ≤ (c₂ ^ 2 * (n k : ℝ) ^ 2) * (C ^ 6 / (n k : ℝ) ^ 3) / (8 / 3) := by gcongr
    _ = 3 / 8 * c₂ ^ 2 * C ^ 6 * (n k : ℝ)⁻¹ := by field_simp [hn_pos.ne']

private lemma tendsto_var_mainterm_part4 (h : IsEllipticalNullArray n p P S u ξ τ)
    (hdiag : ∀ k j, S k j j = 1) :
    Tendsto (fun k ↦ (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1) ^ 2 *
      Var[fun ω ↦ ∑ j : Fin (p k), (sampleCovFirst (sampleArr S u ξ k ω) j j - 1); P k] /
        sigmaSq1 (S k)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hros_ev⟩ := exists_eLpNorm_sampleCovFirst_diag_sub_one_le h hdiag
  have hpr2 := tendsto_mul_ellipticalRatio_two_sub_one h
  have hlim : Tendsto (fun k ↦ (3 / 8 * ((|τ - 2| + 1) ^ 2 * C ^ 2)) * (n k : ℝ)⁻¹)
      atTop (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp h.n_tendsto)).const_mul
      (3 / 8 * ((|τ - 2| + 1) ^ 2 * C ^ 2))
    simpa only [Function.comp_def, mul_zero] using h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦
      div_nonneg (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) (sigmaSq1_nonneg _)) ?_
  filter_upwards [hros_ev, hpr2.eventually (Metric.ball_mem_nhds (τ - 2) one_pos)] with
    k hk_ros hball
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
  have hsig_lb : (8 / 3 : ℝ) ≤ sigmaSq1 (S k) := eight_div_three_le_sigmaSq1 (h.p_pos k) (S k)
  have h2_j (j : Fin (p k)) : Integrable (fun ω ↦
      (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2) (P k) ∧
      ∫ ω, (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2 ∂P k ≤ C ^ 2 / (n k : ℝ) := by
    have h2 := integrable_even_pow_and_eq_eLpNorm (m := 1) one_pos (by decide)
      (memLp_sampleCovFirst_diag_sub_one h k j)
    refine ⟨h2.1, h2.2.le.trans ?_⟩
    have hle := hk_ros 2 (by norm_num) j
    calc (eLpNorm (fun ω ↦ sampleCovFirst (sampleArr S u ξ k ω) j j - 1) 2 (P k)).toReal ^ 2
        ≤ (C / √(n k : ℝ)) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
      _ = C ^ 2 / (n k : ℝ) := by rw [div_pow, Real.sq_sqrt hn_pos.le]
  have hmem2 : MemLp (fun ω ↦ ∑ j : Fin (p k),
      (sampleCovFirst (sampleArr S u ξ k ω) j j - 1)) 2 (P k) :=
    MeasureTheory.memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_sampleCovFirst_diag_sub_one h k j).mono_exponent (by norm_num)
  have hvar_le : Var[fun ω ↦ ∑ j : Fin (p k),
      (sampleCovFirst (sampleArr S u ξ k ω) j j - 1); P k] ≤
      (p k : ℝ) ^ 2 * (C ^ 2 / (n k : ℝ)) := by
    have h1 : Var[fun ω ↦ ∑ j : Fin (p k), (sampleCovFirst (sampleArr S u ξ k ω) j j - 1); P k] ≤
        ∫ ω, (∑ j : Fin (p k), (sampleCovFirst (sampleArr S u ξ k ω) j j - 1)) ^ 2 ∂P k := by
      have hv := variance_eq_sub hmem2
      simp only [Pi.pow_apply] at hv
      linarith [sq_nonneg (∫ ω, ∑ j : Fin (p k),
        (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ∂P k)]
    refine h1.trans ?_
    have hsq_int := (memLp_two_iff_integrable_sq hmem2.aestronglyMeasurable).mp hmem2
    refine (integral_mono hsq_int ((MeasureTheory.integrable_finsetSum _ fun j _ ↦
      (h2_j j).1).const_mul _) fun ω ↦ sum_sq_le_card_mul_sum_sq _).trans ?_
    rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun j _ ↦ (h2_j j).1]
    have hsum : ∑ j : Fin (p k),
        ∫ ω, (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2 ∂P k ≤
        (p k : ℝ) * (C ^ 2 / (n k : ℝ)) :=
      (Finset.sum_le_sum fun j _ ↦ (h2_j j).2).trans_eq (by simp [nsmul_eq_mul])
    nlinarith [Nat.cast_nonneg (α := ℝ) (p k)]
  have hpr2_sq : ((p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)) ^ 2 ≤
      (|τ - 2| + 1) ^ 2 := by
    rw [Real.dist_eq] at hball
    have habs : |(p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)| ≤
        |τ - 2| + 1 := by
      linarith [abs_sub_abs_le_abs_sub ((p k : ℝ) *
        (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)) (τ - 2)]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  refine (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left hvar_le (sq_nonneg _)) (by norm_num) hsig_lb).trans ?_
  calc (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1) ^ 2 *
        ((p k : ℝ) ^ 2 * (C ^ 2 / (n k : ℝ))) / (8 / 3)
      = ((p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)) ^ 2 *
          (C ^ 2 / (n k : ℝ)) / (8 / 3) := by ring
    _ ≤ (|τ - 2| + 1) ^ 2 * (C ^ 2 / (n k : ℝ)) / (8 / 3) := by gcongr
    _ = 3 / 8 * ((|τ - 2| + 1) ^ 2 * C ^ 2) * (n k : ℝ)⁻¹ := by field_simp [hn_pos.ne']

/-- **Lemma B.3 (`lem:mainterm`)**: under `IsEllipticalNullArray` with unit-diagonal scatter,
`(1 / σ_{n,1}) ∑_{j=1}^p (Σ̃_{jj} - 1)(ℓ_j + Δ_j) →_P 0`. -/
theorem tendstoInProbZero_sum_diag_dev_mul_ell_add_delta
    (h : IsEllipticalNullArray n p P S u ξ τ) (hdiag : ∀ k j, S k j j = 1) :
    TendstoInProbZero P (fun k ω ↦ (∑ j : Fin (p k),
      (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) *
        (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
          deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j)) /
      √(sigmaSq1 (S k))) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  let Z (k : ℕ) (ω : Ω k) : ℝ := ∑ j : Fin (p k),
    (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) *
      (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
        deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j)
  have hZ_mem2 (k : ℕ) : MemLp (Z k) 2 (P k) :=
    MeasureTheory.memLp_finsetSum Finset.univ fun j _ ↦
      memLp_two_mul_of_memLp_four ((memLp_sampleCovFirst_diag_sub_one h k j).mono_exponent
        (by norm_num)) (memLp_ell_add_delta_coord h k j)
  have hvar_lim : Tendsto (fun k ↦ Var[Z k; P k] / sigmaSq1 (S k)) atTop (𝓝 0) := by
    have h4 := (((tendsto_var_mainterm_part1 h hdiag).add
      ((tendsto_var_sum_diag_dev_sq h hdiag).const_mul 4)).add
      (tendsto_var_mainterm_part3 h hdiag)).add
      (tendsto_var_mainterm_part4 h hdiag) |>.const_mul 4
    simp only [mul_zero, add_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
      (Eventually.of_forall fun _ ↦ div_nonneg (variance_nonneg _ _) (sigmaSq1_nonneg _))
      (Eventually.of_forall fun k ↦ ?_)
    let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
    let v₁ : Ω k → ℝ := fun ω ↦ ∑ j : Fin (p k), (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) *
      (((1 / 3 : ℝ) * ((n k / 2 : ℕ) : ℝ)⁻¹) * ∑ i ∈ firstHalf (n k),
        (obsVec S u ξ k i ω j ^ 4 - ∫ ω', obsVec S u ξ k i₀ ω' j ^ 4 ∂P k))
    let v₂ : Ω k → ℝ := fun ω ↦ -2 * ∑ j : Fin (p k),
      (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2
    let v₃ : Ω k → ℝ := fun ω ↦ -∑ j : Fin (p k),
      (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 3
    let v₄ : Ω k → ℝ := fun ω ↦ (ellipticalRatio (P k) (p k) (ξ k i₀) 2 - 1) *
      ∑ j : Fin (p k), (sampleCovFirst (sampleArr S u ξ k ω) j j - 1)
    have hv1 : MemLp v₁ 2 (P k) := MeasureTheory.memLp_finsetSum _ fun j _ ↦
      memLp_two_mul_of_memLp_four
        ((memLp_sampleCovFirst_diag_sub_one h k j).mono_exponent (by norm_num))
        ((MeasureTheory.memLp_finsetSum _ fun i _ ↦
          (memLp_obsVec_coord_pow_t1 h k i j (d := 4) (m := 4) (by decide) le_rfl).sub
            (memLp_const _)).const_mul _)
    have hv2 : MemLp v₂ 2 (P k) := (MeasureTheory.memLp_finsetSum _ fun j _ ↦
      (memLp_two_mul_of_memLp_four
        ((memLp_sampleCovFirst_diag_sub_one h k j).mono_exponent (by norm_num))
        ((memLp_sampleCovFirst_diag_sub_one h k j).mono_exponent (by norm_num))).ae_eq
        (Eventually.of_forall fun _ ↦ by ring)).const_mul _
    have hv3 : MemLp v₃ 2 (P k) := (MeasureTheory.memLp_finsetSum _ fun j _ ↦
      (memLp_two_iff_integrable_sq
        (((memLp_sampleCovFirst_diag_sub_one h k j).aestronglyMeasurable).pow 3)).mpr
        ((integrable_even_pow_and_eq_eLpNorm (m := 3) (by decide) (by decide)
          (memLp_sampleCovFirst_diag_sub_one h k j)).1.congr
          (Eventually.of_forall fun _ ↦ by
            change _ = ((sampleCovFirst _ j j - 1) ^ 3) ^ 2; ring))).neg
    have hv4 : MemLp v₄ 2 (P k) := (MeasureTheory.memLp_finsetSum _ fun j _ ↦
      (memLp_sampleCovFirst_diag_sub_one h k j).mono_exponent (by norm_num)).const_mul _
    have hZ_eq : Z k = fun ω ↦ v₁ ω + v₂ ω + v₃ ω + v₄ ω := funext fun ω ↦ by
      dsimp only [Z, v₁, v₂, v₃, v₄]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ellCoord_def, deltaCoord_def, integral_obsVec_coord_pow_four h k i₀ j, hdiag k j,
        one_pow, mul_one]
      simp only [sampleArr_apply]
      ring
    rw [hZ_eq]
    have hsig_pos : 0 < sigmaSq1 (S k) :=
      lt_of_lt_of_le (by norm_num) (eight_div_three_le_sigmaSq1 (h.p_pos k) (S k))
    have hle := variance_sum_four_le hv1 hv2 hv3 hv4
    have hv2_eq : Var[v₂; P k] = 4 * Var[fun ω ↦ ∑ j : Fin (p k),
        (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2; P k] := by
      simpa only [v₂] using (variance_const_mul (-2) (fun ω ↦ ∑ j : Fin (p k),
        (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2) (P k)).trans (by ring)
    have hv3_eq : Var[v₃; P k] = Var[fun ω ↦ ∑ j : Fin (p k),
        (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 3; P k] := by
      change Var[-fun ω ↦ ∑ j : Fin (p k),
        (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 3; P k] = _
      exact variance_neg
    have hv4_eq : Var[v₄; P k] = (ellipticalRatio (P k) (p k) (ξ k i₀) 2 - 1) ^ 2 *
        Var[fun ω ↦ ∑ j : Fin (p k), (sampleCovFirst (sampleArr S u ξ k ω) j j - 1); P k] :=
      variance_const_mul _ _ _
    rw [hv2_eq, hv3_eq, hv4_eq] at hle
    refine (div_le_div_of_nonneg_right hle hsig_pos.le).trans_eq ?_
    ring
  have hZ_div (k : ℕ) : MemLp (fun ω ↦ Z k ω / √(sigmaSq1 (S k))) 2 (P k) :=
    ((hZ_mem2 k).const_mul (√(sigmaSq1 (S k)))⁻¹).ae_eq
      (Eventually.of_forall fun _ ↦ by rw [inv_mul_eq_div])
  have hL2 : Tendsto (fun k ↦ ∫ ω, (Z k ω / √(sigmaSq1 (S k))) ^ 2 ∂P k) atTop (𝓝 0) := by
    have hmean_sq := (tendsto_mean_sum_diag_dev_mul_ell_add_delta h hdiag).pow 2
    rw [zero_pow two_ne_zero] at hmean_sq
    have hsum_lim := hvar_lim.add hmean_sq
    rw [add_zero] at hsum_lim
    refine hsum_lim.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    have hsig_nn : 0 ≤ sigmaSq1 (S k) := sigmaSq1_nonneg (S k)
    have hve := variance_eq_sub (hZ_div k)
    simp only [Pi.pow_apply] at hve
    have hvar_div : Var[fun ω ↦ Z k ω / √(sigmaSq1 (S k)); P k] =
        Var[Z k; P k] / sigmaSq1 (S k) := by
      simp_rw [div_eq_inv_mul]
      rw [variance_const_mul, inv_pow, Real.sq_sqrt hsig_nn, inv_mul_eq_div]
    rw [hvar_div, integral_div] at hve
    linarith
  exact TendstoInProbZero.of_integral_sq_tendsto
    (Eventually.of_forall fun k ↦ (hZ_div k).integrable_sq) hL2

end LemmaMaintermProof

/-! ### 3. Lemma B.2 (`lem:epilson`): Ratio-Error Term Negligibility -/

section LemmaEpsilonProof

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

private lemma etaCoord_sq_le {n p : ℕ} (hn_half : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / 2)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    etaCoord n x j ^ 2 ≤ 64 * (sampleCovFirst x j j - 1) ^ 4 +
      (2 + 8 * (sampleCovFirst x j j - 1) ^ 2) * (if diagEventA n x j then 0 else 1) := by
  set a := sampleCovFirst x j j
  by_cases hA : diagEventA n x j
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hA h), mul_zero, add_zero]
    have ha_ge : 1 / 2 ≤ a := by
      have habs := (diagEventA_iff n x j).mp hA
      linarith [(abs_le.mp habs).1]
    have ha_pos : 0 < a := by linarith
    have heta : etaCoord n x j = (2 / a + 1 / a ^ 2) * (a - 1) ^ 2 := by
      rw [etaCoord_def, varepsCoord_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h ha_pos.ne'),
        ite_eq_left_iff.mpr (fun h ↦ absurd hA h)]
      change (1 / a ^ 2 - 1) + 2 * (a - 1) = _
      field_simp [ha_pos.ne']; ring
    have hcoeff : 2 / a + 1 / a ^ 2 ≤ 8 := by
      have h1 : 2 / a ≤ 4 := (div_le_iff₀ ha_pos).mpr (by linarith)
      have h2 : 1 / a ^ 2 ≤ 4 := (div_le_iff₀ (sq_pos_of_pos ha_pos)).mpr (by nlinarith)
      linarith
    have hcoeff_nn : 0 ≤ 2 / a + 1 / a ^ 2 := by positivity
    rw [heta, mul_pow, show ((a - 1) ^ 2) ^ 2 = (a - 1) ^ 4 by ring]
    have hsq : (2 / a + 1 / a ^ 2) ^ 2 ≤ 64 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA), mul_one]
    have hve : |varepsCoord n x j| ≤ 1 := by
      rw [varepsCoord_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hA)]
      split_ifs <;> norm_num
    have heta : |etaCoord n x j| ≤ 1 + 2 * |a - 1| := by
      rw [etaCoord_def]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hsq : etaCoord n x j ^ 2 ≤ (1 + 2 * |a - 1|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) heta 2
    have h2 : (1 + 2 * |a - 1|) ^ 2 ≤ 2 + 8 * (a - 1) ^ 2 := by
      nlinarith [sq_nonneg (1 - 2 * |a - 1|), sq_abs (a - 1)]
    have h4_nn : 0 ≤ 64 * (a - 1) ^ 4 := by positivity
    linarith

private lemma exists_integral_etaCoord_sq_le (h : IsEllipticalNullArray n p P S u ξ τ)
    (hdiag : ∀ k j, S k j j = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ k in atTop, ∀ j : Fin (p k),
      Integrable (fun ω ↦ etaCoord (n k) (sampleArr S u ξ k ω) j ^ 2) (P k) ∧
      ∫ ω, etaCoord (n k) (sampleArr S u ξ k ω) j ^ 2 ∂P k ≤ K / (n k : ℝ) ^ 2 := by
  obtain ⟨C, hC, hros_ev⟩ := exists_eLpNorm_sampleCovFirst_diag_sub_one_le h hdiag
  have hε_lim : Tendsto (fun k ↦ (n k : ℝ) ^ (-(1 / 20 : ℝ))) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
      (tendsto_natCast_atTop_atTop.comp h.n_tendsto))).congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [Real.rpow_neg (Nat.cast_nonneg _)]
  let K : ℝ := 64 * C ^ 4 + 2 * C ^ 8 + 8 * C ^ 6
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  filter_upwards [hros_ev, hε_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20 * 10))]
    with k hk_ros hε_lt j
  have hε_le : (n k : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / 2 := by linarith
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
  have hn_ge1 : (1 : ℝ) ≤ n k := Nat.one_le_cast.mpr (h.n_pos k)
  have h4 := integrable_even_pow_and_eq_eLpNorm (m := 2) (by decide) (by decide)
    (memLp_sampleCovFirst_diag_sub_one h k j)
  have h8 := integrable_even_pow_and_eq_eLpNorm (m := 4) (by decide) le_rfl
    (memLp_sampleCovFirst_diag_sub_one h k j)
  have h4_int : Integrable (fun ω ↦ (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 4) (P k) :=
    h4.1
  have h4_le : ∫ ω, (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 4 ∂P k ≤
      C ^ 4 / (n k : ℝ) ^ 2 := by
    rw [h4.2]
    calc (eLpNorm (fun ω ↦ sampleCovFirst (sampleArr S u ξ k ω) j j - 1) 4 (P k)).toReal ^ 4
        ≤ (C / √(n k : ℝ)) ^ 4 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg (hk_ros 4 (by norm_num) j) 4
      _ = C ^ 4 / (n k : ℝ) ^ 2 := by
          rw [div_pow, show √(n k : ℝ) ^ 4 = (√(n k : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt hn_pos.le]
  have h8_le : ∫ ω, (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 8 ∂P k ≤
      C ^ 8 / (n k : ℝ) ^ 4 := by
    rw [h8.2]
    calc (eLpNorm (fun ω ↦ sampleCovFirst (sampleArr S u ξ k ω) j j - 1) 8 (P k)).toReal ^ 8
        ≤ (C / √(n k : ℝ)) ^ 8 := pow_le_pow_left₀ ENNReal.toReal_nonneg (hk_ros 8 le_rfl j) 8
      _ = C ^ 8 / (n k : ℝ) ^ 4 := by
          rw [div_pow, show √(n k : ℝ) ^ 8 = (√(n k : ℝ) ^ 2) ^ 4 by ring, Real.sq_sqrt hn_pos.le]
  let ind : Ω k → ℝ := fun ω ↦ if diagEventA (n k) (sampleArr S u ξ k ω) j then 0 else 1
  have hind_meas : AEMeasurable ind (P k) :=
    (Measurable.ite (measurableSet_diagEventA (n k) (p k) j) (measurable_const (a := (0 : ℝ)))
      (measurable_const (a := (1 : ℝ)))).comp_aemeasurable (h.aemeasurable_sampleArr k)
  have hind_int : Integrable ind (P k) := Integrable.of_bound hind_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      dsimp only [ind]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hind_sq : (fun ω ↦ ind ω ^ 2) = ind := funext fun ω ↦ by
    dsimp only [ind]; split_ifs <;> norm_num
  have hmarkov : ∫ ω, ind ω ∂P k ≤ C ^ 8 / (n k : ℝ) ^ 3 := by
    have hε_pos : 0 < (n k : ℝ) ^ (-(1 / 20 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    have hpt (ω : Ω k) : ind ω ≤
        (n k : ℝ) ^ (2 / 5 : ℝ) * (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 8 := by
      dsimp only [ind]
      split_ifs with hA
      · positivity
      · have hgt : (n k : ℝ) ^ (-(1 / 20 : ℝ)) <
            |sampleCovFirst (sampleArr S u ξ k ω) j j - 1| := by
          rw [diagEventA_iff] at hA; exact lt_of_not_ge hA
        have hpow8 := pow_le_pow_left₀ hε_pos.le hgt.le 8
        have hrpow8 : ((n k : ℝ) ^ (-(1 / 20 : ℝ))) ^ 8 = ((n k : ℝ) ^ (2 / 5 : ℝ))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
            show -(1 / 20 : ℝ) * (8 : ℕ) = -(2 / 5 : ℝ) by norm_num, Real.rpow_neg hn_pos.le]
        have habs8 : |sampleCovFirst (sampleArr S u ξ k ω) j j - 1| ^ 8 =
            (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 8 := by
          rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, sq_abs, ← pow_mul]
        rw [hrpow8, habs8] at hpow8
        have hmul := mul_le_mul_of_nonneg_left hpow8 (Real.rpow_nonneg hn_pos.le (2 / 5 : ℝ))
        rwa [mul_inv_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne'] at hmul
    refine (integral_mono hind_int (h8.1.const_mul _) hpt).trans ?_
    rw [integral_const_mul]
    have hpow_le : (n k : ℝ) ^ (2 / 5 : ℝ) ≤ (n k : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (2 / 5 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)
    calc (n k : ℝ) ^ (2 / 5 : ℝ) * ∫ ω, (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 8 ∂P k
        ≤ (n k : ℝ) * (C ^ 8 / (n k : ℝ) ^ 4) :=
          mul_le_mul hpow_le h8_le (integral_nonneg fun ω ↦ by
            rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul]; positivity) hn_pos.le
      _ = C ^ 8 / (n k : ℝ) ^ 3 := by field_simp [hn_pos.ne']
  have hcross_int : Integrable (fun ω ↦
      (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2 * ind ω) (P k) :=
    ((memLp_sampleCovFirst_diag_sub_one h k j).mono_exponent (by norm_num)).integrable_sq.mono'
      ((((memLp_sampleCovFirst_diag_sub_one h k j).aestronglyMeasurable.pow 2)).mul
        hind_meas.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        dsimp only [ind]; split_ifs <;> simp [sq_nonneg])
  have hcross_le : ∫ ω, (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2 * ind ω ∂P k ≤
      C ^ 6 / (n k : ℝ) ^ 2 := by
    have habs_pt (ω : Ω k) : |(sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2 * ind ω| =
        (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2 * ind ω :=
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (by dsimp only [ind]; split_ifs <;> norm_num))
    have h4_sq : Integrable (fun ω ↦
        ((sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2) ^ 2) (P k) :=
      h4_int.congr (Eventually.of_forall fun _ ↦ by ring)
    have hind_sq_int : Integrable (fun ω ↦ ind ω ^ 2) (P k) :=
      hind_int.congr (Eventually.of_forall fun ω ↦ by
        exact (congrFun hind_sq ω).symm)
    have hcs := integral_abs_mul_le_sqrt_mul_sqrt h4_sq hind_sq_int
      (hcross_int.congr (Eventually.of_forall fun ω ↦ (habs_pt ω).symm))
    simp_rw [habs_pt, congrFun hind_sq] at hcs
    have h4_eq : (fun ω ↦ ((sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2) ^ 2) =
        fun ω ↦ (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 4 := funext fun _ ↦ by ring
    rw [h4_eq] at hcs
    have hs1 : √(∫ ω, (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 4 ∂P k) ≤
        C ^ 2 / (n k : ℝ) := by
      refine (Real.sqrt_le_sqrt h4_le).trans_eq ?_
      rw [Real.sqrt_div (by positivity), show C ^ 4 = (C ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity), Real.sqrt_sq hn_pos.le]
    have hs2 : √(∫ ω, ind ω ∂P k) ≤ C ^ 4 / (n k : ℝ) := by
      have h3_le : C ^ 8 / (n k : ℝ) ^ 3 ≤ C ^ 8 / (n k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn_pos)
          (by nlinarith [hn_ge1])
      refine (Real.sqrt_le_sqrt (hmarkov.trans h3_le)).trans_eq ?_
      rw [Real.sqrt_div (by positivity), show C ^ 8 = (C ^ 4) ^ 2 by ring,
        Real.sqrt_sq (by positivity), Real.sqrt_sq hn_pos.le]
    refine hcs.trans ((mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_)
    ring
  have hdom_int : Integrable (fun ω ↦ 64 * (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 4 +
      (2 * ind ω + 8 * ((sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2 * ind ω))) (P k) :=
    (h4_int.const_mul 64).fun_add ((hind_int.const_mul 2).fun_add (hcross_int.const_mul 8))
  have heta_meas : AEStronglyMeasurable (fun ω ↦ etaCoord (n k) (sampleArr S u ξ k ω) j ^ 2)
      (P k) := (((measurable_etaCoord (n k) (p k) j).pow_const 2).comp_aemeasurable
        (h.aemeasurable_sampleArr k)).aestronglyMeasurable
  have hpt (ω : Ω k) : etaCoord (n k) (sampleArr S u ξ k ω) j ^ 2 ≤
      64 * (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 4 +
        (2 * ind ω + 8 * ((sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2 * ind ω)) := by
    have hle := etaCoord_sq_le hε_le (sampleArr S u ξ k ω) j
    dsimp only [ind]; linarith
  have heta_int : Integrable (fun ω ↦ etaCoord (n k) (sampleArr S u ξ k ω) j ^ 2) (P k) :=
    hdom_int.mono' heta_meas (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨heta_int, (integral_mono heta_int hdom_int hpt).trans ?_⟩
  rw [integral_add (h4_int.const_mul 64) ((hind_int.const_mul 2).fun_add (hcross_int.const_mul 8)),
    integral_add (hind_int.const_mul 2) (hcross_int.const_mul 8),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have h3_le : C ^ 8 / (n k : ℝ) ^ 3 ≤ C ^ 8 / (n k : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn_pos) (by nlinarith [hn_ge1])
  have htot_le : 64 * (C ^ 4 / (n k : ℝ) ^ 2) + (2 * (C ^ 8 / (n k : ℝ) ^ 2) +
      8 * (C ^ 6 / (n k : ℝ) ^ 2)) = K / (n k : ℝ) ^ 2 := by dsimp only [K]; ring
  linarith [hmarkov.trans h3_le]

private lemma exists_integral_ell_add_delta_sq_le (h : IsEllipticalNullArray n p P S u ξ τ)
    (hdiag : ∀ k j, S k j j = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ k in atTop, ∀ j : Fin (p k),
      ∫ ω, (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
        deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j) ^ 2 ∂P k ≤
      K / (n k : ℝ) := by
  obtain ⟨C, hC, hros_ev⟩ := exists_eLpNorm_sampleCovFirst_diag_sub_one_le h hdiag
  obtain ⟨Cₘ, hCₘ, hmom_ev⟩ := exists_obsVec_coord_even_moment_bound h hdiag
  obtain ⟨c₁, hc₁, _, _, hp_ev⟩ := h.p_asymp_n
  have hpr2 := tendsto_mul_ellipticalRatio_two_sub_one h
  have hr2 := tendsto_ellipticalRatio_one h 2 (by decide)
  let M₁ : ℝ := 16 * (2 * Cₘ + 4)
  let K : ℝ := 3 * (2 * M₁ + C ^ 4 + ((|τ - 2| + 1) / c₁) ^ 2)
  refine ⟨K, by dsimp only [K, M₁]; positivity, ?_⟩
  filter_upwards [hros_ev, hmom_ev, hp_ev,
    hpr2.eventually (Metric.ball_mem_nhds (τ - 2) one_pos),
    hr2.eventually (Metric.ball_mem_nhds 1 one_pos)] with k hk_ros hk_mom hk_p hball hr2b j
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
  have hn_ge1 : (1 : ℝ) ≤ n k := Nat.one_le_cast.mpr (h.n_pos k)
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hm_pos : 0 < n k / 2 := by obtain ⟨a, ha⟩ := h.n_even k; have := h.n_pos k; omega
  have hm_eq : ((n k / 2 : ℕ) : ℝ) = (n k : ℝ) / 2 := by
    obtain ⟨a, ha⟩ := h.n_even k; simp [ha, ← two_mul]
  let f : EuclideanSpace ℝ (Fin (p k)) → ℝ := fun x ↦
    (1 / 3 : ℝ) * (x j ^ 4 - 3 * ellipticalRatio (P k) (p k) (ξ k i₀) 2) - 2 * (x j ^ 2 - 1)
  have hf_meas : Measurable f :=
    (((((EuclideanSpace.proj j).continuous.pow 4).measurable.sub measurable_const).const_mul _).sub
      ((((EuclideanSpace.proj j).continuous.pow 2).measurable.sub measurable_const).const_mul _))
  have hf2 : MemLp (fun ω ↦ f (obsVec S u ξ k i₀ ω)) 2 (P k) :=
    (((memLp_obsVec_coord_pow_t1 h k i₀ j (d := 4) (m := 2) (by decide) (by decide)).sub
      (memLp_const _)).const_mul _).sub
      (((memLp_obsVec_coord_pow_t1 h k i₀ j (d := 2) (m := 2) (by decide) (by decide)).sub
        (memLp_const _)).const_mul _)
  have hf0 : ∫ ω, f (obsVec S u ξ k i₀ ω) ∂P k = 0 := by
    dsimp only [f]
    have h4i : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 4) (P k) :=
      integrable_obsVec_coord_even_pow h k i₀ j (m := 2) (by decide) (by decide)
    have h2i : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 2) (P k) :=
      integrable_obsVec_coord_even_pow h k i₀ j (m := 1) le_rfl (by decide)
    have h4s : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 4 -
        3 * ellipticalRatio (P k) (p k) (ξ k i₀) 2) (P k) := h4i.sub (integrable_const _)
    have h2s : Integrable (fun ω ↦ obsVec S u ξ k i₀ ω j ^ 2 - 1) (P k) :=
      h2i.sub (integrable_const _)
    rw [integral_sub (h4s.const_mul _) (h2s.const_mul _),
      integral_const_mul, integral_const_mul, integral_sub h4i (integrable_const _),
      integral_sub h2i (integrable_const _), integral_obsVec_coord_pow_four h k i₀ j,
      integral_obsVec_coord_sq h k i₀ j, hdiag k j, one_pow, mul_one,
      integral_const, integral_const, probReal_univ, one_smul, one_smul]; ring
  have hell_pt (ω : Ω k) : ellCoord (P k) (obsVec S u ξ k i₀) (sampleArr S u ξ k ω) j =
      ((firstHalf (n k)).card : ℝ)⁻¹ * ∑ i ∈ firstHalf (n k), f (obsVec S u ξ k i ω) := by
    have hm_ne : ((n k / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    rw [ellCoord_def, sampleCovFirst_apply, firstHalf_card,
      integral_obsVec_coord_pow_four h k i₀ j, hdiag k j, one_pow, mul_one]
    simp only [sampleArr_apply, f, ← sq, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, firstHalf_card, nsmul_eq_mul]
    dsimp only [i₀]
    field_simp [hm_ne]
  have hell_sq : ∫ ω, ellCoord (P k) (obsVec S u ξ k i₀) (sampleArr S u ξ k ω) j ^ 2 ∂P k ≤
      2 * M₁ / (n k : ℝ) := by
    simp_rw [hell_pt]
    rw [integral_inv_card_sum_sq_eq (h.iIndepFun_obsVec k) (h.identDistrib_obsVec k)
      (by rw [← Finset.card_pos, firstHalf_card]; exact hm_pos) hf_meas hf2 hf0,
      firstHalf_card, hm_eq]
    have hr2_le2 : ellipticalRatio (P k) (p k) (ξ k i₀) 2 ≤ 2 := by
      rw [Real.dist_eq] at hr2b; linarith [(abs_lt.mp hr2b).2]
    have hr2_nn : 0 ≤ ellipticalRatio (P k) (p k) (ξ k i₀) 2 := ellipticalRatio_nonneg _ _ _ _
    have hpt (ω : Ω k) : f (obsVec S u ξ k i₀ ω) ^ 2 ≤
        16 * (obsVec S u ξ k i₀ ω j ^ (2 * 4) + obsVec S u ξ k i₀ ω j ^ (2 * 2) + 4) := by
      set x := obsVec S u ξ k i₀ ω j
      set r := ellipticalRatio (P k) (p k) (ξ k i₀) 2
      have h1 : f (obsVec S u ξ k i₀ ω) = (1 / 3 : ℝ) * x ^ 4 - 2 * x ^ 2 + (2 - r) := by
        dsimp only [f]; ring
      rw [h1]
      have h2r : (2 - r) ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg ((1 / 3 : ℝ) * x ^ 4 - 2 * x ^ 2 - (2 - r)),
        sq_nonneg ((1 / 3 : ℝ) * x ^ 4 + 2 * x ^ 2), sq_nonneg (x ^ 4), sq_nonneg (x ^ 2)]
    have h8i := integrable_obsVec_coord_even_pow h k i₀ j (m := 4) (by decide) (by decide)
    have h4i := integrable_obsVec_coord_even_pow h k i₀ j (m := 2) (by decide) (by decide)
    have hf_sq : ∫ ω, f (obsVec S u ξ k i₀ ω) ^ 2 ∂P k ≤ M₁ := by
      refine (integral_mono hf2.integrable_sq
        (((h8i.fun_add h4i).fun_add (integrable_const 4)).const_mul 16) hpt).trans ?_
      rw [integral_const_mul, integral_add (h8i.fun_add h4i) (integrable_const 4),
        integral_add h8i h4i, integral_const, probReal_univ, one_smul]
      have h4_le := hk_mom 2 (by decide) (by decide) i₀ j
      have h8_le := hk_mom 4 (by decide) (by decide) i₀ j
      dsimp only [M₁]; linarith
    calc ((n k : ℝ) / 2)⁻¹ * ∫ ω, f (obsVec S u ξ k i₀ ω) ^ 2 ∂P k
        ≤ ((n k : ℝ) / 2)⁻¹ * M₁ := mul_le_mul_of_nonneg_left hf_sq (by positivity)
      _ = 2 * M₁ / (n k : ℝ) := by field_simp [hn_pos.ne']
  have h4 := integrable_even_pow_and_eq_eLpNorm (m := 2) (by decide) (by decide)
    (memLp_sampleCovFirst_diag_sub_one h k j)
  have h4_int : Integrable (fun ω ↦ (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 4) (P k) :=
    h4.1
  have h4_le : ∫ ω, (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 4 ∂P k ≤
      C ^ 4 / (n k : ℝ) := by
    rw [h4.2]
    have hle := pow_le_pow_left₀ ENNReal.toReal_nonneg (hk_ros 4 (by norm_num) j) 4
    have heq : (C / √(n k : ℝ)) ^ 4 = C ^ 4 / (n k : ℝ) ^ 2 := by
      rw [div_pow, show √(n k : ℝ) ^ 4 = (√(n k : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt hn_pos.le]
    exact hle.trans (heq.le.trans (div_le_div_of_nonneg_left (by positivity) hn_pos
      (by nlinarith [hn_ge1])))
  have hr2_sq : (ellipticalRatio (P k) (p k) (ξ k i₀) 2 - 1) ^ 2 ≤
      ((|τ - 2| + 1) / c₁) ^ 2 / (n k : ℝ) := by
    rw [Real.dist_eq] at hball
    have habs : |(p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k i₀) 2 - 1)| ≤ |τ - 2| + 1 := by
      linarith [abs_sub_abs_le_abs_sub ((p k : ℝ) *
        (ellipticalRatio (P k) (p k) (ξ k i₀) 2 - 1)) (τ - 2)]
    have hdiv : |ellipticalRatio (P k) (p k) (ξ k i₀) 2 - 1| ≤
        (|τ - 2| + 1) / (c₁ * (n k : ℝ)) := by
      rw [abs_mul, abs_of_pos hp_pos] at habs
      calc |ellipticalRatio (P k) (p k) (ξ k i₀) 2 - 1|
          ≤ (|τ - 2| + 1) / (p k : ℝ) := (le_div_iff₀ hp_pos).mpr (by linarith)
        _ ≤ (|τ - 2| + 1) / (c₁ * (n k : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hc₁ hn_pos) hk_p.1
    rw [← sq_abs]
    calc |ellipticalRatio (P k) (p k) (ξ k i₀) 2 - 1| ^ 2
        ≤ ((|τ - 2| + 1) / (c₁ * (n k : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiv 2
      _ = ((|τ - 2| + 1) / c₁) ^ 2 / (n k : ℝ) ^ 2 := by field_simp [hc₁.ne', hn_pos.ne']
      _ ≤ ((|τ - 2| + 1) / c₁) ^ 2 / (n k : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hn_pos (by nlinarith [hn_ge1])
  have hpt_tot (ω : Ω k) : (ellCoord (P k) (obsVec S u ξ k i₀) (sampleArr S u ξ k ω) j +
      deltaCoord (P k) (obsVec S u ξ k i₀) (sampleArr S u ξ k ω) j) ^ 2 ≤
      3 * (ellCoord (P k) (obsVec S u ξ k i₀) (sampleArr S u ξ k ω) j ^ 2 +
        (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 4 +
        (ellipticalRatio (P k) (p k) (ξ k i₀) 2 - 1) ^ 2) := by
    have hdecomp : ellCoord (P k) (obsVec S u ξ k i₀) (sampleArr S u ξ k ω) j +
        deltaCoord (P k) (obsVec S u ξ k i₀) (sampleArr S u ξ k ω) j =
        ellCoord (P k) (obsVec S u ξ k i₀) (sampleArr S u ξ k ω) j +
          (-(sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2) +
          (ellipticalRatio (P k) (p k) (ξ k i₀) 2 - 1) := by
      rw [deltaCoord_def, integral_obsVec_coord_pow_four h k i₀ j, hdiag k j, one_pow, mul_one]
      ring
    rw [hdecomp]
    set a := ellCoord (P k) (obsVec S u ξ k i₀) (sampleArr S u ξ k ω) j
    set b := -(sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 2
    set c := ellipticalRatio (P k) (p k) (ξ k i₀) 2 - 1
    have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have hb2 : b ^ 2 = (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) ^ 4 := by dsimp only [b]; ring
    rwa [hb2] at h3
  have hell_int : Integrable (fun ω ↦ ellCoord (P k) (obsVec S u ξ k i₀)
      (sampleArr S u ξ k ω) j ^ 2) (P k) := by
    simp_rw [hell_pt]
    exact ((MeasureTheory.memLp_finsetSum _ fun i _ ↦
      ((h.identDistrib_obsVec k i).comp hf_meas).memLp_iff.mpr hf2).const_mul _).integrable_sq
  have htot_int := ((memLp_ell_add_delta_coord h k j).mono_exponent (by norm_num)).integrable_sq
  refine (integral_mono htot_int (((hell_int.fun_add h4_int).fun_add
    (integrable_const _)).const_mul 3) hpt_tot).trans ?_
  rw [integral_const_mul, integral_add (hell_int.fun_add h4_int) (integrable_const _),
    integral_add hell_int h4_int, integral_const, probReal_univ, one_smul]
  have hsum_eq : 3 * (2 * M₁ / (n k : ℝ) + C ^ 4 / (n k : ℝ) +
      ((|τ - 2| + 1) / c₁) ^ 2 / (n k : ℝ)) = K / (n k : ℝ) := by dsimp only [K]; ring
  linarith

/-- **Lemma B.2 (`lem:epilson`)**: under `IsEllipticalNullArray` with unit-diagonal scatter,
`(1 / σ_{n,1}) ∑_{j=1}^p ε_j (ℓ_j + Δ_j) →_P 0`. -/
theorem tendstoInProbZero_sum_varepsCoord_mul_ell_add_delta
    (h : IsEllipticalNullArray n p P S u ξ τ) (hdiag : ∀ k j, S k j j = 1) :
    TendstoInProbZero P (fun k ω ↦ (∑ j : Fin (p k),
      varepsCoord (n k) (sampleArr S u ξ k ω) j *
        (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
          deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j)) /
      √(sigmaSq1 (S k))) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  have hmain := (tendstoInProbZero_sum_diag_dev_mul_ell_add_delta h hdiag).const_mul (-2)
  obtain ⟨K₁, hK₁, heta_ev⟩ := exists_integral_etaCoord_sq_le h hdiag
  obtain ⟨K₂, hK₂, helld_ev⟩ := exists_integral_ell_add_delta_sq_le h hdiag
  obtain ⟨_, _, c₂, hc₂, hp_ev⟩ := h.p_asymp_n
  have hrem : TendstoInProbZero P (fun k ω ↦ (∑ j : Fin (p k),
      etaCoord (n k) (sampleArr S u ξ k ω) j *
        (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
          deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j)) /
      √(sigmaSq1 (S k))) := by
    have hlim : Tendsto (fun k ↦ (c₂ * √K₁ * √K₂ / √(8 / 3 : ℝ)) * (√(n k : ℝ))⁻¹)
        atTop (𝓝 0) := by
      have h0 := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp h.n_tendsto))).const_mul
        (c₂ * √K₁ * √K₂ / √(8 / 3 : ℝ))
      simpa only [Function.comp_def, mul_zero] using h0
    have hint_ev : ∀ᶠ k in atTop, Integrable (fun ω ↦ (∑ j : Fin (p k),
        etaCoord (n k) (sampleArr S u ξ k ω) j *
          (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
            deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j)) /
        √(sigmaSq1 (S k))) (P k) := by
      filter_upwards [heta_ev] with k hk_eta
      refine (MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ ?_).div_const _
      have he2 : MemLp (fun ω ↦ etaCoord (n k) (sampleArr S u ξ k ω) j) 2 (P k) :=
        (memLp_two_iff_integrable_sq (((measurable_etaCoord (n k) (p k) j).comp_aemeasurable
          (h.aemeasurable_sampleArr k)).aestronglyMeasurable)).mpr (hk_eta j).1
      exact he2.integrable_mul
        ((memLp_ell_add_delta_coord h k j).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
    refine TendstoInProbZero.of_integral_abs_tendsto hint_ev
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_)
    filter_upwards [heta_ev, helld_ev, hp_ev] with k hk_eta hk_ed hk_p
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
    have hsig_lb : √(8 / 3 : ℝ) ≤ √(sigmaSq1 (S k)) :=
      Real.sqrt_le_sqrt (eight_div_three_le_sigmaSq1 (h.p_pos k) (S k))
    have hsig_pos : 0 < √(sigmaSq1 (S k)) := lt_of_lt_of_le (by positivity) hsig_lb
    have hprod_int (j : Fin (p k)) : Integrable (fun ω ↦
        |etaCoord (n k) (sampleArr S u ξ k ω) j *
          (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
            deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j)|) (P k) := by
      have he2 : MemLp (fun ω ↦ etaCoord (n k) (sampleArr S u ξ k ω) j) 2 (P k) :=
        (memLp_two_iff_integrable_sq (((measurable_etaCoord (n k) (p k) j).comp_aemeasurable
          (h.aemeasurable_sampleArr k)).aestronglyMeasurable)).mpr (hk_eta j).1
      exact (he2.integrable_mul
        ((memLp_ell_add_delta_coord h k j).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))).abs
    have hsum_int : Integrable (fun ω ↦ |(∑ j : Fin (p k),
        etaCoord (n k) (sampleArr S u ξ k ω) j *
          (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
            deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j)) /
        √(sigmaSq1 (S k))|) (P k) := by
      have hmeas_sum : AEMeasurable (fun ω ↦ |(∑ j : Fin (p k),
          etaCoord (n k) (sampleArr S u ξ k ω) j *
            (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
              deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j)) /
          √(sigmaSq1 (S k))|) (P k) :=
        continuous_abs.measurable.comp_aemeasurable
          ((Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
            ((measurable_etaCoord (n k) (p k) j).comp_aemeasurable (h.aemeasurable_sampleArr k)).mul
              (((measurable_ellCoord (P k) _ j).add
                (measurable_deltaCoord (P k) _ j)).comp_aemeasurable
                  (h.aemeasurable_sampleArr k))).div_const _)
      refine ((MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hprod_int j).div_const
        √(sigmaSq1 (S k))).mono' hmeas_sum.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_div, abs_of_pos hsig_pos]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hsig_pos.le
    have hpt_div (ω : Ω k) : |(∑ j : Fin (p k),
        etaCoord (n k) (sampleArr S u ξ k ω) j *
          (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
            deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j)) /
        √(sigmaSq1 (S k))| ≤ (∑ j : Fin (p k),
        |etaCoord (n k) (sampleArr S u ξ k ω) j *
          (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
            deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j)|) /
        √(sigmaSq1 (S k)) := by
      rw [abs_div, abs_of_pos hsig_pos]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hsig_pos.le
    refine (integral_mono hsum_int
      ((MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hprod_int j).div_const _)
      hpt_div).trans ?_
    rw [integral_div, MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hprod_int j]
    have hterm_le (j : Fin (p k)) : ∫ ω, |etaCoord (n k) (sampleArr S u ξ k ω) j *
        (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
          deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j)| ∂P k ≤
        √K₁ * √K₂ / ((n k : ℝ) * √(n k : ℝ)) := by
      have hcs := integral_abs_mul_le_sqrt_mul_sqrt (hk_eta j).1
        ((memLp_ell_add_delta_coord h k j).mono_exponent (by norm_num)).integrable_sq (hprod_int j)
      have hs1 : √(∫ ω, etaCoord (n k) (sampleArr S u ξ k ω) j ^ 2 ∂P k) ≤ √K₁ / (n k : ℝ) :=
        (Real.sqrt_le_sqrt (hk_eta j).2).trans_eq (by
          rw [Real.sqrt_div hK₁.le, Real.sqrt_sq hn_pos.le])
      have hs2 : √(∫ ω, (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
          deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j) ^ 2 ∂P k) ≤
          √K₂ / √(n k : ℝ) :=
        (Real.sqrt_le_sqrt (hk_ed j)).trans_eq (Real.sqrt_div hK₂.le _)
      refine hcs.trans ((mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_)
      ring
    have hsum_le : ∑ j : Fin (p k), ∫ ω, |etaCoord (n k) (sampleArr S u ξ k ω) j *
        (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
          deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j)| ∂P k ≤
        (p k : ℝ) * (√K₁ * √K₂ / ((n k : ℝ) * √(n k : ℝ))) :=
      (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans_eq (by simp [nsmul_eq_mul])
    refine (div_le_div₀ (by positivity) hsum_le (by positivity) hsig_lb).trans ?_
    calc (p k : ℝ) * (√K₁ * √K₂ / ((n k : ℝ) * √(n k : ℝ))) / √(8 / 3 : ℝ)
        ≤ (c₂ * (n k : ℝ)) * (√K₁ * √K₂ / ((n k : ℝ) * √(n k : ℝ))) / √(8 / 3 : ℝ) := by
          have hp2 := hk_p.2; gcongr
      _ = c₂ * √K₁ * √K₂ / √(8 / 3 : ℝ) * (√(n k : ℝ))⁻¹ := by
          field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  refine (hmain.add hrem).mono_const_mul_le one_pos (Eventually.of_forall fun k ω ↦ ?_)
  rw [one_mul]
  refine le_of_eq (congrArg abs ?_)
  have hsum : ∑ j : Fin (p k), varepsCoord (n k) (sampleArr S u ξ k ω) j *
      (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
        deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j) =
      (-2) * ∑ j : Fin (p k), (sampleCovFirst (sampleArr S u ξ k ω) j j - 1) *
        (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
          deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j) +
      ∑ j : Fin (p k), etaCoord (n k) (sampleArr S u ξ k ω) j *
        (ellCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j +
          deltaCoord (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [etaCoord_def]; ring
  rw [hsum]; ring

end LemmaEpsilonProof

end Papers.arxiv_2408_05514
