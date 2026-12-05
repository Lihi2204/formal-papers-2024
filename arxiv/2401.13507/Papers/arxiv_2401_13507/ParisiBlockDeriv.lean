module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sebastiani, Marius Alexander
   Schmidt, "On the GREM approximation of TAP free energies", arXiv:2401.13507 (v1),
   https://arxiv.org/abs/2401.13507v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2401_13507.ParisiMinimizer

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Block Directional Derivatives of the Parisi Functional in `m`

Definition of the coordinate-block perturbation `blockUpdate` and proof of the exact directional
derivative `hasDerivAt_parisiValue_blockUpdate` along any constant block `S` of `m` for Section 4
of Sebastiani and Schmidt, *On the GREM approximation of TAP free energies* (`arXiv:2401.13507v1`).

## Main declarations

* `blockUpdate`, `blockUpdate_def`, `blockUpdate_apply`, `blockUpdate_self`: scalar perturbation
  of a vector `m₀ : Fin n → ℝ` on a coordinate subset `S : Finset (Fin n)`.
* `hasDerivAt_parisiValue_blockUpdate`: directional derivative of `t ↦ P(q, blockUpdate m₀ S t)`
  at `t₀` whenever `m₀ j = t₀` for all `j ∈ S` (`\eqref{P_gradient}`, `\eqref{block_function}`,
  `\eqref{derivative_to_rel_entr}`).

## Source correspondence

* `main.tex` (`arXiv:2401.13507v1`):
  - Equations `\eqref{P_gradient}` (`main.tex:506-507`), `\eqref{block_function}`
    (`main.tex:529-534`), and `\eqref{derivative_to_rel_entr}` (`main.tex:538-539`):
    `blockUpdate`, `hasDerivAt_parisiValue_blockUpdate`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_13507

/-! ### 1. Analytic and Measurability Helpers -/

section Helpers

private lemma abs_exp_sub_exp_le {u v M : ℝ} (hu : u ≤ M) (hv : v ≤ M) :
    |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := by
  have hlip : LipschitzOnWith (Real.nnabs (Real.exp M)) Real.exp (Set.Iic M) := by
    refine (convex_Iic M).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs, Real.norm_of_nonneg (Real.exp_pos _).le,
      abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hx
  have hdist := hlip.dist_le_mul u hu v hv
  simpa only [Real.dist_eq, Real.coe_nnabs, abs_of_pos (Real.exp_pos _)] using hdist

private lemma measurable_update_pi_right {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    Measurable (fun y : ℝ ↦ Function.update x k y) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    simp only [Function.update_self]
    exact measurable_id
  · simpa only [Function.update_of_ne hjk] using measurable_const

private lemma measurable_update_pi_pair {n : ℕ} (k : Fin n) :
    Measurable (fun p : (Fin n → ℝ) × ℝ ↦ Function.update p.1 k p.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simpa only [Function.update_self] using measurable_snd
  · simpa only [Function.update_of_ne hjk, Function.comp_def] using
      (measurable_pi_apply j).comp measurable_fst

end Helpers

/-! ### 2. Coordinate-Block Update and Directional Derivative of `parisiValue` -/

section BlockDeriv

/-- Block coordinate update of `m₀ : Fin n → ℝ` on index subset `S` to scalar value `t`. -/
def blockUpdate {n : ℕ} (m₀ : Fin n → ℝ) (S : Finset (Fin n)) (t : ℝ) : Fin n → ℝ :=
  fun j ↦ if j ∈ S then t else m₀ j

/-- Definitional unfolding of `blockUpdate`. -/
theorem blockUpdate_def {n : ℕ} (m₀ : Fin n → ℝ) (S : Finset (Fin n)) (t : ℝ) :
    blockUpdate m₀ S t = fun j ↦ if j ∈ S then t else m₀ j := by rfl

/-- Evaluation simp lemma for `blockUpdate`. -/
@[simp]
theorem blockUpdate_apply {n : ℕ} (m₀ : Fin n → ℝ) (S : Finset (Fin n)) (t : ℝ) (j : Fin n) :
    blockUpdate m₀ S t j = if j ∈ S then t else m₀ j := by rfl

/-- When `m₀` is constant equal to `t₀` on `S`, `blockUpdate m₀ S t₀ = m₀`. -/
theorem blockUpdate_self {n : ℕ} {m₀ : Fin n → ℝ} {S : Finset (Fin n)} {t₀ : ℝ}
    (hS : ∀ j ∈ S, m₀ j = t₀) : blockUpdate m₀ S t₀ = m₀ := by
  ext j
  by_cases hj : j ∈ S
  · simp [hj, hS j hj]
  · simp [hj]

private lemma blockUpdate_pos {n : ℕ} {m₀ : Fin n → ℝ} (hm₀ : ∀ j : Fin n, 0 < m₀ j)
    (S : Finset (Fin n)) {t : ℝ} (ht : 0 < t) :
    ∀ j : Fin n, 0 < blockUpdate m₀ S t j := fun j ↦ by
  by_cases hj : j ∈ S <;> simp [hj, ht, hm₀ j]

private def parisiAuxDerivM {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m₀ : Fin n → ℝ)
    (S : Finset (Fin n)) (t₀ : ℝ) : ℕ → (Fin n → ℝ) → ℝ
  | k, x =>
    if hk : k < n then
      (if ⟨k, hk⟩ ∈ S then t₀⁻¹ ^ 2 * parisiCondEnt Φ φ f μ q m₀ ⟨k, hk⟩ x else 0) +
        ∫ y : ℝ,
          parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) (Function.update x ⟨k, hk⟩ y) *
            parisiTiltFactor Φ φ f μ q m₀ ⟨k, hk⟩ (Function.update x ⟨k, hk⟩ y)
          ∂(μ ⟨k, hk⟩ : Measure ℝ)
    else 0
termination_by k => n - k

private lemma parisiAuxDerivM_of_le {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m₀ : Fin n → ℝ)
    (S : Finset (Fin n)) (t₀ : ℝ) {k : ℕ} (hk : n ≤ k) (x : Fin n → ℝ) :
    parisiAuxDerivM Φ φ f μ q m₀ S t₀ k x = 0 := by
  rw [parisiAuxDerivM]
  have hnk : ¬k < n := Nat.not_lt.mpr hk
  simp only [hnk, ↓reduceDIte]

private lemma parisiAuxDerivM_lt {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m₀ : Fin n → ℝ)
    (S : Finset (Fin n)) (t₀ : ℝ) {k : ℕ} (hk : k < n) (x : Fin n → ℝ) :
    parisiAuxDerivM Φ φ f μ q m₀ S t₀ k x =
      (if ⟨k, hk⟩ ∈ S then t₀⁻¹ ^ 2 * parisiCondEnt Φ φ f μ q m₀ ⟨k, hk⟩ x else 0) +
        ∫ y : ℝ,
          parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) (Function.update x ⟨k, hk⟩ y) *
            parisiTiltFactor Φ φ f μ q m₀ ⟨k, hk⟩ (Function.update x ⟨k, hk⟩ y)
          ∂(μ ⟨k, hk⟩ : Measure ℝ) := by
  rw [parisiAuxDerivM]
  simp only [hk, ↓reduceDIte]

private lemma measurable_parisiAuxDerivM {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m₀ : Fin n → ℝ)
    (S : Finset (Fin n)) (t₀ : ℝ) :
    ∀ (d k : ℕ), n - k = d → Measurable (parisiAuxDerivM Φ φ f μ q m₀ S t₀ k) := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have heq : parisiAuxDerivM Φ φ f μ q m₀ S t₀ k = fun _ ↦ 0 :=
      funext fun x ↦ parisiAuxDerivM_of_le Φ φ f μ q m₀ S t₀ (Nat.sub_eq_zero_iff_le.mp hk) x
    rw [heq]
    exact measurable_const
  | succ d ih =>
    intro k hk
    have hkn : k < n := by omega
    set k₀ : Fin n := ⟨k, hkn⟩
    have h1 := ih (k + 1) (by omega)
    have h2 := measurable_parisiTiltFactor Φ hφ_meas hf_meas μ q m₀ k₀
    have hce := measurable_parisiCondEnt Φ hφ_meas hf_meas μ q m₀ k₀
    have hst : StronglyMeasurable fun p : (Fin n → ℝ) × ℝ ↦
        parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) (Function.update p.1 k₀ p.2) *
          parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update p.1 k₀ p.2) :=
      ((h1.comp (measurable_update_pi_pair k₀)).mul
        (h2.comp (measurable_update_pi_pair k₀))).stronglyMeasurable
    have heq : parisiAuxDerivM Φ φ f μ q m₀ S t₀ k = fun x ↦
        (if k₀ ∈ S then t₀⁻¹ ^ 2 * parisiCondEnt Φ φ f μ q m₀ k₀ x else 0) +
          ∫ y : ℝ, parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) (Function.update x k₀ y) *
            parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y) ∂(μ k₀ : Measure ℝ) :=
      funext fun x ↦ parisiAuxDerivM_lt Φ φ f μ q m₀ S t₀ hkn x
    rw [heq]
    refine Measurable.add ?_ hst.integral_prod_right'.measurable
    by_cases hkS : k₀ ∈ S
    · simp only [hkS, ↓reduceIte]; exact hce.const_mul _
    · simp only [hkS, ↓reduceIte]; exact measurable_const

private lemma integrable_parisiAuxDerivM_mul_tilt {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m₀ : Fin n → ℝ}
    (hm₀_pos : ∀ j : Fin n, 0 < m₀ j) (S : Finset (Fin n)) (t₀ : ℝ)
    {k : ℕ} (hkn : k < n) {C1 : ℝ}
    (hC1 : ∀ z : Fin n → ℝ, |parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) z| ≤ C1)
    (x : Fin n → ℝ) :
    Integrable (fun y : ℝ ↦
      parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) (Function.update x ⟨k, hkn⟩ y) *
        parisiTiltFactor Φ φ f μ q m₀ ⟨k, hkn⟩ (Function.update x ⟨k, hkn⟩ y))
      (μ ⟨k, hkn⟩ : Measure ℝ) := by
  set k₀ : Fin n := ⟨k, hkn⟩
  have hC1_0 : 0 ≤ C1 := (abs_nonneg _).trans (hC1 0)
  set B : ℝ := |deriv Φ q| * Cφ + Cf
  set Tmax : ℝ := Real.exp (2 * m₀ k₀ * B)
  have hm_meas : Measurable fun y : ℝ ↦
      parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) (Function.update x k₀ y) *
        parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y) :=
    ((measurable_parisiAuxDerivM Φ hφ_meas hf_meas μ q m₀ S t₀ (n - (k + 1)) (k + 1) rfl).comp
      (measurable_update_pi_right x k₀)).mul
      ((measurable_parisiTiltFactor Φ hφ_meas hf_meas μ q m₀ k₀).comp
        (measurable_update_pi_right x k₀))
  refine Integrable.of_bound hm_meas.aestronglyMeasurable (C1 * Tmax) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos
    (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀ _)]
  exact mul_le_mul (hC1 _)
    (parisiTiltFactor_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀ _).2
    (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀ _).le hC1_0

private lemma abs_integral_parisiAuxDerivM_mul_tilt_le {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m₀ : Fin n → ℝ}
    (hm₀_pos : ∀ j : Fin n, 0 < m₀ j) (S : Finset (Fin n)) (t₀ : ℝ)
    {k : ℕ} (hkn : k < n) {C1 : ℝ}
    (hC1 : ∀ z : Fin n → ℝ, |parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) z| ≤ C1)
    (x : Fin n → ℝ) :
    |∫ y : ℝ,
      parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) (Function.update x ⟨k, hkn⟩ y) *
        parisiTiltFactor Φ φ f μ q m₀ ⟨k, hkn⟩ (Function.update x ⟨k, hkn⟩ y)
      ∂(μ ⟨k, hkn⟩ : Measure ℝ)| ≤ C1 := by
  set k₀ : Fin n := ⟨k, hkn⟩
  have hC1_0 : 0 ≤ C1 := (abs_nonneg _).trans (hC1 0)
  set B : ℝ := |deriv Φ q| * Cφ + Cf
  set Tmax : ℝ := Real.exp (2 * m₀ k₀ * B)
  have hg₀_int := integrable_parisiAuxDerivM_mul_tilt Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos
    S t₀ hkn hC1 x
  have ht_int : Integrable
      (fun y : ℝ ↦ C1 * parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y))
      (μ k₀ : Measure ℝ) :=
    Integrable.of_bound (((measurable_parisiTiltFactor Φ hφ_meas hf_meas μ q m₀ k₀).comp
      (measurable_update_pi_right x k₀)).const_mul C1).aestronglyMeasurable (C1 * Tmax)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC1_0, abs_of_pos
          (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀ _)]
        exact mul_le_mul_of_nonneg_left
          (parisiTiltFactor_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀ _).2 hC1_0)
  let g₀ : ℝ → ℝ := fun y ↦
    parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) (Function.update x k₀ y) *
      parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y)
  calc |∫ y : ℝ, g₀ y ∂(μ k₀ : Measure ℝ)|
      ≤ ∫ y : ℝ, ‖g₀ y‖ ∂(μ k₀ : Measure ℝ) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g₀
    _ ≤ ∫ y : ℝ, C1 * parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y)
          ∂(μ k₀ : Measure ℝ) := by
        refine integral_mono hg₀_int.norm ht_int fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos
          (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀ _)]
        exact mul_le_mul_of_nonneg_right (hC1 _)
          (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀ _).le
    _ = C1 := by
        rw [integral_const_mul,
          integral_parisiTiltFactor Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀ x, mul_one]

private lemma parisiAuxDerivM_bdd {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m₀ : Fin n → ℝ}
    (hm₀_pos : ∀ j : Fin n, 0 < m₀ j) (S : Finset (Fin n)) (t₀ : ℝ) :
    ∀ (d k : ℕ), n - k = d → ∃ C : ℝ, ∀ x : Fin n → ℝ,
      |parisiAuxDerivM Φ φ f μ q m₀ S t₀ k x| ≤ C := by
  intro d
  induction d with
  | zero =>
    intro k hk
    refine ⟨0, fun x ↦ ?_⟩
    rw [parisiAuxDerivM_of_le Φ φ f μ q m₀ S t₀ (Nat.sub_eq_zero_iff_le.mp hk) x, abs_zero]
  | succ d ih =>
    intro k hk
    have hkn : k < n := by omega
    set k₀ : Fin n := ⟨k, hkn⟩
    obtain ⟨C1, hC1⟩ := ih (k + 1) (by omega)
    obtain ⟨Cce, hCce⟩ := parisiCondEnt_bdd Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀
    have hCce_0 : 0 ≤ Cce := (abs_nonneg _).trans (hCce 0)
    refine ⟨t₀⁻¹ ^ 2 * Cce + C1, fun x ↦ ?_⟩
    have hint_le := abs_integral_parisiAuxDerivM_mul_tilt_le Φ hφ_meas hf_meas hφ_bdd hf_bdd
      μ q hm₀_pos S t₀ hkn hC1 x
    have hhead : |if k₀ ∈ S then t₀⁻¹ ^ 2 * parisiCondEnt Φ φ f μ q m₀ k₀ x else 0| ≤
        t₀⁻¹ ^ 2 * Cce := by
      by_cases hkS : k₀ ∈ S
      · simp only [hkS, ↓reduceIte, abs_mul, abs_of_nonneg (sq_nonneg t₀⁻¹)]
        exact mul_le_mul_of_nonneg_left (hCce x) (sq_nonneg _)
      · simp only [hkS, ↓reduceIte, abs_zero]
        exact mul_nonneg (sq_nonneg _) hCce_0
    rw [parisiAuxDerivM_lt Φ φ f μ q m₀ S t₀ hkn x]
    exact (abs_add_le _ _).trans (add_le_add hhead hint_le)

private lemma parisiAuxDerivM_eq_of_lt_eq {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m₀ : Fin n → ℝ)
    (S : Finset (Fin n)) (t₀ : ℝ) :
    ∀ (d k : ℕ), n - k = d → ∀ (x x' : Fin n → ℝ),
      (∀ j : Fin n, j.1 < k → x j = x' j) →
      parisiAuxDerivM Φ φ f μ q m₀ S t₀ k x = parisiAuxDerivM Φ φ f μ q m₀ S t₀ k x' := by
  intro d
  induction d with
  | zero =>
    intro k hk x x' _
    have hnk := Nat.sub_eq_zero_iff_le.mp hk
    rw [parisiAuxDerivM_of_le Φ φ f μ q m₀ S t₀ hnk x,
      parisiAuxDerivM_of_le Φ φ f μ q m₀ S t₀ hnk x']
  | succ d ih =>
    intro k hk x x' hxx'
    have hkn : k < n := by omega
    set k₀ : Fin n := ⟨k, hkn⟩
    rw [parisiAuxDerivM_lt Φ φ f μ q m₀ S t₀ hkn x,
      parisiAuxDerivM_lt Φ φ f μ q m₀ S t₀ hkn x']
    have hce := parisiCondEnt_eq_of_lt_eq Φ φ f μ q m₀ k₀ hxx'
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases hkS : k₀ ∈ S
      · have hkS' : ⟨k, hkn⟩ ∈ S := hkS
        dsimp only [k₀] at hce
        simp only [hkS', ↓reduceIte]
        rw [hce]
      · have hkS' : ⟨k, hkn⟩ ∉ S := hkS
        simp only [hkS', ↓reduceIte]
    · refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have hsub : ∀ j : Fin n, j.1 < k + 1 →
          Function.update x k₀ y j = Function.update x' k₀ y j := fun j hj ↦ by
        by_cases hjk : j = k₀
        · subst hjk; simp
        · have hjlt : j.1 < k := by
            have hne : j.1 ≠ k₀.1 := Fin.val_ne_of_ne hjk
            dsimp only [k₀] at hne; omega
          simp [Function.update_of_ne hjk, hxx' j hjlt]
      dsimp only
      congr 1
      · exact ih (k + 1) (by omega) _ _ hsub
      · exact parisiTiltFactor_eq_of_lt_eq Φ φ f μ q m₀ k₀ hsub

private lemma integral_parisiAuxDerivM_mul_parisiDensityUpTo {n : ℕ} (Φ : ℝ → ℝ)
    {φ f : (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m₀ : Fin n → ℝ}
    (hm₀_pos : ∀ j : Fin n, 0 < m₀ j) (S : Finset (Fin n)) (t₀ : ℝ) :
    ∀ (d k : ℕ), n - k = d →
      ∫ x : Fin n → ℝ,
          parisiAuxDerivM Φ φ f μ q m₀ S t₀ k x * parisiDensityUpTo Φ φ f μ q m₀ k x
          ∂(prodMeasure μ : Measure (Fin n → ℝ)) =
        ∑ j ∈ S.filter (fun j : Fin n ↦ k ≤ j.1),
          t₀⁻¹ ^ 2 * ∫ x : Fin n → ℝ, parisiCondEnt Φ φ f μ q m₀ j x
            ∂(parisiMeasure Φ φ f μ q m₀ : Measure (Fin n → ℝ)) := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hnk : n ≤ k := Nat.sub_eq_zero_iff_le.mp hk
    have hfilt : S.filter (fun j : Fin n ↦ k ≤ j.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _; omega
    simp_rw [parisiAuxDerivM_of_le Φ φ f μ q m₀ S t₀ hnk, zero_mul, integral_zero, hfilt,
      Finset.sum_empty]
  | succ d ih =>
    intro k hk
    have hkn : k < n := by omega
    set k₀ : Fin n := ⟨k, hkn⟩
    obtain ⟨C1, hC1⟩ := parisiAuxDerivM_bdd Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos S t₀
      (n - (k + 1)) (k + 1) rfl
    have hC1_0 : 0 ≤ C1 := (abs_nonneg _).trans (hC1 0)
    obtain ⟨au1, bd1, hau1, hbd1⟩ :=
      parisiDensityUpTo_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos (k + 1)
    obtain ⟨au0, bd0, hau0, hbd0⟩ :=
      parisiDensityUpTo_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k
    obtain ⟨Cce, hCce⟩ := parisiCondEnt_bdd Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀
    have hCce_0 : 0 ≤ Cce := (abs_nonneg _).trans (hCce 0)
    have hhead_int : Integrable (fun x : Fin n → ℝ ↦
        (if k₀ ∈ S then t₀⁻¹ ^ 2 * parisiCondEnt Φ φ f μ q m₀ k₀ x else 0) *
          parisiDensityUpTo Φ φ f μ q m₀ k x)
        (prodMeasure μ : Measure (Fin n → ℝ)) := by
      have hm1 : Measurable fun x : Fin n → ℝ ↦
          if k₀ ∈ S then t₀⁻¹ ^ 2 * parisiCondEnt Φ φ f μ q m₀ k₀ x else 0 := by
        by_cases hkS : k₀ ∈ S
        · simp only [hkS, ↓reduceIte]
          exact (measurable_parisiCondEnt Φ hφ_meas hf_meas μ q m₀ k₀).const_mul _
        · simp only [hkS, ↓reduceIte]; exact measurable_const
      refine Integrable.of_bound
        (hm1.mul (measurable_parisiDensityUpTo Φ hφ_meas hf_meas μ q m₀ k)).aestronglyMeasurable
        ((t₀⁻¹ ^ 2 * Cce) * bd0) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hau0.le.trans (hbd0 x).1)]
      refine mul_le_mul ?_ (hbd0 x).2 (hau0.le.trans (hbd0 x).1)
        (mul_nonneg (sq_nonneg _) hCce_0)
      by_cases hkS : k₀ ∈ S
      · simp only [hkS, ↓reduceIte, abs_mul, abs_of_nonneg (sq_nonneg t₀⁻¹)]
        exact mul_le_mul_of_nonneg_left (hCce x) (sq_nonneg _)
      · simp only [hkS, ↓reduceIte, abs_zero]
        exact mul_nonneg (sq_nonneg _) hCce_0
    have htail_int : Integrable (fun x : Fin n → ℝ ↦
        parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) x * parisiDensityUpTo Φ φ f μ q m₀ (k + 1) x)
        (prodMeasure μ : Measure (Fin n → ℝ)) := by
      have hm := (measurable_parisiAuxDerivM Φ hφ_meas hf_meas μ q m₀ S t₀ (n - (k + 1))
        (k + 1) rfl).mul (measurable_parisiDensityUpTo Φ hφ_meas hf_meas μ q m₀ (k + 1))
      refine Integrable.of_bound hm.aestronglyMeasurable (C1 * bd1) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hau1.le.trans (hbd1 x).1)]
      exact mul_le_mul (hC1 x) (hbd1 x).2 (hau1.le.trans (hbd1 x).1) hC1_0
    have hpi :
        ∫ x : Fin n → ℝ,
          (∫ y : ℝ, parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) (Function.update x k₀ y) *
              parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y) ∂(μ k₀ : Measure ℝ)) *
            parisiDensityUpTo Φ φ f μ q m₀ k x ∂(prodMeasure μ : Measure (Fin n → ℝ)) =
        ∫ x : Fin n → ℝ,
          parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) x *
            parisiDensityUpTo Φ φ f μ q m₀ (k + 1) x
          ∂(prodMeasure μ : Measure (Fin n → ℝ)) := by
      rw [prodMeasure_toMeasure] at htail_int ⊢
      have hupd := TauCeti.integral_integral_update_pi (fun j ↦ (μ j : Measure ℝ)) k₀ htail_int
      rw [← hupd]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have hdu : ∀ y : ℝ, parisiDensityUpTo Φ φ f μ q m₀ k (Function.update x k₀ y) =
          parisiDensityUpTo Φ φ f μ q m₀ k x := fun y ↦
        parisiDensityUpTo_eq_of_lt_eq Φ φ f μ q m₀ k fun j hj ↦ by
          have hjne : j ≠ k₀ := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [k₀] at this; omega
          exact Function.update_of_ne hjne y x
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [parisiDensityUpTo_succ Φ φ f μ q m₀ hkn (Function.update x k₀ y), hdu y]
      ring
    have hsplit_eq : (fun x : Fin n → ℝ ↦
        parisiAuxDerivM Φ φ f μ q m₀ S t₀ k x * parisiDensityUpTo Φ φ f μ q m₀ k x) =
        fun x ↦ (if k₀ ∈ S then t₀⁻¹ ^ 2 * parisiCondEnt Φ φ f μ q m₀ k₀ x else 0) *
            parisiDensityUpTo Φ φ f μ q m₀ k x +
          (∫ y : ℝ, parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) (Function.update x k₀ y) *
              parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y) ∂(μ k₀ : Measure ℝ)) *
            parisiDensityUpTo Φ φ f μ q m₀ k x := by
      ext x
      rw [parisiAuxDerivM_lt Φ φ f μ q m₀ S t₀ hkn x, add_mul]
    have htail_out_int : Integrable (fun x : Fin n → ℝ ↦
        (∫ y : ℝ, parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) (Function.update x k₀ y) *
            parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y) ∂(μ k₀ : Measure ℝ)) *
          parisiDensityUpTo Φ φ f μ q m₀ k x)
        (prodMeasure μ : Measure (Fin n → ℝ)) := by
      have hm_int : Measurable fun x : Fin n → ℝ ↦
          ∫ y : ℝ, parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) (Function.update x k₀ y) *
              parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y) ∂(μ k₀ : Measure ℝ) := by
        have hst : StronglyMeasurable fun p : (Fin n → ℝ) × ℝ ↦
            parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) (Function.update p.1 k₀ p.2) *
              parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update p.1 k₀ p.2) :=
          (((measurable_parisiAuxDerivM Φ hφ_meas hf_meas μ q m₀ S t₀ (n - (k + 1)) (k + 1)
            rfl).comp (measurable_update_pi_pair k₀)).mul
            ((measurable_parisiTiltFactor Φ hφ_meas hf_meas μ q m₀ k₀).comp
              (measurable_update_pi_pair k₀))).stronglyMeasurable
        exact hst.integral_prod_right'.measurable
      refine Integrable.of_bound
        (hm_int.mul (measurable_parisiDensityUpTo Φ hφ_meas hf_meas μ q m₀ k)).aestronglyMeasurable
        (C1 * bd0) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hau0.le.trans (hbd0 x).1)]
      exact mul_le_mul (abs_integral_parisiAuxDerivM_mul_tilt_le Φ hφ_meas hf_meas hφ_bdd hf_bdd
        μ q hm₀_pos S t₀ hkn hC1 x) (hbd0 x).2 (hau0.le.trans (hbd0 x).1) hC1_0
    have hhead_eq :
        ∫ x : Fin n → ℝ,
          (if k₀ ∈ S then t₀⁻¹ ^ 2 * parisiCondEnt Φ φ f μ q m₀ k₀ x else 0) *
            parisiDensityUpTo Φ φ f μ q m₀ k x ∂(prodMeasure μ : Measure (Fin n → ℝ)) =
        if k₀ ∈ S then
          t₀⁻¹ ^ 2 * ∫ x : Fin n → ℝ, parisiCondEnt Φ φ f μ q m₀ k₀ x
            ∂(parisiMeasure Φ φ f μ q m₀ : Measure (Fin n → ℝ))
        else 0 := by
      by_cases hkS : k₀ ∈ S
      · simp only [hkS, ↓reduceIte, mul_assoc, integral_const_mul]
        congr 1
        rw [← integral_mul_parisiDensity_eq_upTo Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k
          (measurable_parisiCondEnt Φ hφ_meas hf_meas μ q m₀ k₀) hCce
          (fun x x' hxx' ↦ parisiCondEnt_eq_of_lt_eq Φ φ f μ q m₀ k₀ hxx'),
          ← integral_parisiMeasure_eq_prod Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos]
      · simp [hkS]
    rw [hsplit_eq, integral_add hhead_int htail_out_int, hhead_eq, hpi, ih (k + 1) (by omega)]
    by_cases hkS : k₀ ∈ S
    · have hmem : k₀ ∈ S.filter (fun j : Fin n ↦ k ≤ j.1) := by simp [hkS, k₀]
      have hfilt : (S.filter (fun j : Fin n ↦ k ≤ j.1)).erase k₀ =
          S.filter (fun j : Fin n ↦ k + 1 ≤ j.1) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_filter]
        constructor
        · intro ⟨hne, hjS, hjk⟩
          have hv : j.1 ≠ k₀.1 := Fin.val_ne_of_ne hne
          dsimp only [k₀] at hv
          exact ⟨hjS, by omega⟩
        · intro ⟨hjS, hjk⟩
          exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only [k₀] at this; omega, hjS,
            by omega⟩
      simp only [hkS, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ hmem, hfilt]
    · have hfilt : S.filter (fun j : Fin n ↦ k ≤ j.1) =
          S.filter (fun j : Fin n ↦ k + 1 ≤ j.1) := by
        ext j
        simp only [Finset.mem_filter]
        constructor
        · intro ⟨hjS, hjk⟩
          refine ⟨hjS, ?_⟩
          rcases Nat.eq_or_lt_of_le hjk with hjk_eq | hjk_lt
          · have hj_eq : j = k₀ := Fin.ext (by dsimp only [k₀]; exact hjk_eq.symm)
            exact absurd (hj_eq ▸ hjS) hkS
          · omega
        · intro ⟨hjS, hjk⟩; exact ⟨hjS, by omega⟩
      simp only [hkS, ↓reduceIte, zero_add, hfilt]

private lemma abs_parisiAux_blockUpdate_sub_le {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m₀ : Fin n → ℝ}
    (hm₀_pos : ∀ j : Fin n, 0 < m₀ j) (S : Finset (Fin n)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioo (t₀ / 2) (2 * t₀))
    (ht₂ : t₂ ∈ Set.Ioo (t₀ / 2) (2 * t₀)) (k : ℕ) (x : Fin n → ℝ) :
    |parisiAux Φ φ f μ q (blockUpdate m₀ S t₁) k x -
        parisiAux Φ φ f μ q (blockUpdate m₀ S t₂) k x| ≤
      ((n : ℝ) * (4 * (|deriv Φ q| * Cφ + Cf) / t₀)) * |t₁ - t₂| := by
  set B : ℝ := |deriv Φ q| * Cφ + Cf
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hφ_bdd 0)))
    ((abs_nonneg _).trans (hf_bdd 0))
  have hm₁ := blockUpdate_pos hm₀_pos S (t := t₁) (by linarith [ht₁.1])
  have hm₂ := blockUpdate_pos hm₀_pos S (t := t₂) (by linarith [ht₂.1])
  have hlip := abs_parisiAux_m_sub_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₁ hm₂ k x
  have hterm : ∀ j : Fin n,
      (2 * B / blockUpdate m₀ S t₁ j) * |blockUpdate m₀ S t₁ j - blockUpdate m₀ S t₂ j| ≤
        (4 * B / t₀) * |t₁ - t₂| := fun j ↦ by
    by_cases hj : j ∈ S
    · simp only [blockUpdate_apply, hj, ↓reduceIte]
      have hdiv : 2 * B / t₁ ≤ 4 * B / t₀ := by
        rw [div_le_div_iff₀ (by linarith [ht₁.1]) ht₀]
        nlinarith [ht₁.1]
      exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
    · simp only [blockUpdate_apply, hj, ↓reduceIte, sub_self, abs_zero, mul_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hB0) ht₀.le) (abs_nonneg _)
  calc |parisiAux Φ φ f μ q (blockUpdate m₀ S t₁) k x -
          parisiAux Φ φ f μ q (blockUpdate m₀ S t₂) k x|
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1),
          (2 * B / blockUpdate m₀ S t₁ j) * |blockUpdate m₀ S t₁ j - blockUpdate m₀ S t₂ j| := hlip
    _ ≤ ∑ _ ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1), (4 * B / t₀) * |t₁ - t₂| :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ ≤ ∑ _ : Fin n, (4 * B / t₀) * |t₁ - t₂| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
          mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hB0) ht₀.le) (abs_nonneg _)
    _ = ((n : ℝ) * (4 * B / t₀)) * |t₁ - t₂| := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]

private lemma hasDerivAt_parisiAux_blockUpdate {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m₀ : Fin n → ℝ}
    (hm₀_pos : ∀ j : Fin n, 0 < m₀ j) (S : Finset (Fin n)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hS : ∀ j ∈ S, m₀ j = t₀) :
    ∀ (d k : ℕ), n - k = d → ∀ x : Fin n → ℝ,
      HasDerivAt (fun t ↦ parisiAux Φ φ f μ q (blockUpdate m₀ S t) k x)
        (parisiAuxDerivM Φ φ f μ q m₀ S t₀ k x) t₀ := by
  set B : ℝ := |deriv Φ q| * Cφ + Cf
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hφ_bdd 0)))
    ((abs_nonneg _).trans (hf_bdd 0))
  set L : ℝ := (n : ℝ) * (4 * B / t₀)
  have hL0 : 0 ≤ L := mul_nonneg (Nat.cast_nonneg n)
    (div_nonneg (mul_nonneg (by norm_num) hB0) ht₀.le)
  set s : Set ℝ := Set.Ioo (t₀ / 2) (2 * t₀)
  have hs_nhds : s ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  intro d
  induction d with
  | zero =>
    intro k hk x
    have hnk := Nat.sub_eq_zero_iff_le.mp hk
    have heq : (fun t ↦ parisiAux Φ φ f μ q (blockUpdate m₀ S t) k x) =
        fun _ ↦ deriv Φ q * φ x + f x :=
      funext fun t ↦ parisiAux_of_le Φ φ f μ q (blockUpdate m₀ S t) hnk x
    rw [heq, parisiAuxDerivM_of_le Φ φ f μ q m₀ S t₀ hnk x]
    exact hasDerivAt_const t₀ _
  | succ d ih =>
    intro k hk x
    have hkn : k < n := by omega
    set k₀ : Fin n := ⟨k, hkn⟩
    set K_m : ℝ := max (2 * t₀) (m₀ k₀)
    set LipF : ℝ := Real.exp (K_m * B) * (B + K_m * L)
    have hKm0 : 0 < K_m := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hLipF0 : 0 ≤ LipF := mul_nonneg (Real.exp_pos _).le (by positivity)
    let F : ℝ → ℝ → ℝ := fun t y ↦
      Real.exp (blockUpdate m₀ S t k₀ *
        parisiAux Φ φ f μ q (blockUpdate m₀ S t) (k + 1) (Function.update x k₀ y))
    let F' : ℝ → ℝ := fun y ↦
      F t₀ y *
        ((if k₀ ∈ S then 1 else 0) *
            parisiAux Φ φ f μ q m₀ (k + 1) (Function.update x k₀ y) +
          m₀ k₀ * parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) (Function.update x k₀ y))
    have hF_meas : ∀ t : ℝ, Measurable (F t) := fun t ↦
      Real.continuous_exp.measurable.comp
        (((measurable_parisiAux Φ hφ_meas hf_meas μ q (blockUpdate m₀ S t) (k + 1)).comp
          (measurable_update_pi_right x k₀)).const_mul _)
    have hF_int : Integrable (F t₀) (μ k₀ : Measure ℝ) := by
      refine Integrable.of_bound (hF_meas t₀).aestronglyMeasurable
        (Real.exp (m₀ k₀ * B)) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, blockUpdate_self hS]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (abs_le.mp (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos (k + 1) _)).2
        (hm₀_pos k₀).le)
    have hF'_meas : AEStronglyMeasurable F' (μ k₀ : Measure ℝ) := by
      have h_aux := (measurable_parisiAux Φ hφ_meas hf_meas μ q m₀ (k + 1)).comp
        (measurable_update_pi_right x k₀)
      have h_dm := (measurable_parisiAuxDerivM Φ hφ_meas hf_meas μ q m₀ S t₀ (n - (k + 1))
        (k + 1) rfl).comp (measurable_update_pi_right x k₀)
      exact ((hF_meas t₀).mul ((h_aux.const_mul _).add (h_dm.const_mul _))).aestronglyMeasurable
    have h_lipsch : ∀ᵐ y ∂(μ k₀ : Measure ℝ),
        LipschitzOnWith (Real.nnabs LipF) (fun t ↦ F t y) s := by
      refine ae_of_all _ fun y ↦ LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg hLipF0]
      have hm₁ := blockUpdate_pos hm₀_pos S (t := t₁) (by linarith [ht₁.1])
      have hm₂ := blockUpdate_pos hm₀_pos S (t := t₂) (by linarith [ht₂.1])
      have hmt₁_le : blockUpdate m₀ S t₁ k₀ ≤ K_m := by
        by_cases hkS : k₀ ∈ S
        · simp only [blockUpdate_apply, hkS, ↓reduceIte]
          exact ht₁.2.le.trans (le_max_left _ _)
        · simp only [blockUpdate_apply, hkS, ↓reduceIte]; exact le_max_right _ _
      have hmt₂_le : blockUpdate m₀ S t₂ k₀ ≤ K_m := by
        by_cases hkS : k₀ ∈ S
        · simp only [blockUpdate_apply, hkS, ↓reduceIte]
          exact ht₂.2.le.trans (le_max_left _ _)
        · simp only [blockUpdate_apply, hkS, ↓reduceIte]; exact le_max_right _ _
      have hp₁_bdd := abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₁ (k + 1)
        (Function.update x k₀ y)
      have hp₂_bdd := abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₂ (k + 1)
        (Function.update x k₀ y)
      have hu₁ : blockUpdate m₀ S t₁ k₀ *
          parisiAux Φ φ f μ q (blockUpdate m₀ S t₁) (k + 1) (Function.update x k₀ y) ≤
          K_m * B :=
        (mul_le_mul_of_nonneg_left (abs_le.mp hp₁_bdd).2 (hm₁ k₀).le).trans
          (mul_le_mul_of_nonneg_right hmt₁_le hB0)
      have hu₂ : blockUpdate m₀ S t₂ k₀ *
          parisiAux Φ φ f μ q (blockUpdate m₀ S t₂) (k + 1) (Function.update x k₀ y) ≤
          K_m * B :=
        (mul_le_mul_of_nonneg_left (abs_le.mp hp₂_bdd).2 (hm₂ k₀).le).trans
          (mul_le_mul_of_nonneg_right hmt₂_le hB0)
      have hm_sub : |blockUpdate m₀ S t₁ k₀ - blockUpdate m₀ S t₂ k₀| ≤ |t₁ - t₂| := by
        by_cases hkS : k₀ ∈ S <;> simp [blockUpdate_apply, hkS]
      have hp_sub := abs_parisiAux_blockUpdate_sub_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q
        hm₀_pos S ht₀ ht₁ ht₂ (k + 1) (Function.update x k₀ y)
      calc |F t₁ y - F t₂ y|
          ≤ Real.exp (K_m * B) * |blockUpdate m₀ S t₁ k₀ *
              parisiAux Φ φ f μ q (blockUpdate m₀ S t₁) (k + 1) (Function.update x k₀ y) -
              blockUpdate m₀ S t₂ k₀ *
              parisiAux Φ φ f μ q (blockUpdate m₀ S t₂) (k + 1) (Function.update x k₀ y)| :=
            abs_exp_sub_exp_le hu₁ hu₂
        _ = Real.exp (K_m * B) * |(blockUpdate m₀ S t₁ k₀ - blockUpdate m₀ S t₂ k₀) *
              parisiAux Φ φ f μ q (blockUpdate m₀ S t₁) (k + 1) (Function.update x k₀ y) +
              blockUpdate m₀ S t₂ k₀ * (parisiAux Φ φ f μ q (blockUpdate m₀ S t₁) (k + 1)
                (Function.update x k₀ y) - parisiAux Φ φ f μ q (blockUpdate m₀ S t₂) (k + 1)
                (Function.update x k₀ y))| := by
            congr 1; ring_nf
        _ ≤ Real.exp (K_m * B) * (|t₁ - t₂| * B + K_m * (L * |t₁ - t₂|)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              exact mul_le_mul hm_sub hp₁_bdd (abs_nonneg _) (abs_nonneg _)
            · rw [abs_mul, abs_of_pos (hm₂ k₀)]
              exact mul_le_mul hmt₂_le hp_sub (abs_nonneg _) hKm0.le
        _ = LipF * |t₁ - t₂| := by dsimp only [LipF]; ring
    have h_diff : ∀ᵐ y ∂(μ k₀ : Measure ℝ), HasDerivAt (fun t ↦ F t y) (F' y) t₀ := by
      refine ae_of_all _ fun y ↦ ?_
      have hm_d : HasDerivAt (fun t ↦ blockUpdate m₀ S t k₀) (if k₀ ∈ S then 1 else 0) t₀ := by
        by_cases hkS : k₀ ∈ S
        · simp only [blockUpdate_apply, hkS, ↓reduceIte]
          exact hasDerivAt_id t₀
        · simp only [blockUpdate_apply, hkS, ↓reduceIte]
          exact hasDerivAt_const t₀ _
      have hp_d := ih (k + 1) (by omega) (Function.update x k₀ y)
      have hmul_d := hm_d.fun_mul hp_d
      rw [blockUpdate_self hS] at hmul_d
      exact hmul_d.exp
    have hF_deriv_int := (hasDerivAt_integral_of_dominated_loc_of_lip hs_nhds
      (Eventually.of_forall fun t ↦ (hF_meas t).aestronglyMeasurable)
      hF_int hF'_meas h_lipsch (integrable_const LipF) h_diff).2
    have hZ_eq : ∫ y, F t₀ y ∂(μ k₀ : Measure ℝ) =
        Real.exp (m₀ k₀ * parisiAux Φ φ f μ q m₀ k x) := by
      have hF0 : F t₀ = fun y ↦
          Real.exp (m₀ k₀ * parisiAux Φ φ f μ q m₀ (k + 1) (Function.update x k₀ y)) := by
        ext y; dsimp only [F]; rw [blockUpdate_self hS]
      rw [hF0]
      exact integral_exp_parisiAux_eq Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀ x
    have hZ_ne : ∫ y, F t₀ y ∂(μ k₀ : Measure ℝ) ≠ 0 := by
      rw [hZ_eq]; exact (Real.exp_pos _).ne'
    have hlog_d := hF_deriv_int.log hZ_ne
    have hfun_eq : (fun t ↦ (blockUpdate m₀ S t k₀)⁻¹ *
        Real.log (∫ y, F t y ∂(μ k₀ : Measure ℝ))) =
        fun t ↦ parisiAux Φ φ f μ q (blockUpdate m₀ S t) k x :=
      funext fun t ↦ (parisiAux_lt Φ φ f μ q (blockUpdate m₀ S t) hkn x).symm
    set Z := ∫ y, F t₀ y ∂(μ k₀ : Measure ℝ)
    have htilt_eq : ∀ y : ℝ, F t₀ y / Z =
        parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y) := fun y ↦ by
      rw [parisiTiltFactor_apply]
      have hden : (∫ y', Real.exp (m₀ k₀ * parisiAux Φ φ f μ q m₀ (k + 1)
          (Function.update (Function.update x k₀ y) k₀ y')) ∂(μ k₀ : Measure ℝ)) = Z := by
        refine integral_congr_ae (ae_of_all _ fun y' ↦ ?_)
        dsimp only [F]
        rw [blockUpdate_self hS, Function.update_idem]
      dsimp only [F]
      rw [blockUpdate_self hS, hden]
    by_cases hkS : k₀ ∈ S
    · have hm₀_eq : m₀ k₀ = t₀ := hS k₀ hkS
      have hlogZ : Real.log Z = t₀ * parisiAux Φ φ f μ q m₀ k x := by
        rw [hZ_eq, hm₀_eq, Real.log_exp]
      have hprod := (hasDerivAt_inv ht₀.ne').fun_mul hlog_d
      have hfun_eq' : (fun t ↦ t⁻¹ * Real.log (∫ y, F t y ∂(μ k₀ : Measure ℝ))) =
          fun t ↦ parisiAux Φ φ f μ q (blockUpdate m₀ S t) k x := by
        rw [← hfun_eq]
        ext t; simp [hkS]
      have hF'_eq : (fun y : ℝ ↦ F' y / Z) = fun y ↦
          parisiAux Φ φ f μ q m₀ (k + 1) (Function.update x k₀ y) *
              parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y) +
            t₀ * (parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) (Function.update x k₀ y) *
              parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y)) := by
        ext y
        dsimp only [F']
        simp only [hkS, ↓reduceIte, one_mul, hm₀_eq]
        rw [← htilt_eq y]
        ring
      have h_int_p : Integrable (fun y : ℝ ↦
          parisiAux Φ φ f μ q m₀ (k + 1) (Function.update x k₀ y) *
            parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y)) (μ k₀ : Measure ℝ) := by
        set Tmax := Real.exp (2 * m₀ k₀ * B)
        refine Integrable.of_bound
          (((measurable_parisiAux Φ hφ_meas hf_meas μ q m₀ (k + 1)).comp
            (measurable_update_pi_right x k₀)).mul
            ((measurable_parisiTiltFactor Φ hφ_meas hf_meas μ q m₀ k₀).comp
              (measurable_update_pi_right x k₀))).aestronglyMeasurable
          (B * Tmax) (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos
          (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀ _)]
        exact mul_le_mul (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos (k + 1) _)
          (parisiTiltFactor_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀ _).2
          (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀ _).le hB0
      have h_int_dm : Integrable (fun y : ℝ ↦
          parisiAuxDerivM Φ φ f μ q m₀ S t₀ (k + 1) (Function.update x k₀ y) *
            parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y)) (μ k₀ : Measure ℝ) := by
        obtain ⟨C1, hC1⟩ := parisiAuxDerivM_bdd Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos S t₀
          (n - (k + 1)) (k + 1) rfl
        exact integrable_parisiAuxDerivM_mul_tilt Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos S t₀
          hkn hC1 x
      have h_int_const_t : Integrable (fun y : ℝ ↦
          parisiAux Φ φ f μ q m₀ k x *
            parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y)) (μ k₀ : Measure ℝ) := by
        set Tmax := Real.exp (2 * m₀ k₀ * B)
        refine Integrable.of_bound
          (((measurable_parisiTiltFactor Φ hφ_meas hf_meas μ q m₀ k₀).comp
            (measurable_update_pi_right x k₀)).const_mul _).aestronglyMeasurable
          (|parisiAux Φ φ f μ q m₀ k x| * Tmax) (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos
          (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀ _)]
        exact mul_le_mul_of_nonneg_left
          (parisiTiltFactor_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀ _).2
          (abs_nonneg _)
      have h_ce_eq : parisiCondEnt Φ φ f μ q m₀ k₀ x =
          t₀ * (∫ y : ℝ, parisiAux Φ φ f μ q m₀ (k + 1) (Function.update x k₀ y) *
              parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y) ∂(μ k₀ : Measure ℝ) -
            parisiAux Φ φ f μ q m₀ k x) := by
        have h1 : ∫ y : ℝ, parisiAux Φ φ f μ q m₀ k x *
            parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y) ∂(μ k₀ : Measure ℝ) =
            parisiAux Φ φ f μ q m₀ k x := by
          rw [integral_const_mul,
            integral_parisiTiltFactor Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀ x, mul_one]
        rw [parisiCondEnt_apply]
        conv_rhs => rw [← h1, ← integral_sub h_int_p h_int_const_t, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        have hlogt : Real.log (parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y)) =
            t₀ * (parisiAux Φ φ f μ q m₀ (k + 1) (Function.update x k₀ y) -
              parisiAux Φ φ f μ q m₀ k x) := by
          rw [parisiTiltFactor_eq_exp Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos k₀,
            Real.log_exp, hm₀_eq]
          congr 2
          exact (parisiAux_eq_of_lt_eq Φ φ f μ q m₀ (n - k) k rfl _ _ fun j hj ↦ by
            have hjne : j ≠ k₀ := fun h ↦ by
              have := congrArg Fin.val h; dsimp only [k₀] at this; omega
            exact (Function.update_of_ne hjne y x).symm).symm
        dsimp only
        rw [hlogt]
        ring
      have hval_eq : -(t₀ ^ 2)⁻¹ * Real.log Z + t₀⁻¹ * ((∫ y, F' y ∂(μ k₀ : Measure ℝ)) / Z) =
          parisiAuxDerivM Φ φ f μ q m₀ S t₀ k x := by
        rw [hlogZ, ← integral_div, hF'_eq, integral_add h_int_p (h_int_dm.const_mul t₀),
          integral_const_mul, parisiAuxDerivM_lt Φ φ f μ q m₀ S t₀ hkn x, h_ce_eq]
        have hkS' : ⟨k, hkn⟩ ∈ S := hkS
        simp only [hkS', ↓reduceIte]
        have ht₀_ne : t₀ ≠ 0 := ht₀.ne'
        field_simp
        ring
      rwa [hfun_eq', hval_eq] at hprod
    · have hfun_eq' : (fun t ↦ (m₀ k₀)⁻¹ * Real.log (∫ y, F t y ∂(μ k₀ : Measure ℝ))) =
          fun t ↦ parisiAux Φ φ f μ q (blockUpdate m₀ S t) k x := by
        rw [← hfun_eq]
        ext t; simp [hkS]
      have hd := hlog_d.const_mul (m₀ k₀)⁻¹
      have hFt0 : ∀ y : ℝ, F t₀ y =
          Z * parisiTiltFactor Φ φ f μ q m₀ k₀ (Function.update x k₀ y) := fun y ↦ by
        rw [← htilt_eq y, mul_div_cancel₀ _ hZ_ne]
      have hval_eq : (m₀ k₀)⁻¹ * ((∫ y, F' y ∂(μ k₀ : Measure ℝ)) / Z) =
          parisiAuxDerivM Φ φ f μ q m₀ S t₀ k x := by
        rw [parisiAuxDerivM_lt Φ φ f μ q m₀ S t₀ hkn x, ← integral_div, ← integral_const_mul]
        have hkS' : ⟨k, hkn⟩ ∉ S := hkS
        simp only [hkS', ↓reduceIte, zero_add]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only [F']
        simp only [hkS, ↓reduceIte, zero_mul, zero_add, hFt0 y]
        dsimp only [k₀]
        have hm₀_ne : m₀ ⟨k, hkn⟩ ≠ 0 := (hm₀_pos k₀).ne'
        field_simp
      rwa [hfun_eq', hval_eq] at hd

/-- Directional derivative of `t ↦ parisiValue Φ φ f γ Θ μ q (blockUpdate m₀ S t)` at `t₀`
(`main.tex:506-507, 528-539`, `\eqref{P_gradient}`, `\eqref{derivative_to_rel_entr}`). -/
theorem hasDerivAt_parisiValue_blockUpdate {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m₀ : Fin n → ℝ}
    (hm₀_pos : ∀ j : Fin n, 0 < m₀ j) (S : Finset (Fin n)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hS : ∀ j ∈ S, m₀ j = t₀) :
    HasDerivAt (fun t ↦ parisiValue Φ φ f γ Θ μ q (blockUpdate m₀ S t))
      (∑ j ∈ S, t₀⁻¹ ^ 2 *
        (∫ x : Fin n → ℝ, parisiCondEnt Φ φ f μ q m₀ j x
            ∂(parisiMeasure Φ φ f μ q m₀ : Measure (Fin n → ℝ)) -
          γ j * Θ * Real.log 2)) t₀ := by
  have haux := hasDerivAt_parisiAux_blockUpdate Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀_pos S
    ht₀ hS n 0 (Nat.sub_zero n) 0
  have hint := integral_parisiAuxDerivM_mul_parisiDensityUpTo Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q
    hm₀_pos S t₀ n 0 (Nat.sub_zero n)
  have hconst : ∀ x : Fin n → ℝ,
      parisiAuxDerivM Φ φ f μ q m₀ S t₀ 0 x = parisiAuxDerivM Φ φ f μ q m₀ S t₀ 0 0 :=
    fun x ↦ parisiAuxDerivM_eq_of_lt_eq Φ φ f μ q m₀ S t₀ n 0 (Nat.sub_zero n) x 0
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _)
  have hint_eq : ∫ x : Fin n → ℝ,
        parisiAuxDerivM Φ φ f μ q m₀ S t₀ 0 x * parisiDensityUpTo Φ φ f μ q m₀ 0 x
        ∂(prodMeasure μ : Measure (Fin n → ℝ)) =
      parisiAuxDerivM Φ φ f μ q m₀ S t₀ 0 0 := by
    rw [integral_congr_ae (ae_of_all _ fun x ↦ by
      rw [hconst x, parisiDensityUpTo_zero, mul_one])]
    simp
  rw [hint_eq] at hint
  have hfilt : S.filter (fun j : Fin n ↦ 0 ≤ j.1) = S := by
    ext j; simp
  rw [hfilt] at hint
  rw [hint] at haux
  have hpen : HasDerivAt (fun t ↦ ∑ j : Fin n, γ j * Θ * Real.log 2 / blockUpdate m₀ S t j)
      (∑ j ∈ S, t₀⁻¹ ^ 2 * -(γ j * Θ * Real.log 2)) t₀ := by
    have hterm : ∀ j ∈ Finset.univ, HasDerivAt
        (fun t ↦ γ j * Θ * Real.log 2 / blockUpdate m₀ S t j)
        (if j ∈ S then t₀⁻¹ ^ 2 * -(γ j * Θ * Real.log 2) else 0) t₀ := fun j _ ↦ by
      by_cases hj : j ∈ S
      · simp only [blockUpdate_apply, hj, ↓reduceIte, div_eq_mul_inv]
        have hd := (hasDerivAt_inv ht₀.ne').const_mul (γ j * Θ * Real.log 2)
        convert hd using 1
        ring
      · simp only [blockUpdate_apply, hj, ↓reduceIte]
        exact hasDerivAt_const t₀ _
    convert HasDerivAt.fun_sum hterm using 1
    rw [← Finset.sum_filter]
    congr 1
    ext j; simp
  have htotal := ((hasDerivAt_const t₀ (Φ q - q * deriv Φ q)).fun_add haux).fun_add hpen
    |>.sub_const (Θ * Real.log 2)
  convert htotal using 1
  · ext t; simp [parisiValue_apply]
  · rw [zero_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

end BlockDeriv

end Papers.arxiv_2401_13507
