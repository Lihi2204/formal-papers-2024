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
public import Papers.arxiv_2401_13507.ParisiBlockDeriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Partial Derivatives and Optimality Consequences for the Parisi Functional

Exact partial derivative in `q`, re-exported minimizer existence and block directional derivatives
in `m`, and the first-order optimality consequences (`q̄ = E_G[φ]`, entropic feasibility `G ∈ K`,
and block entropy saturation identities and inequalities) for Section 4 of Sebastiani and Schmidt,
*On the GREM approximation of TAP free energies* (`arXiv:2401.13507v1`).

## Main declarations

* `hasDerivAt_parisiValue_q`: exact partial derivative `∂_q P(q₀, m) = Φ''(q₀) (E_G[φ] - q₀)`
  (`\eqref{P_gradient}`).
* `integral_varphi_parisiMeasure_eq_of_isMin`: first-order stationarity `∫ φ dG = q̄` at any
  minimizer `(q̄, m̄)` with `Φ''(q̄) < 0` (`\eqref{equality_q}`).
* `parisiMeasure_mem_entropicSet_of_isMin`: entropic feasibility `G^{q̄, m̄} ∈ entropicSet γ Θ μ`
  (`\eqref{base_case_G_in_K}`–`\eqref{claim_induction_grem_tap}`).
* `toReal_klDiv_prefixMarginal_eq_of_isMin_jump`, `klDiv_parisiMeasure_eq_of_isMin_lt_one`,
  `toReal_klDiv_prefixMarginal_one_eq_of_isMin_lt`: block entropy saturation identities at jump
  indices and when `m̄_{n-1} < 1` (`\eqref{1_max2_zero}`–`\eqref{max12_zero}`).
* `inv_mul_klDiv_prefixMarginal_sub_ge`, `inv_mul_klDiv_prefixMarginal_one_sub_ge`: monotonicity
  of `m̄_r⁻¹ * (H(G^(r) | μ^(r)) - H(ν^(r) | μ^(r)))` across consecutive coordinates
  (`\eqref{D1_pre_ineq}`).

## Source correspondence

* `main.tex` (`arXiv:2401.13507v1`):
  - Equations `\eqref{P_gradient}`, `\eqref{equality_q}` (`main.tex:502-512`):
    `hasDerivAt_parisiValue_q`, `integral_varphi_parisiMeasure_eq_of_isMin`.
  - Equations `\eqref{base_case_G_in_K}`–`\eqref{claim_induction_grem_tap}` (`main.tex:513-549`):
    `parisiMeasure_mem_entropicSet_of_isMin`.
  - Equations `\eqref{D1_pre_ineq}`, `\eqref{1_max2_zero}`–`\eqref{max12_zero}`
    (`main.tex:569-618`): `toReal_klDiv_prefixMarginal_eq_of_isMin_jump`,
    `klDiv_parisiMeasure_eq_of_isMin_lt_one`, `toReal_klDiv_prefixMarginal_one_eq_of_isMin_lt`,
    `inv_mul_klDiv_prefixMarginal_sub_ge`, `inv_mul_klDiv_prefixMarginal_one_sub_ge`.

## Formalization Notes

None in this module (see `ParisiMinimizer.lean` and `README.md#formalization-notes` for
`main.tex:453`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Finset Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_13507

/-! ### 1. Analytic and Endpoint Optimality Helpers -/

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

private lemma isMinOn_right_hasDerivAt_nonneg {f : ℝ → ℝ} {f' x₀ b : ℝ} {s : Set ℝ}
    (hs : Set.Ico x₀ b ⊆ s) (hb : x₀ < b) (hmin : IsMinOn f s x₀)
    (hf : HasDerivAt f f' x₀) : 0 ≤ f' := by
  have ht := hf.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ • (f (x₀ + t) - f x₀) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds 0 (sub_pos.mpr hb)] with t ht htp
    have hmem : x₀ + t ∈ Set.Ico x₀ b := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have htb : t < b - x₀ := (abs_lt.mp ht).2
      exact ⟨by linarith [Set.mem_Ioi.mp htp], by linarith⟩
    have hfge : 0 ≤ f (x₀ + t) - f x₀ := sub_nonneg.mpr (hmin (hs hmem))
    exact mul_nonneg (inv_nonneg.mpr (Set.mem_Ioi.mp htp).le) hfge
  exact ge_of_tendsto ht hev

private lemma isMinOn_left_hasDerivAt_nonpos {f : ℝ → ℝ} {f' a x₀ : ℝ} {s : Set ℝ}
    (hs : Set.Ioc a x₀ ⊆ s) (ha : a < x₀) (hmin : IsMinOn f s x₀)
    (hf : HasDerivAt f f' x₀) : f' ≤ 0 := by
  have ht := hf.tendsto_slope_zero_left
  have hev : ∀ᶠ t : ℝ in 𝓝[<] 0, t⁻¹ • (f (x₀ + t) - f x₀) ≤ 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds 0 (sub_pos.mpr ha)] with t ht htn
    have hmem : x₀ + t ∈ Set.Ioc a x₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have hta : -(x₀ - a) < t := (abs_lt.mp ht).1
      exact ⟨by linarith, by linarith [Set.mem_Iio.mp htn]⟩
    have hfge : 0 ≤ f (x₀ + t) - f x₀ := sub_nonneg.mpr (hmin (hs hmem))
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (Set.mem_Iio.mp htn).le) hfge
  exact le_of_tendsto ht hev

end Helpers

/-! ### 2. Partial Derivative with Respect to `q` -/

section PartialDerivQ

private def parisiAuxDerivQ {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) : ℕ → (Fin n → ℝ) → ℝ
  | k, x =>
    if hk : k < n then
      ∫ y : ℝ,
        parisiAuxDerivQ Φ φ f μ q m (k + 1) (Function.update x ⟨k, hk⟩ y) *
          parisiTiltFactor Φ φ f μ q m ⟨k, hk⟩ (Function.update x ⟨k, hk⟩ y)
        ∂(μ ⟨k, hk⟩ : Measure ℝ)
    else
      deriv (deriv Φ) q * φ x
termination_by k => n - k

private lemma parisiAuxDerivQ_of_le {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    {k : ℕ} (hk : n ≤ k) (x : Fin n → ℝ) :
    parisiAuxDerivQ Φ φ f μ q m k x = deriv (deriv Φ) q * φ x := by
  rw [parisiAuxDerivQ]
  have hnk : ¬k < n := Nat.not_lt.mpr hk
  simp only [hnk, ↓reduceDIte]

private lemma parisiAuxDerivQ_lt {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    {k : ℕ} (hk : k < n) (x : Fin n → ℝ) :
    parisiAuxDerivQ Φ φ f μ q m k x =
      ∫ y : ℝ,
        parisiAuxDerivQ Φ φ f μ q m (k + 1) (Function.update x ⟨k, hk⟩ y) *
          parisiTiltFactor Φ φ f μ q m ⟨k, hk⟩ (Function.update x ⟨k, hk⟩ y)
        ∂(μ ⟨k, hk⟩ : Measure ℝ) := by
  rw [parisiAuxDerivQ]
  simp only [hk, ↓reduceDIte]

private lemma measurable_parisiAuxDerivQ {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) :
    ∀ (d k : ℕ), n - k = d → Measurable (parisiAuxDerivQ Φ φ f μ q m k) := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have heq : parisiAuxDerivQ Φ φ f μ q m k = fun x ↦ deriv (deriv Φ) q * φ x :=
      funext fun x ↦ parisiAuxDerivQ_of_le Φ φ f μ q m (Nat.sub_eq_zero_iff_le.mp hk) x
    rw [heq]
    exact hφ_meas.const_mul _
  | succ d ih =>
    intro k hk
    have hkn : k < n := by omega
    set k₀ : Fin n := ⟨k, hkn⟩
    have h1 := ih (k + 1) (by omega)
    have h2 := measurable_parisiTiltFactor Φ hφ_meas hf_meas μ q m k₀
    have hst : StronglyMeasurable fun p : (Fin n → ℝ) × ℝ ↦
        parisiAuxDerivQ Φ φ f μ q m (k + 1) (Function.update p.1 k₀ p.2) *
          parisiTiltFactor Φ φ f μ q m k₀ (Function.update p.1 k₀ p.2) :=
      ((h1.comp (measurable_update_pi_pair k₀)).mul
        (h2.comp (measurable_update_pi_pair k₀))).stronglyMeasurable
    have heq : parisiAuxDerivQ Φ φ f μ q m k = fun x ↦
        ∫ y : ℝ, parisiAuxDerivQ Φ φ f μ q m (k + 1) (Function.update x k₀ y) *
          parisiTiltFactor Φ φ f μ q m k₀ (Function.update x k₀ y) ∂(μ k₀ : Measure ℝ) :=
      funext fun x ↦ parisiAuxDerivQ_lt Φ φ f μ q m hkn x
    rw [heq]
    exact hst.integral_prod_right'.measurable

private lemma abs_parisiAuxDerivQ_le {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) :
    ∀ (d k : ℕ), n - k = d → ∀ x : Fin n → ℝ,
      |parisiAuxDerivQ Φ φ f μ q m k x| ≤ |deriv (deriv Φ) q| * Cφ := by
  set D : ℝ := |deriv (deriv Φ) q| * Cφ
  have hD0 : 0 ≤ D := mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hφ_bdd 0))
  intro d
  induction d with
  | zero =>
    intro k hk x
    rw [parisiAuxDerivQ_of_le Φ φ f μ q m (Nat.sub_eq_zero_iff_le.mp hk) x, abs_mul]
    exact mul_le_mul_of_nonneg_left (hφ_bdd x) (abs_nonneg _)
  | succ d ih =>
    intro k hk x
    have hkn : k < n := by omega
    set k₀ : Fin n := ⟨k, hkn⟩
    set B : ℝ := |deriv Φ q| * Cφ + Cf
    set Tmax : ℝ := Real.exp (2 * m k₀ * B)
    let g₀ : ℝ → ℝ := fun y ↦
      parisiAuxDerivQ Φ φ f μ q m (k + 1) (Function.update x k₀ y) *
        parisiTiltFactor Φ φ f μ q m k₀ (Function.update x k₀ y)
    have hg₀_meas : Measurable g₀ :=
      ((measurable_parisiAuxDerivQ Φ hφ_meas hf_meas μ q m (n - (k + 1)) (k + 1) rfl).comp
        (measurable_update_pi_right x k₀)).mul
        ((measurable_parisiTiltFactor Φ hφ_meas hf_meas μ q m k₀).comp
          (measurable_update_pi_right x k₀))
    have hg₀_int : Integrable g₀ (μ k₀ : Measure ℝ) :=
      Integrable.of_bound hg₀_meas.aestronglyMeasurable (D * Tmax) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos
          (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k₀ _)]
        exact mul_le_mul (ih (k + 1) (by omega) _)
          (parisiTiltFactor_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k₀ _).2
          (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k₀ _).le hD0)
    have ht_int : Integrable
        (fun y : ℝ ↦ D * parisiTiltFactor Φ φ f μ q m k₀ (Function.update x k₀ y))
        (μ k₀ : Measure ℝ) :=
      Integrable.of_bound (((measurable_parisiTiltFactor Φ hφ_meas hf_meas μ q m k₀).comp
        (measurable_update_pi_right x k₀)).const_mul D).aestronglyMeasurable (D * Tmax)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hD0, abs_of_pos
            (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k₀ _)]
          exact mul_le_mul_of_nonneg_left
            (parisiTiltFactor_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k₀ _).2 hD0)
    rw [parisiAuxDerivQ_lt Φ φ f μ q m hkn x]
    calc |∫ y : ℝ, g₀ y ∂(μ k₀ : Measure ℝ)|
        ≤ ∫ y : ℝ, ‖g₀ y‖ ∂(μ k₀ : Measure ℝ) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g₀
      _ ≤ ∫ y : ℝ, D * parisiTiltFactor Φ φ f μ q m k₀ (Function.update x k₀ y)
            ∂(μ k₀ : Measure ℝ) := by
          refine integral_mono hg₀_int.norm ht_int fun y ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos
            (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k₀ _)]
          exact mul_le_mul_of_nonneg_right (ih (k + 1) (by omega) _)
            (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k₀ _).le
      _ = D := by
          rw [integral_const_mul,
            integral_parisiTiltFactor Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k₀ x, mul_one]

private lemma parisiAuxDerivQ_eq_of_lt_eq {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) :
    ∀ (d k : ℕ), n - k = d → ∀ (x x' : Fin n → ℝ),
      (∀ j : Fin n, j.1 < k → x j = x' j) →
      parisiAuxDerivQ Φ φ f μ q m k x = parisiAuxDerivQ Φ φ f μ q m k x' := by
  intro d
  induction d with
  | zero =>
    intro k hk x x' hxx'
    have heq : x = x' := funext fun j ↦
      hxx' j (lt_of_lt_of_le j.isLt (Nat.sub_eq_zero_iff_le.mp hk))
    rw [heq]
  | succ d ih =>
    intro k hk x x' hxx'
    have hkn : k < n := by omega
    set k₀ : Fin n := ⟨k, hkn⟩
    rw [parisiAuxDerivQ_lt Φ φ f μ q m hkn x, parisiAuxDerivQ_lt Φ φ f μ q m hkn x']
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hsub : ∀ j : Fin n, j.1 < k + 1 → Function.update x k₀ y j = Function.update x' k₀ y j :=
      fun j hj ↦ by
        by_cases hjk : j = k₀
        · subst hjk; simp
        · have hjlt : j.1 < k := by
            have hne : j.1 ≠ k₀.1 := Fin.val_ne_of_ne hjk
            dsimp only [k₀] at hne
            omega
          simp [Function.update_of_ne hjk, hxx' j hjlt]
    dsimp only
    congr 1
    · exact ih (k + 1) (by omega) _ _ hsub
    · exact parisiTiltFactor_eq_of_lt_eq Φ φ f μ q m k₀ hsub

private lemma integral_parisiAuxDerivQ_mul_parisiDensityUpTo {n : ℕ} (Φ : ℝ → ℝ)
    {φ f : (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) :
    ∀ (d k : ℕ), n - k = d →
      ∫ x : Fin n → ℝ,
          parisiAuxDerivQ Φ φ f μ q m k x * parisiDensityUpTo Φ φ f μ q m k x
          ∂(prodMeasure μ : Measure (Fin n → ℝ)) =
        deriv (deriv Φ) q *
          ∫ x : Fin n → ℝ, φ x ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) := by
  set D : ℝ := |deriv (deriv Φ) q| * Cφ
  have hD0 : 0 ≤ D := mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hφ_bdd 0))
  intro d
  induction d with
  | zero =>
    intro k hk
    have hnk : n ≤ k := Nat.sub_eq_zero_iff_le.mp hk
    have heq : (fun x : Fin n → ℝ ↦
        parisiAuxDerivQ Φ φ f μ q m k x * parisiDensityUpTo Φ φ f μ q m k x) =
        fun x ↦ deriv (deriv Φ) q * (φ x * parisiDensity Φ φ f μ q m x) := by
      ext x
      rw [parisiAuxDerivQ_of_le Φ φ f μ q m hnk x, parisiDensityUpTo_of_le Φ φ f μ q m hnk x]
      ring
    rw [heq, integral_const_mul,
      ← integral_parisiMeasure_eq_prod Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos φ]
  | succ d ih =>
    intro k hk
    have hkn : k < n := by omega
    set k₀ : Fin n := ⟨k, hkn⟩
    obtain ⟨au, bd, hau, hbd⟩ :=
      parisiDensityUpTo_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos (k + 1)
    have h1_int : Integrable (fun x : Fin n → ℝ ↦
        parisiAuxDerivQ Φ φ f μ q m (k + 1) x * parisiDensityUpTo Φ φ f μ q m (k + 1) x)
        (prodMeasure μ : Measure (Fin n → ℝ)) := by
      have hm := (measurable_parisiAuxDerivQ Φ hφ_meas hf_meas μ q m (n - (k + 1)) (k + 1) rfl).mul
        (measurable_parisiDensityUpTo Φ hφ_meas hf_meas μ q m (k + 1))
      refine Integrable.of_bound hm.aestronglyMeasurable (D * bd) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hau.le.trans (hbd x).1)]
      exact mul_le_mul (abs_parisiAuxDerivQ_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos
        (n - (k + 1)) (k + 1) rfl x) (hbd x).2 (hau.le.trans (hbd x).1) hD0
    rw [prodMeasure_toMeasure] at h1_int
    have hpi := TauCeti.integral_integral_update_pi (fun j ↦ (μ j : Measure ℝ)) k₀ h1_int
    rw [← prodMeasure_toMeasure] at hpi
    have hinner : (fun x : Fin n → ℝ ↦ ∫ y : ℝ,
        parisiAuxDerivQ Φ φ f μ q m (k + 1) (Function.update x k₀ y) *
          parisiDensityUpTo Φ φ f μ q m (k + 1) (Function.update x k₀ y) ∂(μ k₀ : Measure ℝ)) =
        fun x ↦ parisiAuxDerivQ Φ φ f μ q m k x * parisiDensityUpTo Φ φ f μ q m k x := by
      ext x
      have hdu : ∀ y : ℝ, parisiDensityUpTo Φ φ f μ q m k (Function.update x k₀ y) =
          parisiDensityUpTo Φ φ f μ q m k x := fun y ↦
        parisiDensityUpTo_eq_of_lt_eq Φ φ f μ q m k fun j hj ↦ by
          have hjne : j ≠ k₀ := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [k₀] at this; omega
          exact Function.update_of_ne hjne y x
      simp_rw [parisiDensityUpTo_succ Φ φ f μ q m hkn, hdu]
      rw [parisiAuxDerivQ_lt Φ φ f μ q m hkn x, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      ring
    rw [← hinner, hpi, ih (k + 1) (by omega)]

private lemma hasDerivAt_parisiAux_q {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) {q₀ : ℝ} (hΦ' : DifferentiableAt ℝ (deriv Φ) q₀)
    {m : Fin n → ℝ} (hm_pos : ∀ j : Fin n, 0 < m j) :
    ∀ (d k : ℕ), n - k = d → ∀ x : Fin n → ℝ,
      HasDerivAt (fun q ↦ parisiAux Φ φ f μ q m k x)
        (parisiAuxDerivQ Φ φ f μ q₀ m k x) q₀ := by
  have hCφ : 0 ≤ Cφ := (abs_nonneg (φ 0)).trans (hφ_bdd 0)
  intro d
  induction d with
  | zero =>
    intro k hk x
    have hnk : n ≤ k := Nat.sub_eq_zero_iff_le.mp hk
    have heq : (fun q ↦ parisiAux Φ φ f μ q m k x) = fun q ↦ deriv Φ q * φ x + f x :=
      funext fun q ↦ parisiAux_of_le Φ φ f μ q m hnk x
    rw [heq, parisiAuxDerivQ_of_le Φ φ f μ q₀ m hnk x]
    exact (hΦ'.hasDerivAt.mul_const (φ x)).add_const (f x)
  | succ d ih =>
    intro k hk x
    have hkn : k < n := by omega
    set k₀ : Fin n := ⟨k, hkn⟩
    set m₀ : ℝ := m k₀
    have hm₀ : 0 < m₀ := hm_pos k₀
    let F : ℝ → ℝ → ℝ := fun q y ↦
      Real.exp (m₀ * parisiAux Φ φ f μ q m (k + 1) (Function.update x k₀ y))
    let F' : ℝ → ℝ := fun y ↦
      F q₀ y * (m₀ * parisiAuxDerivQ Φ φ f μ q₀ m (k + 1) (Function.update x k₀ y))
    have hF_meas : ∀ q : ℝ, Measurable (F q) := fun q ↦
      Real.continuous_exp.measurable.comp
        (((measurable_parisiAux Φ hφ_meas hf_meas μ q m (k + 1)).comp
          (measurable_update_pi_right x k₀)).const_mul m₀)
    have hF_int : ∀ q : ℝ, Integrable (F q) (μ k₀ : Measure ℝ) := fun q ↦
      Integrable.of_bound (hF_meas q).aestronglyMeasurable
        (Real.exp (m₀ * (|deriv Φ q| * Cφ + Cf))) (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (abs_le.mp (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos (k + 1) _)).2
            hm₀.le))
    have hslope_eq : slope (fun q' ↦ ∫ y, F q' y ∂(μ k₀ : Measure ℝ)) q₀ =
        fun q ↦ ∫ y, slope (fun q' ↦ F q' y) q₀ q ∂(μ k₀ : Measure ℝ) := funext fun q ↦ by
      simp only [slope_def_field]
      rw [← integral_sub (hF_int q) (hF_int q₀), ← integral_div]
    have hcont_ev : ∀ᶠ q in 𝓝[≠] q₀, |deriv Φ q - deriv Φ q₀| < 1 :=
      (Metric.tendsto_nhds.mp hΦ'.continuousAt 1 zero_lt_one).filter_mono nhdsWithin_le_nhds
    have hslope_ev : ∀ᶠ q in 𝓝[≠] q₀,
        |slope (deriv Φ) q₀ q - deriv (deriv Φ) q₀| < 1 :=
      Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hΦ'.hasDerivAt) 1 zero_lt_one
    set M : ℝ := m₀ * ((|deriv Φ q₀| + 1) * Cφ + Cf)
    set K : ℝ := Real.exp M * (m₀ * (Cφ * (|deriv (deriv Φ) q₀| + 1)))
    have hF_deriv_int : HasDerivAt (fun q ↦ ∫ y, F q y ∂(μ k₀ : Measure ℝ))
        (∫ y, F' y ∂(μ k₀ : Measure ℝ)) q₀ := by
      rw [hasDerivAt_iff_tendsto_slope, hslope_eq]
      refine tendsto_integral_filter_of_norm_le_const ?_ ⟨K, ?_⟩ ?_
      · refine Eventually.of_forall fun q ↦ ?_
        exact (((hF_meas q).sub (hF_meas q₀)).const_mul (q - q₀)⁻¹).aestronglyMeasurable
      · filter_upwards [hcont_ev, hslope_ev] with q hq_c hq_s
        refine ae_of_all _ fun y ↦ ?_
        have hdq : |deriv Φ q| ≤ |deriv Φ q₀| + 1 := by
          have := abs_sub_abs_le_abs_sub (deriv Φ q) (deriv Φ q₀)
          linarith [Real.dist_eq (deriv Φ q) (deriv Φ q₀) ▸ hq_c]
        have hsd : |slope (deriv Φ) q₀ q| ≤ |deriv (deriv Φ) q₀| + 1 := by
          have := abs_sub_abs_le_abs_sub (slope (deriv Φ) q₀ q) (deriv (deriv Φ) q₀)
          linarith [Real.dist_eq (slope (deriv Φ) q₀ q) (deriv (deriv Φ) q₀) ▸ hq_s]
        have hu : m₀ * parisiAux Φ φ f μ q m (k + 1) (Function.update x k₀ y) ≤ M := by
          have h1 := (abs_le.mp (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos
            (k + 1) (Function.update x k₀ y))).2
          exact mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) hm₀.le
        have hu₀ : m₀ * parisiAux Φ φ f μ q₀ m (k + 1) (Function.update x k₀ y) ≤ M := by
          have h1 := (abs_le.mp (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q₀ hm_pos
            (k + 1) (Function.update x k₀ y))).2
          exact mul_le_mul_of_nonneg_left (h1.trans (by gcongr; linarith)) hm₀.le
        have hexp := abs_exp_sub_exp_le hu hu₀
        have haux := abs_parisiAux_q_sub_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q q₀ hm_pos
          (k + 1) (Function.update x k₀ y)
        rw [Real.norm_eq_abs, slope_def_field, abs_div]
        calc |F q y - F q₀ y| / |q - q₀|
            ≤ (Real.exp M * (m₀ * |parisiAux Φ φ f μ q m (k + 1)
                (Function.update x k₀ y) -
                parisiAux Φ φ f μ q₀ m (k + 1) (Function.update x k₀ y)|)) / |q - q₀| := by
              refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
              simpa [F, ← mul_sub, abs_mul, abs_of_pos hm₀] using hexp
          _ ≤ (Real.exp M * (m₀ * (Cφ * |deriv Φ q - deriv Φ q₀|))) / |q - q₀| := by
              gcongr
          _ = Real.exp M * (m₀ * (Cφ * (|deriv Φ q - deriv Φ q₀| / |q - q₀|))) := by ring
          _ ≤ K := by
              have hsl : |deriv Φ q - deriv Φ q₀| / |q - q₀| = |slope (deriv Φ) q₀ q| := by
                rw [slope_def_field, abs_div]
              rw [hsl]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsd hCφ) hm₀.le) (Real.exp_pos _).le
      · refine ae_of_all _ fun y ↦ ?_
        have hdy := ((ih (k + 1) (by omega) (Function.update x k₀ y)).const_mul m₀).exp
        exact hasDerivAt_iff_tendsto_slope.mp hdy
    have hZ_eq : ∫ y, F q₀ y ∂(μ k₀ : Measure ℝ) =
        Real.exp (m₀ * parisiAux Φ φ f μ q₀ m k x) :=
      integral_exp_parisiAux_eq Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q₀ hm_pos k₀ x
    have hZ_ne : ∫ y, F q₀ y ∂(μ k₀ : Measure ℝ) ≠ 0 := by rw [hZ_eq]; exact (Real.exp_pos _).ne'
    have hlog_d := (hF_deriv_int.log hZ_ne).const_mul m₀⁻¹
    have hfun_eq : (fun q ↦ m₀⁻¹ * Real.log (∫ y, F q y ∂(μ k₀ : Measure ℝ))) =
        fun q ↦ parisiAux Φ φ f μ q m k x :=
      funext fun q ↦ (parisiAux_lt Φ φ f μ q m hkn x).symm
    have hval_eq : m₀⁻¹ * ((∫ y, F' y ∂(μ k₀ : Measure ℝ)) /
        (∫ y, F q₀ y ∂(μ k₀ : Measure ℝ))) = parisiAuxDerivQ Φ φ f μ q₀ m k x := by
      set Z := ∫ y, F q₀ y ∂(μ k₀ : Measure ℝ)
      rw [parisiAuxDerivQ_lt Φ φ f μ q₀ m hkn x, ← integral_div, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have hden : (∫ y', Real.exp (m₀ * parisiAux Φ φ f μ q₀ m (k + 1)
          (Function.update (Function.update x k₀ y) k₀ y')) ∂(μ k₀ : Measure ℝ)) = Z := by
        refine integral_congr_ae (ae_of_all _ fun y' ↦ ?_)
        dsimp only [F]
        rw [Function.update_idem]
      dsimp only [F']
      rw [parisiTiltFactor_apply, hden]
      dsimp only [F, m₀, k₀]
      have hm₀_ne : m ⟨k, hkn⟩ ≠ 0 := hm₀.ne'
      field_simp
    rwa [hfun_eq, hval_eq] at hlog_d

/-- Partial derivative of `parisiValue` with respect to `q` (`main.tex:505`, `\eqref{P_gradient}`):
`∂_q P(q₀, m) = Φ''(q₀) * (∫ φ dG^{q₀, m} - q₀)`. -/
theorem hasDerivAt_parisiValue_q {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) {q₀ : ℝ}
    (hΦ : DifferentiableAt ℝ Φ q₀) (hΦ' : DifferentiableAt ℝ (deriv Φ) q₀)
    {m : Fin n → ℝ} (hm_pos : ∀ j : Fin n, 0 < m j) :
    HasDerivAt (fun q ↦ parisiValue Φ φ f γ Θ μ q m)
      (deriv (deriv Φ) q₀ *
        (∫ x : Fin n → ℝ, φ x ∂(parisiMeasure Φ φ f μ q₀ m : Measure (Fin n → ℝ)) - q₀)) q₀ := by
  have h1 : HasDerivAt (fun q ↦ Φ q - q * deriv Φ q) (-q₀ * deriv (deriv Φ) q₀) q₀ := by
    have hmul := (hasDerivAt_id q₀).fun_mul hΦ'.hasDerivAt
    convert hΦ.hasDerivAt.fun_sub hmul using 1
    · ext q; rfl
    · dsimp; ring
  have h2 : HasDerivAt (fun q ↦ parisiAux Φ φ f μ q m 0 0)
      (deriv (deriv Φ) q₀ *
        ∫ x : Fin n → ℝ, φ x ∂(parisiMeasure Φ φ f μ q₀ m : Measure (Fin n → ℝ))) q₀ := by
    have hd := hasDerivAt_parisiAux_q Φ hφ_meas hf_meas hφ_bdd hf_bdd μ hΦ' hm_pos
      n 0 (Nat.sub_zero n) 0
    have hint := integral_parisiAuxDerivQ_mul_parisiDensityUpTo Φ hφ_meas hf_meas hφ_bdd hf_bdd
      μ q₀ hm_pos n 0 (Nat.sub_zero n)
    have hconst : ∀ x : Fin n → ℝ,
        parisiAuxDerivQ Φ φ f μ q₀ m 0 x = parisiAuxDerivQ Φ φ f μ q₀ m 0 0 := fun x ↦
      parisiAuxDerivQ_eq_of_lt_eq Φ φ f μ q₀ m n 0 (Nat.sub_zero n) x 0
        fun _ hj ↦ absurd hj (Nat.not_lt_zero _)
    have hint_eq : ∫ x : Fin n → ℝ,
          parisiAuxDerivQ Φ φ f μ q₀ m 0 x * parisiDensityUpTo Φ φ f μ q₀ m 0 x
          ∂(prodMeasure μ : Measure (Fin n → ℝ)) =
        parisiAuxDerivQ Φ φ f μ q₀ m 0 0 := by
      rw [integral_congr_ae (ae_of_all _ fun x ↦ by
        rw [hconst x, parisiDensityUpTo_zero, mul_one])]
      simp
    rw [hint_eq] at hint
    rwa [hint] at hd
  have hsum := ((h1.fun_add h2).add_const (∑ k : Fin n, γ k * Θ * Real.log 2 / m k)).sub_const
    (Θ * Real.log 2)
  convert hsum using 1
  · ext q; simp [parisiValue_apply]
  · ring

end PartialDerivQ

/-! ### 3. Optimality Consequences at `(q̄, m̄)` -/

section Optimality

/-- First-order stationarity in `q`: at any minimizer `(q̄, m̄)` of `parisiValue` on
`[inf φ, sup φ] × parisiSimplex n` with `Φ''(q̄) < 0`, `∫ φ dG^{q̄, m̄} = q̄`
(`main.tex:510-512`, `\eqref{equality_q}`). -/
theorem integral_varphi_parisiMeasure_eq_of_isMin {n : ℕ} (Φ : ℝ → ℝ)
    {φ f : (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) {qm : ℝ × (Fin n → ℝ)}
    (hqm_mem : qm ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n)
    (hqm_min : IsMinOn (fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2)
      (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n) qm)
    (hΦ : DifferentiableAt ℝ Φ qm.1) (hΦ' : DifferentiableAt ℝ (deriv Φ) qm.1)
    (hΦ''_neg : deriv (deriv Φ) qm.1 < 0) :
    ∫ x : Fin n → ℝ, φ x ∂(parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ)) = qm.1 := by
  set a : ℝ := sInf (Set.range φ)
  set b : ℝ := sSup (Set.range φ)
  have hφ_bddB : BddBelow (Set.range φ) :=
    ⟨-Cφ, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hφ_bdd x)).1⟩
  have hφ_bddA : BddAbove (Set.range φ) :=
    ⟨Cφ, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hφ_bdd x)).2⟩
  have hφ_int : Integrable φ (parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ)) :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable Cφ (ae_of_all _ hφ_bdd)
  set E : ℝ := ∫ x : Fin n → ℝ, φ x ∂(parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ))
  have ha_le_E : a ≤ E := by
    rw [← show ∫ _ : Fin n → ℝ, a ∂(parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ)) = a
      by simp]
    exact integral_mono (integrable_const a) hφ_int fun x ↦ csInf_le hφ_bddB ⟨x, rfl⟩
  have hE_le_b : E ≤ b := by
    rw [← show ∫ _ : Fin n → ℝ, b ∂(parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ)) = b
      by simp]
    exact integral_mono hφ_int (integrable_const b) fun x ↦ le_csSup hφ_bddA ⟨x, rfl⟩
  have hq_min : IsMinOn (fun q ↦ parisiValue Φ φ f γ Θ μ q qm.2) (Set.Icc a b) qm.1 :=
    fun q hq ↦ hqm_min (a := (q, qm.2)) ⟨hq, hqm_mem.2⟩
  have hq_deriv := hasDerivAt_parisiValue_q Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ hΦ hΦ'
    (fun j ↦ parisiSimplex_pos hqm_mem.2 j)
  have hE_le : E ≤ qm.1 := by
    rcases eq_or_lt_of_le hqm_mem.1.2 with hqb | hqb
    · exact hE_le_b.trans_eq hqb.symm
    · have hd := isMinOn_right_hasDerivAt_nonneg (s := Set.Icc a b)
        (fun _ hx ↦ ⟨hqm_mem.1.1.trans hx.1, hx.2.le⟩) hqb hq_min hq_deriv
      nlinarith
  have hle_E : qm.1 ≤ E := by
    rcases eq_or_lt_of_le hqm_mem.1.1 with haq | haq
    · exact haq.symm.le.trans ha_le_E
    · have hd := isMinOn_left_hasDerivAt_nonpos (s := Set.Icc a b)
        (fun _ hx ↦ ⟨hx.1.le, hx.2.trans hqm_mem.1.2⟩) haq hq_min hq_deriv
      nlinarith
  exact le_antisymm hE_le hle_E

private lemma blockUpdate_mem_parisiSimplex {n : ℕ} {m₀ : Fin n → ℝ} (hm₀ : m₀ ∈ parisiSimplex n)
    {r : ℕ} (hr0 : 0 < r) (hrn : r ≤ n) :
    let k₀ : Fin n := ⟨r - 1, by omega⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.1 < r ∧ m₀ j = m₀ k₀)
    let j₀ : Fin n := S.min' ⟨k₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by dsimp only [k₀]; omega, rfl⟩⟩
    let a_lo : ℝ := if h : 0 < j₀.1 then m₀ ⟨j₀.1 - 1, by omega⟩ else 0
    let b_hi : ℝ := if h : r < n then m₀ ⟨r, h⟩ else 1
    a_lo < m₀ k₀ ∧ m₀ k₀ ≤ b_hi ∧
      (∀ j : Fin n, j ∈ S ↔ j₀.1 ≤ j.1 ∧ j.1 < r) ∧
      (∀ t : ℝ, a_lo < t → t ≤ b_hi → blockUpdate m₀ S t ∈ parisiSimplex n) := by
  intro k₀ S j₀ a_lo b_hi
  have hm₀_mono : Monotone m₀ := (mem_parisiSimplex_iff.mp hm₀).1
  have hk₀_mem : k₀ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [k₀]; omega, rfl⟩
  have hj₀_mem : j₀ ∈ S := Finset.min'_mem S _
  have hj₀_lt : j₀.1 < r := (Finset.mem_filter.mp hj₀_mem).2.1
  have hj₀_eq : m₀ j₀ = m₀ k₀ := (Finset.mem_filter.mp hj₀_mem).2.2
  have hmem_iff : ∀ j : Fin n, j ∈ S ↔ j₀.1 ≤ j.1 ∧ j.1 < r := fun j ↦ by
    constructor
    · intro hj
      exact ⟨Fin.le_def.mp (Finset.min'_le S j hj), (Finset.mem_filter.mp hj).2.1⟩
    · intro ⟨h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, ?_⟩
      have hj_le_k₀ : j ≤ k₀ := Fin.le_def.mpr (by dsimp only [k₀]; omega)
      have hj₀_le_j : j₀ ≤ j := Fin.le_def.mpr h1
      exact le_antisymm (hm₀_mono hj_le_k₀) (hj₀_eq ▸ hm₀_mono hj₀_le_j)
  have ha_lo_lt : a_lo < m₀ k₀ := by
    dsimp only [a_lo]
    split_ifs with hj0
    · set p : Fin n := ⟨j₀.1 - 1, by omega⟩
      have hp_lt : p < j₀ := Fin.lt_def.mpr (by dsimp only [p]; omega)
      have hp_not : p ∉ S := fun h ↦ absurd (Finset.min'_le S p h) (not_le_of_gt hp_lt)
      have hp_ne : m₀ p ≠ m₀ k₀ := fun h ↦
        hp_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [p]; omega, h⟩)
      exact lt_of_le_of_ne (hm₀_mono (hp_lt.le.trans (Finset.min'_le S k₀ hk₀_mem))) hp_ne
    · exact parisiSimplex_pos hm₀ k₀
  have ha_lo_nonneg : 0 ≤ a_lo := by
    dsimp only [a_lo]
    split_ifs with hj0
    · exact (parisiSimplex_pos hm₀ _).le
    · exact le_rfl
  have hle_b_hi : m₀ k₀ ≤ b_hi := by
    dsimp only [b_hi]
    split_ifs with hrlt
    · exact hm₀_mono (Fin.le_def.mpr (by dsimp only [k₀]; omega))
    · exact parisiSimplex_le_one hm₀ k₀
  have hb_hi_le_one : b_hi ≤ 1 := by
    dsimp only [b_hi]
    split_ifs with hrlt
    · exact parisiSimplex_le_one hm₀ _
    · exact le_rfl
  refine ⟨ha_lo_lt, hle_b_hi, hmem_iff, fun t hat htb ↦ ?_⟩
  rw [mem_parisiSimplex_iff]
  refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [blockUpdate_apply, hi, hj, ↓reduceIte, le_rfl]
    · simp only [blockUpdate_apply, hi, hj, ↓reduceIte]
      have hjr : r ≤ j.1 := by
        by_contra hlt
        have hlt' : j.1 < r := Nat.lt_of_not_le hlt
        exact hj ((hmem_iff j).mpr ⟨((hmem_iff i).mp hi).1.trans (Fin.le_def.mp hij), hlt'⟩)
      have hrlt : r < n := lt_of_le_of_lt hjr j.isLt
      have hb_eq : b_hi = m₀ ⟨r, hrlt⟩ := by simp only [b_hi, hrlt, ↓reduceDIte]
      exact htb.trans (hb_eq ▸ hm₀_mono (Fin.le_def.mpr hjr))
    · simp only [blockUpdate_apply, hi, hj, ↓reduceIte]
      have hij₀ : i.1 < j₀.1 := by
        by_contra hge
        have hge' : j₀.1 ≤ i.1 := Nat.le_of_not_lt hge
        exact hi ((hmem_iff i).mpr ⟨hge', ((Fin.le_def.mp hij).trans_lt ((hmem_iff j).mp hj).2)⟩)
      have hj0 : 0 < j₀.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hij₀
      have ha_eq : a_lo = m₀ ⟨j₀.1 - 1, by omega⟩ := by simp only [a_lo, hj0, ↓reduceDIte]
      exact (hm₀_mono (Fin.le_def.mpr (by omega : i.1 ≤ j₀.1 - 1))).trans (ha_eq ▸ hat.le)
    · simp only [blockUpdate_apply, hi, hj, ↓reduceIte]
      exact hm₀_mono hij
  · by_cases hj : j ∈ S
    · simp only [blockUpdate_apply, hj, ↓reduceIte]; exact ha_lo_nonneg.trans_lt hat
    · simp only [blockUpdate_apply, hj, ↓reduceIte]; exact parisiSimplex_pos hm₀ j
  · by_cases hj : j ∈ S
    · simp only [blockUpdate_apply, hj, ↓reduceIte]; exact htb.trans hb_hi_le_one
    · simp only [blockUpdate_apply, hj, ↓reduceIte]; exact parisiSimplex_le_one hm₀ j

private lemma toReal_klDiv_prefixMarginal_eq_sum_condEnt {n : ℕ} (Φ : ℝ → ℝ)
    {φ f : (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) {r : ℕ} (hr : r ≤ n) :
    (klDiv (prefixMarginal r hr (parisiMeasure Φ φ f μ q m) : Measure (Fin r → ℝ))
        (prefixMarginal r hr (prodMeasure μ) : Measure (Fin r → ℝ))).toReal =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r),
        ∫ x : Fin n → ℝ, parisiCondEnt Φ φ f μ q m j x
          ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) := by
  rw [toReal_klDiv_prefixMarginal_parisiMeasure Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos hr]
  have hterm : ∀ j : Fin r,
      m ⟨j.1, lt_of_lt_of_le j.isLt hr⟩ *
          (∫ x : Fin n → ℝ, parisiAux Φ φ f μ q m (j.1 + 1) x
              ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) -
            ∫ x : Fin n → ℝ, parisiAux Φ φ f μ q m j.1 x
              ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ))) =
        ∫ x : Fin n → ℝ, parisiCondEnt Φ φ f μ q m ⟨j.1, lt_of_lt_of_le j.isLt hr⟩ x
          ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) := fun j ↦
    (integral_parisiCondEnt Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos
      ⟨j.1, lt_of_lt_of_le j.isLt hr⟩).symm
  simp_rw [hterm]
  refine Finset.sum_bij (fun (j : Fin r) _ ↦ (⟨j.1, lt_of_lt_of_le j.isLt hr⟩ : Fin n))
    ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

private lemma entropicBound_eq_sum_filter {n : ℕ} (γ : Fin n → ℝ) (Θ : ℝ)
    {r : ℕ} (hr : r ≤ n) :
    entropicBound γ Θ r hr =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r), γ j * Θ * Real.log 2 := by
  rw [entropicBound_def, Finset.mul_sum]
  refine Finset.sum_bij (fun (j : Fin r) _ ↦ Fin.castLE hr j) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
  · intro j _; dsimp only [Fin.castLE]; ring

private lemma block_deriv_sum_nonpos_of_isMin {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) {qm : ℝ × (Fin n → ℝ)}
    (hqm_mem : qm ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n)
    (hqm_min : IsMinOn (fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2)
      (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n) qm)
    {r : ℕ} (hr0 : 0 < r) (hrn : r ≤ n) :
    let k₀ : Fin n := ⟨r - 1, by omega⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.1 < r ∧ qm.2 j = qm.2 k₀)
    ∑ j ∈ S, ∫ x : Fin n → ℝ, parisiCondEnt Φ φ f μ qm.1 qm.2 j x
        ∂(parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ)) ≤
      ∑ j ∈ S, γ j * Θ * Real.log 2 := by
  intro k₀ S
  have hm₀_pos : ∀ j : Fin n, 0 < qm.2 j := fun j ↦ parisiSimplex_pos hqm_mem.2 j
  have ht₀ : 0 < qm.2 k₀ := hm₀_pos k₀
  have hS_const : ∀ j ∈ S, qm.2 j = qm.2 k₀ := fun j hj ↦ (Finset.mem_filter.mp hj).2.2
  have hblk := blockUpdate_mem_parisiSimplex hqm_mem.2 hr0 hrn
  obtain ⟨ha_lo_lt, hle_b_hi, _, hmem_sim⟩ := hblk
  set j₀ : Fin n := S.min' ⟨k₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by dsimp only [k₀]; omega, rfl⟩⟩
  set a_lo : ℝ := if h : 0 < j₀.1 then qm.2 ⟨j₀.1 - 1, by omega⟩ else 0
  have hmin_t : IsMinOn (fun t ↦ parisiValue Φ φ f γ Θ μ qm.1 (blockUpdate qm.2 S t))
      (Set.Ioc a_lo (qm.2 k₀)) (qm.2 k₀) := fun t ht ↦ by
    change parisiValue Φ φ f γ Θ μ qm.1 (blockUpdate qm.2 S (qm.2 k₀)) ≤
      parisiValue Φ φ f γ Θ μ qm.1 (blockUpdate qm.2 S t)
    rw [blockUpdate_self hS_const]
    exact hqm_min (a := (qm.1, blockUpdate qm.2 S t))
      ⟨hqm_mem.1, hmem_sim t ht.1 (ht.2.trans hle_b_hi)⟩
  have hderiv := hasDerivAt_parisiValue_blockUpdate Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ qm.1
    hm₀_pos S ht₀ hS_const
  have hle0 := isMinOn_left_hasDerivAt_nonpos Subset.rfl ha_lo_lt hmin_t hderiv
  rw [← Finset.mul_sum] at hle0
  have hinv_pos : 0 < (qm.2 k₀)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr ht₀)
  have hsum_le0 : ∑ j ∈ S,
      (∫ x : Fin n → ℝ, parisiCondEnt Φ φ f μ qm.1 qm.2 j x
          ∂(parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ)) -
        γ j * Θ * Real.log 2) ≤ 0 :=
    nonpos_of_mul_nonpos_right hle0 hinv_pos
  rw [Finset.sum_sub_distrib] at hsum_le0
  linarith

private lemma block_deriv_sum_eq_of_isMin_lt {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) {qm : ℝ × (Fin n → ℝ)}
    (hqm_mem : qm ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n)
    (hqm_min : IsMinOn (fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2)
      (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n) qm)
    {r : ℕ} (hr0 : 0 < r) (hrn : r ≤ n)
    (hlt : qm.2 ⟨r - 1, by omega⟩ < if h : r < n then qm.2 ⟨r, h⟩ else 1) :
    let k₀ : Fin n := ⟨r - 1, by omega⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.1 < r ∧ qm.2 j = qm.2 k₀)
    ∑ j ∈ S, ∫ x : Fin n → ℝ, parisiCondEnt Φ φ f μ qm.1 qm.2 j x
        ∂(parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ)) =
      ∑ j ∈ S, γ j * Θ * Real.log 2 := by
  intro k₀ S
  have hm₀_pos : ∀ j : Fin n, 0 < qm.2 j := fun j ↦ parisiSimplex_pos hqm_mem.2 j
  have ht₀ : 0 < qm.2 k₀ := hm₀_pos k₀
  have hS_const : ∀ j ∈ S, qm.2 j = qm.2 k₀ := fun j hj ↦ (Finset.mem_filter.mp hj).2.2
  have hblk := blockUpdate_mem_parisiSimplex hqm_mem.2 hr0 hrn
  obtain ⟨ha_lo_lt, _, _, hmem_sim⟩ := hblk
  set j₀ : Fin n := S.min' ⟨k₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by dsimp only [k₀]; omega, rfl⟩⟩
  set a_lo : ℝ := if h : 0 < j₀.1 then qm.2 ⟨j₀.1 - 1, by omega⟩ else 0
  set b_hi : ℝ := if h : r < n then qm.2 ⟨r, h⟩ else 1
  have hmin_t : IsMinOn (fun t ↦ parisiValue Φ φ f γ Θ μ qm.1 (blockUpdate qm.2 S t))
      (Set.Ico (qm.2 k₀) b_hi) (qm.2 k₀) := fun t ht ↦ by
    change parisiValue Φ φ f γ Θ μ qm.1 (blockUpdate qm.2 S (qm.2 k₀)) ≤
      parisiValue Φ φ f γ Θ μ qm.1 (blockUpdate qm.2 S t)
    rw [blockUpdate_self hS_const]
    exact hqm_min (a := (qm.1, blockUpdate qm.2 S t))
      ⟨hqm_mem.1, hmem_sim t (ha_lo_lt.trans_le ht.1) ht.2.le⟩
  have hderiv := hasDerivAt_parisiValue_blockUpdate Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ qm.1
    hm₀_pos S ht₀ hS_const
  have hge0 := isMinOn_right_hasDerivAt_nonneg Subset.rfl hlt hmin_t hderiv
  rw [← Finset.mul_sum] at hge0
  have hinv_pos : 0 < (qm.2 k₀)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr ht₀)
  have hsum_ge0 : 0 ≤ ∑ j ∈ S,
      (∫ x : Fin n → ℝ, parisiCondEnt Φ φ f μ qm.1 qm.2 j x
          ∂(parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ)) -
        γ j * Θ * Real.log 2) :=
    nonneg_of_mul_nonneg_right hge0 hinv_pos
  rw [Finset.sum_sub_distrib] at hsum_ge0
  have hle := block_deriv_sum_nonpos_of_isMin Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ hqm_mem
    hqm_min hr0 hrn
  linarith

/-- Entropic feasibility of the Parisi measure (`main.tex:513-549`, `\eqref{base_case_G_in_K}`–
`\eqref{claim_induction_grem_tap}`): at any minimizer `(q̄, m̄)` of `parisiValue`,
`parisiMeasure Φ φ f μ q̄ m̄ ∈ entropicSet γ Θ μ`. -/
theorem parisiMeasure_mem_entropicSet_of_isMin {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) {qm : ℝ × (Fin n → ℝ)}
    (hqm_mem : qm ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n)
    (hqm_min : IsMinOn (fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2)
      (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n) qm) :
    parisiMeasure Φ φ f μ qm.1 qm.2 ∈ entropicSet γ Θ μ := by
  have hm₀_pos : ∀ j : Fin n, 0 < qm.2 j := fun j ↦ parisiSimplex_pos hqm_mem.2 j
  have hbound : ∀ r : ℕ, ∀ hr : r ≤ n,
      (klDiv (prefixMarginal r hr (parisiMeasure Φ φ f μ qm.1 qm.2) : Measure (Fin r → ℝ))
          (prefixMarginal r hr (prodMeasure μ) : Measure (Fin r → ℝ))).toReal ≤
        entropicBound γ Θ r hr := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · rw [toReal_klDiv_prefixMarginal_eq_sum_condEnt Φ hφ_meas hf_meas hφ_bdd hf_bdd μ qm.1
          hm₀_pos hr, entropicBound_zero]
        have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 < 0) = ∅ := by
          ext j; simp
        rw [hfilt, Finset.sum_empty]
      · set k₀ : Fin n := ⟨r - 1, by omega⟩
        set S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.1 < r ∧ qm.2 j = qm.2 k₀)
        set j₀ : Fin n := S.min' ⟨k₀, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp only [k₀]; omega, rfl⟩⟩
        have hj₀_mem : j₀ ∈ S := Finset.min'_mem S _
        have hj₀_lt : j₀.1 < r := (Finset.mem_filter.mp hj₀_mem).2.1
        have hj₀_le : j₀.1 ≤ n := hj₀_lt.le.trans hr
        obtain ⟨_, _, hmem_S, _⟩ := blockUpdate_mem_parisiSimplex hqm_mem.2 hr0 hr
        have hmem_S' : ∀ j : Fin n, j ∈ S ↔ j₀.1 ≤ j.1 ∧ j.1 < r := hmem_S
        have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n ↦ j.1 < j₀.1)) S := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          have h1 : j.1 < j₀.1 := (Finset.mem_filter.mp hj1).2
          have h2 : j₀.1 ≤ j.1 := ((hmem_S' j).mp hj2).1
          omega
        have hunion : Finset.univ.filter (fun j : Fin n ↦ j.1 < j₀.1) ∪ S =
            Finset.univ.filter (fun j : Fin n ↦ j.1 < r) := by
          ext j
          rw [Finset.mem_union, hmem_S' j]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hkl_split :
            (klDiv (prefixMarginal r hr (parisiMeasure Φ φ f μ qm.1 qm.2) : Measure (Fin r → ℝ))
                (prefixMarginal r hr (prodMeasure μ) : Measure (Fin r → ℝ))).toReal =
              (klDiv (prefixMarginal j₀.1 hj₀_le (parisiMeasure Φ φ f μ qm.1 qm.2) :
                    Measure (Fin j₀.1 → ℝ))
                  (prefixMarginal j₀.1 hj₀_le (prodMeasure μ) : Measure (Fin j₀.1 → ℝ))).toReal +
                ∑ j ∈ S, ∫ x : Fin n → ℝ, parisiCondEnt Φ φ f μ qm.1 qm.2 j x
                  ∂(parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ)) := by
          rw [toReal_klDiv_prefixMarginal_eq_sum_condEnt Φ hφ_meas hf_meas hφ_bdd hf_bdd μ qm.1
              hm₀_pos hr,
            toReal_klDiv_prefixMarginal_eq_sum_condEnt Φ hφ_meas hf_meas hφ_bdd hf_bdd μ qm.1
              hm₀_pos hj₀_le,
            ← hunion, Finset.sum_union hdisj]
        have hbound_split : entropicBound γ Θ r hr =
            entropicBound γ Θ j₀.1 hj₀_le + ∑ j ∈ S, γ j * Θ * Real.log 2 := by
          rw [entropicBound_eq_sum_filter γ Θ hr, entropicBound_eq_sum_filter γ Θ hj₀_le,
            ← hunion, Finset.sum_union hdisj]
        have hih := ih j₀.1 hj₀_lt hj₀_le
        have hblock := block_deriv_sum_nonpos_of_isMin Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ
          hqm_mem hqm_min hr0 hr
        linarith
  rw [mem_entropicSet_iff]
  intro r hr
  have hne : klDiv (prefixMarginal r hr (parisiMeasure Φ φ f μ qm.1 qm.2) : Measure (Fin r → ℝ))
      (prefixMarginal r hr (prodMeasure μ) : Measure (Fin r → ℝ)) ≠ ⊤ :=
    klDiv_prefixMarginal_parisiMeasure_ne_top Φ hφ_meas hf_meas hφ_bdd hf_bdd μ qm.1 hm₀_pos hr
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal (hbound r hr)

/-- Entropy saturation at any jump index `r ≤ n` of `m̄` (`main.tex:569, 601-617`,
`\eqref{1_max2_zero}`, `\eqref{max12_zero}`): if either `r = 0`, or `0 < r < n` with
`m̄_{r-1} < m̄_r`, or `r = n > 0` with `m̄_{n-1} < 1`, then
`(klDiv G^(r) μ^(r)).toReal = entropicBound γ Θ r hr`. -/
theorem toReal_klDiv_prefixMarginal_eq_of_isMin_jump {n : ℕ} (Φ : ℝ → ℝ)
    {φ f : (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) {qm : ℝ × (Fin n → ℝ)}
    (hqm_mem : qm ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n)
    (hqm_min : IsMinOn (fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2)
      (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n) qm)
    {r : ℕ} (hr : r ≤ n)
    (h_jump_lt : ∀ h : r < n, 0 < r → qm.2 ⟨r - 1, Nat.lt_of_le_of_lt (Nat.sub_le r 1) h⟩ <
      qm.2 ⟨r, h⟩)
    (h_jump_n : r = n → ∀ hn : 0 < n, qm.2 ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ < 1) :
    (klDiv (prefixMarginal r hr (parisiMeasure Φ φ f μ qm.1 qm.2) : Measure (Fin r → ℝ))
        (prefixMarginal r hr (prodMeasure μ) : Measure (Fin r → ℝ))).toReal =
      entropicBound γ Θ r hr := by
  have hm₀_pos : ∀ j : Fin n, 0 < qm.2 j := fun j ↦ parisiSimplex_pos hqm_mem.2 j
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · rw [toReal_klDiv_prefixMarginal_eq_sum_condEnt Φ hφ_meas hf_meas hφ_bdd hf_bdd μ qm.1
        hm₀_pos hr, entropicBound_zero]
      have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 < 0) = ∅ := by
        ext j; simp
      rw [hfilt, Finset.sum_empty]
    · set k₀ : Fin n := ⟨r - 1, by omega⟩
      set S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.1 < r ∧ qm.2 j = qm.2 k₀)
      set j₀ : Fin n := S.min' ⟨k₀, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp only [k₀]; omega, rfl⟩⟩
      have hj₀_mem : j₀ ∈ S := Finset.min'_mem S _
      have hj₀_lt : j₀.1 < r := (Finset.mem_filter.mp hj₀_mem).2.1
      have hj₀_eq : qm.2 j₀ = qm.2 k₀ := (Finset.mem_filter.mp hj₀_mem).2.2
      have hj₀_le : j₀.1 ≤ n := hj₀_lt.le.trans hr
      obtain ⟨_, _, hmem_S, _⟩ := blockUpdate_mem_parisiSimplex hqm_mem.2 hr0 hr
      have hmem_S' : ∀ j : Fin n, j ∈ S ↔ j₀.1 ≤ j.1 ∧ j.1 < r := hmem_S
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n ↦ j.1 < j₀.1)) S := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have h1 : j.1 < j₀.1 := (Finset.mem_filter.mp hj1).2
        have h2 : j₀.1 ≤ j.1 := ((hmem_S' j).mp hj2).1
        omega
      have hunion : Finset.univ.filter (fun j : Fin n ↦ j.1 < j₀.1) ∪ S =
          Finset.univ.filter (fun j : Fin n ↦ j.1 < r) := by
        ext j
        rw [Finset.mem_union, hmem_S' j]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hj₀_jump_lt : ∀ h : j₀.1 < n, 0 < j₀.1 →
          qm.2 ⟨j₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j₀.1 1) h⟩ < qm.2 ⟨j₀.1, h⟩ :=
        fun h hj0_pos ↦ by
          set p : Fin n := ⟨j₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j₀.1 1) h⟩
          have hp_lt : p < j₀ := Fin.lt_def.mpr (by dsimp only [p]; omega)
          have hp_not : p ∉ S := fun hmem ↦ absurd (Finset.min'_le S p hmem) (not_le_of_gt hp_lt)
          have hp_ne : qm.2 p ≠ qm.2 k₀ := fun heq ↦
            hp_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [p]; omega, heq⟩)
          have hle := (mem_parisiSimplex_iff.mp hqm_mem.2).1 hp_lt.le
          rw [hj₀_eq] at hle
          have hlt_k₀ := lt_of_le_of_ne hle hp_ne
          rw [← hj₀_eq] at hlt_k₀
          exact hlt_k₀
      have hj₀_jump_n : j₀.1 = n → ∀ hn : 0 < n, qm.2 ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ < 1 :=
        fun h _ ↦ absurd (h ▸ hj₀_lt) (not_lt_of_ge hr)
      have hih := ih j₀.1 hj₀_lt hj₀_le hj₀_jump_lt hj₀_jump_n
      have hlt_b : qm.2 ⟨r - 1, by omega⟩ < if h : r < n then qm.2 ⟨r, h⟩ else 1 := by
        split_ifs with hrlt
        · exact h_jump_lt hrlt hr0
        · have hr_eq : r = n := le_antisymm hr (Nat.le_of_not_lt hrlt)
          subst hr_eq
          exact h_jump_n rfl hr0
      have hblock := block_deriv_sum_eq_of_isMin_lt Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ hqm_mem
        hqm_min hr0 hr hlt_b
      rw [toReal_klDiv_prefixMarginal_eq_sum_condEnt Φ hφ_meas hf_meas hφ_bdd hf_bdd μ qm.1
          hm₀_pos hr,
        entropicBound_eq_sum_filter γ Θ hr, ← hunion, Finset.sum_union hdisj,
        Finset.sum_union hdisj,
        ← toReal_klDiv_prefixMarginal_eq_sum_condEnt Φ hφ_meas hf_meas hφ_bdd hf_bdd μ qm.1
          hm₀_pos hj₀_le,
        ← entropicBound_eq_sum_filter γ Θ hj₀_le, hih, hblock]

/-- Full relative entropy saturation when `m̄_{n-1} < 1` (`main.tex:603-617`,
`\eqref{1_max2_zero}`–`\eqref{max12_zero}`). -/
theorem klDiv_parisiMeasure_eq_of_isMin_lt_one {n : ℕ} (Φ : ℝ → ℝ)
    {φ f : (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    {γ : Fin n → ℝ} (hγ_sum : ∑ k : Fin n, γ k = 1) (Θ : ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) {qm : ℝ × (Fin n → ℝ)}
    (hqm_mem : qm ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n)
    (hqm_min : IsMinOn (fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2)
      (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n) qm)
    (hn : 0 < n) (hm_lt : qm.2 ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ < 1) :
    (klDiv (parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ))
        (prodMeasure μ : Measure (Fin n → ℝ))).toReal = Θ * Real.log 2 := by
  have h := toReal_klDiv_prefixMarginal_eq_of_isMin_jump Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ
    hqm_mem hqm_min le_rfl (fun hlt ↦ absurd hlt (lt_irrefl n)) (fun _ _ ↦ hm_lt)
  simpa only [prefixMarginal_self, entropicBound_self γ Θ hγ_sum] using h

/-- First-level entropy saturation when `1 < n` and `m̄_0 < m̄_1` (`main.tex:569`). -/
theorem toReal_klDiv_prefixMarginal_one_eq_of_isMin_lt {n : ℕ} (Φ : ℝ → ℝ)
    {φ f : (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) {qm : ℝ × (Fin n → ℝ)}
    (hqm_mem : qm ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n)
    (hqm_min : IsMinOn (fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2)
      (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n) qm)
    (hn : 1 < n) (hm_lt : qm.2 ⟨0, by omega⟩ < qm.2 ⟨1, hn⟩) :
    (klDiv (prefixMarginal 1 (by omega) (parisiMeasure Φ φ f μ qm.1 qm.2) : Measure (Fin 1 → ℝ))
        (prefixMarginal 1 (by omega) (prodMeasure μ) : Measure (Fin 1 → ℝ))).toReal =
      γ ⟨0, by omega⟩ * Θ * Real.log 2 := by
  have h := toReal_klDiv_prefixMarginal_eq_of_isMin_jump Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ
    hqm_mem hqm_min (by omega : 1 ≤ n) (fun _ _ ↦ hm_lt) (fun h1n ↦ absurd h1n hn.ne)
  rw [entropicBound_def, Fin.sum_univ_one] at h
  have h0 : Fin.castLE (by omega : 1 ≤ n) (0 : Fin 1) = ⟨0, by omega⟩ :=
    Fin.ext (by simp)
  rw [h0] at h
  rw [h]
  ring

/-- General level-`r` monotonicity inequality between consecutive weights (`main.tex:572`,
`\eqref{D1_pre_ineq}` extended to arbitrary `0 < r ≤ n`): for any `ν ∈ entropicSet γ Θ μ`,
`(c_next) * (H(G^(r) | μ^(r)) - H(ν^(r) | μ^(r))) ≤ (m̄_{r-1})⁻¹ * (...)`, where `c_next` is
`(m̄_r)⁻¹` for `r < n` and `1` for `r = n`. -/
theorem inv_mul_klDiv_prefixMarginal_sub_ge {n : ℕ} (Φ : ℝ → ℝ)
    {φ f : (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) {qm : ℝ × (Fin n → ℝ)}
    (hqm_mem : qm ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n)
    (hqm_min : IsMinOn (fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2)
      (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n) qm)
    {r : ℕ} (hr0 : 0 < r) (hrn : r ≤ n) {ν : ProbabilityMeasure (Fin n → ℝ)}
    (hν : ν ∈ entropicSet γ Θ μ) :
    (if h : r < n then (qm.2 ⟨r, h⟩)⁻¹ else 1) *
        ((klDiv (prefixMarginal r hrn (parisiMeasure Φ φ f μ qm.1 qm.2) : Measure (Fin r → ℝ))
            (prefixMarginal r hrn (prodMeasure μ) : Measure (Fin r → ℝ))).toReal -
          (klDiv (prefixMarginal r hrn ν : Measure (Fin r → ℝ))
            (prefixMarginal r hrn (prodMeasure μ) : Measure (Fin r → ℝ))).toReal) ≤
      (qm.2 ⟨r - 1, by omega⟩)⁻¹ *
        ((klDiv (prefixMarginal r hrn (parisiMeasure Φ φ f μ qm.1 qm.2) : Measure (Fin r → ℝ))
            (prefixMarginal r hrn (prodMeasure μ) : Measure (Fin r → ℝ))).toReal -
          (klDiv (prefixMarginal r hrn ν : Measure (Fin r → ℝ))
            (prefixMarginal r hrn (prodMeasure μ) : Measure (Fin r → ℝ))).toReal) := by
  have hm_pos : 0 < qm.2 ⟨r - 1, by omega⟩ := parisiSimplex_pos hqm_mem.2 _
  by_cases hrlt : r < n
  · simp only [hrlt, ↓reduceDIte]
    have hm_le : qm.2 ⟨r - 1, by omega⟩ ≤ qm.2 ⟨r, hrlt⟩ :=
      (mem_parisiSimplex_iff.mp hqm_mem.2).1 (Fin.le_def.mpr (by dsimp only; omega))
    rcases eq_or_lt_of_le hm_le with heq | hlt
    · rw [heq]
    · have hG := toReal_klDiv_prefixMarginal_eq_of_isMin_jump Φ hφ_meas hf_meas hφ_bdd hf_bdd
        γ Θ μ hqm_mem hqm_min hrn (fun _ _ ↦ hlt) (fun hr_eq ↦ absurd hr_eq hrlt.ne)
      have hB0 : 0 ≤ entropicBound γ Θ r hrn := hG ▸ ENNReal.toReal_nonneg
      have hν_le : (klDiv (prefixMarginal r hrn ν : Measure (Fin r → ℝ))
          (prefixMarginal r hrn (prodMeasure μ) : Measure (Fin r → ℝ))).toReal ≤
          entropicBound γ Θ r hrn :=
        ENNReal.toReal_le_of_le_ofReal hB0 (mem_entropicSet_iff.mp hν r hrn)
      have hdiff : 0 ≤
          (klDiv (prefixMarginal r hrn (parisiMeasure Φ φ f μ qm.1 qm.2) : Measure (Fin r → ℝ))
              (prefixMarginal r hrn (prodMeasure μ) : Measure (Fin r → ℝ))).toReal -
            (klDiv (prefixMarginal r hrn ν : Measure (Fin r → ℝ))
              (prefixMarginal r hrn (prodMeasure μ) : Measure (Fin r → ℝ))).toReal := by
        linarith
      have hinv : (qm.2 ⟨r, hrlt⟩)⁻¹ ≤ (qm.2 ⟨r - 1, by omega⟩)⁻¹ :=
        inv_anti₀ hm_pos hlt.le
      exact mul_le_mul_of_nonneg_right hinv hdiff
  · simp only [hrlt, ↓reduceDIte]
    have hm_le1 : qm.2 ⟨r - 1, by omega⟩ ≤ 1 := parisiSimplex_le_one hqm_mem.2 _
    rcases eq_or_lt_of_le hm_le1 with heq | hlt
    · rw [heq, inv_one]
    · have hr_eq : r = n := le_antisymm hrn (Nat.le_of_not_lt hrlt)
      have hG := toReal_klDiv_prefixMarginal_eq_of_isMin_jump Φ hφ_meas hf_meas hφ_bdd hf_bdd
        γ Θ μ hqm_mem hqm_min hrn (fun h ↦ absurd h hrlt) (fun _ _ ↦ by
          have : (⟨r - 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [← this])
      have hB0 : 0 ≤ entropicBound γ Θ r hrn := hG ▸ ENNReal.toReal_nonneg
      have hν_le : (klDiv (prefixMarginal r hrn ν : Measure (Fin r → ℝ))
          (prefixMarginal r hrn (prodMeasure μ) : Measure (Fin r → ℝ))).toReal ≤
          entropicBound γ Θ r hrn :=
        ENNReal.toReal_le_of_le_ofReal hB0 (mem_entropicSet_iff.mp hν r hrn)
      have hdiff : 0 ≤
          (klDiv (prefixMarginal r hrn (parisiMeasure Φ φ f μ qm.1 qm.2) : Measure (Fin r → ℝ))
              (prefixMarginal r hrn (prodMeasure μ) : Measure (Fin r → ℝ))).toReal -
            (klDiv (prefixMarginal r hrn ν : Measure (Fin r → ℝ))
              (prefixMarginal r hrn (prodMeasure μ) : Measure (Fin r → ℝ))).toReal := by
        linarith
      have hinv : 1 ≤ (qm.2 ⟨r - 1, by omega⟩)⁻¹ := (one_le_inv₀ hm_pos).mpr hlt.le
      exact mul_le_mul_of_nonneg_right hinv hdiff

/-- First-level monotonicity inequality (`main.tex:572`, `\eqref{D1_pre_ineq}`):
for `1 < n` and any `ν ∈ entropicSet γ Θ μ`,
`m̄_1⁻¹ * (H(G^(1) | μ^(1)) - H(ν^(1) | μ^(1))) ≤ m̄_0⁻¹ * (H(G^(1) | μ^(1)) - H(ν^(1) | μ^(1)))`.
-/
theorem inv_mul_klDiv_prefixMarginal_one_sub_ge {n : ℕ} (Φ : ℝ → ℝ)
    {φ f : (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) {qm : ℝ × (Fin n → ℝ)}
    (hqm_mem : qm ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n)
    (hqm_min : IsMinOn (fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2)
      (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n) qm)
    (hn : 1 < n) {ν : ProbabilityMeasure (Fin n → ℝ)} (hν : ν ∈ entropicSet γ Θ μ) :
    (qm.2 ⟨1, hn⟩)⁻¹ *
        ((klDiv (prefixMarginal 1 (by omega) (parisiMeasure Φ φ f μ qm.1 qm.2) :
              Measure (Fin 1 → ℝ))
            (prefixMarginal 1 (by omega) (prodMeasure μ) : Measure (Fin 1 → ℝ))).toReal -
          (klDiv (prefixMarginal 1 (by omega) ν : Measure (Fin 1 → ℝ))
            (prefixMarginal 1 (by omega) (prodMeasure μ) : Measure (Fin 1 → ℝ))).toReal) ≤
      (qm.2 ⟨0, by omega⟩)⁻¹ *
        ((klDiv (prefixMarginal 1 (by omega) (parisiMeasure Φ φ f μ qm.1 qm.2) :
              Measure (Fin 1 → ℝ))
            (prefixMarginal 1 (by omega) (prodMeasure μ) : Measure (Fin 1 → ℝ))).toReal -
          (klDiv (prefixMarginal 1 (by omega) ν : Measure (Fin 1 → ℝ))
            (prefixMarginal 1 (by omega) (prodMeasure μ) : Measure (Fin 1 → ℝ))).toReal) := by
  have h := inv_mul_klDiv_prefixMarginal_sub_ge Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ hqm_mem
    hqm_min Nat.zero_lt_one (by omega : 1 ≤ n) hν
  simpa only [hn, ↓reduceDIte] using h

end Optimality

end Papers.arxiv_2401_13507
