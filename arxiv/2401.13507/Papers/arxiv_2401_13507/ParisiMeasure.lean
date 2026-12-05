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

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2401_13507.Defs

import PaperLib.Probability.LogSobolev.Entropy
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Parisi Gibbs Measure, Tilted Factors, and Marginal Relative Entropy

Construction of the tilted Gibbs probability measure `parisiMeasure Φ φ f μ q m` (`G^{q, m}`)
and its prefix marginals, conditional entropies `parisiCondEnt`, and relative-entropy chain-rule
identities used in Section 4 of Sebastiani and Schmidt, *On the GREM approximation of TAP free
energies* (`arXiv:2401.13507v1`).

## Main declarations

* `measurable_parisiAux`, `abs_parisiAux_le`, `integral_exp_parisiAux_eq`: measurability,
  uniform sup-norm bound, and exponential-integral identity for `parisiAux`.
* `parisiTiltFactor`, `parisiTiltFactor_eq_exp`, `integral_parisiTiltFactor`: one-step tilted
  transition density factor and its unit-integral normalization.
* `parisiDensityUpTo`, `parisiDensity`, `parisiPrefixDensity`, `parisiMeasure`,
  `parisiMeasure_eq_withDensity`: partial and full Radon–Nikodym densities and the Gibbs
  probability measure `G^{q, m}`.
* `integral_mul_parisiDensity_eq_upTo`, `integral_parisiMeasure_eq_prod`,
  `prefixMarginal_parisiMeasure_eq_withDensity`: backward-Fubini marginalization and expectation
  formulas.
* `parisiCondEnt`, `parisiCondEnt_nonneg`, `toReal_klDiv_prefixMarginal_parisiMeasure`,
  `klDiv_prefixMarginal_parisiMeasure_ne_top`, `integral_parisiCondEnt`: conditional entropy
  `H_j^{q, m}`, finite prefix relative-entropy formulas, and the `G` chain rule.

## Source correspondence

* `main.tex` (`arXiv:2401.13507v1`):
  - Equations `\eqref{radon_candid_n}` (`main.tex:463`): `parisiDensity`, `parisiMeasure`,
    `parisiMeasure_eq_withDensity`.
  - Equations `\eqref{exp_marginal_j}`–`\eqref{relation_H_HG}` (`main.tex:480-499`):
    `integral_mul_parisiDensity_eq_upTo`, `parisiCondEnt`,
    `prefixMarginal_parisiMeasure_eq_withDensity`, `toReal_klDiv_prefixMarginal_parisiMeasure`.
  - Equation `\eqref{chain_rule_G}` (`main.tex:541`): `integral_parisiCondEnt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_13507

/-! ### 1. Measurability and Uniform Bounds for `parisiAux` -/

section ParisiAuxProps

private lemma measurable_update_pi {n : ℕ} (k : Fin n) :
    Measurable (fun p : (Fin n → ℝ) × ℝ ↦ Function.update p.1 k p.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    simpa only [Function.update_self] using measurable_snd
  · simpa only [Function.update_of_ne hjk, Function.comp_def] using
      (measurable_pi_apply j).comp measurable_fst

private lemma measurable_parisiAux_aux {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (hφ : Measurable φ) (hf : Measurable f) (μ : Fin n → ProbabilityMeasure ℝ)
    (q : ℝ) (m : Fin n → ℝ) :
    ∀ (d k : ℕ), n - k = d → Measurable (parisiAux Φ φ f μ q m k) := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hnk : n ≤ k := Nat.sub_eq_zero_iff_le.mp hk
    have heq : parisiAux Φ φ f μ q m k = fun x ↦ deriv Φ q * φ x + f x :=
      funext fun x ↦ parisiAux_of_le Φ φ f μ q m hnk x
    rw [heq]
    exact (hφ.const_mul (deriv Φ q)).add hf
  | succ d ih =>
    intro k hk
    have hkn : k < n := by omega
    have hk1 : Measurable (parisiAux Φ φ f μ q m (k + 1)) := ih (k + 1) (by omega)
    have hprod : StronglyMeasurable fun p : (Fin n → ℝ) × ℝ ↦
        Real.exp (m ⟨k, hkn⟩ * parisiAux Φ φ f μ q m (k + 1)
          (Function.update p.1 ⟨k, hkn⟩ p.2)) :=
      (Real.continuous_exp.measurable.comp
        ((hk1.comp (measurable_update_pi ⟨k, hkn⟩)).const_mul _)).stronglyMeasurable
    have heq : parisiAux Φ φ f μ q m k = fun x ↦
        (m ⟨k, hkn⟩)⁻¹ * Real.log (∫ y : ℝ, Real.exp (m ⟨k, hkn⟩ *
          parisiAux Φ φ f μ q m (k + 1) (Function.update x ⟨k, hkn⟩ y))
            ∂(μ ⟨k, hkn⟩ : Measure ℝ)) :=
      funext fun x ↦ parisiAux_lt Φ φ f μ q m hkn x
    rw [heq]
    exact (Real.measurable_log.comp hprod.integral_prod_right'.measurable).const_mul _

/-- For measurable `φ` and `f`, `parisiAux Φ φ f μ q m k` is measurable for every `k`. -/
theorem measurable_parisiAux {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ : Measurable φ) (hf : Measurable f) (μ : Fin n → ProbabilityMeasure ℝ)
    (q : ℝ) (m : Fin n → ℝ) (k : ℕ) :
    Measurable (parisiAux Φ φ f μ q m k) := by
  by_cases hkn : k < n
  · exact measurable_parisiAux_aux Φ φ f hφ hf μ q m (n - k) k rfl
  · exact measurable_parisiAux_aux Φ φ f hφ hf μ q m 0 k
      (Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hkn))

private lemma abs_parisiAux_le_aux {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ k : Fin n, 0 < m k) :
    ∀ (d k : ℕ), n - k = d → ∀ x,
      |parisiAux Φ φ f μ q m k x| ≤ |deriv Φ q| * Cφ + Cf := by
  intro d
  induction d with
  | zero =>
    intro k hk x
    have hnk : n ≤ k := Nat.sub_eq_zero_iff_le.mp hk
    rw [parisiAux_of_le Φ φ f μ q m hnk x]
    calc |deriv Φ q * φ x + f x|
        ≤ |deriv Φ q * φ x| + |f x| := abs_add_le _ _
      _ = |deriv Φ q| * |φ x| + |f x| := by rw [abs_mul]
      _ ≤ |deriv Φ q| * Cφ + Cf :=
          add_le_add (mul_le_mul_of_nonneg_left (hφ_bdd x) (abs_nonneg _)) (hf_bdd x)
  | succ d ih =>
    intro k hk x
    have hkn : k < n := by omega
    have hk1_meas : Measurable (parisiAux Φ φ f μ q m (k + 1)) :=
      measurable_parisiAux Φ hφ_meas hf_meas μ q m (k + 1)
    have hk1_bdd : ∀ y : ℝ,
        |parisiAux Φ φ f μ q m (k + 1) (Function.update x ⟨k, hkn⟩ y)| ≤
          |deriv Φ q| * Cφ + Cf :=
      fun y ↦ ih (k + 1) (by omega) _
    set B : ℝ := |deriv Φ q| * Cφ + Cf
    set m₀ : ℝ := m ⟨k, hkn⟩
    have hm₀ : 0 < m₀ := hm_pos ⟨k, hkn⟩
    set g : ℝ → ℝ := fun y ↦ Real.exp (m₀ * parisiAux Φ φ f μ q m (k + 1)
      (Function.update x ⟨k, hkn⟩ y))
    have hg_meas : Measurable g :=
      Real.continuous_exp.measurable.comp
        ((hk1_meas.comp (measurable_update_pi ⟨k, hkn⟩ |>.comp measurable_prodMk_left)).const_mul _)
    have hg_int : Integrable g (μ ⟨k, hkn⟩ : Measure ℝ) := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable (Real.exp (m₀ * B))
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (abs_le.mp (hk1_bdd y)).2 hm₀.le)
    have hlow : Real.exp (-(m₀ * B)) ≤ ∫ y : ℝ, g y ∂(μ ⟨k, hkn⟩ : Measure ℝ) := by
      rw [← show ∫ _ : ℝ, Real.exp (-(m₀ * B)) ∂(μ ⟨k, hkn⟩ : Measure ℝ) = Real.exp (-(m₀ * B))
          by simp]
      refine integral_mono (integrable_const _) hg_int fun y ↦ Real.exp_le_exp.mpr ?_
      have h1 : -B ≤ parisiAux Φ φ f μ q m (k + 1) (Function.update x ⟨k, hkn⟩ y) :=
        (abs_le.mp (hk1_bdd y)).1
      nlinarith
    have hupp : ∫ y : ℝ, g y ∂(μ ⟨k, hkn⟩ : Measure ℝ) ≤ Real.exp (m₀ * B) := by
      rw [← show ∫ _ : ℝ, Real.exp (m₀ * B) ∂(μ ⟨k, hkn⟩ : Measure ℝ) = Real.exp (m₀ * B) by simp]
      refine integral_mono hg_int (integrable_const _) fun y ↦ Real.exp_le_exp.mpr ?_
      have h2 : parisiAux Φ φ f μ q m (k + 1) (Function.update x ⟨k, hkn⟩ y) ≤ B :=
        (abs_le.mp (hk1_bdd y)).2
      nlinarith
    have hpos : 0 < ∫ y : ℝ, g y ∂(μ ⟨k, hkn⟩ : Measure ℝ) :=
      lt_of_lt_of_le (Real.exp_pos _) hlow
    have hlog_low : -(m₀ * B) ≤ Real.log (∫ y : ℝ, g y ∂(μ ⟨k, hkn⟩ : Measure ℝ)) := by
      rw [← Real.log_exp (-(m₀ * B))]
      exact Real.log_le_log (Real.exp_pos _) hlow
    have hlog_upp : Real.log (∫ y : ℝ, g y ∂(μ ⟨k, hkn⟩ : Measure ℝ)) ≤ m₀ * B := by
      rw [← Real.log_exp (m₀ * B)]
      exact Real.log_le_log hpos hupp
    rw [parisiAux_lt Φ φ f μ q m hkn x]
    have hinv : 0 < m₀⁻¹ := inv_pos.mpr hm₀
    refine abs_le.mpr ⟨?_, ?_⟩
    · calc -B = m₀⁻¹ * (-(m₀ * B)) := by field_simp
        _ ≤ m₀⁻¹ * Real.log (∫ y : ℝ, g y ∂(μ ⟨k, hkn⟩ : Measure ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_low hinv.le
    · calc m₀⁻¹ * Real.log (∫ y : ℝ, g y ∂(μ ⟨k, hkn⟩ : Measure ℝ))
          ≤ m₀⁻¹ * (m₀ * B) := mul_le_mul_of_nonneg_left hlog_upp hinv.le
        _ = B := by field_simp

/-- Uniform bound `|parisiAux Φ φ f μ q m k x| ≤ |deriv Φ q| * Cφ + Cf` for all `k` and `x`. -/
theorem abs_parisiAux_le {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ k : Fin n, 0 < m k) (k : ℕ) (x : Fin n → ℝ) :
    |parisiAux Φ φ f μ q m k x| ≤ |deriv Φ q| * Cφ + Cf := by
  by_cases hkn : k < n
  · exact abs_parisiAux_le_aux Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos (n - k) k rfl x
  · exact abs_parisiAux_le_aux Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos 0 k
      (Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hkn)) x

/-- Exponential-integral recursion for `parisiAux`:
`∫ y, exp (m k * parisiAux ... (k + 1) (update x k y)) dμ_k = exp (m k * parisiAux ... k x)`. -/
theorem integral_exp_parisiAux_eq {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ k : Fin n, 0 < m k) (k : Fin n) (x : Fin n → ℝ) :
    ∫ y : ℝ, Real.exp (m k * parisiAux Φ φ f μ q m (k.1 + 1) (Function.update x k y))
        ∂(μ k : Measure ℝ) =
      Real.exp (m k * parisiAux Φ φ f μ q m k.1 x) := by
  set B : ℝ := |deriv Φ q| * Cφ + Cf
  set g : ℝ → ℝ := fun y ↦ Real.exp (m k * parisiAux Φ φ f μ q m (k.1 + 1)
    (Function.update x k y))
  have hk1_meas : Measurable (parisiAux Φ φ f μ q m (k.1 + 1)) :=
    measurable_parisiAux Φ hφ_meas hf_meas μ q m (k.1 + 1)
  have hg_meas : Measurable g :=
    Real.continuous_exp.measurable.comp
      ((hk1_meas.comp (measurable_update_pi k |>.comp measurable_prodMk_left)).const_mul _)
  have hg_int : Integrable g (μ k : Measure ℝ) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable (Real.exp (m k * B))
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hbdd := (abs_le.mp (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos
      (k.1 + 1) (Function.update x k y))).2
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbdd (hm_pos k).le)
  have hlow : Real.exp (-(m k * B)) ≤ ∫ y : ℝ, g y ∂(μ k : Measure ℝ) := by
    rw [← show ∫ _ : ℝ, Real.exp (-(m k * B)) ∂(μ k : Measure ℝ) = Real.exp (-(m k * B)) by simp]
    refine integral_mono (integrable_const _) hg_int fun y ↦ Real.exp_le_exp.mpr ?_
    have hbdd := (abs_le.mp (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos
      (k.1 + 1) (Function.update x k y))).1
    nlinarith [hm_pos k]
  have hpos : 0 < ∫ y : ℝ, g y ∂(μ k : Measure ℝ) :=
    lt_of_lt_of_le (Real.exp_pos _) hlow
  have haux := parisiAux_lt Φ φ f μ q m k.isLt x
  have hmul : m k * parisiAux Φ φ f μ q m k.1 x = Real.log (∫ y : ℝ, g y ∂(μ k : Measure ℝ)) := by
    rw [haux]
    have hne : m k ≠ 0 := (hm_pos k).ne'
    dsimp only [g]
    field_simp
  rw [hmul, Real.exp_log hpos]

end ParisiAuxProps

/-! ### 2. Tilt Factors, Densities, and the Parisi Gibbs Measure -/

section ParisiTiltAndMeasure

/-- One-step tilted Radon–Nikodym factor `exp(m_k P_{k+1}(x)) / ∫ exp(m_k P_{k+1}(x_k↦y)) dμ_k`
(`main.tex:463`). -/
def parisiTiltFactor {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    (k : Fin n) (x : Fin n → ℝ) : ℝ :=
  Real.exp (m k * parisiAux Φ φ f μ q m (k.1 + 1) x) /
    ∫ y : ℝ, Real.exp (m k * parisiAux Φ φ f μ q m (k.1 + 1) (Function.update x k y))
      ∂(μ k : Measure ℝ)

/-- Definitional unfolding of `parisiTiltFactor`. -/
theorem parisiTiltFactor_def {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) (k : Fin n) :
    parisiTiltFactor Φ φ f μ q m k = fun x ↦
      Real.exp (m k * parisiAux Φ φ f μ q m (k.1 + 1) x) /
        ∫ y : ℝ, Real.exp (m k * parisiAux Φ φ f μ q m (k.1 + 1) (Function.update x k y))
          ∂(μ k : Measure ℝ) := by rfl

/-- Evaluation simp lemma for `parisiTiltFactor`. -/
@[simp]
theorem parisiTiltFactor_apply {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    (k : Fin n) (x : Fin n → ℝ) :
    parisiTiltFactor Φ φ f μ q m k x =
      Real.exp (m k * parisiAux Φ φ f μ q m (k.1 + 1) x) /
        ∫ y : ℝ, Real.exp (m k * parisiAux Φ φ f μ q m (k.1 + 1) (Function.update x k y))
          ∂(μ k : Measure ℝ) := by rfl

/-- Under `0 < m k` and boundedness of `φ, f`,
`parisiTiltFactor ... k x = exp (m k * (parisiAux ... (k + 1) x - parisiAux ... k x))`. -/
theorem parisiTiltFactor_eq_exp {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) (k : Fin n) (x : Fin n → ℝ) :
    parisiTiltFactor Φ φ f μ q m k x =
      Real.exp (m k * (parisiAux Φ φ f μ q m (k.1 + 1) x -
        parisiAux Φ φ f μ q m k.1 x)) := by
  rw [parisiTiltFactor_apply, integral_exp_parisiAux_eq Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos,
    ← Real.exp_sub, mul_sub]

/-- `parisiTiltFactor` is strictly positive. -/
theorem parisiTiltFactor_pos {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) (k : Fin n) (x : Fin n → ℝ) :
    0 < parisiTiltFactor Φ φ f μ q m k x := by
  rw [parisiTiltFactor_eq_exp Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k x]
  exact Real.exp_pos _

/-- `parisiTiltFactor ... k` is measurable. -/
theorem measurable_parisiTiltFactor {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) (k : Fin n) :
    Measurable (parisiTiltFactor Φ φ f μ q m k) := by
  have hk1 : Measurable (parisiAux Φ φ f μ q m (k.1 + 1)) :=
    measurable_parisiAux Φ hφ_meas hf_meas μ q m (k.1 + 1)
  have hnum : Measurable fun x : Fin n → ℝ ↦
      Real.exp (m k * parisiAux Φ φ f μ q m (k.1 + 1) x) :=
    Real.continuous_exp.measurable.comp (hk1.const_mul (m k))
  have hprod : StronglyMeasurable fun p : (Fin n → ℝ) × ℝ ↦
      Real.exp (m k * parisiAux Φ φ f μ q m (k.1 + 1) (Function.update p.1 k p.2)) :=
    (Real.continuous_exp.measurable.comp
      ((hk1.comp (measurable_update_pi k)).const_mul (m k))).stronglyMeasurable
  have hden : Measurable fun x : Fin n → ℝ ↦
      ∫ y : ℝ, Real.exp (m k * parisiAux Φ φ f μ q m (k.1 + 1) (Function.update x k y))
        ∂(μ k : Measure ℝ) :=
    hprod.integral_prod_right'.measurable
  exact hnum.div hden

/-- Uniform two-sided bounds on `parisiTiltFactor ... k x`. -/
theorem parisiTiltFactor_bounds {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) (k : Fin n) (x : Fin n → ℝ) :
    Real.exp (-(2 * m k * (|deriv Φ q| * Cφ + Cf))) ≤ parisiTiltFactor Φ φ f μ q m k x ∧
      parisiTiltFactor Φ φ f μ q m k x ≤ Real.exp (2 * m k * (|deriv Φ q| * Cφ + Cf)) := by
  rw [parisiTiltFactor_eq_exp Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k x]
  have h1 := abs_le.mp (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos (k.1 + 1) x)
  have h0 := abs_le.mp (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k.1 x)
  have hm := hm_pos k
  refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩ <;> nlinarith

private lemma abs_log_parisiTiltFactor_le {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) (k : Fin n) (x : Fin n → ℝ) :
    |Real.log (parisiTiltFactor Φ φ f μ q m k x)| ≤ 2 * m k * (|deriv Φ q| * Cφ + Cf) := by
  rw [parisiTiltFactor_eq_exp Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k x, Real.log_exp]
  have h1 := abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos (k.1 + 1) x
  have h0 := abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k.1 x
  rw [abs_mul, abs_of_pos (hm_pos k)]
  have hsub : |parisiAux Φ φ f μ q m (k.1 + 1) x - parisiAux Φ φ f μ q m k.1 x| ≤
      2 * (|deriv Φ q| * Cφ + Cf) := by
    calc |parisiAux Φ φ f μ q m (k.1 + 1) x - parisiAux Φ φ f μ q m k.1 x|
        ≤ |parisiAux Φ φ f μ q m (k.1 + 1) x| + |parisiAux Φ φ f μ q m k.1 x| := abs_sub _ _
      _ ≤ _ := by linarith
  nlinarith [hm_pos k]

/-- `parisiTiltFactor ... k x` depends only on coordinates `j.1 < k.1 + 1`. -/
theorem parisiTiltFactor_eq_of_lt_eq {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) (k : Fin n)
    {x x' : Fin n → ℝ} (hxx' : ∀ j : Fin n, j.1 < k.1 + 1 → x j = x' j) :
    parisiTiltFactor Φ φ f μ q m k x = parisiTiltFactor Φ φ f μ q m k x' := by
  rw [parisiTiltFactor_apply, parisiTiltFactor_apply]
  have hnum : parisiAux Φ φ f μ q m (k.1 + 1) x = parisiAux Φ φ f μ q m (k.1 + 1) x' :=
    parisiAux_eq_of_lt_eq Φ φ f μ q m (n - (k.1 + 1)) (k.1 + 1) rfl x x' hxx'
  have hden :
      (∫ y : ℝ, Real.exp (m k * parisiAux Φ φ f μ q m (k.1 + 1) (Function.update x k y))
        ∂(μ k : Measure ℝ)) =
      ∫ y : ℝ, Real.exp (m k * parisiAux Φ φ f μ q m (k.1 + 1) (Function.update x' k y))
        ∂(μ k : Measure ℝ) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    congr 2
    refine parisiAux_eq_of_lt_eq Φ φ f μ q m (n - (k.1 + 1)) (k.1 + 1) rfl _ _ fun j hj ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Function.update_of_ne hjk, hxx' j hj]
  rw [hnum, hden]

/-- Integrating `parisiTiltFactor ... k` over coordinate `k` against `μ k` gives `1`. -/
theorem integral_parisiTiltFactor {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) (k : Fin n) (x : Fin n → ℝ) :
    ∫ y : ℝ, parisiTiltFactor Φ φ f μ q m k (Function.update x k y) ∂(μ k : Measure ℝ) = 1 := by
  set Z : ℝ := ∫ y : ℝ, Real.exp (m k * parisiAux Φ φ f μ q m (k.1 + 1) (Function.update x k y))
    ∂(μ k : Measure ℝ)
  have hZ_eq : Z = Real.exp (m k * parisiAux Φ φ f μ q m k.1 x) :=
    integral_exp_parisiAux_eq Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k x
  have hZ_pos : 0 < Z := by rw [hZ_eq]; exact Real.exp_pos _
  have hfun : (fun y : ℝ ↦ parisiTiltFactor Φ φ f μ q m k (Function.update x k y)) =
      fun y : ℝ ↦ Real.exp (m k * parisiAux Φ φ f μ q m (k.1 + 1) (Function.update x k y)) / Z := by
    ext y
    rw [parisiTiltFactor_apply]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y' ↦ ?_)
    dsimp only
    rw [Function.update_idem]
  rw [hfun, integral_div, div_self hZ_pos.ne']

/-- Partial product of the first `r` tilted factors `∏_{k < r} parisiTiltFactor ... k x`. -/
def parisiDensityUpTo {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    (r : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ k : Fin n, if k.1 < r then parisiTiltFactor Φ φ f μ q m k x else 1

/-- Definitional unfolding of `parisiDensityUpTo`. -/
theorem parisiDensityUpTo_def {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) (r : ℕ) :
    parisiDensityUpTo Φ φ f μ q m r = fun x ↦
      ∏ k : Fin n, if k.1 < r then parisiTiltFactor Φ φ f μ q m k x else 1 := by rfl

/-- Evaluation lemma for `parisiDensityUpTo`. -/
theorem parisiDensityUpTo_apply {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    (r : ℕ) (x : Fin n → ℝ) :
    parisiDensityUpTo Φ φ f μ q m r x =
      ∏ k : Fin n, if k.1 < r then parisiTiltFactor Φ φ f μ q m k x else 1 := by rfl

/-- At `r = 0`, `parisiDensityUpTo` equals `1`. -/
@[simp]
theorem parisiDensityUpTo_zero {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) (x : Fin n → ℝ) :
    parisiDensityUpTo Φ φ f μ q m 0 x = 1 := by
  simp [parisiDensityUpTo_apply]

/-- Full Radon–Nikodym density `dG / dμ` (`main.tex:463`, `\eqref{radon_candid_n}`). -/
def parisiDensity {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ k : Fin n, parisiTiltFactor Φ φ f μ q m k x

/-- Definitional unfolding of `parisiDensity`. -/
theorem parisiDensity_def {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) :
    parisiDensity Φ φ f μ q m = fun x ↦ ∏ k : Fin n, parisiTiltFactor Φ φ f μ q m k x := by rfl

/-- Evaluation simp lemma for `parisiDensity`. -/
@[simp]
theorem parisiDensity_apply {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) (x : Fin n → ℝ) :
    parisiDensity Φ φ f μ q m x = ∏ k : Fin n, parisiTiltFactor Φ φ f μ q m k x := by rfl

/-- For `n ≤ r`, `parisiDensityUpTo ... r x = parisiDensity ... x`. -/
theorem parisiDensityUpTo_of_le {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    {r : ℕ} (hr : n ≤ r) (x : Fin n → ℝ) :
    parisiDensityUpTo Φ φ f μ q m r x = parisiDensity Φ φ f μ q m x := by
  rw [parisiDensityUpTo_apply, parisiDensity_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [lt_of_lt_of_le k.isLt hr, ↓reduceIte]

/-- Step recurrence
`parisiDensityUpTo ... (r + 1) x = parisiDensityUpTo ... r x * parisiTiltFactor ... ⟨r, hr⟩ x`. -/
theorem parisiDensityUpTo_succ {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    {r : ℕ} (hr : r < n) (x : Fin n → ℝ) :
    parisiDensityUpTo Φ φ f μ q m (r + 1) x =
      parisiDensityUpTo Φ φ f μ q m r x * parisiTiltFactor Φ φ f μ q m ⟨r, hr⟩ x := by
  rw [parisiDensityUpTo_apply, parisiDensityUpTo_apply]
  have hsplit := (Finset.mul_prod_erase Finset.univ
    (fun k : Fin n ↦ if k.1 < r + 1 then parisiTiltFactor Φ φ f μ q m k x else 1)
    (Finset.mem_univ (⟨r, hr⟩ : Fin n))).symm
  have hsplit0 := (Finset.mul_prod_erase Finset.univ
    (fun k : Fin n ↦ if k.1 < r then parisiTiltFactor Φ φ f μ q m k x else 1)
    (Finset.mem_univ (⟨r, hr⟩ : Fin n))).symm
  rw [hsplit, hsplit0]
  simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hkne : k.1 ≠ r := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
  have hiff : k.1 < r + 1 ↔ k.1 < r := by omega
  simp [hiff]

/-- `parisiDensityUpTo ... r x` depends only on coordinates `j.1 < r`. -/
theorem parisiDensityUpTo_eq_of_lt_eq {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) (r : ℕ)
    {x x' : Fin n → ℝ} (hxx' : ∀ j : Fin n, j.1 < r → x j = x' j) :
    parisiDensityUpTo Φ φ f μ q m r x = parisiDensityUpTo Φ φ f μ q m r x' := by
  rw [parisiDensityUpTo_apply, parisiDensityUpTo_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · exact parisiTiltFactor_eq_of_lt_eq Φ φ f μ q m k fun j hj ↦ hxx' j (by omega)
  · rfl

/-- Measurability of `parisiDensityUpTo ... r`. -/
theorem measurable_parisiDensityUpTo {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) (r : ℕ) :
    Measurable (parisiDensityUpTo Φ φ f μ q m r) := by
  rw [parisiDensityUpTo_def]
  refine Finset.measurable_prod _ fun k _ ↦ ?_
  split_ifs
  · exact measurable_parisiTiltFactor Φ hφ_meas hf_meas μ q m k
  · exact measurable_const

/-- Measurability of `parisiDensity`. -/
theorem measurable_parisiDensity {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) :
    Measurable (parisiDensity Φ φ f μ q m) := by
  rw [parisiDensity_def]
  exact Finset.measurable_prod _ fun k _ ↦ measurable_parisiTiltFactor Φ hφ_meas hf_meas μ q m k

/-- Positivity and uniform boundedness of `parisiDensityUpTo ... r`. -/
theorem parisiDensityUpTo_bounds {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) (r : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x, a ≤ parisiDensityUpTo Φ φ f μ q m r x ∧
      parisiDensityUpTo Φ φ f μ q m r x ≤ b := by
  set B : ℝ := |deriv Φ q| * Cφ + Cf
  let lo : Fin n → ℝ := fun k ↦ if k.1 < r then Real.exp (-(2 * m k * B)) else 1
  let hi : Fin n → ℝ := fun k ↦ if k.1 < r then Real.exp (2 * m k * B) else 1
  refine ⟨∏ k : Fin n, lo k, ∏ k : Fin n, hi k, ?_, fun x ↦ ⟨?_, ?_⟩⟩
  · refine Finset.prod_pos fun k _ ↦ ?_
    dsimp only [lo]
    split_ifs <;> positivity
  · rw [parisiDensityUpTo_apply]
    refine Finset.prod_le_prod₀ (fun k _ ↦ by dsimp only [lo]; split_ifs <;> positivity)
      fun k _ ↦ ?_
    dsimp only [lo]
    split_ifs
    · exact (parisiTiltFactor_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k x).1
    · exact le_rfl
  · rw [parisiDensityUpTo_apply]
    refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) fun k _ ↦ ?_
    · split_ifs
      · exact (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k x).le
      · exact zero_le_one
    · dsimp only [hi]
      split_ifs
      · exact (parisiTiltFactor_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k x).2
      · exact le_rfl

/-- Positivity and uniform boundedness of `parisiDensity`. -/
theorem parisiDensity_bounds {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x, a ≤ parisiDensity Φ φ f μ q m x ∧
      parisiDensity Φ φ f μ q m x ≤ b := by
  obtain ⟨a, b, ha, hab⟩ :=
    parisiDensityUpTo_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos n
  refine ⟨a, b, ha, fun x ↦ ?_⟩
  simpa only [parisiDensityUpTo_of_le Φ φ f μ q m le_rfl x] using hab x

/-- Positivity of `parisiDensity`. -/
theorem parisiDensity_pos {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) (x : Fin n → ℝ) :
    0 < parisiDensity Φ φ f μ q m x := by
  rw [parisiDensity_apply]
  exact Finset.prod_pos fun k _ ↦
    parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k x

/-- Candidate Gibbs probability measure `G^{q, m}` with Radon–Nikodym derivative `parisiDensity`
w.r.t. `prodMeasure μ`, falling back to `prodMeasure μ` outside the well-posed domain
(`main.tex:462-464`, `\eqref{radon_candid_n}`). -/
def parisiMeasure {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) :
    ProbabilityMeasure (Fin n → ℝ) := by
  classical
  exact if h : IsProbabilityMeasure
      ((prodMeasure μ : Measure (Fin n → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (parisiDensity Φ φ f μ q m x))) then
    ⟨_, h⟩
  else
    prodMeasure μ

/-- Conditional Kullback–Leibler density `H_k^{q, m}(x)` (`main.tex:488`,
`\eqref{rel_en_condjm1_onj}`): fiberwise relative entropy of the `k`-th tilted conditional law
relative to `μ k`. -/
def parisiCondEnt {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    (k : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∫ y : ℝ,
    Real.log (parisiTiltFactor Φ φ f μ q m k (Function.update x k y)) *
      parisiTiltFactor Φ φ f μ q m k (Function.update x k y)
    ∂(μ k : Measure ℝ)

/-- Definitional unfolding of `parisiCondEnt`. -/
theorem parisiCondEnt_def {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) (k : Fin n) :
    parisiCondEnt Φ φ f μ q m k = fun x ↦
      ∫ y : ℝ,
        Real.log (parisiTiltFactor Φ φ f μ q m k (Function.update x k y)) *
          parisiTiltFactor Φ φ f μ q m k (Function.update x k y)
        ∂(μ k : Measure ℝ) := by rfl

/-- Evaluation simp lemma for `parisiCondEnt`. -/
@[simp]
theorem parisiCondEnt_apply {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    (k : Fin n) (x : Fin n → ℝ) :
    parisiCondEnt Φ φ f μ q m k x =
      ∫ y : ℝ,
        Real.log (parisiTiltFactor Φ φ f μ q m k (Function.update x k y)) *
          parisiTiltFactor Φ φ f μ q m k (Function.update x k y)
        ∂(μ k : Measure ℝ) := by rfl

/-- `parisiCondEnt ... k` is measurable. -/
theorem measurable_parisiCondEnt {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) (k : Fin n) :
    Measurable (parisiCondEnt Φ φ f μ q m k) := by
  have ht := measurable_parisiTiltFactor Φ hφ_meas hf_meas μ q m k
  have hcomp : Measurable fun p : (Fin n → ℝ) × ℝ ↦
      parisiTiltFactor Φ φ f μ q m k (Function.update p.1 k p.2) :=
    ht.comp (measurable_update_pi k)
  have hst : StronglyMeasurable fun p : (Fin n → ℝ) × ℝ ↦
      Real.log (parisiTiltFactor Φ φ f μ q m k (Function.update p.1 k p.2)) *
        parisiTiltFactor Φ φ f μ q m k (Function.update p.1 k p.2) :=
    ((Real.measurable_log.comp hcomp).mul hcomp).stronglyMeasurable
  rw [parisiCondEnt_def]
  exact hst.integral_prod_right'.measurable

/-- `parisiCondEnt ... k x` depends only on coordinates `j.1 < k.1`. -/
theorem parisiCondEnt_eq_of_lt_eq {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) (k : Fin n)
    {x x' : Fin n → ℝ} (hxx' : ∀ j : Fin n, j.1 < k.1 → x j = x' j) :
    parisiCondEnt Φ φ f μ q m k x = parisiCondEnt Φ φ f μ q m k x' := by
  rw [parisiCondEnt_apply, parisiCondEnt_apply]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hupd : parisiTiltFactor Φ φ f μ q m k (Function.update x k y) =
      parisiTiltFactor Φ φ f μ q m k (Function.update x' k y) := by
    refine parisiTiltFactor_eq_of_lt_eq Φ φ f μ q m k fun j hj ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · have hjlt : j.1 < k.1 := by
        have hne : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
        omega
      simp [Function.update_of_ne hjk, hxx' j hjlt]
  dsimp only
  rw [hupd]

private lemma integrable_tilt_mul_log_tilt {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) (k : Fin n) (x : Fin n → ℝ) :
    Integrable (fun y : ℝ ↦
      parisiTiltFactor Φ φ f μ q m k (Function.update x k y) *
        Real.log (parisiTiltFactor Φ φ f μ q m k (Function.update x k y)))
      (μ k : Measure ℝ) := by
  set B : ℝ := |deriv Φ q| * Cφ + Cf
  set M : ℝ := Real.exp (2 * m k * B) * (2 * m k * B)
  have ht_meas : Measurable fun y : ℝ ↦
      parisiTiltFactor Φ φ f μ q m k (Function.update x k y) :=
    (measurable_parisiTiltFactor Φ hφ_meas hf_meas μ q m k).comp
      (measurable_update_pi k |>.comp measurable_prodMk_left)
  refine Integrable.of_bound (ht_meas.mul (Real.measurable_log.comp ht_meas)).aestronglyMeasurable
    M (ae_of_all _ fun y ↦ ?_)
  have hb := parisiTiltFactor_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k
    (Function.update x k y)
  have hp := parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k
    (Function.update x k y)
  have hl := abs_log_parisiTiltFactor_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k
    (Function.update x k y)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  exact mul_le_mul hb.2 hl (abs_nonneg _) (Real.exp_pos _).le

/-- Uniform bound on `parisiCondEnt ... k x`. -/
theorem parisiCondEnt_bdd {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) (k : Fin n) :
    ∃ C : ℝ, ∀ x, |parisiCondEnt Φ φ f μ q m k x| ≤ C := by
  set B : ℝ := |deriv Φ q| * Cφ + Cf
  set M : ℝ := Real.exp (2 * m k * B) * (2 * m k * B)
  refine ⟨M, fun x ↦ ?_⟩
  rw [parisiCondEnt_apply]
  have hint := integrable_tilt_mul_log_tilt Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k x
  have hint' : Integrable (fun y : ℝ ↦
      Real.log (parisiTiltFactor Φ φ f μ q m k (Function.update x k y)) *
        parisiTiltFactor Φ φ f μ q m k (Function.update x k y)) (μ k : Measure ℝ) :=
    hint.congr (ae_of_all _ fun y ↦ mul_comm _ _)
  have hpt : ∀ y : ℝ,
      ‖Real.log (parisiTiltFactor Φ φ f μ q m k (Function.update x k y)) *
        parisiTiltFactor Φ φ f μ q m k (Function.update x k y)‖ ≤ M := fun y ↦ by
    have hb := parisiTiltFactor_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k
      (Function.update x k y)
    have hp := parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k
      (Function.update x k y)
    have hl := abs_log_parisiTiltFactor_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k
      (Function.update x k y)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp, mul_comm]
    exact mul_le_mul hb.2 hl (abs_nonneg _) (Real.exp_pos _).le
  let f₀ : ℝ → ℝ := fun y ↦
    Real.log (parisiTiltFactor Φ φ f μ q m k (Function.update x k y)) *
      parisiTiltFactor Φ φ f μ q m k (Function.update x k y)
  calc |∫ y : ℝ, _ ∂(μ k : Measure ℝ)|
      ≤ ∫ y : ℝ, ‖f₀ y‖ ∂(μ k : Measure ℝ) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f₀
    _ ≤ ∫ _ : ℝ, M ∂(μ k : Measure ℝ) := integral_mono hint'.norm (integrable_const M) hpt
    _ = M := by simp

/-- Nonnegativity of `parisiCondEnt ... k x` (as conditional entropy of a probability density). -/
theorem parisiCondEnt_nonneg {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) (k : Fin n) (x : Fin n → ℝ) :
    0 ≤ parisiCondEnt Φ φ f μ q m k x := by
  let g : ℝ → ℝ := fun y ↦ parisiTiltFactor Φ φ f μ q m k (Function.update x k y)
  have hg0 : ∀ y, 0 ≤ g y := fun y ↦
    (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k _).le
  have hg1 : ∫ y : ℝ, g y ∂(μ k : Measure ℝ) = 1 :=
    integral_parisiTiltFactor Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k x
  have hg_meas : Measurable g :=
    (measurable_parisiTiltFactor Φ hφ_meas hf_meas μ q m k).comp
      (measurable_update_pi k |>.comp measurable_prodMk_left)
  have hg_int : Integrable g (μ k : Measure ℝ) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable
      (Real.exp (2 * m k * (|deriv Φ q| * Cφ + Cf))) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (hg0 y)]
        exact (parisiTiltFactor_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k _).2)
  have hglog_int := integrable_tilt_mul_log_tilt Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k x
  have hent := (μ k : Measure ℝ).entropy_nonneg (ae_of_all _ hg0) hg_int hglog_int
  rw [Measure.entropy_def, hg1, Real.log_one, mul_zero, sub_zero] at hent
  rw [parisiCondEnt_apply]
  simpa only [mul_comm (Real.log _)] using hent

end ParisiTiltAndMeasure

/-! ### 3. Backward-Fubini Marginalization and KL Chain Rule -/

section ParisiMarginalsAndKL

private lemma integrable_of_bounded_prod {n : ℕ} (μ : Fin n → ProbabilityMeasure ℝ)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g) {Cg : ℝ} (hg_bdd : ∀ x, |g x| ≤ Cg) :
    Integrable g (prodMeasure μ : Measure (Fin n → ℝ)) :=
  Integrable.of_bound hg_meas.aestronglyMeasurable Cg (ae_of_all _ fun x ↦ hg_bdd x)

private lemma integral_peel_parisiTiltFactor {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) {r : ℕ} (hr : r < n)
    {h : (Fin n → ℝ) → ℝ} (hh_meas : Measurable h) {Ch : ℝ} (hh_bdd : ∀ x, |h x| ≤ Ch)
    (hh_dep : ∀ x x' : Fin n → ℝ, (∀ j : Fin n, j.1 < r → x j = x' j) → h x = h x') :
    ∫ x : Fin n → ℝ, h x * parisiTiltFactor Φ φ f μ q m ⟨r, hr⟩ x
        ∂(prodMeasure μ : Measure (Fin n → ℝ)) =
      ∫ x : Fin n → ℝ, h x ∂(prodMeasure μ : Measure (Fin n → ℝ)) := by
  have ht_meas := measurable_parisiTiltFactor Φ hφ_meas hf_meas μ q m ⟨r, hr⟩
  have ht_bdd := parisiTiltFactor_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos ⟨r, hr⟩
  set B : ℝ := |deriv Φ q| * Cφ + Cf
  set Tmax : ℝ := Real.exp (2 * m ⟨r, hr⟩ * B)
  have hprod_int : Integrable (fun x ↦ h x * parisiTiltFactor Φ φ f μ q m ⟨r, hr⟩ x)
      (prodMeasure μ : Measure (Fin n → ℝ)) := by
    refine Integrable.of_bound (hh_meas.mul ht_meas).aestronglyMeasurable (|Ch| * Tmax)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos
      (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos ⟨r, hr⟩ x)]
    exact mul_le_mul ((hh_bdd x).trans (le_abs_self Ch)) (ht_bdd x).2
      (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos ⟨r, hr⟩ x).le
      (abs_nonneg Ch)
  rw [prodMeasure_toMeasure] at hprod_int ⊢
  rw [← TauCeti.integral_integral_update_pi (fun k ↦ (μ k : Measure ℝ)) ⟨r, hr⟩ hprod_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hupd_eq : ∀ y : ℝ, h (Function.update x ⟨r, hr⟩ y) = h x := fun y ↦
    hh_dep _ x fun j hj ↦ by
      have hjne : j ≠ ⟨r, hr⟩ := fun h ↦ by
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      exact Function.update_of_ne hjne y x
  simp_rw [hupd_eq, integral_const_mul,
    integral_parisiTiltFactor Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos ⟨r, hr⟩ x, mul_one]

/-- Backward-Fubini marginalization: for a bounded measurable `g` depending only on coordinates
`< r`, integrating `g * parisiDensity` w.r.t. `prodMeasure μ` equals integrating
`g * parisiDensityUpTo r` w.r.t. `prodMeasure μ`. -/
theorem integral_mul_parisiDensity_eq_upTo {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) (r : ℕ)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g) {Cg : ℝ} (hg_bdd : ∀ x, |g x| ≤ Cg)
    (hg_dep : ∀ x x' : Fin n → ℝ, (∀ j : Fin n, j.1 < r → x j = x' j) → g x = g x') :
    ∫ x : Fin n → ℝ, g x * parisiDensity Φ φ f μ q m x
        ∂(prodMeasure μ : Measure (Fin n → ℝ)) =
      ∫ x : Fin n → ℝ, g x * parisiDensityUpTo Φ φ f μ q m r x
        ∂(prodMeasure μ : Measure (Fin n → ℝ)) := by
  by_cases hrn : n ≤ r
  · simp_rw [parisiDensityUpTo_of_le Φ φ f μ q m hrn]
  · have hr_lt : r < n := Nat.lt_of_not_le hrn
    have step : ∀ s : ℕ, r ≤ s → s < n →
        ∫ x : Fin n → ℝ, g x * parisiDensityUpTo Φ φ f μ q m (s + 1) x
            ∂(prodMeasure μ : Measure (Fin n → ℝ)) =
          ∫ x : Fin n → ℝ, g x * parisiDensityUpTo Φ φ f μ q m s x
            ∂(prodMeasure μ : Measure (Fin n → ℝ)) := by
      intro s hrs hsn
      have heq : (fun x : Fin n → ℝ ↦ g x * parisiDensityUpTo Φ φ f μ q m (s + 1) x) =
          fun x ↦ (g x * parisiDensityUpTo Φ φ f μ q m s x) *
            parisiTiltFactor Φ φ f μ q m ⟨s, hsn⟩ x := by
        ext x
        rw [parisiDensityUpTo_succ Φ φ f μ q m hsn x, mul_assoc]
      rw [heq]
      obtain ⟨au, bd, hau, hbd⟩ :=
        parisiDensityUpTo_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos s
      refine integral_peel_parisiTiltFactor Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos hsn
        (hg_meas.mul (measurable_parisiDensityUpTo Φ hφ_meas hf_meas μ q m s))
        (Ch := |Cg| * |bd|) (fun x ↦ ?_) (fun x x' hxx' ↦ ?_)
      · rw [abs_mul]
        exact mul_le_mul ((hg_bdd x).trans (le_abs_self Cg))
          (abs_le.mpr ⟨by linarith [hau, (hbd x).1, abs_nonneg bd],
            (hbd x).2.trans (le_abs_self bd)⟩)
          (abs_nonneg _) (abs_nonneg Cg)
      · rw [hg_dep x x' (fun j hj ↦ hxx' j (by omega)),
          parisiDensityUpTo_eq_of_lt_eq Φ φ f μ q m s (x := x) (x' := x') hxx']
    have hind : ∀ d : ℕ, r + d ≤ n →
        ∫ x : Fin n → ℝ, g x * parisiDensityUpTo Φ φ f μ q m (r + d) x
            ∂(prodMeasure μ : Measure (Fin n → ℝ)) =
          ∫ x : Fin n → ℝ, g x * parisiDensityUpTo Φ φ f μ q m r x
            ∂(prodMeasure μ : Measure (Fin n → ℝ)) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, step (r + d) (Nat.le_add_right r d) (by omega)]
        exact ih (by omega)
    have hn_eq : r + (n - r) = n := Nat.add_sub_of_le hr_lt.le
    calc ∫ x, g x * parisiDensity Φ φ f μ q m x ∂(prodMeasure μ : Measure (Fin n → ℝ))
        = ∫ x, g x * parisiDensityUpTo Φ φ f μ q m n x
            ∂(prodMeasure μ : Measure (Fin n → ℝ)) := by
          simp_rw [parisiDensityUpTo_of_le Φ φ f μ q m le_rfl]
      _ = ∫ x, g x * parisiDensityUpTo Φ φ f μ q m (r + (n - r)) x
            ∂(prodMeasure μ : Measure (Fin n → ℝ)) := by rw [hn_eq]
      _ = ∫ x, g x * parisiDensityUpTo Φ φ f μ q m r x
            ∂(prodMeasure μ : Measure (Fin n → ℝ)) := hind (n - r) (by omega)

/-- `parisiMeasure` has total density `1` w.r.t. `prodMeasure μ`, so its underlying measure
equals `(prodMeasure μ).withDensity (ENNReal.ofReal ∘ parisiDensity)` (`\eqref{radon_candid_n}`). -/
theorem parisiMeasure_eq_withDensity {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) :
    (parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) =
      (prodMeasure μ : Measure (Fin n → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (parisiDensity Φ φ f μ q m x)) := by
  obtain ⟨_, b, _, hb⟩ :=
    parisiDensity_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos
  have hd_meas := measurable_parisiDensity Φ hφ_meas hf_meas μ q m
  have hd_int : Integrable (parisiDensity Φ φ f μ q m)
      (prodMeasure μ : Measure (Fin n → ℝ)) :=
    integrable_of_bounded_prod μ hd_meas fun x ↦ by
      rw [abs_of_pos (parisiDensity_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos x)]
      exact (hb x).2
  have hd_one : ∫ x : Fin n → ℝ, parisiDensity Φ φ f μ q m x
      ∂(prodMeasure μ : Measure (Fin n → ℝ)) = 1 := by
    have h := integral_mul_parisiDensity_eq_upTo Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos 0
      (g := fun _ ↦ (1 : ℝ)) measurable_const (Cg := 1) (fun _ ↦ by norm_num)
      (fun _ _ _ ↦ rfl)
    simpa only [one_mul, parisiDensityUpTo_zero, integral_const, probReal_univ, smul_eq_mul,
      mul_one] using h
  have hprob : IsProbabilityMeasure ((prodMeasure μ : Measure (Fin n → ℝ)).withDensity
      (fun x ↦ ENNReal.ofReal (parisiDensity Φ φ f μ q m x))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hd_int
        (ae_of_all _ fun x ↦
          (parisiDensity_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos x).le),
      hd_one, ENNReal.ofReal_one]
  classical
  have hpm : parisiMeasure Φ φ f μ q m =
      ⟨(prodMeasure μ : Measure (Fin n → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (parisiDensity Φ φ f μ q m x)), hprob⟩ := by
    unfold parisiMeasure
    simp only [hprob, ↓reduceDIte]
    exact Subtype.ext rfl
  rw [hpm]
  rfl

/-- Expectation under `parisiMeasure` in terms of `prodMeasure μ` and `parisiDensity`. -/
theorem integral_parisiMeasure_eq_prod {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) (g : (Fin n → ℝ) → ℝ) :
    ∫ x : Fin n → ℝ, g x ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) =
      ∫ x : Fin n → ℝ, g x * parisiDensity Φ φ f μ q m x
        ∂(prodMeasure μ : Measure (Fin n → ℝ)) := by
  rw [parisiMeasure_eq_withDensity Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos]
  have hd_meas := measurable_parisiDensity Φ hφ_meas hf_meas μ q m
  rw [integral_withDensity_eq_integral_toReal_smul hd_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal
    (parisiDensity_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos x).le, mul_comm]

/-- Canonical extension of a prefix vector `z : Fin k → ℝ` to `Fin n → ℝ` by padding with `0`. -/
def parisiPrefixDensity {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    (k : ℕ) (z : Fin k → ℝ) : ℝ :=
  parisiDensityUpTo Φ φ f μ q m k (fun j ↦ if hj : j.1 < k then z ⟨j.1, hj⟩ else 0)

/-- Definitional unfolding of `parisiPrefixDensity`. -/
theorem parisiPrefixDensity_def {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) (k : ℕ) :
    parisiPrefixDensity Φ φ f μ q m k = fun z ↦
      parisiDensityUpTo Φ φ f μ q m k (fun j ↦ if hj : j.1 < k then z ⟨j.1, hj⟩ else 0) := by rfl

/-- Evaluation simp lemma for `parisiPrefixDensity`. -/
@[simp]
theorem parisiPrefixDensity_apply {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    (k : ℕ) (z : Fin k → ℝ) :
    parisiPrefixDensity Φ φ f μ q m k z =
      parisiDensityUpTo Φ φ f μ q m k (fun j ↦ if hj : j.1 < k then z ⟨j.1, hj⟩ else 0) := by rfl

/-- `parisiPrefixDensity` is measurable. -/
theorem measurable_parisiPrefixDensity {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) (k : ℕ) :
    Measurable (parisiPrefixDensity Φ φ f μ q m k) := by
  have hext : Measurable (fun (z : Fin k → ℝ) (j : Fin n) ↦
      if hj : j.1 < k then z ⟨j.1, hj⟩ else 0) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    split_ifs with hj
    · exact measurable_pi_apply (⟨j.1, hj⟩ : Fin k)
    · exact measurable_const
  exact (measurable_parisiDensityUpTo Φ hφ_meas hf_meas μ q m k).comp hext

/-- Composition of `parisiPrefixDensity` with `prefixProj` recovers `parisiDensityUpTo`. -/
theorem parisiPrefixDensity_comp_prefixProj {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    {k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) :
    parisiPrefixDensity Φ φ f μ q m k (prefixProj k hk x) =
      parisiDensityUpTo Φ φ f μ q m k x := by
  rw [parisiPrefixDensity_apply]
  refine parisiDensityUpTo_eq_of_lt_eq Φ φ f μ q m k fun j hj ↦ ?_
  simp only [hj, ↓reduceDIte, prefixProj_apply]
  rfl

/-- Exact Radon–Nikodym density of the `k`-th prefix marginal `G^(k)` of `parisiMeasure` w.r.t.
`prodMeasure μ` marginal `μ^(k)` (`main.tex:480-495`). -/
theorem prefixMarginal_parisiMeasure_eq_withDensity {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) {k : ℕ} (hk : k ≤ n) :
    (prefixMarginal k hk (parisiMeasure Φ φ f μ q m) : Measure (Fin k → ℝ)) =
      (prefixMarginal k hk (prodMeasure μ) : Measure (Fin k → ℝ)).withDensity
        (fun z ↦ ENNReal.ofReal (parisiPrefixDensity Φ φ f μ q m k z)) := by
  ext s hs
  rw [prefixMarginal_toMeasure, Measure.map_apply (measurable_prefixProj k hk) hs,
    parisiMeasure_eq_withDensity Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos,
    withDensity_apply _ (measurable_prefixProj k hk hs),
    withDensity_apply _ hs,
    prefixMarginal_toMeasure,
    Measure.restrict_map (measurable_prefixProj k hk) hs,
    lintegral_map (measurable_parisiPrefixDensity Φ hφ_meas hf_meas μ q m k).ennreal_ofReal
      (measurable_prefixProj k hk)]
  · obtain ⟨ad, bd, had, hbd⟩ :=
      parisiDensity_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos
    obtain ⟨au, bdu, hau, hbdu⟩ :=
      parisiDensityUpTo_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k
    let g : (Fin n → ℝ) → ℝ := fun x ↦ s.indicator (fun _ ↦ (1 : ℝ)) (prefixProj k hk x)
    have hg_meas : Measurable g :=
      (measurable_const.indicator hs).comp (measurable_prefixProj k hk)
    have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (prefixProj k hk x)
    have hg_bdd : ∀ x, |g x| ≤ 1 := fun x ↦ by
      dsimp only [g]
      by_cases hx : prefixProj k hk x ∈ s <;> simp [hx]
    have hg_dep : ∀ x x' : Fin n → ℝ, (∀ j : Fin n, j.1 < k → x j = x' j) → g x = g x' := by
      intro x x' hxx'
      have hproj : prefixProj k hk x = prefixProj k hk x' := by
        ext j
        simp only [prefixProj_apply]
        exact hxx' (Fin.castLE hk j) j.isLt
      simp [g, hproj]
    have hint_eq := integral_mul_parisiDensity_eq_upTo Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q
      hm_pos k hg_meas hg_bdd hg_dep
    have hL_nonneg : ∀ x, 0 ≤ g x * parisiDensity Φ φ f μ q m x := fun x ↦
      mul_nonneg (hg_nonneg x) (had.le.trans (hbd x).1)
    have hR_nonneg : ∀ x, 0 ≤ g x * parisiDensityUpTo Φ φ f μ q m k x := fun x ↦
      mul_nonneg (hg_nonneg x) (hau.le.trans (hbdu x).1)
    have hL_int : Integrable (fun x ↦ g x * parisiDensity Φ φ f μ q m x)
        (prodMeasure μ : Measure (Fin n → ℝ)) := by
      refine integrable_of_bounded_prod μ
        (hg_meas.mul (measurable_parisiDensity Φ hφ_meas hf_meas μ q m)) (Cg := bd) fun x ↦ ?_
      rw [abs_of_nonneg (hL_nonneg x)]
      calc g x * parisiDensity Φ φ f μ q m x
          ≤ 1 * bd := mul_le_mul (by rw [← abs_of_nonneg (hg_nonneg x)]; exact hg_bdd x)
            (hbd x).2 (had.le.trans (hbd x).1) zero_le_one
        _ = bd := one_mul bd
    have hR_int : Integrable (fun x ↦ g x * parisiDensityUpTo Φ φ f μ q m k x)
        (prodMeasure μ : Measure (Fin n → ℝ)) := by
      refine integrable_of_bounded_prod μ
        (hg_meas.mul (measurable_parisiDensityUpTo Φ hφ_meas hf_meas μ q m k))
        (Cg := bdu) fun x ↦ ?_
      rw [abs_of_nonneg (hR_nonneg x)]
      calc g x * parisiDensityUpTo Φ φ f μ q m k x
          ≤ 1 * bdu := mul_le_mul (by rw [← abs_of_nonneg (hg_nonneg x)]; exact hg_bdd x)
            (hbdu x).2 (hau.le.trans (hbdu x).1) zero_le_one
        _ = bdu := one_mul bdu
    have hofReal := congrArg ENNReal.ofReal hint_eq
    rw [ofReal_integral_eq_lintegral_ofReal hL_int (ae_of_all _ hL_nonneg),
      ofReal_integral_eq_lintegral_ofReal hR_int (ae_of_all _ hR_nonneg)] at hofReal
    have hlhs_eq : (∫⁻ x in prefixProj k hk ⁻¹' s,
        ENNReal.ofReal (parisiDensity Φ φ f μ q m x) ∂(prodMeasure μ : Measure (Fin n → ℝ))) =
        ∫⁻ x, ENNReal.ofReal (g x * parisiDensity Φ φ f μ q m x)
          ∂(prodMeasure μ : Measure (Fin n → ℝ)) := by
      rw [← lintegral_indicator (measurable_prefixProj k hk hs)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : prefixProj k hk x ∈ s
      · simp [g, hx]
      · simp [g, hx]
    have hrhs_eq : (∫⁻ x in prefixProj k hk ⁻¹' s,
        ENNReal.ofReal (parisiPrefixDensity Φ φ f μ q m k (prefixProj k hk x))
          ∂(prodMeasure μ : Measure (Fin n → ℝ))) =
        ∫⁻ x, ENNReal.ofReal (g x * parisiDensityUpTo Φ φ f μ q m k x)
          ∂(prodMeasure μ : Measure (Fin n → ℝ)) := by
      rw [← lintegral_indicator (measurable_prefixProj k hk hs)]
      refine lintegral_congr fun x ↦ ?_
      have hcomp := parisiPrefixDensity_comp_prefixProj Φ φ f μ q m hk x
      by_cases hx : prefixProj k hk x ∈ s
      · have hxp : x ∈ prefixProj k hk ⁻¹' s := hx
        rw [Set.indicator_of_mem hxp, hcomp]
        dsimp only [g]
        rw [Set.indicator_of_mem hx, one_mul]
      · have hxp : x ∉ prefixProj k hk ⁻¹' s := hx
        rw [Set.indicator_of_notMem hxp]
        dsimp only [g]
        rw [Set.indicator_of_notMem hx, zero_mul, ENNReal.ofReal_zero]
    rw [hlhs_eq, hrhs_eq, hofReal]

private lemma klDiv_prefixMarginal_parisiMeasure_eq_ofReal_entropy {n : ℕ} (Φ : ℝ → ℝ)
    {φ f : (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) {k : ℕ} (hk : k ≤ n) :
    klDiv (prefixMarginal k hk (parisiMeasure Φ φ f μ q m) : Measure (Fin k → ℝ))
        (prefixMarginal k hk (prodMeasure μ) : Measure (Fin k → ℝ)) =
      ENNReal.ofReal ((prefixMarginal k hk (prodMeasure μ) : Measure (Fin k → ℝ)).entropy
        (parisiPrefixDensity Φ φ f μ q m k)) ∧
      0 ≤ (prefixMarginal k hk (prodMeasure μ) : Measure (Fin k → ℝ)).entropy
        (parisiPrefixDensity Φ φ f μ q m k) ∧
      ∫ z : Fin k → ℝ, parisiPrefixDensity Φ φ f μ q m k z
        ∂(prefixMarginal k hk (prodMeasure μ) : Measure (Fin k → ℝ)) = 1 := by
  let μk : Measure (Fin k → ℝ) := (prefixMarginal k hk (prodMeasure μ) : Measure (Fin k → ℝ))
  let D : (Fin k → ℝ) → ℝ := parisiPrefixDensity Φ φ f μ q m k
  have hD_meas : Measurable D := measurable_parisiPrefixDensity Φ hφ_meas hf_meas μ q m k
  obtain ⟨au, bu, hau, hbu⟩ :=
    parisiDensityUpTo_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k
  have hD_pos : ∀ z, au ≤ D z ∧ D z ≤ bu := fun z ↦ hbu _
  have hbu0 : 0 ≤ bu := le_trans (hau.le.trans (hD_pos 0).1) (hD_pos 0).2
  have hD_int : Integrable D μk := Integrable.of_bound hD_meas.aestronglyMeasurable bu
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (hau.le.trans (hD_pos z).1)]
      exact (hD_pos z).2)
  have hDlog_int : Integrable (fun z ↦ D z * Real.log (D z)) μk := by
    have hlog_bdd : ∀ z, |Real.log (D z)| ≤ max |Real.log au| |Real.log bu| := fun z ↦ by
      refine abs_le.mpr ⟨?_, ?_⟩
      · calc -(max |Real.log au| |Real.log bu|) ≤ -|Real.log au| := neg_le_neg (le_max_left _ _)
          _ ≤ Real.log au := neg_abs_le _
          _ ≤ Real.log (D z) := Real.log_le_log hau (hD_pos z).1
      · calc Real.log (D z) ≤ Real.log bu :=
              Real.log_le_log (hau.trans_le (hD_pos z).1) (hD_pos z).2
          _ ≤ |Real.log bu| := le_abs_self _
          _ ≤ max |Real.log au| |Real.log bu| := le_max_right _ _
    refine Integrable.of_bound (hD_meas.mul (Real.measurable_log.comp hD_meas)).aestronglyMeasurable
      (bu * max |Real.log au| |Real.log bu|) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hau.le.trans (hD_pos z).1)]
    exact mul_le_mul (hD_pos z).2 (hlog_bdd z) (abs_nonneg _) hbu0
  have hD_one : ∫ z : Fin k → ℝ, D z ∂μk = 1 := by
    have hprob :
        (prefixMarginal k hk (parisiMeasure Φ φ f μ q m) : Measure (Fin k → ℝ)) Set.univ = 1 :=
      measure_univ
    rw [prefixMarginal_parisiMeasure_eq_withDensity Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos hk,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
    change ∫⁻ z : Fin k → ℝ, ENNReal.ofReal (D z) ∂μk = 1 at hprob
    rw [← ofReal_integral_eq_lintegral_ofReal hD_int
      (ae_of_all _ fun z ↦ hau.le.trans (hD_pos z).1)] at hprob
    have hnonneg : 0 ≤ ∫ z, D z ∂μk := integral_nonneg fun z ↦ hau.le.trans (hD_pos z).1
    simpa only [ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_one] using
      congrArg ENNReal.toReal hprob
  refine ⟨?_, μk.entropy_nonneg (ae_of_all _ fun z ↦ hau.le.trans (hD_pos z).1) hD_int hDlog_int,
    hD_one⟩
  rw [prefixMarginal_parisiMeasure_eq_withDensity Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos hk]
  exact Measure.klDiv_withDensity_eq_ofReal_entropy
    (ae_of_all _ fun z ↦ hau.le.trans (hD_pos z).1) hD_int hDlog_int hD_one

/-- Finiteness of
`klDiv (prefixMarginal k hk (parisiMeasure ...)) (prefixMarginal k hk (prodMeasure μ))`. -/
theorem klDiv_prefixMarginal_parisiMeasure_ne_top {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) {k : ℕ} (hk : k ≤ n) :
    klDiv (prefixMarginal k hk (parisiMeasure Φ φ f μ q m) : Measure (Fin k → ℝ))
      (prefixMarginal k hk (prodMeasure μ) : Measure (Fin k → ℝ)) ≠ ⊤ := by
  rw [(klDiv_prefixMarginal_parisiMeasure_eq_ofReal_entropy Φ hφ_meas hf_meas hφ_bdd hf_bdd
    μ q hm_pos hk).1]
  exact ENNReal.ofReal_ne_top

/-- Explicit prefix KL divergence formula for `parisiMeasure` (`main.tex:498-543`):
`klDiv (G^(k) | μ^(k)).toReal = ∑ j < k, m_j * (E_G[P_{j+1}] - E_G[P_j])`. -/
theorem toReal_klDiv_prefixMarginal_parisiMeasure {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) {k : ℕ} (hk : k ≤ n) :
    (klDiv (prefixMarginal k hk (parisiMeasure Φ φ f μ q m) : Measure (Fin k → ℝ))
        (prefixMarginal k hk (prodMeasure μ) : Measure (Fin k → ℝ))).toReal =
      ∑ j : Fin k, m ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ *
        (∫ x : Fin n → ℝ, parisiAux Φ φ f μ q m (j.1 + 1) x
            ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) -
          ∫ x : Fin n → ℝ, parisiAux Φ φ f μ q m j.1 x
            ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ))) := by
  let μk : Measure (Fin k → ℝ) := (prefixMarginal k hk (prodMeasure μ) : Measure (Fin k → ℝ))
  let D : (Fin k → ℝ) → ℝ := parisiPrefixDensity Φ φ f μ q m k
  have hD_meas : Measurable D := measurable_parisiPrefixDensity Φ hφ_meas hf_meas μ q m k
  obtain ⟨au, bu, hau, hbu⟩ :=
    parisiDensityUpTo_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k
  obtain ⟨hkl_eq, hent_nonneg, hD_one⟩ :=
    klDiv_prefixMarginal_parisiMeasure_eq_ofReal_entropy Φ hφ_meas hf_meas hφ_bdd hf_bdd
      μ q hm_pos hk
  rw [hkl_eq, ENNReal.toReal_ofReal hent_nonneg, Measure.entropy_def, hD_one, Real.log_one,
    mul_zero, sub_zero]
  have hmap : ∫ z : Fin k → ℝ, D z * Real.log (D z) ∂μk =
      ∫ x : Fin n → ℝ, parisiDensityUpTo Φ φ f μ q m k x *
          Real.log (parisiDensityUpTo Φ φ f μ q m k x)
        ∂(prodMeasure μ : Measure (Fin n → ℝ)) := by
    dsimp only [μk]
    rw [prefixMarginal_toMeasure,
      integral_map (f := fun z ↦ D z * Real.log (D z)) (measurable_prefixProj k hk).aemeasurable
        (hD_meas.mul (Real.measurable_log.comp hD_meas)).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [D]
    rw [parisiPrefixDensity_comp_prefixProj Φ φ f μ q m hk x]
  rw [hmap]
  have hlog_dep : ∀ x x' : Fin n → ℝ, (∀ j : Fin n, j.1 < k → x j = x' j) →
      Real.log (parisiDensityUpTo Φ φ f μ q m k x) =
        Real.log (parisiDensityUpTo Φ φ f μ q m k x') := fun x x' hxx' ↦
    congrArg Real.log (parisiDensityUpTo_eq_of_lt_eq Φ φ f μ q m k hxx')
  have hlog_bdd : ∀ x, |Real.log (parisiDensityUpTo Φ φ f μ q m k x)| ≤
      max |Real.log au| |Real.log bu| := fun x ↦ by
    refine abs_le.mpr ⟨?_, ?_⟩
    · calc -(max |Real.log au| |Real.log bu|) ≤ -|Real.log au| := neg_le_neg (le_max_left _ _)
        _ ≤ Real.log au := neg_abs_le _
        _ ≤ Real.log (parisiDensityUpTo Φ φ f μ q m k x) := Real.log_le_log hau (hbu x).1
    · calc Real.log (parisiDensityUpTo Φ φ f μ q m k x) ≤ Real.log bu :=
            Real.log_le_log (hau.trans_le (hbu x).1) (hbu x).2
        _ ≤ |Real.log bu| := le_abs_self _
        _ ≤ max |Real.log au| |Real.log bu| := le_max_right _ _
  have hlog_meas : Measurable fun x ↦ Real.log (parisiDensityUpTo Φ φ f μ q m k x) :=
    Real.measurable_log.comp (measurable_parisiDensityUpTo Φ hφ_meas hf_meas μ q m k)
  have heq_comm : (∫ x, parisiDensityUpTo Φ φ f μ q m k x *
      Real.log (parisiDensityUpTo Φ φ f μ q m k x) ∂(prodMeasure μ : Measure (Fin n → ℝ))) =
      ∫ x, Real.log (parisiDensityUpTo Φ φ f μ q m k x) *
        parisiDensityUpTo Φ φ f μ q m k x ∂(prodMeasure μ : Measure (Fin n → ℝ)) :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  rw [heq_comm,
    ← integral_mul_parisiDensity_eq_upTo Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k
      hlog_meas hlog_bdd hlog_dep,
    ← integral_parisiMeasure_eq_prod Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos]
  have hsum_log : ∀ x : Fin n → ℝ,
      Real.log (parisiDensityUpTo Φ φ f μ q m k x) =
        ∑ j : Fin k, m ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ *
          (parisiAux Φ φ f μ q m (j.1 + 1) x - parisiAux Φ φ f μ q m j.1 x) := by
    intro x
    rw [parisiDensityUpTo_apply, Real.log_prod]
    · have heq_sum :
          (∑ i : Fin n, Real.log (if i.1 < k then parisiTiltFactor Φ φ f μ q m i x else 1)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k),
            Real.log (parisiTiltFactor Φ φ f μ q m i x) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      rw [heq_sum]
      refine Finset.sum_bij (fun (i : Fin n) hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
      · intro j _; exact ⟨⟨j.1, lt_of_lt_of_le j.isLt hk⟩, by simp [j.isLt], rfl⟩
      · intro i _
        rw [parisiTiltFactor_eq_exp Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos i x, Real.log_exp]
    · intro i _
      split_ifs
      · exact (parisiTiltFactor_pos Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos i x).ne'
      · exact one_ne_zero
  simp_rw [hsum_log]
  set B : ℝ := |deriv Φ q| * Cφ + Cf
  have hint_j : ∀ j : Fin k, Integrable (fun x : Fin n → ℝ ↦
      m ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ *
        (parisiAux Φ φ f μ q m (j.1 + 1) x - parisiAux Φ φ f μ q m j.1 x))
      (parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) := by
    intro j
    have hm1 := measurable_parisiAux Φ hφ_meas hf_meas μ q m (j.1 + 1)
    have hm0 := measurable_parisiAux Φ hφ_meas hf_meas μ q m j.1
    refine Integrable.of_bound ((hm1.sub hm0).const_mul _).aestronglyMeasurable
      (2 * m ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ * B) (ae_of_all _ fun x ↦ ?_)
    have h1 := abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos (j.1 + 1) x
    have h0 := abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos j.1 x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hm_pos _)]
    have hsub : |parisiAux Φ φ f μ q m (j.1 + 1) x - parisiAux Φ φ f μ q m j.1 x| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith)
    nlinarith [hm_pos ⟨j.1, lt_of_lt_of_le j.isLt hk⟩]
  rw [integral_finsetSum _ fun j _ ↦ hint_j j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hint1 : Integrable (parisiAux Φ φ f μ q m (j.1 + 1))
      (parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) :=
    Integrable.of_bound
      (measurable_parisiAux Φ hφ_meas hf_meas μ q m (j.1 + 1)).aestronglyMeasurable B
      (ae_of_all _ fun x ↦
        abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos (j.1 + 1) x)
  have hint0 : Integrable (parisiAux Φ φ f μ q m j.1)
      (parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) :=
    Integrable.of_bound (measurable_parisiAux Φ hφ_meas hf_meas μ q m j.1).aestronglyMeasurable
      B (ae_of_all _ fun x ↦ abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos j.1 x)
  rw [integral_const_mul, integral_sub hint1 hint0]

/-- Expectation of conditional entropy `parisiCondEnt ... k` under `parisiMeasure` equals
`m k * (E_G[P_{k+1}] - E_G[P_k])` (`main.tex:541`, `\eqref{chain_rule_G}`). -/
theorem integral_parisiCondEnt {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) (k : Fin n) :
    ∫ x : Fin n → ℝ, parisiCondEnt Φ φ f μ q m k x
        ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) =
      m k * (∫ x : Fin n → ℝ, parisiAux Φ φ f μ q m (k.1 + 1) x
          ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) -
        ∫ x : Fin n → ℝ, parisiAux Φ φ f μ q m k.1 x
          ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ))) := by
  obtain ⟨Cce, hCce⟩ := parisiCondEnt_bdd Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k
  have hce_meas := measurable_parisiCondEnt Φ hφ_meas hf_meas μ q m k
  have hce_dep : ∀ x x' : Fin n → ℝ, (∀ j : Fin n, j.1 < k.1 → x j = x' j) →
      parisiCondEnt Φ φ f μ q m k x = parisiCondEnt Φ φ f μ q m k x' :=
    fun x x' hxx' ↦ parisiCondEnt_eq_of_lt_eq Φ φ f μ q m k hxx'
  rw [integral_parisiMeasure_eq_prod Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos
      (parisiCondEnt Φ φ f μ q m k),
    integral_mul_parisiDensity_eq_upTo Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k.1
      hce_meas hCce hce_dep]
  set B : ℝ := |deriv Φ q| * Cφ + Cf
  set Lmax : ℝ := 2 * m k * B
  let L : (Fin n → ℝ) → ℝ := fun x ↦ Real.log (parisiTiltFactor Φ φ f μ q m k x)
  have hL_meas : Measurable L :=
    Real.measurable_log.comp (measurable_parisiTiltFactor Φ hφ_meas hf_meas μ q m k)
  have hL_bdd : ∀ x, |L x| ≤ Lmax := fun x ↦
    abs_log_parisiTiltFactor_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k x
  have hL_dep : ∀ x x' : Fin n → ℝ, (∀ j : Fin n, j.1 < k.1 + 1 → x j = x' j) → L x = L x' :=
    fun x x' hxx' ↦ congrArg Real.log (parisiTiltFactor_eq_of_lt_eq Φ φ f μ q m k hxx')
  let F : (Fin n → ℝ) → ℝ := fun x ↦ L x * parisiDensityUpTo Φ φ f μ q m (k.1 + 1) x
  have hF_meas : Measurable F :=
    hL_meas.mul (measurable_parisiDensityUpTo Φ hφ_meas hf_meas μ q m (k.1 + 1))
  have hF_int : Integrable F (prodMeasure μ : Measure (Fin n → ℝ)) := by
    obtain ⟨au1, bdu1, hau1, hbdu1⟩ :=
      parisiDensityUpTo_bounds Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos (k.1 + 1)
    refine integrable_of_bounded_prod μ hF_meas (Cg := |Lmax| * |bdu1|) fun x ↦ ?_
    rw [abs_mul]
    have hnonneg : 0 ≤ parisiDensityUpTo Φ φ f μ q m (k.1 + 1) x := hau1.le.trans (hbdu1 x).1
    exact mul_le_mul ((hL_bdd x).trans (le_abs_self Lmax))
      ((abs_of_nonneg hnonneg).trans_le ((hbdu1 x).2.trans (le_abs_self bdu1)))
      (abs_nonneg _) (abs_nonneg Lmax)
  have hinner : (fun x : Fin n → ℝ ↦
      parisiCondEnt Φ φ f μ q m k x * parisiDensityUpTo Φ φ f μ q m k.1 x) =
      fun x ↦ ∫ y : ℝ, F (Function.update x k y) ∂(μ k : Measure ℝ) := by
    ext x
    rw [parisiCondEnt_apply, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hdu : parisiDensityUpTo Φ φ f μ q m k.1 (Function.update x k y) =
        parisiDensityUpTo Φ φ f μ q m k.1 x :=
      parisiDensityUpTo_eq_of_lt_eq Φ φ f μ q m k.1 fun j hj ↦ by
        have hjne : j ≠ k := fun h ↦ by
          have hv := congrArg Fin.val h
          omega
        exact Function.update_of_ne hjne y x
    dsimp only [F, L]
    rw [parisiDensityUpTo_succ Φ φ f μ q m k.isLt (Function.update x k y), hdu]
    ring
  rw [prodMeasure_toMeasure] at hF_int
  rw [hinner, prodMeasure_toMeasure,
    TauCeti.integral_integral_update_pi (fun j ↦ (μ j : Measure ℝ)) k hF_int,
    ← prodMeasure_toMeasure]
  change ∫ x, L x * parisiDensityUpTo Φ φ f μ q m (k.1 + 1) x
      ∂(prodMeasure μ : Measure (Fin n → ℝ)) = _
  rw [← integral_mul_parisiDensity_eq_upTo Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos (k.1 + 1)
      hL_meas hL_bdd hL_dep,
    ← integral_parisiMeasure_eq_prod Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos]
  have hL_eq : L = fun x ↦ m k * (parisiAux Φ φ f μ q m (k.1 + 1) x -
      parisiAux Φ φ f μ q m k.1 x) := by
    ext x
    dsimp only [L]
    rw [parisiTiltFactor_eq_exp Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k x, Real.log_exp]
  have hint1 : Integrable (parisiAux Φ φ f μ q m (k.1 + 1))
      (parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) :=
    Integrable.of_bound
      (measurable_parisiAux Φ hφ_meas hf_meas μ q m (k.1 + 1)).aestronglyMeasurable B
      (ae_of_all _ fun x ↦
        abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos (k.1 + 1) x)
  have hint0 : Integrable (parisiAux Φ φ f μ q m k.1)
      (parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) :=
    Integrable.of_bound (measurable_parisiAux Φ hφ_meas hf_meas μ q m k.1).aestronglyMeasurable
      B (ae_of_all _ fun x ↦ abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k.1 x)
  rw [hL_eq, integral_const_mul, integral_sub hint1 hint0]

/-- Step increment of prefix KL divergence of `parisiMeasure` equals the expected conditional
entropy `E_G[parisiCondEnt ... k]` (`main.tex:541`, `\eqref{chain_rule_G}`). -/
theorem toReal_klDiv_prefixMarginal_succ_sub {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) (k : Fin n) :
    (klDiv (prefixMarginal (k.1 + 1) k.isLt (parisiMeasure Φ φ f μ q m) :
          Measure (Fin (k.1 + 1) → ℝ))
        (prefixMarginal (k.1 + 1) k.isLt (prodMeasure μ) :
          Measure (Fin (k.1 + 1) → ℝ))).toReal -
      (klDiv (prefixMarginal k.1 k.isLt.le (parisiMeasure Φ φ f μ q m) :
          Measure (Fin k.1 → ℝ))
        (prefixMarginal k.1 k.isLt.le (prodMeasure μ) :
          Measure (Fin k.1 → ℝ))).toReal =
      ∫ x : Fin n → ℝ, parisiCondEnt Φ φ f μ q m k x
        ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) := by
  rw [toReal_klDiv_prefixMarginal_parisiMeasure Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k.isLt,
    toReal_klDiv_prefixMarginal_parisiMeasure Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos
      k.isLt.le,
    integral_parisiCondEnt Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k,
    Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, add_sub_cancel_left]

/-- At level `1`, the first-coordinate KL divergence of `parisiMeasure` equals `parisiCondEnt`
at coordinate `0` (`main.tex:498`, `\eqref{relation_H_HG}`). -/
theorem toReal_klDiv_prefixMarginal_one {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) (hn : 0 < n) :
    (klDiv (prefixMarginal 1 hn (parisiMeasure Φ φ f μ q m) : Measure (Fin 1 → ℝ))
        (prefixMarginal 1 hn (prodMeasure μ) : Measure (Fin 1 → ℝ))).toReal =
      parisiCondEnt Φ φ f μ q m ⟨0, hn⟩ 0 := by
  rw [toReal_klDiv_prefixMarginal_parisiMeasure Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos hn,
    Fin.sum_univ_one]
  have h1 := integral_parisiCondEnt Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos ⟨0, hn⟩
  have hconst : (fun x : Fin n → ℝ ↦ parisiCondEnt Φ φ f μ q m ⟨0, hn⟩ x) =
      fun _ ↦ parisiCondEnt Φ φ f μ q m ⟨0, hn⟩ 0 := funext fun x ↦
    parisiCondEnt_eq_of_lt_eq Φ φ f μ q m ⟨0, hn⟩ fun _ hj ↦ absurd hj (Nat.not_lt_zero _)
  rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  exact h1.symm

end ParisiMarginalsAndKL

end Papers.arxiv_2401_13507
