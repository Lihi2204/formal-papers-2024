module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin W Cripps, "The Asymptotic Cost of
   Complexity", arXiv:2408.14949 (v1), https://arxiv.org/abs/2408.14949. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14949.Model

import PaperLib.InformationTheory.Renyi.Hellinger
import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Chernoff Exponents and Finite-State Minimax Rates

Formalizes the Hellinger integral, Chernoff information, pairwise Chernoff exponents, and the
exponential finite-state minimax rate characterization (Proposition 1) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_14949.hellingerIntegralDensity`, `Papers.arxiv_2408_14949.chernoffInfo`,
  `Papers.arxiv_2408_14949.chernoffExponent`, `Papers.arxiv_2408_14949.maxChernoffExponent`:
  Chernoff information and off-diagonal Chernoff exponent.
* `Papers.arxiv_2408_14949.proposition_1_param`, `Papers.arxiv_2408_14949.proposition_1_set`:
  exponential minimax learning efficiency rates for finite families of bounded densities.

## Source correspondence

From Martin W. Cripps, *"The Asymptotic Cost of Complexity"*, `arXiv:2408.14949v1`:

* Section 3 Chernoff exponent (lines 325–332) & Proposition 1 (`\label{msfii}`, lines 336–345,
  Appendix Section A.1, lines 858–940): `hellingerIntegralDensity`, `chernoffInfo`,
  `chernoffExponent`, `maxChernoffExponent`, `proposition_1_param`, `proposition_1_set`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2408_14949

section MinimaxRiskAndEfficiency

/-! ### Chernoff exponent and Proposition 1 -/

/-- The Hellinger integral `∫ p(x)^κ q(x)^(1 - κ) dν` of order `κ` between two bounded
densities. -/
@[expose]
noncomputable def hellingerIntegralDensity {a b M : ℝ} (p q : BoundedDensity a b M)
    (κ : ℝ) : ℝ :=
  ∫ x : Set.Icc a b, p x ^ κ * q x ^ (1 - κ) ∂(intervalLebesgue a b)

/-- Definitional unfolding of `hellingerIntegralDensity`. -/
theorem hellingerIntegralDensity_def {a b M : ℝ} (p q : BoundedDensity a b M) (κ : ℝ) :
    hellingerIntegralDensity p q κ =
      ∫ x : Set.Icc a b, p x ^ κ * q x ^ (1 - κ) ∂(intervalLebesgue a b) := rfl

/-- The Chernoff information `inf_{κ ∈ [0, 1]} ∫ p(x)^κ q(x)^(1 - κ) dν` between two bounded
densities. -/
@[expose]
noncomputable def chernoffInfo {a b M : ℝ} (p q : BoundedDensity a b M) : ℝ :=
  sInf ((hellingerIntegralDensity p q) '' Set.Icc 0 1)

/-- Definitional unfolding of `chernoffInfo`. -/
theorem chernoffInfo_def {a b M : ℝ} (p q : BoundedDensity a b M) :
    chernoffInfo p q = sInf ((hellingerIntegralDensity p q) '' Set.Icc 0 1) := rfl

/-- The Chernoff exponent `λ(p, q) = log (inf_{κ ∈ [0, 1]} ∫ p(x)^κ q(x)^(1 - κ) dν)`. -/
@[expose]
noncomputable def chernoffExponent {a b M : ℝ} (p q : BoundedDensity a b M) : ℝ :=
  Real.log (chernoffInfo p q)

/-- Definitional unfolding of `chernoffExponent`. -/
theorem chernoffExponent_def {a b M : ℝ} (p q : BoundedDensity a b M) :
    chernoffExponent p q = Real.log (chernoffInfo p q) := rfl

/-- Maximum off-diagonal Chernoff exponent `λ* = max_{i ≠ j} λ_{ij}` over a finite family of
`n ≥ 2` bounded densities. -/
@[expose]
noncomputable def maxChernoffExponent {a b M : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → BoundedDensity a b M) : ℝ :=
  (Finset.univ.filter (fun ij : Fin n × Fin n ↦ ij.1 ≠ ij.2)).sup'
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
    (fun ij ↦ chernoffExponent (p ij.1) (p ij.2))

/-- Definitional unfolding of `maxChernoffExponent`. -/
theorem maxChernoffExponent_def {a b M : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → BoundedDensity a b M) :
    maxChernoffExponent hn p =
      (Finset.univ.filter (fun ij : Fin n × Fin n ↦ ij.1 ≠ ij.2)).sup'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
        (fun ij ↦ chernoffExponent (p ij.1) (p ij.2)) := rfl

private lemma hellingerIntegralDensity_nonneg {a b M : ℝ} (hab : a < b)
    (p q : BoundedDensity a b M) (κ : ℝ) : 0 ≤ hellingerIntegralDensity p q κ :=
  integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (p.nonneg hab x) κ)
    (Real.rpow_nonneg (q.nonneg hab x) (1 - κ))

private lemma rpow_mul_rpow_bounds {a b M : ℝ} (hab : a < b) (p q : BoundedDensity a b M)
    {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) (x : Set.Icc a b) :
    M⁻¹ ≤ p x ^ κ * q x ^ (1 - κ) ∧ p x ^ κ * q x ^ (1 - κ) ≤ M := by
  have hM : 0 < M := p.pos_M hab; have hMinv : 0 < M⁻¹ := inv_pos.mpr hM
  have h1κ : 0 ≤ 1 - κ := sub_nonneg.mpr hκ.2; have hadd : κ + (1 - κ) = 1 := add_sub_cancel κ 1
  constructor
  · calc M⁻¹ = (M⁻¹) ^ (κ + (1 - κ)) := by rw [hadd, Real.rpow_one]
      _ = (M⁻¹) ^ κ * (M⁻¹) ^ (1 - κ) := Real.rpow_add hMinv κ (1 - κ)
      _ ≤ p x ^ κ * q x ^ (1 - κ) :=
        mul_le_mul (Real.rpow_le_rpow hMinv.le (p.lower_bound_coe x) hκ.1)
          (Real.rpow_le_rpow hMinv.le (q.lower_bound_coe x) h1κ)
          (Real.rpow_nonneg hMinv.le _) (Real.rpow_nonneg (p.nonneg hab x) _)
  · calc p x ^ κ * q x ^ (1 - κ)
        ≤ M ^ κ * M ^ (1 - κ) :=
          mul_le_mul (Real.rpow_le_rpow (p.nonneg hab x) (p.upper_bound_coe x) hκ.1)
            (Real.rpow_le_rpow (q.nonneg hab x) (q.upper_bound_coe x) h1κ)
            (Real.rpow_nonneg (q.nonneg hab x) _) (Real.rpow_nonneg hM.le _)
      _ = M ^ (κ + (1 - κ)) := (Real.rpow_add hM κ (1 - κ)).symm
      _ = M := by rw [hadd, Real.rpow_one]

private lemma integrable_rpow_mul_rpow {a b M : ℝ} (hab : a < b) (p q : BoundedDensity a b M)
    {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : Set.Icc a b ↦ p x ^ κ * q x ^ (1 - κ)) (intervalLebesgue a b) := by
  have hM : 0 < M := p.pos_M hab
  refine (integrable_const M).mono'
    ((p.measurable_toFun.pow_const κ).mul
      (q.measurable_toFun.pow_const (1 - κ))).aestronglyMeasurable ?_
  filter_upwards with x; have hbd := rpow_mul_rpow_bounds hab p q hκ x
  rw [Real.norm_of_nonneg ((inv_pos.mpr hM).le.trans hbd.1)]; exact hbd.2

private lemma hellingerIntegralDensity_half {a b M : ℝ} (hab : a < b)
    (p q : BoundedDensity a b M) :
    hellingerIntegralDensity p q (1 / 2) = 1 - hellingerSqDensity p q / 2 := by
  rw [hellingerSqDensity_eq_two_sub hab p q, hellingerIntegralDensity_def]
  have hcongr : (fun x : Set.Icc a b ↦ p x ^ (1 / 2 : ℝ) * q x ^ (1 - (1 / 2 : ℝ))) =
      fun x ↦ Real.sqrt (p x * q x) := by
    ext x; have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h12, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (p.nonneg hab x)]
  rw [hcongr]; ring

private lemma chernoffInfo_pos {a b M : ℝ} (hab : a < b) (p q : BoundedDensity a b M) :
    0 < chernoffInfo p q := by
  let ν₀ := intervalLebesgue a b
  have hν_pos : 0 < ν₀.real Set.univ := by
    rw [intervalLebesgue_real_univ_of_le hab.le]; exact sub_pos.mpr hab
  refine (mul_pos (inv_pos.mpr (p.pos_M hab)) hν_pos).trans_le ?_
  rw [chernoffInfo_def]
  refine le_csInf ⟨hellingerIntegralDensity p q (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
  rintro _ ⟨κ, hκ, rfl⟩
  calc M⁻¹ * ν₀.real Set.univ = ∫ _, M⁻¹ ∂ν₀ := by rw [integral_const, smul_eq_mul, mul_comm]
    _ ≤ hellingerIntegralDensity p q κ :=
      integral_mono (integrable_const M⁻¹) (integrable_rpow_mul_rpow hab p q hκ)
        fun x ↦ (rpow_mul_rpow_bounds hab p q hκ x).1

private lemma chernoffExponent_lt_zero {a b M : ℝ} (hab : a < b)
    {p q : BoundedDensity a b M} (hsep : 0 < hellingerSqDensity p q) :
    chernoffExponent p q < 0 := by
  rw [chernoffExponent_def, ← Real.log_one]
  refine Real.log_lt_log (chernoffInfo_pos hab p q) ?_
  have hle : chernoffInfo p q ≤ 1 - hellingerSqDensity p q / 2 := by
    rw [← hellingerIntegralDensity_half hab p q, chernoffInfo_def]
    exact csInf_le ⟨0, by rintro _ ⟨κ, _, rfl⟩; exact hellingerIntegralDensity_nonneg hab p q κ⟩
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  linarith

private lemma maxChernoffExponent_lt_zero {a b M : ℝ} (hab : a < b) {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → BoundedDensity a b M)
    (hsep : ∀ i j : Fin n, i ≠ j → 0 < hellingerSqDensity (p i) (p j)) :
    maxChernoffExponent hn p < 0 := by
  rw [maxChernoffExponent_def]
  exact (Finset.sup'_lt_iff _).mpr fun ij hij ↦
    chernoffExponent_lt_zero hab (hsep ij.1 ij.2 (Finset.mem_filter.mp hij).2)

private lemma one_lt_M_of_hellingerSq_pos {a b M : ℝ} (hab : a < b)
    {p q : BoundedDensity a b M} (hsep : 0 < hellingerSqDensity p q) : 1 < M := by
  refine lt_of_le_of_ne (p.one_le_M hab) fun hM1 ↦ ?_
  have hpq : p = q := by
    ext x
    have hp1 : p x = 1 := by
      have h1 : 1⁻¹ ≤ p x := by simpa [← hM1] using p.lower_bound_coe x
      have h2 : p x ≤ 1 := by simpa [← hM1] using p.upper_bound_coe x
      linarith [inv_one (G := ℝ)]
    have hq1 : q x = 1 := by
      have h1 : 1⁻¹ ≤ q x := by simpa [← hM1] using q.lower_bound_coe x
      have h2 : q x ≤ 1 := by simpa [← hM1] using q.upper_bound_coe x
      linarith [inv_one (G := ℝ)]
    exact hp1.trans hq1.symm
  subst hpq; simp at hsep

private lemma abs_log_div_le {a b M : ℝ} (hab : a < b) (p q : BoundedDensity a b M)
    (x : Set.Icc a b) : |Real.log (p x / q x)| ≤ 2 * Real.log M := by
  have hM : 0 < M := p.pos_M hab
  have hpx : 0 < p x := p.pos hab x
  have hqx : 0 < q x := q.pos hab x
  have hupper : p x / q x ≤ M ^ 2 := by
    calc p x / q x ≤ M / M⁻¹ :=
          div_le_div₀ hM.le (p.upper_bound_coe x) (inv_pos.mpr hM) (q.lower_bound_coe x)
      _ = M ^ 2 := by field_simp [hM.ne']
  have hlower : (M ^ 2)⁻¹ ≤ p x / q x := by
    calc (M ^ 2)⁻¹ = M⁻¹ / M := by field_simp [hM.ne']
      _ ≤ p x / q x := div_le_div₀ (p.nonneg hab x) (p.lower_bound_coe x) hqx (q.upper_bound_coe x)
  rw [abs_le]; constructor
  · have hlog := Real.log_le_log (inv_pos.mpr (sq_pos_of_pos hM)) hlower
    rw [Real.log_inv, Real.log_pow] at hlog; push_cast at hlog; linarith
  · have hlog := Real.log_le_log (div_pos hpx hqx) hupper
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith

private lemma exists_chernoff_saddle_point {a b M : ℝ} (hab : a < b)
    (p q : BoundedDensity a b M) (hsep : 0 < hellingerSqDensity p q) :
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1,
      hellingerIntegralDensity p q κ = chernoffInfo p q ∧
        ∫ x : Set.Icc a b, p x ^ κ * q x ^ (1 - κ) * Real.log (p x / q x)
          ∂(intervalLebesgue a b) = 0 := by
  let ν₀ := intervalLebesgue a b; have hM : 0 < M := p.pos_M hab
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (p.one_le_M hab)
  let φ : ℝ → ℝ := fun κ ↦
    ∫ x : Set.Icc a b, p x ^ κ * q x ^ (1 - κ) * Real.log (p x / q x) ∂ν₀
  have hφ_bd : ∀ κ ∈ Set.Icc (0 : ℝ) 1, ∀ x : Set.Icc a b,
      ‖p x ^ κ * q x ^ (1 - κ) * Real.log (p x / q x)‖ ≤ M * (2 * Real.log M) := by
    intro κ hκ x; rw [Real.norm_eq_abs, abs_mul]
    have hbd := rpow_mul_rpow_bounds hab p q hκ x
    rw [abs_of_nonneg ((inv_pos.mpr hM).le.trans hbd.1)]
    exact mul_le_mul hbd.2 (abs_log_div_le hab p q x) (abs_nonneg _) hM.le
  have hφ_int : ∀ κ ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun x : Set.Icc a b ↦ p x ^ κ * q x ^ (1 - κ) * Real.log (p x / q x)) ν₀ :=
    fun κ hκ ↦ (integrable_const (M * (2 * Real.log M))).mono'
      (((p.measurable_toFun.pow_const κ).mul (q.measurable_toFun.pow_const (1 - κ))).mul
        (p.measurable_toFun.div q.measurable_toFun).log).aestronglyMeasurable
      (ae_of_all _ (hφ_bd κ hκ))
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := continuousOn_of_dominated
    (bound := fun _ ↦ M * (2 * Real.log M)) (fun κ hκ ↦ (hφ_int κ hκ).aestronglyMeasurable)
    (fun κ hκ ↦ ae_of_all _ (hφ_bd κ hκ)) (integrable_const _) (ae_of_all _ fun x ↦
      (((Real.continuous_const_rpow (p.pos hab x).ne').mul
        ((Real.continuous_const_rpow (q.pos hab x).ne').comp
          (continuous_const.sub continuous_id))).mul continuous_const).continuousOn)
  have hlog_bound (f g : BoundedDensity a b M) :
      ∫ x : Set.Icc a b, g x * Real.log (f x / g x) ∂ν₀ ≤ -hellingerSqDensity f g := by
    have hint1 : Integrable (fun x : Set.Icc a b ↦ g x * Real.log (f x / g x)) ν₀ :=
      (integrable_const (M * (2 * Real.log M))).mono'
        (g.measurable_toFun.mul
          (f.measurable_toFun.div g.measurable_toFun).log).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (g.nonneg hab x)]
          exact mul_le_mul (g.upper_bound_coe x) (abs_log_div_le hab f g x) (abs_nonneg _) hM.le)
    have hpt : ∀ x : Set.Icc a b,
        g x * Real.log (f x / g x) ≤ 2 * Real.sqrt (f x * g x) - 2 * g x := fun x ↦ by
      have hfx : 0 < f x := f.pos hab x; have hgx : 0 < g x := g.pos hab x
      let u := Real.sqrt (f x / g x)
      have hlog_le : Real.log (f x / g x) ≤ 2 * (u - 1) := by
        rw [← Real.sq_sqrt (div_pos hfx hgx).le, Real.log_pow]; push_cast
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos hfx hgx))]
      have hgu : g x * u = Real.sqrt (f x * g x) := by
        calc g x * u = Real.sqrt (g x ^ 2) * Real.sqrt (f x / g x) := by rw [Real.sqrt_sq hgx.le]
          _ = Real.sqrt (g x ^ 2 * (f x / g x)) := (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = Real.sqrt (f x * g x) := by congr 1; field_simp [hgx.ne']
      calc g x * Real.log (f x / g x) ≤ g x * (2 * (u - 1)) :=
            mul_le_mul_of_nonneg_left hlog_le hgx.le
        _ = 2 * Real.sqrt (f x * g x) - 2 * g x := by rw [← hgu]; ring
    calc ∫ x : Set.Icc a b, g x * Real.log (f x / g x) ∂ν₀
        ≤ ∫ x : Set.Icc a b, (2 * Real.sqrt (f x * g x) - 2 * g x) ∂ν₀ := integral_mono hint1
          (((integrable_sqrt_mul_density hab f g).const_mul 2).sub (g.integrable.const_mul 2)) hpt
      _ = 2 * ∫ x : Set.Icc a b, Real.sqrt (f x * g x) ∂ν₀ - 2 * ∫ x : Set.Icc a b, g x ∂ν₀ := by
          rw [integral_sub ((integrable_sqrt_mul_density hab f g).const_mul 2)
              (g.integrable.const_mul 2), integral_const_mul, integral_const_mul]
      _ = -hellingerSqDensity f g := by
          rw [g.integral_eq_one_coe, hellingerSqDensity_eq_two_sub hab f g]; ring
  have hφ0 : φ 0 < 0 := by
    rw [show φ 0 = ∫ x : Set.Icc a b, q x * Real.log (p x / q x) ∂ν₀ by
      dsimp [φ]; congr 1 with x; simp]
    linarith [hlog_bound p q]
  have hφ1 : 0 < φ 1 := by
    rw [show φ 1 = -(∫ x : Set.Icc a b, p x * Real.log (q x / p x) ∂ν₀) by
      rw [← integral_neg]; dsimp [φ]; congr 1 with x
      have hlog_inv : Real.log (p x / q x) = -Real.log (q x / p x) := by
        rw [← Real.log_inv, inv_div]
      rw [Real.rpow_one, sub_self, Real.rpow_zero, mul_one, hlog_inv]; ring]
    have hb := hlog_bound q p; rw [hellingerSqDensity_comm q p] at hb; linarith
  obtain ⟨κ, hκ_mem, hφκ⟩ := intermediate_value_Icc zero_le_one hφ_cont ⟨hφ0.le, hφ1.le⟩
  refine ⟨κ, ⟨lt_of_le_of_ne hκ_mem.1 (fun h0 ↦ hφ0.ne (h0.symm ▸ hφκ)),
    lt_of_le_of_ne hκ_mem.2 (fun h1 ↦ hφ1.ne' (h1 ▸ hφκ))⟩, le_antisymm ?_ ?_, hφκ⟩
  · refine le_csInf ⟨hellingerIntegralDensity p q κ, κ, hκ_mem, rfl⟩ ?_
    rintro _ ⟨κ', hκ', rfl⟩
    have hpt : ∀ x : Set.Icc a b,
        p x ^ κ * q x ^ (1 - κ) +
          (κ' - κ) * (p x ^ κ * q x ^ (1 - κ) * Real.log (p x / q x)) ≤
          p x ^ κ' * q x ^ (1 - κ') := fun x ↦ by
      have hpx : 0 < p x := p.pos hab x; have hqx : 0 < q x := q.pos hab x
      have hexp : (κ' - κ) * Real.log (p x / q x) + 1 ≤ (p x / q x) ^ (κ' - κ) := by
        rw [Real.rpow_def_of_pos (div_pos hpx hqx), mul_comm]; exact Real.add_one_le_exp _
      have hmul_eq : (p x ^ κ * q x ^ (1 - κ)) * (p x / q x) ^ (κ' - κ) =
          p x ^ κ' * q x ^ (1 - κ') := by
        rw [Real.div_rpow hpx.le hqx.le]
        have hp_add : p x ^ κ * p x ^ (κ' - κ) = p x ^ κ' := by
          rw [← Real.rpow_add hpx, add_sub_cancel]
        have hq_add : q x ^ (1 - κ') * q x ^ (κ' - κ) = q x ^ (1 - κ) := by
          rw [← Real.rpow_add hqx]; congr 1; ring
        calc (p x ^ κ * q x ^ (1 - κ)) * (p x ^ (κ' - κ) / q x ^ (κ' - κ))
            = (p x ^ κ * p x ^ (κ' - κ)) * (q x ^ (1 - κ) / q x ^ (κ' - κ)) := by ring
          _ = p x ^ κ' * ((q x ^ (1 - κ') * q x ^ (κ' - κ)) / q x ^ (κ' - κ)) := by
              rw [hp_add, hq_add]
          _ = p x ^ κ' * q x ^ (1 - κ') := by
              rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hqx _).ne']
      calc p x ^ κ * q x ^ (1 - κ) + (κ' - κ) * (p x ^ κ * q x ^ (1 - κ) * Real.log (p x / q x))
          = (p x ^ κ * q x ^ (1 - κ)) * ((κ' - κ) * Real.log (p x / q x) + 1) := by ring
        _ ≤ (p x ^ κ * q x ^ (1 - κ)) * (p x / q x) ^ (κ' - κ) := mul_le_mul_of_nonneg_left
            hexp (mul_nonneg (Real.rpow_nonneg hpx.le _) (Real.rpow_nonneg hqx.le _))
        _ = p x ^ κ' * q x ^ (1 - κ') := hmul_eq
    have hint_lhs : Integrable (fun x : Set.Icc a b ↦
        p x ^ κ * q x ^ (1 - κ) +
          (κ' - κ) * (p x ^ κ * q x ^ (1 - κ) * Real.log (p x / q x))) ν₀ :=
      (integrable_rpow_mul_rpow hab p q hκ_mem).add ((hφ_int κ hκ_mem).const_mul (κ' - κ))
    have hint_mono := integral_mono hint_lhs (integrable_rpow_mul_rpow hab p q hκ') hpt
    rw [integral_add (f := fun x ↦ p x ^ κ * q x ^ (1 - κ))
        (g := fun x ↦ (κ' - κ) * (p x ^ κ * q x ^ (1 - κ) * Real.log (p x / q x)))
        (integrable_rpow_mul_rpow hab p q hκ_mem) ((hφ_int κ hκ_mem).const_mul (κ' - κ)),
      integral_const_mul] at hint_mono
    change hellingerIntegralDensity p q κ + (κ' - κ) * φ κ ≤ hellingerIntegralDensity p q κ'
      at hint_mono
    rw [hφκ, mul_zero, add_zero] at hint_mono; exact hint_mono
  · exact csInf_le ⟨0, by rintro _ ⟨κ', _, rfl⟩; exact hellingerIntegralDensity_nonneg hab p q κ'⟩
      ⟨κ, hκ_mem, rfl⟩

private lemma prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (κ : ℝ) : (∏ i ∈ s, f i) ^ κ = ∏ i ∈ s, f i ^ κ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum' μ s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma withDensity_ofReal_real_apply {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ} (hf_int : Integrable f μ)
    (hf_pos : ∀ x, 0 ≤ f x) {s : Set α} (hs : MeasurableSet s) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).real s = ∫ x in s, f x ∂μ := by
  rw [measureReal_def, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_pos),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ ↦ hf_pos x)]

private lemma tilted_ratio_bounds {Pp Pq Z κ K : ℝ}
    (hPp : 0 < Pp) (hPq : 0 < Pq) (hZ : 0 < Z)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hK : |Real.log (Pp / Pq)| ≤ K) :
    let W := (Pp ^ κ * Pq ^ (1 - κ)) / Z
    Z * Real.exp (-K) * W ≤ Pp ∧ Z * Real.exp (-K) * W ≤ Pq := by
  dsimp only; set W := (Pp ^ κ * Pq ^ (1 - κ)) / Z; set S := Real.log (Pp / Pq); rw [abs_le] at hK
  have hZW : Z * W = Pp ^ κ * Pq ^ (1 - κ) := mul_div_cancel₀ _ hZ.ne'
  have hZW_nn : 0 ≤ Z * W :=
    hZW ▸ mul_nonneg (Real.rpow_nonneg hPp.le _) (Real.rpow_nonneg hPq.le _)
  have hratio : Pp / Pq = Real.exp S := (Real.exp_log (div_pos hPp hPq)).symm
  constructor
  · have hPp_split : Pp ^ κ * Pp ^ (1 - κ) = Pp := by
      rw [← Real.rpow_add hPp, add_sub_cancel, Real.rpow_one]
    have hPp_eq : Pp = (Z * W) * Real.exp ((1 - κ) * S) := by
      symm
      calc (Z * W) * Real.exp ((1 - κ) * S)
          = (Pp ^ κ * Pq ^ (1 - κ)) * (Pp ^ (1 - κ) / Pq ^ (1 - κ)) := by
              rw [hZW, mul_comm (1 - κ), Real.exp_mul, ← hratio, Real.div_rpow hPp.le hPq.le]
        _ = (Pp ^ κ * Pp ^ (1 - κ)) * (Pq ^ (1 - κ) / Pq ^ (1 - κ)) := by ring
        _ = Pp := by rw [hPp_split, div_self (Real.rpow_pos_of_pos hPq (1 - κ)).ne', mul_one]
    rw [hPp_eq]
    calc Z * Real.exp (-K) * W = (Z * W) * Real.exp (-K) := by ring
      _ ≤ (Z * W) * Real.exp ((1 - κ) * S) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by have : 0 ≤ 1 - κ := sub_nonneg.mpr hκ1; nlinarith)) hZW_nn
  · have hPq_split : Pq ^ (1 - κ) * Pq ^ κ = Pq := by
      rw [← Real.rpow_add hPq, sub_add_cancel, Real.rpow_one]
    have hPq_eq : Pq = (Z * W) * Real.exp (-κ * S) := by
      symm
      calc (Z * W) * Real.exp (-κ * S)
          = (Pp ^ κ * Pq ^ (1 - κ)) * (Pq ^ κ / Pp ^ κ) := by
              rw [hZW, mul_comm (-κ), Real.exp_mul, ← hratio,
                Real.rpow_neg (div_nonneg hPp.le hPq.le),
                Real.div_rpow hPp.le hPq.le, inv_div]
        _ = (Pp ^ κ / Pp ^ κ) * (Pq ^ (1 - κ) * Pq ^ κ) := by ring
        _ = Pq := by rw [div_self (Real.rpow_pos_of_pos hPp κ).ne', one_mul, hPq_split]
    rw [hPq_eq]
    calc Z * Real.exp (-K) * W = (Z * W) * Real.exp (-K) := by ring
      _ ≤ (Z * W) * Real.exp (-κ * S) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hZW_nn

private lemma integral_sq_sum_pi_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (t : ℕ) {ℓ : Ω → ℝ} (hℓ_meas : Measurable ℓ)
    {B : ℝ} (hB : 0 ≤ B) (hℓ_bd : ∀ x, |ℓ x| ≤ B) (hℓ_mean : ∫ x, ℓ x ∂P = 0) :
    Integrable (fun xs : Fin t → Ω ↦ (∑ m : Fin t, ℓ (xs m)) ^ 2)
        (Measure.pi fun _ : Fin t ↦ P) ∧
      ∫ xs : Fin t → Ω, (∑ m : Fin t, ℓ (xs m)) ^ 2 ∂(Measure.pi fun _ : Fin t ↦ P) ≤
        (t : ℝ) * B ^ 2 := by
  let Q_t := Measure.pi (fun _ : Fin t ↦ P)
  have hℓ_sq_mean : ∫ x, ℓ x ^ 2 ∂P ≤ B ^ 2 := by
    have hint : Integrable (fun x ↦ ℓ x ^ 2) P :=
      (integrable_const (B ^ 2)).mono' (hℓ_meas.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hℓ_bd x) 2)
    calc ∫ x, ℓ x ^ 2 ∂P ≤ ∫ _, B ^ 2 ∂P := integral_mono hint (integrable_const _) fun x ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hℓ_bd x) 2
      _ = B ^ 2 := by simp
  have hprod_int : ∀ m k : Fin t, Integrable (fun xs : Fin t → Ω ↦ ℓ (xs m) * ℓ (xs k)) Q_t :=
    fun m k ↦ (integrable_const (B * B)).mono' ((hℓ_meas.comp (measurable_pi_apply m)).mul
      (hℓ_meas.comp (measurable_pi_apply k))).aestronglyMeasurable
      (ae_of_all _ fun xs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hℓ_bd (xs m)) (hℓ_bd (xs k)) (abs_nonneg _) hB)
  have hsq_eq : (fun xs : Fin t → Ω ↦ (∑ m : Fin t, ℓ (xs m)) ^ 2) =
      fun xs ↦ ∑ m : Fin t, ∑ k : Fin t, ℓ (xs m) * ℓ (xs k) := by
    ext xs; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
  have hint_sq : Integrable (fun xs : Fin t → Ω ↦ (∑ m : Fin t, ℓ (xs m)) ^ 2) Q_t := by
    rw [hsq_eq]
    exact integrable_finset_sum' Q_t _ fun m _ ↦
      integrable_finset_sum' Q_t _ fun k _ ↦ hprod_int m k
  refine ⟨hint_sq, ?_⟩
  rw [hsq_eq, integral_finset_sum' Q_t _ fun m _ ↦
    integrable_finset_sum' Q_t _ fun k _ ↦ hprod_int m k]
  calc ∑ m : Fin t, ∫ xs, (∑ k : Fin t, ℓ (xs m) * ℓ (xs k)) ∂Q_t
      = ∑ m : Fin t, ∑ k : Fin t, ∫ xs, ℓ (xs m) * ℓ (xs k) ∂Q_t :=
        Finset.sum_congr rfl fun m _ ↦ integral_finset_sum' Q_t _ fun k _ ↦ hprod_int m k
    _ ≤ ∑ _ : Fin t, B ^ 2 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [Finset.sum_eq_single m]
        · let v : Fin t → Ω → ℝ := fun i x ↦ if i = m then ℓ x ^ 2 else 1
          have hv_eq : (fun xs : Fin t → Ω ↦ ℓ (xs m) * ℓ (xs m)) =
              fun xs ↦ ∏ i : Fin t, v i (xs i) := by
            ext xs; rw [Finset.prod_eq_single m]
            · simp [v, sq]
            · intro i _ him; simp [v, him]
            · intro hm; exact absurd (Finset.mem_univ m) hm
          rw [hv_eq, integral_fintype_prod_eq_prod v, Finset.prod_eq_single m]
          · simp only [v, ↓reduceIte]; exact hℓ_sq_mean
          · intro i _ him; simp [v, him]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        · intro k _ hkm
          let u : Fin t → Ω → ℝ := fun i x ↦ if i = m then ℓ x else if i = k then ℓ x else 1
          have hu_eq : (fun xs : Fin t → Ω ↦ ℓ (xs m) * ℓ (xs k)) =
              fun xs ↦ ∏ i : Fin t, u i (xs i) := by
            ext xs
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
              ← Finset.mul_prod_erase (Finset.univ.erase m) _
                (Finset.mem_erase.mpr ⟨hkm, Finset.mem_univ k⟩),
              Finset.prod_eq_one (fun i hi ↦ by
                simp [u, (Finset.mem_erase.mp hi).1,
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1]),
              mul_one]
            simp [u, hkm]
          rw [hu_eq, integral_fintype_prod_eq_prod u, Finset.prod_eq_zero (Finset.mem_univ m)]
          simp [u, hℓ_mean]
        · intro hm; exact absurd (Finset.mem_univ m) hm
    _ = (t : ℝ) * B ^ 2 := by simp

private lemma tilted_chebyshev_lower_bound {a b M : ℝ} (hab : a < b)
    (p q : BoundedDensity a b M) (hsep : 0 < hellingerSqDensity p q)
    (t : ℕ) (ht : 1 ≤ t) (est : (Fin t → Set.Icc a b) → BoundedDensity a b M)
    (hest : Measurable est) :
    (3 / 32 : ℝ) * hellingerSqDensity p q *
        Real.exp (chernoffExponent p q * t - 4 * Real.log M * Real.sqrt t) ≤
      max (expectedHellingerRisk p t est) (expectedHellingerRisk q t est) := by
  have : Fact (a < b) := ⟨hab⟩
  let ν₀ := intervalLebesgue a b; let ν_pi := Measure.pi (fun _ : Fin t ↦ ν₀)
  have hlogM_pos : 0 < Real.log M := Real.log_pos (one_lt_M_of_hellingerSq_pos hab hsep)
  obtain ⟨κ, hκ_ioo, hZ_eq, hφ_zero⟩ := exists_chernoff_saddle_point hab p q hsep
  set Z := chernoffInfo p q; have hZ_pos : 0 < Z := chernoffInfo_pos hab p q
  let w : Set.Icc a b → ℝ := fun x ↦ (p x ^ κ * q x ^ (1 - κ)) / Z
  have hw_pos : ∀ x, 0 < w x := fun x ↦ div_pos (mul_pos (Real.rpow_pos_of_pos (p.pos hab x) κ)
    (Real.rpow_pos_of_pos (q.pos hab x) (1 - κ))) hZ_pos
  have hw_meas : Measurable w :=
    ((p.measurable_toFun.pow_const κ).mul (q.measurable_toFun.pow_const (1 - κ))).div_const Z
  have hw_int : Integrable w ν₀ :=
    (integrable_rpow_mul_rpow hab p q ⟨hκ_ioo.1.le, hκ_ioo.2.le⟩).div_const Z
  let Q₁ : Measure (Set.Icc a b) := ν₀.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hQ₁_prob : IsProbabilityMeasure Q₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all _ fun x ↦ (hw_pos x).le)]
    have hw_one : ∫ x, w x ∂ν₀ = 1 := by
      dsimp [w]; rw [integral_div, ← hellingerIntegralDensity_def p q κ, hZ_eq, div_self hZ_pos.ne']
    rw [hw_one, ENNReal.ofReal_one]⟩
  let Q_t : Measure (Fin t → Set.Icc a b) := Measure.pi (fun _ : Fin t ↦ Q₁)
  have hQt_prob : IsProbabilityMeasure Q_t := Measure.pi.instIsProbabilityMeasure _
  have hQt_eq : Q_t = ν_pi.withDensity (fun xs ↦ ENNReal.ofReal (∏ m : Fin t, w (xs m))) :=
    pi_withDensity_eq_withDensity_prod w (fun x ↦ (hw_pos x).le) hw_int t
  let ℓ : Set.Icc a b → ℝ := fun x ↦ Real.log (p x / q x)
  have hℓ_meas : Measurable ℓ := (p.measurable_toFun.div q.measurable_toFun).log
  have hℓ_mean : ∫ x, ℓ x ∂Q₁ = 0 := by
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun x : Set.Icc a b ↦ (ENNReal.ofReal (w x)).toReal • ℓ x) =
        fun x ↦ (1 / Z) * (p x ^ κ * q x ^ (1 - κ) * Real.log (p x / q x)) := by
      ext x; rw [ENNReal.toReal_ofReal (hw_pos x).le, smul_eq_mul]; dsimp [w, ℓ]; ring
    rw [hcongr, integral_const_mul, hφ_zero, mul_zero]
  let S : (Fin t → Set.Icc a b) → ℝ := fun xs ↦ ∑ m : Fin t, ℓ (xs m)
  have hS_meas : Measurable S :=
    Finset.measurable_sum Finset.univ fun m _ ↦ hℓ_meas.comp (measurable_pi_apply m)
  obtain ⟨hS_sq_int, hS_sq_le⟩ := integral_sq_sum_pi_le Q₁ t hℓ_meas (by positivity)
    (abs_log_div_le hab p q) hℓ_mean
  change Integrable (fun xs ↦ S xs ^ 2) Q_t at hS_sq_int
  change ∫ xs, S xs ^ 2 ∂Q_t ≤ (t : ℝ) * (2 * Real.log M) ^ 2 at hS_sq_le
  let K : ℝ := 4 * Real.log M * Real.sqrt t
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hK_sq : K ^ 2 = 4 * ((t : ℝ) * (2 * Real.log M) ^ 2) := by
    dsimp [K]; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)]; ring
  let A : Set (Fin t → Set.Icc a b) := {xs | |S xs| ≤ K}
  have hA : MeasurableSet A :=
    measurableSet_le (continuous_abs.measurable.comp hS_meas) measurable_const
  have hA_ge : 3 / 4 ≤ Q_t.real A := by
    have hmarkov : K ^ 2 * Q_t.real Aᶜ ≤ ∫ xs, S xs ^ 2 ∂Q_t := by
      refine probReal_mul_le_integral Q_t hS_sq_int (fun _ ↦ sq_nonneg _) hA.compl
        fun xs hxs ↦ ?_
      simp only [A, mem_compl_iff, mem_ofPred_eq, not_le] at hxs
      rw [← sq_abs (S xs)]; exact pow_le_pow_left₀ hK_pos.le hxs.le 2
    have hAc_le : Q_t.real Aᶜ ≤ 1 / 4 :=
      le_of_mul_le_mul_left (by linarith : K ^ 2 * Q_t.real Aᶜ ≤ K ^ 2 * (1 / 4))
        (sq_pos_of_pos hK_pos)
    linarith [probReal_compl_eq_one_sub (μ := Q_t) hA]
  let E : Set (Fin t → Set.Icc a b) := {xs | hellingerDistDensity p q / 2 ≤ dist (est xs) p}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    ((continuous_id.dist continuous_const).measurable.comp hest)
  have hEc_sub : Eᶜ ⊆ {xs | hellingerDistDensity p q / 2 ≤ dist (est xs) q} := by
    intro xs hxs; simp only [E, mem_compl_iff, mem_ofPred_eq, not_le] at hxs ⊢
    have htri : dist p q ≤ dist (est xs) p + dist (est xs) q := by
      rw [dist_comm (est xs) p]; exact dist_triangle p (est xs) q
    change hellingerDistDensity p q ≤ _ at htri; linarith
  have hw_prod_int : Integrable (fun xs : Fin t → Set.Icc a b ↦ ∏ m : Fin t, w (xs m)) ν_pi :=
    Integrable.fintype_prod fun _ ↦ hw_int
  have hdens_pq : ∀ xs ∈ A,
      Z ^ t * Real.exp (-K) * (∏ m : Fin t, w (xs m)) ≤ p.prodDensity t xs ∧
        Z ^ t * Real.exp (-K) * (∏ m : Fin t, w (xs m)) ≤ q.prodDensity t xs := by
    intro xs hxs; have hSxs : |S xs| ≤ K := hxs
    let Pp := ∏ m : Fin t, p (xs m); let Pq := ∏ m : Fin t, q (xs m)
    have hPp_pos : 0 < Pp := Finset.prod_pos fun m _ ↦ p.pos hab (xs m)
    have hPq_pos : 0 < Pq := Finset.prod_pos fun m _ ↦ q.pos hab (xs m)
    have hw_prod_eq : ∏ m : Fin t, w (xs m) = (Pp ^ κ * Pq ^ (1 - κ)) / Z ^ t := by
      dsimp [w]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_mul_distrib,
        ← prod_rpow Finset.univ (fun m ↦ p (xs m)) (fun m _ ↦ p.nonneg hab (xs m)) κ,
        ← prod_rpow Finset.univ (fun m ↦ q (xs m)) (fun m _ ↦ q.nonneg hab (xs m)) (1 - κ)]
    have hlog_eq : Real.log (Pp / Pq) = S xs := by
      dsimp [Pp, Pq, S, ℓ]; rw [← Finset.prod_div_distrib]
      exact Real.log_prod (s := Finset.univ) (f := fun m ↦ p (xs m) / q (xs m))
        fun m _ ↦ (div_pos (p.pos hab (xs m)) (q.pos hab (xs m))).ne'
    have htb := tilted_ratio_bounds hPp_pos hPq_pos (pow_pos hZ_pos t)
      hκ_ioo.1.le hκ_ioo.2.le (hlog_eq.symm ▸ hSxs)
    dsimp only at htb; rw [← hw_prod_eq] at htb; exact htb
  have hmeas_bound : ∀ (f : BoundedDensity a b M) (B F : Set (Fin t → Set.Icc a b)),
      MeasurableSet B → B ⊆ F →
      (∀ xs ∈ B, Z ^ t * Real.exp (-K) * (∏ m, w (xs m)) ≤ f.prodDensity t xs) →
      Z ^ t * Real.exp (-K) * Q_t.real B ≤ (f.iidMeasure t).real F := by
    intro f B F hB hBF hbd
    refine le_trans ?_ (measureReal_mono hBF (measure_ne_top _ _))
    have hf_int : Integrable (f.prodDensity t) ν_pi := Integrable.fintype_prod fun _ ↦ f.integrable
    rw [f.iidMeasure_eq_withDensity hab t, hQt_eq,
      withDensity_ofReal_real_apply ν_pi hf_int
        (fun xs ↦ Finset.prod_nonneg fun m _ ↦ f.nonneg hab (xs m)) hB,
      withDensity_ofReal_real_apply ν_pi hw_prod_int
        (fun xs ↦ Finset.prod_nonneg fun m _ ↦ (hw_pos (xs m)).le) hB,
      ← integral_const_mul]
    exact setIntegral_mono_on (hw_prod_int.const_mul _).integrableOn hf_int.integrableOn hB hbd
  have hpart_A : Q_t.real (E ∩ A) + Q_t.real (Eᶜ ∩ A) = Q_t.real A := by
    rw [← measureReal_union (Disjoint.mono inter_subset_left inter_subset_left disjoint_compl_right)
      (hE.compl.inter hA)]
    congr 1; ext xs; simp only [mem_union, mem_inter_iff, mem_compl_iff]; tauto
  have hmax_prob : (3 / 8 : ℝ) * (Z ^ t * Real.exp (-K)) ≤
      max ((p.iidMeasure t).real E) ((q.iidMeasure t).real Eᶜ) := by
    have hadd := add_le_add
      (hmeas_bound p (E ∩ A) E (hE.inter hA) inter_subset_left fun xs hxs ↦ (hdens_pq xs hxs.2).1)
      (hmeas_bound q (Eᶜ ∩ A) Eᶜ (hE.compl.inter hA) inter_subset_left
        fun xs hxs ↦ (hdens_pq xs hxs.2).2)
    rw [← mul_add, hpart_A] at hadd
    have hZ_nn : 0 ≤ Z ^ t * Real.exp (-K) :=
      mul_nonneg (pow_nonneg hZ_pos.le t) (Real.exp_pos _).le
    have hsum : (3 / 4 : ℝ) * (Z ^ t * Real.exp (-K)) ≤
        (p.iidMeasure t).real E + (q.iidMeasure t).real Eᶜ := by
      calc (3 / 4 : ℝ) * (Z ^ t * Real.exp (-K)) = (Z ^ t * Real.exp (-K)) * (3 / 4) := by ring
        _ ≤ (Z ^ t * Real.exp (-K)) * Q_t.real A := mul_le_mul_of_nonneg_left hA_ge hZ_nn
        _ ≤ _ := hadd
    linarith [le_max_left ((p.iidMeasure t).real E) ((q.iidMeasure t).real Eᶜ),
      le_max_right ((p.iidMeasure t).real E) ((q.iidMeasure t).real Eᶜ)]
  let s : ℝ := dist p q / 2; have hs : 0 ≤ s := div_nonneg dist_nonneg (by norm_num)
  have hs_sq : s ^ 2 = hellingerSqDensity p q / 4 := by
    dsimp [s]; change (hellingerDistDensity p q / 2) ^ 2 = hellingerSqDensity p q / 4
    rw [div_pow, hellingerDistDensity_sq]; norm_num
  have hexp_eq : Z ^ t * Real.exp (-K) =
      Real.exp (chernoffExponent p q * t - 4 * Real.log M * Real.sqrt t) := by
    rw [chernoffExponent_def, Real.exp_sub, Real.exp_mul, Real.exp_log hZ_pos, Real.rpow_natCast,
      div_eq_mul_inv, Real.exp_neg]
  calc (3 / 32 : ℝ) * hellingerSqDensity p q *
        Real.exp (chernoffExponent p q * t - 4 * Real.log M * Real.sqrt t)
      = (hellingerSqDensity p q / 4) * ((3 / 8 : ℝ) * (Z ^ t * Real.exp (-K))) := by
        rw [← hexp_eq]; ring
    _ ≤ s ^ 2 * max ((p.iidMeasure t).real E) ((q.iidMeasure t).real Eᶜ) := by
        rw [hs_sq]
        exact mul_le_mul_of_nonneg_left hmax_prob (by linarith [hellingerSqDensity_nonneg p q])
    _ ≤ max (expectedHellingerRisk p t est) (expectedHellingerRisk q t est) := by
        rcases le_total ((p.iidMeasure t).real E) ((q.iidMeasure t).real Eᶜ) with h12 | h21
        · rw [max_eq_right h12]
          exact ((mul_le_mul_of_nonneg_left
            (measureReal_mono hEc_sub (measure_ne_top _ _)) (sq_nonneg s)).trans
            (markov_hellingerSq_event hab q t est hest hs)).trans (le_max_right _ _)
        · rw [max_eq_left h21]
          exact (markov_hellingerSq_event hab p t est hest hs).trans (le_max_left _ _)

private lemma pairwise_likelihood_test_le {a b M : ℝ} (hab : a < b)
    (p q : BoundedDensity a b M) (hsep : 0 < hellingerSqDensity p q) (t : ℕ) :
    (p.iidMeasure t).real {xs : Fin t → Set.Icc a b | p.prodDensity t xs ≤ q.prodDensity t xs} ≤
      Real.exp (chernoffExponent p q * t) := by
  have : Fact (a < b) := ⟨hab⟩
  let ν₀ := intervalLebesgue a b; let ν_pi := Measure.pi (fun _ : Fin t ↦ ν₀)
  obtain ⟨κ, hκ_ioo, hZ_eq, _⟩ := exists_chernoff_saddle_point hab p q hsep
  let E : Set (Fin t → Set.Icc a b) := {xs | p.prodDensity t xs ≤ q.prodDensity t xs}
  have hp_meas : Measurable (p.prodDensity t) :=
    Finset.measurable_prod _ fun m _ ↦ p.measurable_toFun.comp (measurable_pi_apply m)
  have hE : MeasurableSet E := measurableSet_le hp_meas
    (Finset.measurable_prod _ fun m _ ↦ q.measurable_toFun.comp (measurable_pi_apply m))
  let h : Set.Icc a b → ℝ := fun x ↦ p x ^ κ * q x ^ (1 - κ)
  have hh_int : Integrable h ν₀ := integrable_rpow_mul_rpow hab p q ⟨hκ_ioo.1.le, hκ_ioo.2.le⟩
  have hp_prod_int : Integrable (p.prodDensity t) ν_pi :=
    Integrable.fintype_prod fun _ ↦ p.integrable
  have hpt : ∀ xs : Fin t → Set.Icc a b,
      E.indicator (p.prodDensity t) xs ≤ ∏ m : Fin t, h (xs m) := fun xs ↦ by
    by_cases hxs : xs ∈ E
    · rw [indicator_of_mem hxs]
      have hPp_pos : 0 < p.prodDensity t xs := Finset.prod_pos fun m _ ↦ p.pos hab (xs m)
      have hprod_eq : p.prodDensity t xs ^ κ * q.prodDensity t xs ^ (1 - κ) =
          ∏ m : Fin t, h (xs m) := by
        rw [BoundedDensity.prodDensity_def, BoundedDensity.prodDensity_def,
          prod_rpow Finset.univ (fun m ↦ p (xs m)) (fun m _ ↦ p.nonneg hab (xs m)) κ,
          prod_rpow Finset.univ (fun m ↦ q (xs m)) (fun m _ ↦ q.nonneg hab (xs m)) (1 - κ),
          ← Finset.prod_mul_distrib]
      calc p.prodDensity t xs
          = p.prodDensity t xs ^ κ * p.prodDensity t xs ^ (1 - κ) := by
              rw [← Real.rpow_add hPp_pos, add_sub_cancel, Real.rpow_one]
        _ ≤ p.prodDensity t xs ^ κ * q.prodDensity t xs ^ (1 - κ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hPp_pos.le hxs (sub_nonneg.mpr hκ_ioo.2.le))
            (Real.rpow_nonneg hPp_pos.le κ)
        _ = ∏ m : Fin t, h (xs m) := hprod_eq
    · rw [indicator_of_notMem hxs]
      exact Finset.prod_nonneg fun m _ ↦ mul_nonneg (Real.rpow_nonneg (p.nonneg hab (xs m)) κ)
        (Real.rpow_nonneg (q.nonneg hab (xs m)) (1 - κ))
  calc (p.iidMeasure t).real E
      = ∫ xs in E, p.prodDensity t xs ∂ν_pi := by
        rw [p.iidMeasure_eq_withDensity hab t,
          withDensity_ofReal_real_apply ν_pi hp_prod_int
            (fun xs ↦ Finset.prod_nonneg fun m _ ↦ p.nonneg hab (xs m)) hE]
    _ = ∫ xs, E.indicator (p.prodDensity t) xs ∂ν_pi := (integral_indicator hE).symm
    _ ≤ ∫ xs, ∏ m : Fin t, h (xs m) ∂ν_pi :=
        integral_mono (hp_prod_int.indicator hE) (Integrable.fintype_prod fun _ ↦ hh_int) hpt
    _ = chernoffInfo p q ^ t := by
        rw [integral_fintype_prod_eq_pow h, Fintype.card_fin, ← hellingerIntegralDensity_def p q κ,
          hZ_eq]
    _ = Real.exp (chernoffExponent p q * t) := by
        rw [chernoffExponent_def, Real.exp_mul, Real.exp_log (chernoffInfo_pos hab p q),
          Real.rpow_natCast]

private lemma mle_upper_bound {a b M : ℝ} (hab : a < b) {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → BoundedDensity a b M)
    (hsep : ∀ i j : Fin n, i ≠ j → 0 < hellingerSqDensity (p i) (p j)) (t : ℕ) :
    minimaxRiskParam p t ≤ (n : ℝ) ^ 2 * Real.exp (maxChernoffExponent hn p * t) := by
  classical
  have : Fact (a < b) := ⟨hab⟩; have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  let L : Fin n → (Fin t → Set.Icc a b) → ℝ := fun i xs ↦ (p i).prodDensity t xs
  have hL_meas : ∀ i : Fin n, Measurable (L i) := fun i ↦
    Finset.measurable_prod _ fun m _ ↦ (p i).measurable_toFun.comp (measurable_pi_apply m)
  let M_max : (Fin t → Set.Icc a b) → ℝ :=
    fun xs ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ L i xs)
  have h_ex : ∀ xs : Fin t → Set.Icc a b, ∃ k : ℕ, ∃ hk : k < n, L ⟨k, hk⟩ xs = M_max xs := by
    intro xs
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty (fun i : Fin n ↦ L i xs)
    exact ⟨i₀.1, i₀.2, hi₀.symm⟩
  let θhat : (Fin t → Set.Icc a b) → Fin n :=
    fun xs ↦ ⟨Nat.find (h_ex xs), (Nat.find_spec (h_ex xs)).1⟩
  have hθhat_eq_iff : ∀ (i : Fin n) (xs : Fin t → Set.Icc a b),
      θhat xs = i ↔ (∀ j : Fin n, L j xs ≤ L i xs) ∧ (∀ j : Fin n, j < i → L j xs < L i xs) := by
    intro i xs; constructor
    · intro h
      have hfind : Nat.find (h_ex xs) = i.1 := congrArg Fin.val h
      have hLi : L i xs = M_max xs := by
        have hspec := (Nat.find_spec (h_ex xs)).2
        have hidx : (⟨Nat.find (h_ex xs), (Nat.find_spec (h_ex xs)).1⟩ : Fin n) = i := h
        rwa [hidx] at hspec
      refine ⟨fun j ↦ hLi ▸ Finset.le_sup' (fun k : Fin n ↦ L k xs) (Finset.mem_univ j),
        fun j hji ↦ lt_of_le_of_ne
          (hLi ▸ Finset.le_sup' (fun k : Fin n ↦ L k xs) (Finset.mem_univ j))
          fun heq ↦ Nat.find_min (h_ex xs) (m := j.1) (hfind ▸ hji) ⟨j.2, heq.trans hLi⟩⟩
    · rintro ⟨hle, hlt⟩
      have hLi : L i xs = M_max xs := le_antisymm
        (Finset.le_sup' (fun k : Fin n ↦ L k xs) (Finset.mem_univ i))
        (Finset.sup'_le _ _ fun j _ ↦ hle j)
      refine Fin.ext ((Nat.find_eq_iff (h_ex xs)).mpr ⟨⟨i.2, hLi⟩, fun k hk ⟨hk_lt, hLk⟩ ↦ ?_⟩)
      linarith [hlt ⟨k, hk_lt⟩ hk]
  have hθhat_meas : Measurable θhat := by
    intro S _
    have hpre : θhat ⁻¹' S = ⋃ (i : Fin n) (_ : i ∈ S), {xs | θhat xs = i} := by ext xs; simp
    rw [hpre]; refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ ?_
    have hset : {xs | θhat xs = i} =
        (⋂ j : Fin n, {xs | L j xs ≤ L i xs}) ∩
          (⋂ (j : Fin n) (_ : j < i), {xs | L j xs < L i xs}) := by
      ext xs; simp [hθhat_eq_iff i xs]
    rw [hset]
    exact (MeasurableSet.iInter fun j ↦ measurableSet_le (hL_meas j) (hL_meas i)).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (hL_meas j) (hL_meas i))
  have hrisk_le : ∀ i : Fin n,
      expectedHellingerRisk (p i) t (fun xs ↦ p (θhat xs)) ≤
        (n : ℝ) ^ 2 * Real.exp (maxChernoffExponent hn p * t) := by
    intro i; let Err : Set (Fin t → Set.Icc a b) := {xs | θhat xs ≠ i}
    have hErr : MeasurableSet Err := (hθhat_meas (measurableSet_singleton i)).compl
    have hint_risk := integrable_hellingerSq_comp hab (p i) ((p i).iidMeasure t)
      ((measurable_of_countable p).comp hθhat_meas)
    have hpt : ∀ xs : Fin t → Set.Icc a b,
        hellingerSqDensity (p i) (p (θhat xs)) ≤ Err.indicator (fun _ ↦ (2 : ℝ)) xs := fun xs ↦ by
      by_cases hxs : xs ∈ Err
      · rw [indicator_of_mem hxs]; exact hellingerSqDensity_le_two hab (p i) (p (θhat xs))
      · have heq : θhat xs = i := by simpa [Err] using hxs
        rw [indicator_of_notMem hxs, heq, hellingerSqDensity_self]
    have hErr_sub : Err ⊆ ⋃ j ∈ Finset.univ.erase i, {xs | L i xs ≤ L j xs} := fun xs hxs ↦
      mem_iUnion.mpr ⟨θhat xs, mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨hxs, Finset.mem_univ _⟩,
        ((hθhat_eq_iff (θhat xs) xs).mp rfl).1 i⟩⟩
    have hErr_prob : ((p i).iidMeasure t).real Err ≤
        ((n : ℝ) - 1) * Real.exp (maxChernoffExponent hn p * t) := by
      calc ((p i).iidMeasure t).real Err
          ≤ ((p i).iidMeasure t).real (⋃ j ∈ Finset.univ.erase i, {xs | L i xs ≤ L j xs}) :=
            measureReal_mono hErr_sub (measure_ne_top _ _)
        _ ≤ ∑ j ∈ Finset.univ.erase i, ((p i).iidMeasure t).real {xs | L i xs ≤ L j xs} :=
            measureReal_biUnion_finset_le (Finset.univ.erase i) (fun j ↦ {xs | L i xs ≤ L j xs})
        _ ≤ ∑ _ ∈ Finset.univ.erase i, Real.exp (maxChernoffExponent hn p * t) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            calc ((p i).iidMeasure t).real {xs | L i xs ≤ L j xs}
                ≤ Real.exp (chernoffExponent (p i) (p j) * t) :=
                  pairwise_likelihood_test_le hab (p i) (p j) (hsep i j hij) t
              _ ≤ Real.exp (maxChernoffExponent hn p * t) := by
                  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg t))
                  rw [maxChernoffExponent_def]
                  exact Finset.le_sup' (fun ij : Fin n × Fin n ↦ chernoffExponent (p ij.1) (p ij.2))
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
        _ = ((n : ℝ) - 1) * Real.exp (maxChernoffExponent hn p * t) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hquad_n : 2 * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc expectedHellingerRisk (p i) t (fun xs ↦ p (θhat xs))
        ≤ ∫ xs, Err.indicator (fun _ ↦ (2 : ℝ)) xs ∂((p i).iidMeasure t) :=
          integral_mono hint_risk ((integrable_const (2 : ℝ)).indicator hErr) hpt
      _ = 2 * ((p i).iidMeasure t).real Err := by
          rw [integral_indicator hErr, integral_const, smul_eq_mul, mul_comm,
            measureReal_def, measureReal_def, Measure.restrict_apply_univ]
      _ ≤ 2 * (((n : ℝ) - 1) * Real.exp (maxChernoffExponent hn p * t)) :=
          mul_le_mul_of_nonneg_left hErr_prob (by norm_num)
      _ = (2 * ((n : ℝ) - 1)) * Real.exp (maxChernoffExponent hn p * t) := by ring
      _ ≤ (n : ℝ) ^ 2 * Real.exp (maxChernoffExponent hn p * t) :=
          mul_le_mul_of_nonneg_right hquad_n (Real.exp_pos _).le
  set S_risk := {r : ℝ | ∃ θhat' : (Fin t → Set.Icc a b) → Fin n,
    Measurable θhat' ∧
      r = sSup (Set.range fun θ ↦ expectedHellingerRisk (p θ) t (fun xs ↦ p (θhat' xs)))}
  have hbdd_below : BddBelow S_risk := ⟨0, fun r hr ↦ by
    obtain ⟨θhat', _, rfl⟩ := hr; refine Real.sSup_nonneg fun y hy ↦ ?_
    obtain ⟨θ, rfl⟩ := hy; exact expectedHellingerRisk_nonneg (p θ) t (fun xs ↦ p (θhat' xs))⟩
  rw [minimaxRiskParam_def]
  exact (csInf_le hbdd_below ⟨θhat, hθhat_meas, rfl⟩).trans (Real.sSup_le
    (by rintro _ ⟨i, rfl⟩; exact hrisk_le i) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))

private lemma proposition_1_aux {a b M : ℝ} (hab : a < b) {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → BoundedDensity a b M)
    (hsep : ∀ i j : Fin n, i ≠ j → 0 < hellingerSqDensity (p i) (p j))
    (C : ℕ → ℝ) (hC_pos : ∀ t : ℕ, 0 < C t)
    (hC_lower : ∀ i j : Fin n, i ≠ j → ∀ t : ℕ, 1 ≤ t →
      (3 / 32 : ℝ) * hellingerSqDensity (p i) (p j) *
        Real.exp (chernoffExponent (p i) (p j) * t - 4 * Real.log M * Real.sqrt t) ≤ C t)
    (hC_upper : ∀ t : ℕ, C t ≤ (n : ℝ) ^ 2 * Real.exp (maxChernoffExponent hn p * t)) :
    let lamStar := maxChernoffExponent hn p
    lamStar < 0 ∧
      (∀ lam ∈ Set.Ioo lamStar 0, HasLearningEfficiency C (fun t ↦ Real.exp (lam * t))) ∧
      ∃ o : ℕ → ℝ, Filter.Tendsto (fun t ↦ o t / t) Filter.atTop (nhds 0) ∧
        ∀ t : ℕ,
          Real.exp (lamStar * t + o t) ≤ C t ∧
            C t ≤ (n : ℝ) ^ 2 * Real.exp (lamStar * t + o t) := by
  dsimp only; set lamStar := maxChernoffExponent hn p
  refine ⟨maxChernoffExponent_lt_zero hab hn p hsep, ?_, ?_⟩
  · intro lam hlam; rw [hasLearningEfficiency_iff_eventually_le]
    refine ⟨Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg hlam.2 tendsto_natCast_atTop_atTop),
      Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _,
      (n : ℝ) ^ 2, sq_nonneg _, Filter.Eventually.of_forall fun t ↦ ?_⟩
    rw [div_le_iff₀ (Real.exp_pos _)]
    calc C t ≤ (n : ℝ) ^ 2 * Real.exp (lamStar * (t : ℝ)) := hC_upper t
      _ ≤ (n : ℝ) ^ 2 * Real.exp (lam * (t : ℝ)) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlam.1.le (Nat.cast_nonneg t)))
          (sq_nonneg _)
  · let o : ℕ → ℝ := fun t ↦ Real.log (C t) - lamStar * t
    refine ⟨o, ?_, fun t ↦ ?_⟩
    · obtain ⟨ij, hij_mem, hij_eq⟩ := Finset.exists_mem_eq_sup'
        (s := Finset.univ.filter (fun ij : Fin n × Fin n ↦ ij.1 ≠ ij.2))
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
        (fun ij : Fin n × Fin n ↦ chernoffExponent (p ij.1) (p ij.2))
      have hij_ne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij_mem).2
      have hlam_eq : chernoffExponent (p ij.1) (p ij.2) = lamStar := by
        dsimp [lamStar]; rw [maxChernoffExponent_def]; exact hij_eq.symm
      set c₀ := (3 / 32 : ℝ) * hellingerSqDensity (p ij.1) (p ij.2)
      have hc₀_pos : 0 < c₀ := mul_pos (by norm_num) (hsep ij.1 ij.2 hij_ne)
      have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
        have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; positivity
      have h_low_ev : ∀ᶠ t : ℕ in Filter.atTop,
          Real.log c₀ / (t : ℝ) - 4 * Real.log M * (Real.sqrt (t : ℝ) / (t : ℝ)) ≤ o t / t := by
        refine (Filter.eventually_ge_atTop 1).mono fun t ht ↦ ?_
        have hlow_t := hC_lower ij.1 ij.2 hij_ne t ht; rw [hlam_eq] at hlow_t
        have hlog_le := Real.log_le_log (mul_pos hc₀_pos (Real.exp_pos _)) hlow_t
        rw [Real.log_mul hc₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
        have ho_ge : Real.log c₀ - 4 * Real.log M * Real.sqrt t ≤ o t := by dsimp [o]; linarith
        exact (by ring : Real.log c₀ / (t : ℝ) - 4 * Real.log M * (Real.sqrt (t : ℝ) / (t : ℝ)) =
          (Real.log c₀ - 4 * Real.log M * Real.sqrt (t : ℝ)) / (t : ℝ)) ▸
          div_le_div_of_nonneg_right ho_ge (Nat.cast_nonneg t)
      have h_high_ev : ∀ᶠ t : ℕ in Filter.atTop, o t / t ≤ Real.log ((n : ℝ) ^ 2) / (t : ℝ) := by
        refine (Filter.eventually_ge_atTop 1).mono fun t ht ↦ ?_
        have hlog_le := Real.log_le_log (hC_pos t) (hC_upper t)
        rw [Real.log_mul hn_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
        exact div_le_div_of_nonneg_right (by dsimp [o]; linarith) (Nat.cast_nonneg t)
      have h_lim_low : Filter.Tendsto
          (fun t : ℕ ↦ Real.log c₀ / (t : ℝ) - 4 * Real.log M * (Real.sqrt (t : ℝ) / (t : ℝ)))
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun t : ℕ ↦ Real.log c₀ / (t : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h2 : Filter.Tendsto (fun t : ℕ ↦ Real.sqrt (t : ℝ) / (t : ℝ))
            Filter.atTop (nhds 0) := by
          refine (tendsto_inv_atTop_zero.comp
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
          refine (Filter.eventually_ge_atTop 1).mono fun t ht ↦ ?_
          have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
          have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
          calc (Real.sqrt (t : ℝ))⁻¹
              = Real.sqrt (t : ℝ) / (Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ)) := by
                  field_simp [hsqrt_pos.ne']
            _ = Real.sqrt (t : ℝ) / (t : ℝ) := by rw [Real.mul_self_sqrt ht_pos.le]
        simpa using h1.sub (h2.const_mul (4 * Real.log M))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lim_low
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) h_low_ev h_high_ev
    · have hexp_o : Real.exp (lamStar * t + o t) = C t := by
        dsimp [o]; rw [add_sub_cancel, Real.exp_log (hC_pos t)]
      refine ⟨hexp_o.le, ?_⟩; rw [hexp_o]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; nlinarith
      nlinarith [hC_pos t]

/-- Finite-state minimax learning efficiency rate for a parametric family of `n ≥ 2` statistically
distinct bounded densities. -/
theorem proposition_1_param {a b M : ℝ} (hab : a < b) {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → BoundedDensity a b M)
    (hsep : ∀ i j : Fin n, i ≠ j → 0 < hellingerSqDensity (p i) (p j)) :
    let lamStar := maxChernoffExponent hn p
    lamStar < 0 ∧
      (∀ lam ∈ Set.Ioo lamStar 0,
        HasLearningEfficiency (minimaxRiskParam p) (fun t ↦ Real.exp (lam * t))) ∧
      ∃ o : ℕ → ℝ, Filter.Tendsto (fun t ↦ o t / t) Filter.atTop (nhds 0) ∧
        ∀ t : ℕ,
          Real.exp (lamStar * t + o t) ≤ minimaxRiskParam p t ∧
            minimaxRiskParam p t ≤ (n : ℝ) ^ 2 * Real.exp (lamStar * t + o t) := by
  have hi0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine proposition_1_aux hab hn p hsep (minimaxRiskParam p)
    (fun t ↦ minimaxRiskParam_pos_of_two_distinct (measurable_of_countable p) hab (hsep _ _ hi0) t)
    ?_ (fun t ↦ mle_upper_bound hab hn p hsep t)
  intro i j hij t ht; rw [minimaxRiskParam_def]
  refine le_csInf ⟨_, fun _ ↦ i, measurable_const, rfl⟩ fun r hr ↦ ?_
  obtain ⟨θhat, hθhat, rfl⟩ := hr
  have hbdd : BddAbove (Set.range fun k : Fin n ↦
      expectedHellingerRisk (p k) t (fun xs ↦ p (θhat xs))) :=
    ⟨2, by rintro _ ⟨k, rfl⟩; exact expectedHellingerRisk_le_two hab (p k) t _⟩
  exact (tilted_chebyshev_lower_bound hab (p i) (p j) (hsep i j hij) t ht
    (fun xs ↦ p (θhat xs)) ((measurable_of_countable p).comp hθhat)).trans
    (max_le (le_csSup hbdd ⟨i, rfl⟩) (le_csSup hbdd ⟨j, rfl⟩))

/-- Finite-state minimax learning efficiency rate for the nonparametric range `Set.range p` of
`n ≥ 2` statistically distinct bounded densities. -/
theorem proposition_1_set {a b M : ℝ} (hab : a < b) {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → BoundedDensity a b M)
    (hsep : ∀ i j : Fin n, i ≠ j → 0 < hellingerSqDensity (p i) (p j)) :
    let lamStar := maxChernoffExponent hn p
    lamStar < 0 ∧
      (∀ lam ∈ Set.Ioo lamStar 0,
        HasLearningEfficiency (minimaxRiskSet (Set.range p)) (fun t ↦ Real.exp (lam * t))) ∧
      ∃ o : ℕ → ℝ, Filter.Tendsto (fun t ↦ o t / t) Filter.atTop (nhds 0) ∧
        ∀ t : ℕ,
          Real.exp (lamStar * t + o t) ≤ minimaxRiskSet (Set.range p) t ∧
            minimaxRiskSet (Set.range p) t ≤ (n : ℝ) ^ 2 * Real.exp (lamStar * t + o t) := by
  have hi0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine proposition_1_aux hab hn p hsep (minimaxRiskSet (Set.range p))
    (fun t ↦ minimaxRiskSet_pos_of_two_distinct hab (P := Set.range p)
      (p₁ := p ⟨0, by omega⟩) (p₂ := p ⟨1, by omega⟩) ⟨⟨0, by omega⟩, rfl⟩ ⟨⟨1, by omega⟩, rfl⟩
      (hsep _ _ hi0) t)
    ?_ (fun t ↦ (minimaxRiskSet_range_le_minimaxRiskParam (measurable_of_countable p) t).trans
      (mle_upper_bound hab hn p hsep t))
  intro i j hij t ht; rw [minimaxRiskSet_def]
  refine le_csInf ⟨_, fun _ ↦ p i, measurable_const, fun _ ↦ ⟨i, rfl⟩, rfl⟩ fun r hr ↦ ?_
  obtain ⟨est, hest, _, rfl⟩ := hr
  have hbdd : BddAbove ((fun q ↦ expectedHellingerRisk q t est) '' Set.range p) :=
    ⟨2, by rintro _ ⟨q, _, rfl⟩; exact expectedHellingerRisk_le_two hab q t est⟩
  exact (tilted_chebyshev_lower_bound hab (p i) (p j) (hsep i j hij) t ht est hest).trans
    (max_le (le_csSup hbdd ⟨p i, ⟨i, rfl⟩, rfl⟩) (le_csSup hbdd ⟨p j, ⟨j, rfl⟩, rfl⟩))

end MinimaxRiskAndEfficiency

end Papers.arxiv_2408_14949
