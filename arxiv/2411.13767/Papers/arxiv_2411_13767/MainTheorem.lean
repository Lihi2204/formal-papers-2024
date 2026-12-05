module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram Bogart, Santiago Morales,
   "Improved Upper Bounds on Key Invariants of Erdős-Rényi Numerical Semigroups",
   arXiv:2411.13767, https://arxiv.org/abs/2411.13767. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13767.AperyFailureBound
public import Papers.arxiv_2411_13767.DeLoeraConstantProb
public import Papers.arxiv_2411_13767.TailBound

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Asymptotic Upper Bounds and Sandwich Estimates for Erdős–Rényi Numerical Semigroups

Proof of the main polylogarithmic expectation upper bounds, asymptotic sandwich inequalities,
conjecture consistency relations, and concrete intended-domain benchmarks in Lean with standard
axioms from Bogart and Morales, *Improved Upper Bounds on Key Invariants of Erdős-Rényi Numerical
Semigroups* (`arXiv:2411.13767`).

## Main declarations

- `frobeniusCutoff`, `frobeniusCutoff_def`, `one_lt_frobeniusCutoff`,
  `frobeniusNat_lt_frobeniusCutoff_of_mem_eventAperyBounded`,
  `measureReal_frobeniusNat_ge_frobeniusCutoff_le`,
  `measureReal_frobeniusNat_ge_frobeniusCutoff_isLittleO`,
  `tailFactor_frobeniusCutoff_isBigO`,
  `tendsto_setIntegral_frobeniusNat_ge_frobeniusCutoff_zero`: threshold function `u(p)` and `o(1)`
  vanishing of the Frobenius tail integral `∫_{F(S) ≥ u(p)} F(S) dS(p)` as `p → 0⁺`.
- `integral_frobeniusNat_unconstrained_le_frobeniusCutoff_add_tail`,
  `integral_frobeniusNat_unconstrained_le_frobeniusCutoff_add_mul`,
  `integral_frobeniusNat_unconstrained_isBigO`,
  `integral_numericalGenus_le_integral_frobeniusNat_unconstrained`,
  `integral_numericalGenus_unconstrained_isBigO`,
  `integral_ncard_inter_Icc_unconstrainedErGeneratorMeasure`,
  `integral_embeddingDimension_unconstrained_le_head_add_tail`,
  `integral_embeddingDimension_unconstrained_isBigO`,
  `bogart_morales_main_theorem`: main asymptotic upper bounds `E[e(S(p))] = O((log(1 / p)) ^ 3)` and
  `E[g(S(p))] ≤ E[F(S(p))] = O((1 / p) (log(1 / p)) ^ 3)` as `p → 0⁺`.
- `exists_pos_frobeniusNat_sandwich`, `exists_pos_numericalGenus_sandwich`,
  `exists_pos_embeddingDimension_sandwich`,
  `integral_frobeniusNat_unconstrained_isTheta_one_div_mul_embeddingDimension`,
  `bogartMoralesFrobeniusConjecture_iff_embeddingConjecture`,
  `bogart_morales_main_of_conjecture`: asymptotic sandwich bounds in base-`2` logarithms and
  consistency/equivalence properties of `BogartMoralesConjecture`.
- `frobeniusNat_closure_three_five`, `tendsto_measureReal_eventD3Floor_one`,
  `tendsto_measureReal_eventD3_one`, `tendsto_measureReal_eventAperyBounded_one`,
  `tendsto_measureReal_frobeniusNat_lt_frobeniusCutoff_one`,
  `eventually_aperyEvents_pos_and_expectations_pos`: concrete deterministic and probabilistic
  non-vacuity witnesses on the paper's intended domain.

## Source correspondence

Source paper: `paper.tex` (`arXiv:2411.13767`).
- Section 1, Theorem 1.6 (`thm:main`, `lines 188–194`) and Section 4 (`lines 438–481`):
  `frobeniusCutoff`, `tendsto_setIntegral_frobeniusNat_ge_frobeniusCutoff_zero`,
  `integral_frobeniusNat_unconstrained_isBigO`,
  `integral_numericalGenus_le_integral_frobeniusNat_unconstrained`,
  `integral_embeddingDimension_unconstrained_isBigO`, `bogart_morales_main_theorem`.
- Section 5 (`lines 486–497`): `exists_pos_frobeniusNat_sandwich`,
  `exists_pos_embeddingDimension_sandwich`, `bogart_morales_main_of_conjecture`.

## Formalization notes

None in this module (in Section 4 line 476, counting selected generators up to
`⌊2 * frobeniusCutoff p⌋₊ + 1` rather than unrounded `2 * u(p)` covers the `2 * F(S) + 1`
minimal-generator window from line 474 for non-integer `u(p)`; in Section 5 line 489, the constant
lower bound `K₃ ≤ E[e(S(M, p))]` holds for `S(p)` and eventually in `M` as `M → ∞` per Theorem 1.4
and line 521, while the upper bound holds uniformly for all `M : ℕ`).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2411_13767

/-! ### 1. Threshold Function `frobeniusCutoff` and Tail-Integral `o(1)` Decay -/

/-- Explicit Frobenius cutoff function `u(p) = (216 / log 2 + 1) * ((1 / p) * (log(1 / p)) ^ 3)`
dominating the Apéry-set upper bound `36 f(p) log₂(6 f(p))` on `(0, exp(-1))`. -/
@[expose] noncomputable def frobeniusCutoff (p : ℝ) : ℝ :=
  (216 / Real.log 2 + 1) * ((1 / p) * (Real.log (1 / p)) ^ 3)

/-- Definitional unfolding of `frobeniusCutoff`. -/
theorem frobeniusCutoff_def (p : ℝ) :
    frobeniusCutoff p = (216 / Real.log 2 + 1) * ((1 / p) * (Real.log (1 / p)) ^ 3) := by rfl

private lemma exp_neg_one_lt_one : Real.exp (-1) < 1 :=
  Real.exp_lt_one_iff.mpr (by norm_num)

private lemma mem_Ioo_zero_one_of_lt_exp_neg_one {p : ℝ}
    (hp : p ∈ Set.Ioo 0 (Real.exp (-1))) : p ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨hp.1, hp.2.trans exp_neg_one_lt_one⟩

private lemma exp_one_lt_one_div_of_lt_exp_neg_one {p : ℝ}
    (hp : p ∈ Set.Ioo 0 (Real.exp (-1))) : Real.exp 1 < 1 / p := by
  have hp_lt : p < (Real.exp 1)⁻¹ := by simpa [Real.exp_neg] using hp.2
  exact (lt_div_iff₀ hp.1).mpr
    ((mul_lt_mul_of_pos_left hp_lt (Real.exp_pos 1)).trans_eq
      (mul_inv_cancel₀ (Real.exp_pos 1).ne'))

private lemma one_lt_log_one_div_of_lt_exp_neg_one {p : ℝ}
    (hp : p ∈ Set.Ioo 0 (Real.exp (-1))) : 1 < Real.log (1 / p) := by
  simpa using Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_one_div_of_lt_exp_neg_one hp)

private lemma nhdsWithin_Ioo_zero_exp_neg_one :
    Set.Ioo (0 : ℝ) (Real.exp (-1)) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
  mem_nhdsWithin.mpr ⟨Set.Iio (Real.exp (-1)), isOpen_Iio, Real.exp_pos (-1),
    fun _ hx ↦ ⟨hx.2, hx.1⟩⟩

private lemma nhdsWithin_Ioo_zero_one :
    Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
  mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, one_pos, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩

private lemma nhdsWithin_Ioo_zero_half :
    Set.Ioo (0 : ℝ) (1 / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
  mem_nhdsWithin.mpr ⟨Set.Iio (1 / 2), isOpen_Iio, by norm_num, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩

private lemma tendsto_log_one_div_atTop' :
    Tendsto (fun p : ℝ ↦ Real.log (1 / p)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  simpa only [Function.comp_def, one_div] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

/-- For every `p ∈ (0, 1)`, `0 < frobeniusCutoff p`. -/
theorem frobeniusCutoff_pos {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : 0 < frobeniusCutoff p := by
  rw [frobeniusCutoff_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp : 0 < Real.log (1 / p) := Real.log_pos (one_lt_one_div hp.1 hp.2)
  have hp0 : 0 < p := hp.1
  positivity

/-- For every `p ∈ (0, exp(-1))`, `1 < frobeniusCutoff p`. -/
theorem one_lt_frobeniusCutoff {p : ℝ} (hp : p ∈ Set.Ioo 0 (Real.exp (-1))) :
    1 < frobeniusCutoff p := by
  rw [frobeniusCutoff_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hconst : 1 < 216 / Real.log 2 + 1 := by
    linarith [div_pos (by norm_num : (0 : ℝ) < 216) hlog2]
  have hexp1 := exp_one_lt_one_div_of_lt_exp_neg_one hp
  have h1p : 1 < 1 / p := lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hexp1
  have hlogp : 1 < Real.log (1 / p) := one_lt_log_one_div_of_lt_exp_neg_one hp
  have hpow : 1 < (Real.log (1 / p)) ^ 3 := one_lt_pow₀ hlogp (by norm_num)
  have hprod : 1 < (1 / p) * (Real.log (1 / p)) ^ 3 := by nlinarith
  nlinarith

/-- Asymptotic order `frobeniusCutoff p = O((1 / p) * (Real.log (1 / p)) ^ 3)` as `p → 0⁺`. -/
theorem frobeniusCutoff_isBigO :
    frobeniusCutoff =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun p : ℝ ↦ (1 / p) * (Real.log (1 / p)) ^ 3) := by
  refine IsBigO.of_bound (216 / Real.log 2 + 1) ?_
  filter_upwards [nhdsWithin_Ioo_zero_one] with p hp
  have hlogp : 0 < Real.log (1 / p) := Real.log_pos (one_lt_one_div hp.1 hp.2)
  have hp0 : 0 < p := hp.1
  rw [Real.norm_of_nonneg (frobeniusCutoff_pos hp).le,
    Real.norm_of_nonneg (by positivity), frobeniusCutoff_def]

/-- For `p ∈ (0, exp(-1))`, every generator set `A ∈ eventAperyBounded p` satisfies the strict
inequality `(frobeniusNat (AddSubmonoid.closure A) : ℝ) < frobeniusCutoff p`. -/
theorem frobeniusNat_lt_frobeniusCutoff_of_mem_eventAperyBounded
    {p : ℝ} (hp : p ∈ Set.Ioo 0 (Real.exp (-1))) {A : Set ℕ} (hA : A ∈ eventAperyBounded p) :
    (frobeniusNat (AddSubmonoid.closure A) : ℝ) < frobeniusCutoff p := by
  obtain ⟨hF1, hF2⟩ := frobeniusNat_le_of_mem_eventAperyBounded hA
  have h3 := aperyUpperBound_le_const_mul hp.1 hp.2.le
  have hp0 : 0 < p := hp.1
  have hlog : 0 < Real.log (1 / p) :=
    lt_trans zero_lt_one (one_lt_log_one_div_of_lt_exp_neg_one hp)
  have hterm : 0 < (1 / p) * (Real.log (1 / p)) ^ 3 := by positivity
  rw [frobeniusCutoff_def]
  linarith

/-- For `p ∈ (0, exp(-1))`, the probability under `unconstrainedErSemigroupMeasure p` that
`frobeniusCutoff p ≤ (frobeniusNat S : ℝ)` is bounded above by the probability of
`(eventAperyBounded p)ᶜ` under `unconstrainedErGeneratorMeasure p`. -/
theorem measureReal_frobeniusNat_ge_frobeniusCutoff_le
    {p : ℝ} (hp : p ∈ Set.Ioo 0 (Real.exp (-1))) :
    (unconstrainedErSemigroupMeasure p).real
        {S : AddSubmonoid ℕ | frobeniusCutoff p ≤ (frobeniusNat S : ℝ)} ≤
      (unconstrainedErGeneratorMeasure p).real (eventAperyBounded p)ᶜ := by
  rw [measureReal_def, unconstrainedErSemigroupMeasure_def,
    Measure.map_apply measurable_addSubmonoid_closure
      (measurableSet_frobeniusNat_ge (frobeniusCutoff p)),
    ← measureReal_def]
  exact measureReal_mono fun A hge hA ↦
    not_lt_of_ge hge (frobeniusNat_lt_frobeniusCutoff_of_mem_eventAperyBounded hp hA)

/-- Tail probability above `frobeniusCutoff p` decays as `o(p ^ 4)` as `p → 0⁺`. -/
theorem measureReal_frobeniusNat_ge_frobeniusCutoff_isLittleO :
    (fun p : ℝ ↦ (unconstrainedErSemigroupMeasure p).real
        {S : AddSubmonoid ℕ | frobeniusCutoff p ≤ (frobeniusNat S : ℝ)})
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ (4 : ℕ)) := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) measureReal_compl_eventAperyBounded_isLittleO
  filter_upwards [nhdsWithin_Ioo_zero_exp_neg_one] with p hp
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_frobeniusNat_ge_frobeniusCutoff_le hp

private lemma tendsto_mul_log_one_div_pow_three_zero :
    Tendsto (fun p : ℝ ↦ p * (Real.log (1 / p)) ^ (3 : ℕ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have h_atTop : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (3 : ℕ) / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  have hcomp := h_atTop.comp tendsto_inv_nhdsGT_zero
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  simp only [Function.comp_apply, one_div]
  rw [div_inv_eq_mul, mul_comm]

/-- As `p → 0⁺`, `frobeniusCutoff p = o(1 / p ^ 2)`. -/
theorem frobeniusCutoff_isLittleO_inv_sq :
    frobeniusCutoff =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ 1 / p ^ (2 : ℕ)) := by
  have hprod := tendsto_mul_log_one_div_pow_three_zero.const_mul (216 / Real.log 2 + 1)
  rw [mul_zero] at hprod
  have hratio : Tendsto (fun p : ℝ ↦ frobeniusCutoff p / (1 / p ^ (2 : ℕ)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp_pos : (0 : ℝ) < p := hp
    rw [frobeniusCutoff_def]
    field_simp [hp_pos.ne']
  exact isLittleO_of_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with p hp h0
    have hp_pos : (0 : ℝ) < p := hp
    exact absurd h0 (one_div_ne_zero (pow_ne_zero 2 hp_pos.ne'))) hratio

/-- Conditional tail upper-bound factor `8 / p ^ 4 + 4 * frobeniusCutoff p / p ^ 2 +
(frobeniusCutoff p) ^ 2` is `O(1 / p ^ 4)` as `p → 0⁺`. -/
theorem tailFactor_frobeniusCutoff_isBigO :
    (fun p : ℝ ↦ 8 / p ^ (4 : ℕ) + 4 * frobeniusCutoff p / p ^ (2 : ℕ) +
        (frobeniusCutoff p) ^ (2 : ℕ))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ 1 / p ^ (4 : ℕ)) := by
  refine IsBigO.of_bound 13 ?_
  filter_upwards [nhdsWithin_Ioo_zero_exp_neg_one,
    frobeniusCutoff_isLittleO_inv_sq.bound zero_lt_one] with p hp hle
  have hp1 := mem_Ioo_zero_one_of_lt_exp_neg_one hp
  have hp0 : 0 < p := hp.1
  have hu_pos : 0 < frobeniusCutoff p := frobeniusCutoff_pos hp1
  rw [one_mul, Real.norm_of_nonneg hu_pos.le, Real.norm_of_nonneg (by positivity)] at hle
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hterm2 : 4 * frobeniusCutoff p / p ^ (2 : ℕ) ≤ 4 / p ^ (4 : ℕ) := by
    calc 4 * frobeniusCutoff p / p ^ (2 : ℕ)
        ≤ 4 * (1 / p ^ (2 : ℕ)) / p ^ (2 : ℕ) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 4 / p ^ (4 : ℕ) := by field_simp [hp0.ne']
  have hterm3 : (frobeniusCutoff p) ^ (2 : ℕ) ≤ 1 / p ^ (4 : ℕ) := by
    calc (frobeniusCutoff p) ^ (2 : ℕ)
        ≤ (1 / p ^ (2 : ℕ)) ^ (2 : ℕ) := pow_le_pow_left₀ hu_pos.le hle 2
      _ = 1 / p ^ (4 : ℕ) := by field_simp [hp0.ne']
  have hsum13 : 8 / p ^ (4 : ℕ) + 4 / p ^ (4 : ℕ) + 1 / p ^ (4 : ℕ) =
      13 * (1 / p ^ (4 : ℕ)) := by ring
  linarith

/-- As `p → 0⁺`, the Frobenius tail integral
`∫_{frobeniusCutoff p ≤ F(S)} F(S) d(unconstrainedErSemigroupMeasure p)` converges to `0`. -/
theorem tendsto_setIntegral_frobeniusNat_ge_frobeniusCutoff_zero :
    Tendsto
      (fun p : ℝ ↦ ∫ S in {S : AddSubmonoid ℕ | frobeniusCutoff p ≤ (frobeniusNat S : ℝ)},
        (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hprod_o := measureReal_frobeniusNat_ge_frobeniusCutoff_isLittleO.mul_isBigO
    tailFactor_frobeniusCutoff_isBigO
  have hbigO_one : (fun p : ℝ ↦ p ^ (4 : ℕ) * (1 / p ^ (4 : ℕ)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp_pos : (0 : ℝ) < p := hp
    have h1 : p ^ (4 : ℕ) * (1 / p ^ (4 : ℕ)) = 1 := by field_simp [hp_pos.ne']
    rw [h1]; simp
  have hprod_zero := (isLittleO_one_iff ℝ).mp (hprod_o.trans_isBigO hbigO_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod_zero
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _) ?_
  filter_upwards [nhdsWithin_Ioo_zero_exp_neg_one] with p hp
  have hp1 := mem_Ioo_zero_one_of_lt_exp_neg_one hp
  exact setIntegral_frobeniusNat_ge_le hp1 (frobeniusCutoff_pos hp1).le

/-- Little-`o` formulation `∫_{frobeniusCutoff p ≤ F(S)} F(S) dS(p) = o(1)` as `p → 0⁺`. -/
theorem setIntegral_frobeniusNat_ge_frobeniusCutoff_isLittleO_one :
    (fun p : ℝ ↦ ∫ S in {S : AddSubmonoid ℕ | frobeniusCutoff p ≤ (frobeniusNat S : ℝ)},
        (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (isLittleO_one_iff ℝ).mpr tendsto_setIntegral_frobeniusNat_ge_frobeniusCutoff_zero

/-! ### 2. Main Polylogarithmic Expectation Upper Bounds (`bogart_morales_main_theorem`) -/

/-- Head-and-tail decomposition bound on expected Frobenius number for `p ∈ (0, exp(-1))`:
`E[F(S(p))] ≤ frobeniusCutoff p + ∫_{frobeniusCutoff p ≤ F(S)} F(S) dS(p)`. -/
theorem integral_frobeniusNat_unconstrained_le_frobeniusCutoff_add_tail
    {p : ℝ} (hp : p ∈ Set.Ioo 0 (Real.exp (-1))) :
    ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p ≤
      frobeniusCutoff p +
        ∫ S in {S : AddSubmonoid ℕ | frobeniusCutoff p ≤ (frobeniusNat S : ℝ)},
          (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p := by
  let μ := unconstrainedErSemigroupMeasure p
  let T : Set (AddSubmonoid ℕ) := {S : AddSubmonoid ℕ | frobeniusCutoff p ≤ (frobeniusNat S : ℝ)}
  have hp1 := mem_Ioo_zero_one_of_lt_exp_neg_one hp
  have hu_pos : 0 < frobeniusCutoff p := frobeniusCutoff_pos hp1
  have hT_meas : MeasurableSet T := measurableSet_frobeniusNat_ge (frobeniusCutoff p)
  have hint := integrable_frobeniusNat_unconstrainedEr hp1
  rw [← integral_add_compl hT_meas hint, add_comm]
  refine add_le_add ?_ le_rfl
  have hae_head : ∀ᵐ S ∂μ.restrict Tᶜ, (frobeniusNat S : ℝ) ≤ frobeniusCutoff p :=
    (ae_restrict_iff' hT_meas.compl).mpr (Eventually.of_forall fun _ hS ↦ (not_le.mp hS).le)
  have hmono := setIntegral_mono_ae_restrict hint.integrableOn
    (integrable_const (frobeniusCutoff p)).integrableOn hae_head
  rw [setIntegral_const, smul_eq_mul] at hmono
  have hprob_le : μ.real Tᶜ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact hmono.trans ((mul_le_mul_of_nonneg_right hprob_le hu_pos.le).trans_eq (one_mul _))

/-- Pointwise upper bound on `E[F(S(p))]` for `p ∈ (0, exp(-1))` in terms of `frobeniusCutoff p`
and `(eventAperyBounded p)ᶜ`. -/
theorem integral_frobeniusNat_unconstrained_le_frobeniusCutoff_add_mul
    {p : ℝ} (hp : p ∈ Set.Ioo 0 (Real.exp (-1))) :
    ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p ≤
      frobeniusCutoff p +
        (unconstrainedErGeneratorMeasure p).real (eventAperyBounded p)ᶜ *
          (8 / p ^ (4 : ℕ) + 4 * frobeniusCutoff p / p ^ (2 : ℕ) +
            (frobeniusCutoff p) ^ (2 : ℕ)) := by
  have hp1 := mem_Ioo_zero_one_of_lt_exp_neg_one hp
  have hp0 : 0 < p := hp.1
  have hu_pos : 0 < frobeniusCutoff p := frobeniusCutoff_pos hp1
  exact (integral_frobeniusNat_unconstrained_le_frobeniusCutoff_add_tail hp).trans
    (add_le_add le_rfl ((setIntegral_frobeniusNat_ge_le hp1 hu_pos.le).trans
      (mul_le_mul_of_nonneg_right (measureReal_frobeniusNat_ge_frobeniusCutoff_le hp)
        (by positivity))))

/-- Main asymptotic upper bound on expected Frobenius number:
`E[F(S(p))] = O((1 / p) * (Real.log (1 / p)) ^ 3)` as `p → 0⁺`. -/
theorem integral_frobeniusNat_unconstrained_isBigO :
    (fun p : ℝ ↦ ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (1 / p) * (Real.log (1 / p)) ^ 3) := by
  refine IsBigO.of_bound (216 / Real.log 2 + 2) ?_
  have hev_tail := tendsto_setIntegral_frobeniusNat_ge_frobeniusCutoff_zero.eventually
    (eventually_lt_nhds zero_lt_one)
  filter_upwards [nhdsWithin_Ioo_zero_exp_neg_one, hev_tail] with p hp htail
  have hp0 : 0 < p := hp.1
  have h1p : 1 < 1 / p :=
    lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) (exp_one_lt_one_div_of_lt_exp_neg_one hp)
  have hpow : 1 < (Real.log (1 / p)) ^ 3 :=
    one_lt_pow₀ (one_lt_log_one_div_of_lt_exp_neg_one hp) (by norm_num)
  have hscale_gt1 : 1 < (1 / p) * (Real.log (1 / p)) ^ 3 := by nlinarith
  have hdecomp := integral_frobeniusNat_unconstrained_le_frobeniusCutoff_add_tail hp
  have hcut := frobeniusCutoff_def p
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  linarith

/-- For every `p ∈ (0, 1)`, the expected genus does not exceed the expected Frobenius number under
`unconstrainedErSemigroupMeasure p`. -/
theorem integral_numericalGenus_le_integral_frobeniusNat_unconstrained
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ S, (S.numericalGenus : ℝ) ∂unconstrainedErSemigroupMeasure p ≤
      ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p :=
  integral_mono (integrable_numericalGenus_unconstrainedEr hp)
    (integrable_frobeniusNat_unconstrainedEr hp)
    fun S ↦ by exact_mod_cast numericalGenus_le_frobeniusNat S

/-- Asymptotic upper bound on expected genus:
`E[g(S(p))] = O((1 / p) * (Real.log (1 / p)) ^ 3)` as `p → 0⁺`. -/
theorem integral_numericalGenus_unconstrained_isBigO :
    (fun p : ℝ ↦ ∫ S, (S.numericalGenus : ℝ) ∂unconstrainedErSemigroupMeasure p)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (1 / p) * (Real.log (1 / p)) ^ 3) := by
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) integral_frobeniusNat_unconstrained_isBigO
  filter_upwards [nhdsWithin_Ioo_zero_one] with p hp
  rw [one_mul, Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]
  exact integral_numericalGenus_le_integral_frobeniusNat_unconstrained hp

private lemma cast_ncard_inter_Icc_eq_sum_indicator (N : ℕ) (A : Set ℕ) :
    ((A ∩ Set.Icc 1 N).ncard : ℝ) =
      ∑ n ∈ Finset.Icc 1 N,
        ({B : Set ℕ | n ∈ B} : Set (Set ℕ)).indicator (fun _ ↦ (1 : ℝ)) A := by
  classical
  let G : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ A)
  have hcoe : (G : Set ℕ) = A ∩ Set.Icc 1 N := by
    ext x; simp [G]; tauto
  rw [← hcoe, Set.ncard_coe_finset, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n ∈ A <;> simp [hn]

/-- For every `N : ℕ` and `p : ℝ`, `(A ∩ Set.Icc 1 N).ncard` is integrable under
`unconstrainedErGeneratorMeasure p`. -/
theorem integrable_ncard_inter_Icc_unconstrainedErGeneratorMeasure (N : ℕ) (p : ℝ) :
    Integrable (fun A : Set ℕ ↦ ((A ∩ Set.Icc 1 N).ncard : ℝ))
      (unconstrainedErGeneratorMeasure p) := by
  rw [funext (cast_ncard_inter_Icc_eq_sum_indicator N)]
  exact integrable_finsetSum (Finset.Icc 1 N) fun n _ ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_setOfPred.mpr (measurable_set_mem n))

/-- Expected number of selected generators in `{1, …, N}` under `unconstrainedErGeneratorMeasure p`
(`p ∈ [0, 1]`) equals `N * p`. -/
theorem integral_ncard_inter_Icc_unconstrainedErGeneratorMeasure
    (N : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∫ A, ((A ∩ Set.Icc 1 N).ncard : ℝ) ∂unconstrainedErGeneratorMeasure p = (N : ℝ) * p := by
  rw [funext (cast_ncard_inter_Icc_eq_sum_indicator N),
    integral_finsetSum (Finset.Icc 1 N) fun n _ ↦
      (integrable_const (1 : ℝ)).indicator (measurableSet_setOfPred.mpr (measurable_set_mem n))]
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ∫ A, ({B : Set ℕ | n ∈ B} : Set (Set ℕ)).indicator (fun _ ↦ (1 : ℝ)) A
          ∂unconstrainedErGeneratorMeasure p = p := fun n hn ↦ by
    rw [integral_indicator_const (1 : ℝ) (measurableSet_setOfPred.mpr (measurable_set_mem n)),
      smul_eq_mul, mul_one,
      unconstrainedErGeneratorMeasure_real_mem (Finset.mem_Icc.mp hn).1 hp]
  have hcard : N + 1 - 1 = N := by omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, hcard, nsmul_eq_mul]

/-- Head-and-tail decomposition bound on expected embedding dimension for `p ∈ (0, exp(-1))`:
`E[e(S(p))] ≤ (⌊2 * frobeniusCutoff p⌋₊ + 1) * p + 2 * ∫_{frobeniusCutoff p ≤ F(S)} F(S) dS(p)`. -/
theorem integral_embeddingDimension_unconstrained_le_head_add_tail
    {p : ℝ} (hp : p ∈ Set.Ioo 0 (Real.exp (-1))) :
    ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p ≤
      ((⌊2 * frobeniusCutoff p⌋₊ + 1 : ℕ) : ℝ) * p +
        2 * ∫ S in {S : AddSubmonoid ℕ | frobeniusCutoff p ≤ (frobeniusNat S : ℝ)},
          (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p := by
  have hp1 := mem_Ioo_zero_one_of_lt_exp_neg_one hp
  have hp_Icc : p ∈ Set.Icc 0 1 := ⟨hp1.1.le, hp1.2.le⟩
  have hu_gt1 : 1 < frobeniusCutoff p := one_lt_frobeniusCutoff hp
  let P := unconstrainedErGeneratorMeasure p
  let T : Set (AddSubmonoid ℕ) := {S : AddSubmonoid ℕ | frobeniusCutoff p ≤ (frobeniusNat S : ℝ)}
  have hT_meas : MeasurableSet T := measurableSet_frobeniusNat_ge (frobeniusCutoff p)
  let E_tail : Set (Set ℕ) := AddSubmonoid.closure ⁻¹' T
  have hE_meas : MeasurableSet E_tail := hT_meas.preimage measurable_addSubmonoid_closure
  have he_meas : Measurable (fun S : AddSubmonoid ℕ ↦ (S.embeddingDimension : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp measurable_embeddingDimension
  have hF_meas : Measurable (fun S : AddSubmonoid ℕ ↦ (frobeniusNat S : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp measurable_frobeniusNat
  have he_int : Integrable (fun A : Set ℕ ↦ ((AddSubmonoid.closure A).embeddingDimension : ℝ)) P :=
    (integrable_map_measure he_meas.aestronglyMeasurable
      measurable_addSubmonoid_closure.aemeasurable).mp
      (unconstrainedErSemigroupMeasure_def p ▸ integrable_embeddingDimension_unconstrainedEr hp1)
  have hF_int : Integrable (fun A : Set ℕ ↦ (frobeniusNat (AddSubmonoid.closure A) : ℝ)) P :=
    (integrable_map_measure hF_meas.aestronglyMeasurable
      measurable_addSubmonoid_closure.aemeasurable).mp
      (unconstrainedErSemigroupMeasure_def p ▸ integrable_frobeniusNat_unconstrainedEr hp1)
  have hsplit : ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p =
      (∫ A in E_tailᶜ, ((AddSubmonoid.closure A).embeddingDimension : ℝ) ∂P) +
        ∫ A in E_tail, ((AddSubmonoid.closure A).embeddingDimension : ℝ) ∂P := by
    rw [unconstrainedErSemigroupMeasure_def,
      integral_map measurable_addSubmonoid_closure.aemeasurable he_meas.aestronglyMeasurable,
      ← integral_add_compl hE_meas he_int, add_comm]
  let N : ℕ := ⌊2 * frobeniusCutoff p⌋₊ + 1
  have hY_int := integrable_ncard_inter_Icc_unconstrainedErGeneratorMeasure N p
  have hhead : ∫ A in E_tailᶜ, ((AddSubmonoid.closure A).embeddingDimension : ℝ) ∂P ≤
      (N : ℝ) * p := by
    have hae_head : ∀ᵐ A ∂P.restrict E_tailᶜ,
        ((AddSubmonoid.closure A).embeddingDimension : ℝ) ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ) := by
      rw [ae_restrict_iff' hE_meas.compl]
      filter_upwards [ae_isNumericalSemigroup_unconstrainedErGeneratorMeasure hp1] with A hnsg hnot
      exact_mod_cast embeddingDimension_le_ncard_generators_Icc_floor rfl hnsg (not_le.mp hnot).le
    calc ∫ A in E_tailᶜ, ((AddSubmonoid.closure A).embeddingDimension : ℝ) ∂P
        ≤ ∫ A in E_tailᶜ, ((A ∩ Set.Icc 1 N).ncard : ℝ) ∂P :=
          setIntegral_mono_ae_restrict he_int.integrableOn hY_int.integrableOn hae_head
      _ ≤ ∫ A, ((A ∩ Set.Icc 1 N).ncard : ℝ) ∂P :=
          setIntegral_le_integral hY_int (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      _ = (N : ℝ) * p := integral_ncard_inter_Icc_unconstrainedErGeneratorMeasure N hp_Icc
  have htail : ∫ A in E_tail, ((AddSubmonoid.closure A).embeddingDimension : ℝ) ∂P ≤
      2 * ∫ S in T, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p := by
    have hae_tail : ∀ᵐ A ∂P.restrict E_tail,
        ((AddSubmonoid.closure A).embeddingDimension : ℝ) ≤
          2 * (frobeniusNat (AddSubmonoid.closure A) : ℝ) := by
      rw [ae_restrict_iff' hE_meas]
      filter_upwards [ae_isNumericalSemigroup_unconstrainedErGeneratorMeasure hp1] with A hnsg hge
      have hge' : frobeniusCutoff p ≤ (frobeniusNat (AddSubmonoid.closure A) : ℝ) := hge
      have hne : AddSubmonoid.closure A ≠ ⊤ := fun htop ↦ by
        rw [htop, frobeniusNat_top, Nat.cast_zero] at hge'; linarith
      exact_mod_cast embeddingDimension_le_two_mul_frobeniusNat hne hnsg
    calc ∫ A in E_tail, ((AddSubmonoid.closure A).embeddingDimension : ℝ) ∂P
        ≤ ∫ A in E_tail, 2 * (frobeniusNat (AddSubmonoid.closure A) : ℝ) ∂P :=
          setIntegral_mono_ae_restrict he_int.integrableOn (hF_int.const_mul 2).integrableOn
            hae_tail
      _ = 2 * ∫ A in E_tail, (frobeniusNat (AddSubmonoid.closure A) : ℝ) ∂P :=
          integral_const_mul 2 _
      _ = 2 * ∫ S in T, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p := by
          congr 1
          rw [unconstrainedErSemigroupMeasure_def,
            setIntegral_map hT_meas hF_meas.aestronglyMeasurable
              measurable_addSubmonoid_closure.aemeasurable]
  rw [hsplit]
  exact add_le_add hhead htail

/-- Main asymptotic upper bound on expected embedding dimension:
`E[e(S(p))] = O((Real.log (1 / p)) ^ 3)` as `p → 0⁺`. -/
theorem integral_embeddingDimension_unconstrained_isBigO :
    (fun p : ℝ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (Real.log (1 / p)) ^ 3) := by
  refine IsBigO.of_bound (2 * (216 / Real.log 2 + 1) + 2) ?_
  have hev_tail : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∫ S in {S : AddSubmonoid ℕ | frobeniusCutoff p ≤ (frobeniusNat S : ℝ)},
        (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p < 1 / 2 :=
    tendsto_setIntegral_frobeniusNat_ge_frobeniusCutoff_zero.eventually
      (eventually_lt_nhds (by norm_num))
  filter_upwards [nhdsWithin_Ioo_zero_exp_neg_one, hev_tail] with p hp htail
  have hp1 := mem_Ioo_zero_one_of_lt_exp_neg_one hp
  have hp0 : 0 < p := hp.1
  have hu_pos : 0 < frobeniusCutoff p := frobeniusCutoff_pos hp1
  have hlog : 1 < Real.log (1 / p) := one_lt_log_one_div_of_lt_exp_neg_one hp
  have hpow : 1 < (Real.log (1 / p)) ^ 3 := one_lt_pow₀ hlog (by norm_num)
  have hfloor_le : ((⌊2 * frobeniusCutoff p⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * frobeniusCutoff p + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (a := 2 * frobeniusCutoff p) (by positivity)]
  have hhead_le : ((⌊2 * frobeniusCutoff p⌋₊ + 1 : ℕ) : ℝ) * p ≤
      2 * (216 / Real.log 2 + 1) * (Real.log (1 / p)) ^ 3 + p := by
    refine (mul_le_mul_of_nonneg_right hfloor_le hp0.le).trans_eq ?_
    rw [frobeniusCutoff_def]
    field_simp [hp0.ne']
  have hdecomp := integral_embeddingDimension_unconstrained_le_head_add_tail hp
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  linarith [hp1.2]

/-- Combined polylogarithmic asymptotic upper bounds for unconstrained Erdős–Rényi random numerical
semigroups `S(p)` as `p → 0⁺`:
`E[e(S(p))] = O((log(1 / p)) ^ 3)`, `E[g(S(p))] ≤ E[F(S(p))]` for all `p ∈ (0, 1)`, and
`E[F(S(p))] = O((1 / p) (log(1 / p)) ^ 3)`. -/
theorem bogart_morales_main_theorem :
    ((fun p : ℝ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (Real.log (1 / p)) ^ 3)) ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) 1,
        ∫ S, (S.numericalGenus : ℝ) ∂unconstrainedErSemigroupMeasure p ≤
          ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p) ∧
      ((fun p : ℝ ↦ ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (1 / p) * (Real.log (1 / p)) ^ 3)) :=
  ⟨integral_embeddingDimension_unconstrained_isBigO,
    fun _ hp ↦ integral_numericalGenus_le_integral_frobeniusNat_unconstrained hp,
    integral_frobeniusNat_unconstrained_isBigO⟩

/-! ### 3. Base-`2` Sandwich Inequalities and Conjecture Consistency -/

private lemma log_pow_three_eq_mul_logb_pow_three (x : ℝ) :
    (Real.log x) ^ (3 : ℕ) = (Real.log 2) ^ (3 : ℕ) * (Real.logb 2 x) ^ (3 : ℕ) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.logb]
  field_simp [hlog2]

/-- Base-`2` logarithm formulation of `integral_frobeniusNat_unconstrained_isBigO`. -/
theorem integral_frobeniusNat_unconstrained_isBigO_logb :
    (fun p : ℝ ↦ ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (1 / p) * (Real.logb 2 (1 / p)) ^ 3) := by
  refine integral_frobeniusNat_unconstrained_isBigO.trans
    (IsBigO.of_bound ((Real.log 2) ^ (3 : ℕ)) ?_)
  filter_upwards [nhdsWithin_Ioo_zero_one] with p hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp : 0 < Real.log (1 / p) := Real.log_pos (one_lt_one_div hp.1 hp.2)
  have hlogbp : 0 < Real.logb 2 (1 / p) :=
    Real.logb_pos (by norm_num) (one_lt_one_div hp.1 hp.2)
  have hp0 : 0 < p := hp.1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    log_pow_three_eq_mul_logb_pow_three]
  ring_nf
  exact le_rfl

/-- Base-`2` logarithm formulation of `integral_numericalGenus_unconstrained_isBigO`. -/
theorem integral_numericalGenus_unconstrained_isBigO_logb :
    (fun p : ℝ ↦ ∫ S, (S.numericalGenus : ℝ) ∂unconstrainedErSemigroupMeasure p)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (1 / p) * (Real.logb 2 (1 / p)) ^ 3) := by
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) integral_frobeniusNat_unconstrained_isBigO_logb
  filter_upwards [nhdsWithin_Ioo_zero_one] with p hp
  rw [one_mul, Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]
  exact integral_numericalGenus_le_integral_frobeniusNat_unconstrained hp

/-- Base-`2` logarithm formulation of `integral_embeddingDimension_unconstrained_isBigO`. -/
theorem integral_embeddingDimension_unconstrained_isBigO_logb :
    (fun p : ℝ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (Real.logb 2 (1 / p)) ^ 3) := by
  refine integral_embeddingDimension_unconstrained_isBigO.trans
    (IsBigO.of_bound ((Real.log 2) ^ (3 : ℕ)) ?_)
  filter_upwards [nhdsWithin_Ioo_zero_one] with p hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp : 0 < Real.log (1 / p) := Real.log_pos (one_lt_one_div hp.1 hp.2)
  have hlogbp : 0 < Real.logb 2 (1 / p) :=
    Real.logb_pos (by norm_num) (one_lt_one_div hp.1 hp.2)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    log_pow_three_eq_mul_logb_pow_three]

private lemma half_div_le_genus_lower_bound {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (1 / 2 : ℝ) / p ≤
      (6 - 14 * p + 11 * p ^ 2 - 3 * p ^ 3) / (2 * p - 2 * p ^ 3 + p ^ 4) := by
  have hp0 : 0 < p := hp.1
  have h12p : 0 < 1 - 2 * p := by linarith [hp.2]
  have h54p : 0 < 5 - 4 * p := by linarith [hp.2]
  have h87p : 0 < 8 - 7 * p := by linarith [hp.2]
  have hden_pos : 0 < 2 * p - 2 * p ^ 3 + p ^ 4 := by
    have hfac : 2 * p - 2 * p ^ 3 + p ^ 4 = p * (2 * (1 - p ^ 2) + p ^ 3) := by ring
    have h1p2 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
    rw [hfac]
    positivity
  rw [div_le_div_iff₀ hp0 hden_pos]
  have hdiff :
      (6 - 14 * p + 11 * p ^ 2 - 3 * p ^ 3) * p - (1 / 2) * (2 * p - 2 * p ^ 3 + p ^ 4) =
        p * ((1 - 2 * p) * (5 - 4 * p) + (1 / 2) * p ^ 2 * (8 - 7 * p)) := by ring
  have hnn : 0 ≤ p * ((1 - 2 * p) * (5 - 4 * p) + (1 / 2) * p ^ 2 * (8 - 7 * p)) := by positivity
  linarith

private lemma eleven_div_eight_le_embedding_lower_bound {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (11 / 8 : ℝ) ≤ (6 - 8 * p + 3 * p ^ 2) / (2 - 2 * p ^ 2 + p ^ 3) := by
  have hp0 : 0 < p := hp.1
  have h12p : 0 < 1 - 2 * p := by linarith [hp.2]
  have h26 : 0 < 26 - 12 * p := by linarith [hp.2]
  have h22 : 0 < 22 - 11 * p := by linarith [hp.2]
  have hden_pos : 0 < 2 - 2 * p ^ 2 + p ^ 3 := by
    have hfac : 2 - 2 * p ^ 2 + p ^ 3 = 2 * (1 - p ^ 2) + p ^ 3 := by ring
    have h1p2 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
    rw [hfac]
    positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) hden_pos]
  have hdiff : (6 - 8 * p + 3 * p ^ 2) * 8 - 11 * (2 - 2 * p ^ 2 + p ^ 3) =
      (1 - 2 * p) * (26 - 12 * p) + p ^ 2 * (22 - 11 * p) := by ring
  have hnn : 0 ≤ (1 - 2 * p) * (26 - 12 * p) + p ^ 2 * (22 - 11 * p) := by positivity
  linarith

/-- Asymptotic sandwich inequality for the expected Frobenius number of `S(p)`: there exist
constants `K₁, K₂ > 0` such that eventually as `p → 0⁺`,
`K₁ / p ≤ E[F(S(p))] ≤ (K₂ / p) * (log₂(1 / p)) ^ 3`. -/
theorem exists_pos_frobeniusNat_sandwich :
    ∃ K₁ > (0 : ℝ), ∃ K₂ > (0 : ℝ), ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      K₁ / p ≤ ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p ∧
        ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p ≤
          (K₂ / p) * (Real.logb 2 (1 / p)) ^ 3 := by
  obtain ⟨C, hC_pos, hC_ev⟩ := integral_frobeniusNat_unconstrained_isBigO_logb.exists_pos
  refine ⟨1 / 2, by norm_num, C, hC_pos, ?_⟩
  filter_upwards [nhdsWithin_Ioo_zero_half, hC_ev.bound] with p hp hup
  have hp1 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hp0 : 0 < p := hp.1
  have hlogbp : 0 < Real.logb 2 (1 / p) :=
    Real.logb_pos (by norm_num) (one_lt_one_div hp1.1 hp1.2)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity)] at hup
  exact ⟨(half_div_le_genus_lower_bound hp).trans
      (integral_frobeniusNat_unconstrained_bounds hp1).1,
    hup.trans_eq (by ring)⟩

/-- Asymptotic sandwich inequality for the expected genus of `S(p)`: there exist constants
`K₁, K₂ > 0` such that eventually as `p → 0⁺`,
`K₁ / p ≤ E[g(S(p))] ≤ (K₂ / p) * (log₂(1 / p)) ^ 3`. -/
theorem exists_pos_numericalGenus_sandwich :
    ∃ K₁ > (0 : ℝ), ∃ K₂ > (0 : ℝ), ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      K₁ / p ≤ ∫ S, (S.numericalGenus : ℝ) ∂unconstrainedErSemigroupMeasure p ∧
        ∫ S, (S.numericalGenus : ℝ) ∂unconstrainedErSemigroupMeasure p ≤
          (K₂ / p) * (Real.logb 2 (1 / p)) ^ 3 := by
  obtain ⟨_, _, K₂, hK₂, hev⟩ := exists_pos_frobeniusNat_sandwich
  refine ⟨1 / 2, by norm_num, K₂, hK₂, ?_⟩
  filter_upwards [nhdsWithin_Ioo_zero_half, hev] with p hp ⟨_, hF_up⟩
  have hp1 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  exact ⟨(half_div_le_genus_lower_bound hp).trans
      (integral_numericalGenus_unconstrained_bounds hp1).1,
    (integral_numericalGenus_le_integral_frobeniusNat_unconstrained hp1).trans hF_up⟩

/-- Asymptotic sandwich inequalities for the expected embedding dimension of both `S(p)` and the
finite-cutoff model `S(M, p)`: there exist constants `K₃, K₄ > 0` such that eventually as `p → 0⁺`,
`K₃ ≤ E[e(S(p))] ≤ K₄ * (log₂(1 / p)) ^ 3`, `E[e(S(M, p))] ≤ K₄ * (log₂(1 / p)) ^ 3` uniformly for
all `M : ℕ`, and `K₃ ≤ E[e(S(M, p))]` eventually as `M → ∞`. -/
theorem exists_pos_embeddingDimension_sandwich :
    ∃ K₃ > (0 : ℝ), ∃ K₄ > (0 : ℝ), ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (K₃ ≤ ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p ∧
        ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p ≤
          K₄ * (Real.logb 2 (1 / p)) ^ 3) ∧
      (∀ M : ℕ, ∫ S, (S.embeddingDimension : ℝ) ∂erSemigroupMeasure M p ≤
          K₄ * (Real.logb 2 (1 / p)) ^ 3) ∧
      (∀ᶠ M : ℕ in atTop, K₃ ≤ ∫ S, (S.embeddingDimension : ℝ) ∂erSemigroupMeasure M p) := by
  obtain ⟨C, hC_pos, hC_ev⟩ := integral_embeddingDimension_unconstrained_isBigO_logb.exists_pos
  refine ⟨1, zero_lt_one, C, hC_pos, ?_⟩
  filter_upwards [nhdsWithin_Ioo_zero_half, hC_ev.bound] with p hp hup
  have hp1 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hlogbp : 0 < Real.logb 2 (1 / p) :=
    Real.logb_pos (by norm_num) (one_lt_one_div hp1.1 hp1.2)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity)] at hup
  have he_gt1 : (1 : ℝ) < ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 11 / 8)
      ((eleven_div_eight_le_embedding_lower_bound hp).trans
        (integral_embeddingDimension_unconstrained_bounds hp1).1)
  refine ⟨⟨he_gt1.le, hup⟩,
    fun M ↦ (integral_embeddingDimension_erSemigroup_le_unconstrained M hp1).trans hup, ?_⟩
  filter_upwards [(tendsto_integral_embeddingDimension_erSemigroup hp1).eventually
    (eventually_gt_nhds he_gt1)] with M hM
  exact hM.le

/-- Exact asymptotic proportionality `E[F(S(p))] = Θ((1 / p) * E[e(S(p))])` as `p → 0⁺`, deduced
from `g(S) ≤ F(S) ≤ 2 g(S)` together with `E[g(S(p))] = ((1 - p) / p) * E[e(S(p))]`. -/
theorem integral_frobeniusNat_unconstrained_isTheta_one_div_mul_embeddingDimension :
    (fun p : ℝ ↦ ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p)
      =Θ[nhdsWithin 0 (Set.Ioi 0)]
        (fun p : ℝ ↦ (1 / p) *
          ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p) := by
  refine ⟨IsBigO.of_bound 2 ?_, IsBigO.of_bound 2 ?_⟩
  · filter_upwards [nhdsWithin_Ioo_zero_half] with p hp
    have hp1 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
    have hp0 : 0 < p := hp.1
    have he_nn : 0 ≤ ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p :=
      integral_nonneg fun _ ↦ Nat.cast_nonneg _
    have hF_le_2g : ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p ≤
        2 * ∫ S, (S.numericalGenus : ℝ) ∂unconstrainedErSemigroupMeasure p := by
      rw [← integral_const_mul]
      exact integral_mono (integrable_frobeniusNat_unconstrainedEr hp1)
        ((integrable_numericalGenus_unconstrainedEr hp1).const_mul 2)
        fun S ↦ by exact_mod_cast frobeniusNat_le_two_mul_numericalGenus S
    rw [integral_numericalGenus_unconstrained_eq_mul_embeddingDimension hp1] at hF_le_2g
    have hfac_le : (1 - p) / p ≤ 1 / p :=
      div_le_div_of_nonneg_right (by linarith) hp0.le
    have hmul_le := mul_le_mul_of_nonneg_right hfac_le he_nn
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
      Real.norm_of_nonneg (by positivity)]
    linarith
  · filter_upwards [nhdsWithin_Ioo_zero_half] with p hp
    have hp1 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
    have hp0 : 0 < p := hp.1
    have he_nn : 0 ≤ ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p :=
      integral_nonneg fun _ ↦ Nat.cast_nonneg _
    have hg_le_F := integral_numericalGenus_le_integral_frobeniusNat_unconstrained hp1
    rw [integral_numericalGenus_unconstrained_eq_mul_embeddingDimension hp1] at hg_le_F
    have hfac_ge : (1 / 2) * (1 / p) ≤ (1 - p) / p := by
      have h1 : (1 / 2 : ℝ) * (1 / p) = (1 / 2) / p := by ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith [hp.2]) hp0.le
    have hmul_ge := mul_le_mul_of_nonneg_right hfac_ge he_nn
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]
    linarith

/-- Equivalence of the two halves of Bogart and Morales's open conjecture:
`E[F(S(p))] = Θ((1 / p) log(1 / p))` holds if and only if `E[e(S(p))] = Θ(log(1 / p))`. -/
theorem bogartMoralesFrobeniusConjecture_iff_embeddingConjecture :
    BogartMoralesFrobeniusConjecture ↔ BogartMoralesEmbeddingConjecture := by
  rw [bogartMoralesFrobeniusConjecture_def, bogartMoralesEmbeddingConjecture_def]
  have htheta := integral_frobeniusNat_unconstrained_isTheta_one_div_mul_embeddingDimension
  constructor
  · intro hF
    have hmul : (fun p : ℝ ↦ (1 / p) *
        ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p)
          =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (1 / p) * Real.log (1 / p)) :=
      htheta.symm.trans hF
    have hp_theta := (isTheta_refl (fun p : ℝ ↦ p) (nhdsWithin 0 (Set.Ioi 0))).mul hmul
    have heq1 : (fun p : ℝ ↦ p * ((1 / p) *
        ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p))
          =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun p : ℝ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p) := by
      filter_upwards [self_mem_nhdsWithin] with p (hp_pos : (0 : ℝ) < p)
      field_simp [hp_pos.ne']
    have heq2 : (fun p : ℝ ↦ p * ((1 / p) * Real.log (1 / p)))
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ Real.log (1 / p)) := by
      filter_upwards [self_mem_nhdsWithin] with p (hp_pos : (0 : ℝ) < p)
      field_simp [hp_pos.ne']
    exact ⟨hp_theta.1.congr' heq1 heq2, hp_theta.2.congr' heq2 heq1⟩
  · exact fun he ↦ htheta.trans
      ((isTheta_refl (fun p : ℝ ↦ 1 / p) (nhdsWithin 0 (Set.Ioi 0))).mul he)

/-- Under `BogartMoralesConjecture`, the expected Frobenius number and expected embedding dimension
strictly improve upon the unconditional `(log(1 / p)) ^ 3` upper bounds (`o(...)`) while strictly
dominating the linear/constant lower bounds (`1 / p = o(E[F(S(p))])`, `1 = o(E[e(S(p))])`). -/
theorem bogart_morales_main_of_conjecture (h : BogartMoralesConjecture) :
    ((fun p : ℝ ↦ ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p)
        =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (1 / p) * (Real.log (1 / p)) ^ 3)) ∧
      ((fun p : ℝ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p)
        =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (Real.log (1 / p)) ^ 3)) ∧
      ((fun p : ℝ ↦ 1 / p) =o[nhdsWithin 0 (Set.Ioi 0)]
        (fun p : ℝ ↦ ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p)) ∧
      ((fun _ : ℝ ↦ (1 : ℝ)) =o[nhdsWithin 0 (Set.Ioi 0)]
        (fun p : ℝ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p)) := by
  obtain ⟨hF, he⟩ := bogartMoralesConjecture_iff.mp h
  have hinv_L := tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_log_one_div_atTop'
  have hinv_L2 := tendsto_const_nhds (x := (1 : ℝ)).div_atTop
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_log_one_div_atTop')
  have hlog_o_cube : (fun p : ℝ ↦ Real.log (1 / p))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (Real.log (1 / p)) ^ 3) := by
    refine isLittleO_of_tendsto' ?_ (hinv_L2.congr' ?_)
    · filter_upwards [nhdsWithin_Ioo_zero_exp_neg_one] with p hp h0
      exact absurd h0
        (pow_ne_zero 3 (lt_trans zero_lt_one (one_lt_log_one_div_of_lt_exp_neg_one hp)).ne')
    · filter_upwards [nhdsWithin_Ioo_zero_exp_neg_one] with p hp
      have hpos := lt_trans zero_lt_one (one_lt_log_one_div_of_lt_exp_neg_one hp)
      dsimp only [Function.comp_apply]; field_simp [hpos.ne']
  have hF_scale_o :=
    (isBigO_refl (fun p : ℝ ↦ 1 / p) (nhdsWithin 0 (Set.Ioi 0))).mul_isLittleO hlog_o_cube
  have hone_o_log : (fun _ : ℝ ↦ (1 : ℝ))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ Real.log (1 / p)) := by
    refine isLittleO_of_tendsto' ?_ hinv_L
    filter_upwards [nhdsWithin_Ioo_zero_exp_neg_one] with p hp h0
    exact absurd h0 (lt_trans zero_lt_one (one_lt_log_one_div_of_lt_exp_neg_one hp)).ne'
  have hinv_o_F_scale : (fun p : ℝ ↦ 1 / p)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (1 / p) * Real.log (1 / p)) := by
    simpa only [mul_one] using
      (isBigO_refl (fun p : ℝ ↦ 1 / p) (nhdsWithin 0 (Set.Ioi 0))).mul_isLittleO hone_o_log
  exact ⟨hF.isBigO.trans_isLittleO hF_scale_o, he.isBigO.trans_isLittleO hlog_o_cube,
    hinv_o_F_scale.trans_isBigO hF.isBigO_symm, hone_o_log.trans_isBigO he.isBigO_symm⟩

/-! ### 4. Concrete Intended-Domain Benchmarks and Probabilistic Non-Vacuity -/

/-- Deterministic benchmark on the classical numerical semigroup `⟨3, 5⟩`: `AddSubmonoid.closure
{3, 5}` is a numerical semigroup with `frobeniusNat = 7`, `numericalGenus = 4`, and
`embeddingDimension = 2`. -/
theorem frobeniusNat_closure_three_five :
    (AddSubmonoid.closure ({3, 5} : Set ℕ)).IsNumericalSemigroup ∧
      frobeniusNat (AddSubmonoid.closure ({3, 5} : Set ℕ)) = 7 ∧
      (AddSubmonoid.closure ({3, 5} : Set ℕ)).numericalGenus = 4 ∧
      (AddSubmonoid.closure ({3, 5} : Set ℕ)).embeddingDimension = 2 := by
  let S := AddSubmonoid.closure ({3, 5} : Set ℕ)
  have hS : S.IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_pair_iff 3 5).mpr (by decide)
  have hF : frobeniusNat S = 7 := by
    simpa [S] using frobeniusNat_closure_pair (a := 3) (b := 5) (by decide) (by decide) (by decide)
  have hg : S.numericalGenus = 4 := by
    simpa [S] using
      AddSubmonoid.numericalGenus_closure_pair (a := 3) (b := 5) (by decide) (by decide) (by decide)
  have hne : S ≠ ⊤ := fun htop ↦ by have h0 := hF; rw [htop, frobeniusNat_top] at h0; omega
  have he_ge : 2 ≤ S.embeddingDimension := AddSubmonoid.two_le_embeddingDimension hS hne
  have he_le : S.embeddingDimension ≤ 2 := by
    have hsub : S.minimalGenerators ⊆ (({3, 5} : Finset ℕ) : Set ℕ) := by
      simpa only [Finset.coe_insert, Finset.coe_singleton] using
        AddSubmonoid.minimalGenerators_subset_of_closure_eq (G := ({3, 5} : Set ℕ)) rfl
    have hcard : (({3, 5} : Finset ℕ) : Set ℕ).ncard = 2 := by
      rw [Set.ncard_coe_finset, Finset.card_pair (by decide)]
    rw [AddSubmonoid.embeddingDimension_def, ← hcard]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  exact ⟨hS, hF, hg, le_antisymm he_le he_ge⟩

private lemma tendsto_prob_one_of_compl_isLittleO_pow_four {α : Type*} [MeasurableSpace α]
    (μ : ℝ → Measure α) [∀ p, IsProbabilityMeasure (μ p)]
    (E : ℝ → Set α) (hE : ∀ p, MeasurableSet (E p))
    (ho : (fun p : ℝ ↦ (μ p).real (E p)ᶜ) =o[nhdsWithin 0 (Set.Ioi 0)]
      (fun p : ℝ ↦ p ^ (4 : ℕ))) :
    Tendsto (fun p : ℝ ↦ (μ p).real (E p)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have hpow : Tendsto (fun p : ℝ ↦ p ^ (4 : ℕ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    (by simpa using (continuous_pow 4).tendsto (0 : ℝ) :
      Tendsto (fun p : ℝ ↦ p ^ (4 : ℕ)) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (ho.tendsto_zero_of_tendsto hpow)
  rw [sub_zero] at hsub
  refine hsub.congr fun p ↦ ?_
  have hadd := measureReal_add_measureReal_compl (μ := μ p) (hE p)
  rw [probReal_univ] at hadd; linarith

/-- As `p → 0⁺`, the floor-rounded coupled Apéry event `eventD3Floor p` holds with probability
converging to `1`. -/
theorem tendsto_measureReal_eventD3Floor_one :
    Tendsto
      (fun p : ℝ ↦
        (augmentedErMeasure p (fun q ↦ ⌊(12 : ℝ) * Real.logb 2 q⌋₊)).real (eventD3Floor p))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) :=
  tendsto_prob_one_of_compl_isLittleO_pow_four _ _ measurableSet_eventD3Floor
    measureReal_compl_eventD3Floor_isLittleO

/-- As `p → 0⁺`, the ceiling-rounded coupled Apéry event `eventD3 p` holds with probability
converging to `1`. -/
theorem tendsto_measureReal_eventD3_one :
    Tendsto
      (fun p : ℝ ↦
        (augmentedErMeasure p (fun q ↦ 2 * ⌈(6 : ℝ) * Real.logb 2 q⌉₊)).real (eventD3 p))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) :=
  tendsto_prob_one_of_compl_isLittleO_pow_four _ _ measurableSet_eventD3
    measureReal_compl_eventD3_isLittleO

/-- As `p → 0⁺`, `eventAperyBounded p` holds with probability converging to `1` under
`unconstrainedErGeneratorMeasure p`. -/
theorem tendsto_measureReal_eventAperyBounded_one :
    Tendsto (fun p : ℝ ↦ (unconstrainedErGeneratorMeasure p).real (eventAperyBounded p))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) :=
  tendsto_prob_one_of_compl_isLittleO_pow_four _ _ measurableSet_eventAperyBounded
    measureReal_compl_eventAperyBounded_isLittleO

/-- As `p → 0⁺`, `(frobeniusNat S : ℝ) < frobeniusCutoff p` holds with probability converging to
`1` under `unconstrainedErSemigroupMeasure p`. -/
theorem tendsto_measureReal_frobeniusNat_lt_frobeniusCutoff_one :
    Tendsto
      (fun p : ℝ ↦ (unconstrainedErSemigroupMeasure p).real
        {S : AddSubmonoid ℕ | (frobeniusNat S : ℝ) < frobeniusCutoff p})
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have hmeas : ∀ p : ℝ,
      MeasurableSet {S : AddSubmonoid ℕ | (frobeniusNat S : ℝ) < frobeniusCutoff p} := fun p ↦ by
    have hEq : {S : AddSubmonoid ℕ | (frobeniusNat S : ℝ) < frobeniusCutoff p} =
        {S : AddSubmonoid ℕ | frobeniusCutoff p ≤ (frobeniusNat S : ℝ)}ᶜ := by ext S; simp
    rw [hEq]; exact (measurableSet_frobeniusNat_ge (frobeniusCutoff p)).compl
  refine tendsto_prob_one_of_compl_isLittleO_pow_four _ _ hmeas
    (measureReal_frobeniusNat_ge_frobeniusCutoff_isLittleO.congr_left fun p ↦ ?_)
  congr 1; ext S; simp

/-- Joint probabilistic non-vacuity as `p → 0⁺`: eventually all four Apéry generation events
`eventD1 p`, `eventD2 p`, `eventD3Floor p`, and `eventD3 p` have strictly positive probability, and
both `E[e(S(p))]` and `E[F(S(p))]` are strictly positive. -/
theorem eventually_aperyEvents_pos_and_expectations_pos :
    ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < (unconstrainedErGeneratorMeasure p).real (eventD1 p) ∧
      0 < (unconstrainedErGeneratorMeasure p).real (eventD2 p) ∧
      0 < (augmentedErMeasure p (fun q ↦ ⌊(12 : ℝ) * Real.logb 2 q⌋₊)).real (eventD3Floor p) ∧
      0 < (augmentedErMeasure p (fun q ↦ 2 * ⌈(6 : ℝ) * Real.logb 2 q⌉₊)).real (eventD3 p) ∧
      0 < ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p ∧
      0 < ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p := by
  obtain ⟨K₁, hK₁, _, _, hev_F⟩ := exists_pos_frobeniusNat_sandwich
  obtain ⟨K₃, hK₃, _, _, hev_e⟩ := exists_pos_embeddingDimension_sandwich
  filter_upwards [self_mem_nhdsWithin,
    tendsto_measureReal_eventD1_one.eventually (eventually_gt_nhds zero_lt_one),
    tendsto_measureReal_eventD2_one.eventually (eventually_gt_nhds zero_lt_one),
    tendsto_measureReal_eventD3Floor_one.eventually (eventually_gt_nhds zero_lt_one),
    tendsto_measureReal_eventD3_one.eventually (eventually_gt_nhds zero_lt_one),
    hev_e, hev_F] with p hp hD1 hD2 hD3f hD3 he hF
  have hp_pos : (0 : ℝ) < p := hp
  exact ⟨hD1, hD2, hD3f, hD3, lt_of_lt_of_le hK₃ he.1.1,
    lt_of_lt_of_le (div_pos hK₁ hp_pos) hF.1⟩

end Papers.arxiv_2411_13767
