module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trong Dang, Van Ha Hoang, Phuc Hung
   Thai, "Nonparametric density estimation for stationary processes under multiplicative
   measurement errors", arXiv:2403.13410, https://arxiv.org/abs/2403.13410. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13410.BernsteinMixing
public import Papers.arxiv_2403_13410.Defs

import PaperLib.Probability.Ergodic.StationaryProcess
import TauCeti.Probability.MarkovChain.Stationary
import TauCeti.Probability.Process.MarkovChain

/-!
# Counterexamples to Literal `AssumptionB2` and Literal `Lemma 6.2`

This module formalizes counterexamples to two literal statements in `arXiv:2403.13410`:

1. `Papers.«arxiv-2403.13410».not_exists_assumptionB2Literal`: literal `Assumption B_2`
   (`main.tex` line 164) requires a 2-dimensional Lebesgue density $f_{Y_j, Y_k}$ for all
   $1 \le j, k \le n$, which fails on the diagonal $j = k$ since $(Y_0, Y_0)$ concentrates on
   the Lebesgue-null diagonal $\{(u, v) : u = v\}$.
2. `Papers.«arxiv-2403.13410».not_lemma2_literal`: literal `Lemma 2` (`main.tex` lines 620–626)
   asserts an exponential Bernstein tail bound with denominator $4(\mathbb{E}|Z_1|^2 +
   \sqrt{2}\varepsilon d/6)$ and prefactor $2(1 + 4 a e^{-2} L)$ for a constant $L \ge 1$
   independent of $n$; an explicit 2-state stationary symmetric Markov chain with flip probability
   $1/40$ and $\alpha(k) \le (19/20)^k$ refutes this bound for every $L \ge 1$.

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Section 2.3 (`Assumption B`,
  line 164) and Section 5.2 (Lemma 2, `\label{lem2}`, lines 620–626).

## Formalization notes

- Justifies restricting `AssumptionB2` to distinct indices $j \ne k$ and adding the logarithmic
  block-length denominator $\log(n + 2)$ plus remainder $C(n + 2)^{-3}$ in
  `bernstein_geom_alpha_mixing_real` / `bernstein_geom_alpha_mixing_complex`; see
  `Papers/arxiv-2403.13410/README.md`.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory TauCeti.Probability
open PaperLib PaperLib.ProbabilityTheory
open scoped Topology ENNReal

/-! ### 1. Disproof of Literal `AssumptionB2` (`main.tex` line 164) -/

section AssumptionB2Erratum

/-- **Counterexample to literal Assumption `B_2`** (`main.tex` line 164): for any probability space
$(\Omega, \mathcal{A}, P)$ and any measurable process $Y$, the diagonal pair $(Y_0, Y_0)$
concentrates on the Lebesgue-null diagonal $\{(u, v) : u = v\}$ and cannot admit a
2-dimensional Lebesgue probability density; hence `AssumptionB2` must be restricted to distinct
indices $j \ne k$. -/
theorem not_exists_assumptionB2Literal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hY : ∀ j : ℕ, Measurable (Y j)) :
    ¬ ∃ fY2 M, AssumptionB2Literal Y P fY2 M := by
  rintro ⟨fY2, M, hB2⟩
  let diag : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 = z.2}
  have hdiag_set : {z : ℝ × ℝ | z.1 - z.2 = 0} = diag := by ext z; simp [diag, sub_eq_zero]
  have hdiag_meas : MeasurableSet diag := by
    rw [← hdiag_set]; exact (measurable_fst.sub measurable_snd) (measurableSet_singleton 0)
  have hvol_diag : (volume.prod volume : Measure (ℝ × ℝ)) diag = 0 := by
    rw [Measure.prod_apply hdiag_meas]
    have hsec : ∀ u : ℝ, volume (Prod.mk u ⁻¹' diag) = 0 := fun u ↦ by
      have : Prod.mk u ⁻¹' diag = {u} := by ext v; simp [diag, eq_comm]
      rw [this, Real.volume_singleton]
    simp [hsec]
  have hwd : ((volume.prod volume).withDensity
      fun z : ℝ × ℝ ↦ ENNReal.ofReal (fY2 0 0 z.1 z.2)) diag = 0 := by
    rw [withDensity_apply _ hdiag_meas]
    exact setLIntegral_measure_zero _ _ hvol_diag
  have hmap1 : (P.map fun ω ↦ (Y 0 ω, Y 0 ω)) diag = 1 := by
    rw [Measure.map_apply ((hY 0).prodMk (hY 0)) hdiag_meas]
    have : (fun ω ↦ (Y 0 ω, Y 0 ω)) ⁻¹' diag = Set.univ := by ext ω; simp [diag]
    rw [this, measure_univ]
  rw [hB2.hfY2_law 0 0, hwd] at hmap1
  exact zero_ne_one hmap1

end AssumptionB2Erratum

/-! ### 2. Refutation of Literal `Lemma 2` (`main.tex` lines 620–626) -/

section Lemma2Erratum

private noncomputable def twoStateNu : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure twoStateNu :=
  ⟨by dsimp only [twoStateNu]; simp [ENNReal.inv_two_add_inv_two]⟩

private noncomputable def twoStateKappa : Kernel Bool Bool where
  toFun b := (39 / 40 : ℝ≥0∞) • Measure.dirac b + (1 / 40 : ℝ≥0∞) • Measure.dirac (!b)
  measurable' := measurable_from_top

private lemma twoStateKappa_apply (b : Bool) :
    twoStateKappa b = (39 / 40 : ℝ≥0∞) • Measure.dirac b +
      (1 / 40 : ℝ≥0∞) • Measure.dirac (!b) := rfl

private lemma ennreal_39_40_add_1_40 : (39 / 40 : ℝ≥0∞) + 1 / 40 = 1 := by
  rw [← ENNReal.add_div]
  norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

private instance : IsMarkovKernel twoStateKappa :=
  ⟨fun b ↦ ⟨by
    change ((39 / 40 : ℝ≥0∞) • Measure.dirac b +
      (1 / 40 : ℝ≥0∞) • Measure.dirac (!b)) Set.univ = 1
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      mul_one]
    exact ennreal_39_40_add_1_40⟩⟩

private lemma twoStateNu_apply_singleton (b : Bool) : twoStateNu {b} = 2⁻¹ := by
  cases b <;> simp [twoStateNu]

private lemma twoStateKappa_invariant : twoStateKappa.Invariant twoStateNu := by
  rw [Kernel.Invariant]
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton b) twoStateKappa.aemeasurable,
    twoStateNu_apply_singleton]
  have hsum : (∫⁻ a, twoStateKappa a {b} ∂twoStateNu) =
      (2⁻¹ : ℝ≥0∞) * twoStateKappa true {b} + (2⁻¹ : ℝ≥0∞) * twoStateKappa false {b} := by
    dsimp only [twoStateNu]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]
  rw [hsum]
  cases b
  · simp only [twoStateKappa_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
      Bool.not_true, Bool.not_false, Bool.true_eq_false,
      Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true, Pi.one_apply, mul_one,
      mul_zero, add_zero, zero_add]
    rw [← mul_add, add_comm, ennreal_39_40_add_1_40, mul_one]
  · simp only [twoStateKappa_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
      Bool.not_true, Bool.not_false, Bool.false_eq_true,
      Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true, Pi.one_apply, mul_one,
      mul_zero, add_zero, zero_add]
    rw [← mul_add, ennreal_39_40_add_1_40, mul_one]

private lemma ennreal_39_40_eq : (39 / 40 : ℝ≥0∞) = ENNReal.ofReal (39 / 40) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num

private lemma ennreal_1_40_eq : (1 / 40 : ℝ≥0∞) = ENNReal.ofReal (1 / 40) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num

private lemma twoStateKappa_pow_apply (k : ℕ) (a : Bool) :
    (twoStateKappa ^ k) a =
      ENNReal.ofReal ((1 + (19 / 20 : ℝ) ^ k) / 2) • Measure.dirac a +
        ENNReal.ofReal ((1 - (19 / 20 : ℝ) ^ k) / 2) • Measure.dirac (!a) := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero]
    refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
    change Kernel.id a {b} = _
    rw [Kernel.id_apply]
    cases a <;> cases b <;> norm_num
  | succ k ih =>
    refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
    rw [Kernel.pow_succ_apply_eq_lintegral _ k a (measurableSet_singleton b), ih,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac]
    have hpow_le : (19 / 20 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow_nn : 0 ≤ (19 / 20 : ℝ) ^ k := by positivity
    cases a <;> cases b <;>
      simp only [twoStateKappa_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
        Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true, Pi.one_apply, mul_one,
        mul_zero, add_zero, zero_add] <;>
      rw [ennreal_39_40_eq, ennreal_1_40_eq,
        ← ENNReal.ofReal_mul (by nlinarith), ← ENNReal.ofReal_mul (by nlinarith),
        ← ENNReal.ofReal_add (by positivity) (by positivity)] <;>
      congr 1 <;> rw [pow_succ] <;> ring

private lemma twoStateKappa_pow_real (k : ℕ) (a b : Bool) :
    ((twoStateKappa ^ k) a).real {b} =
      if a = b then (1 + (19 / 20 : ℝ) ^ k) / 2 else (1 - (19 / 20 : ℝ) ^ k) / 2 := by
  have hpow_le : (19 / 20 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow_nn : 0 ≤ (19 / 20 : ℝ) ^ k := by positivity
  have h1 : 0 ≤ (1 + (19 / 20 : ℝ) ^ k) / 2 := by linarith
  have h2 : 0 ≤ (1 - (19 / 20 : ℝ) ^ k) / 2 := by linarith
  rw [Measure.real, twoStateKappa_pow_apply]
  cases a <;> cases b <;>
    simp [add_apply, smul_eq_mul, h1, h2]

private lemma twoState_markov_pair_prob (k : ℕ) (a b : Bool) :
    (markovChainLaw twoStateNu twoStateKappa).real {x | x 0 = a ∧ x k = b} =
      (1 / 2 : ℝ) * ((twoStateKappa ^ k) a).real {b} := by
  set P := markovChainLaw twoStateNu twoStateKappa
  have hset : {x : ℕ → Bool | x 0 = a ∧ x k = b} =
      ((fun x : ℕ → Bool ↦ x 0) ⁻¹' {a}) ∩ ((fun x : ℕ → Bool ↦ x k) ⁻¹' {b}) := rfl
  have hm0 : MeasurableSet ((fun x : ℕ → Bool ↦ x 0) ⁻¹' {a}) :=
    (measurable_pi_apply 0) (measurableSet_singleton a)
  have hmk : MeasurableSet ((fun x : ℕ → Bool ↦ x k) ⁻¹' {b}) :=
    (measurable_pi_apply k) (measurableSet_singleton b)
  rw [hset, Measure.real, show P = twoStateKappa.markovChainKernel ∘ₘ twoStateNu from
      Measure.markovChainLaw_eq_comp _ _,
    Measure.bind_apply (hm0.inter hmk) twoStateKappa.markovChainKernel.aemeasurable]
  have hae : ∀ c : Bool, twoStateKappa.markovChainKernel c
      ((fun x : ℕ → Bool ↦ x 0) ⁻¹' {a} ∩ (fun x : ℕ → Bool ↦ x k) ⁻¹' {b}) =
      ({a} : Set Bool).indicator (fun z ↦ (twoStateKappa ^ k) z {b}) c := by
    intro c
    rw [Kernel.markovChainKernel_apply]
    by_cases hca : c = a
    · subst hca
      have hsub : ((fun x : ℕ → Bool ↦ x 0) ⁻¹' {c} ∩ (fun x : ℕ → Bool ↦ x k) ⁻¹' {b}) =ᵐ[
          markovChainLaw (Measure.dirac c) twoStateKappa]
          ((fun x : ℕ → Bool ↦ x k) ⁻¹' {b}) := by
        filter_upwards [markovChainLaw_dirac_ae_apply_zero twoStateKappa c] with x hx
        simp [hx]
      rw [measure_congr hsub,
        ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton b),
        Measure.markovChainLaw_map_eval,
        Measure.bind_apply (measurableSet_singleton b) (twoStateKappa ^ k).aemeasurable,
        lintegral_dirac]
      simp
    · have hemp : ((fun x : ℕ → Bool ↦ x 0) ⁻¹' {a} ∩ (fun x : ℕ → Bool ↦ x k) ⁻¹' {b}) =ᵐ[
          markovChainLaw (Measure.dirac c) twoStateKappa] (∅ : Set (ℕ → Bool)) := by
        filter_upwards [markovChainLaw_dirac_ae_apply_zero twoStateKappa c] with x hx
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false]
        exact ⟨fun (h : x 0 = a ∧ x k = b) ↦ hca (hx.symm.trans h.1), False.elim⟩
      rw [measure_congr hemp, measure_empty]
      simp [Ne.symm hca]
  rw [lintegral_congr hae, lintegral_indicator (measurableSet_singleton a),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
    twoStateNu_apply_singleton, smul_eq_mul, mul_comm, ENNReal.toReal_mul,
    show (2⁻¹ : ℝ≥0∞).toReal = 1 / 2 by simp, Measure.real]
  ring

private lemma set_bool_cases_local (S : Set Bool) :
    S = ∅ ∨ S = Set.univ ∨ S = {true} ∨ S = {false} := by
  by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
  · right; left; ext b; cases b <;> simp [ht, hf]
  · right; right; left; ext b; cases b <;> simp [ht, hf]
  · right; right; right; ext b; cases b <;> simp [ht, hf]
  · left; ext b; cases b <;> simp [ht, hf]

private lemma twoState_alphaMixing_le (k : ℕ) :
    natProcessAlphaMixing (fun n (x : ℕ → Bool) ↦ x n)
      (markovChainLaw twoStateNu twoStateKappa) k ≤ (19 / 20 : ℝ) ^ k := by
  set P := markovChainLaw twoStateNu twoStateKappa
  rw [natProcessAlphaMixing_markovChainLaw_eq twoStateKappa_invariant k]
  refine alphaMixing_le_iff.mpr fun A B hA hB ↦ ?_
  rcases hA with ⟨S, _, rfl⟩
  rcases hB with ⟨T, _, rfl⟩
  have hr_nonneg : 0 ≤ (19 / 20 : ℝ) ^ k := by positivity
  have hsingle : ∀ a b : Bool, P.real {x | x 0 = a} = 1 / 2 := fun a _ ↦ by
    change P.real ((fun x : ℕ → Bool ↦ x 0) ⁻¹' {a}) = 1 / 2
    rw [← map_measureReal_apply (measurable_pi_apply 0) (measurableSet_singleton a),
      markovChainLaw_map_eval_zero, Measure.real, twoStateNu_apply_singleton]; simp
  have hsingle_k : ∀ b : Bool, P.real {x | x k = b} = 1 / 2 := fun b ↦ by
    have hm : MeasurePreserving (shift Bool) P P :=
      twoStateKappa_invariant.measurePreserving_shift_markovChainLaw
    have heq : (fun x : ℕ → Bool ↦ x k) ⁻¹' {b} =
        ((shift Bool)^[k]) ⁻¹' ((fun x : ℕ → Bool ↦ x 0) ⁻¹' {b}) := by
      ext x; simp [shift_iterate_apply]
    change P.real ((fun x : ℕ → Bool ↦ x k) ⁻¹' {b}) = 1 / 2
    rw [heq, Measure.real, (hm.iterate k).measure_preimage (by measurability)]
    exact hsingle b b
  rcases set_bool_cases_local S with rfl | rfl | rfl | rfl
  · rw [Set.preimage_empty, Set.empty_inter, measureReal_empty, zero_mul, sub_zero, abs_zero]
    exact hr_nonneg
  · rw [Set.preimage_univ, Set.univ_inter, probReal_univ, one_mul, sub_self, abs_zero]
    exact hr_nonneg
  · rcases set_bool_cases_local T with rfl | rfl | rfl | rfl
    · rw [Set.preimage_empty, Set.inter_empty, measureReal_empty, mul_zero, sub_zero, abs_zero]
      exact hr_nonneg
    · rw [Set.preimage_univ, Set.inter_univ, probReal_univ, mul_one, sub_self, abs_zero]
      exact hr_nonneg
    · change |P.real {x | x 0 = true ∧ x k = true} -
          P.real {x | x 0 = true} * P.real {x | x k = true}| ≤ _
      rw [twoState_markov_pair_prob, twoStateKappa_pow_real,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsingle true true, hsingle_k true]
      rw [show (1 / 2 : ℝ) * ((1 + (19 / 20 : ℝ) ^ k) / 2) - 1 / 2 * (1 / 2) =
          (1 / 4 : ℝ) * (19 / 20 : ℝ) ^ k by ring,
        abs_of_nonneg (by positivity)]
      nlinarith
    · change |P.real {x | x 0 = true ∧ x k = false} -
          P.real {x | x 0 = true} * P.real {x | x k = false}| ≤ _
      rw [twoState_markov_pair_prob, twoStateKappa_pow_real,
        ite_eq_right_iff.mpr (fun h ↦ by cases h), hsingle true false, hsingle_k false]
      rw [show (1 / 2 : ℝ) * ((1 - (19 / 20 : ℝ) ^ k) / 2) - 1 / 2 * (1 / 2) =
          -((1 / 4 : ℝ) * (19 / 20 : ℝ) ^ k) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
      nlinarith
  · rcases set_bool_cases_local T with rfl | rfl | rfl | rfl
    · rw [Set.preimage_empty, Set.inter_empty, measureReal_empty, mul_zero, sub_zero, abs_zero]
      exact hr_nonneg
    · rw [Set.preimage_univ, Set.inter_univ, probReal_univ, mul_one, sub_self, abs_zero]
      exact hr_nonneg
    · change |P.real {x | x 0 = false ∧ x k = true} -
          P.real {x | x 0 = false} * P.real {x | x k = true}| ≤ _
      rw [twoState_markov_pair_prob, twoStateKappa_pow_real,
        ite_eq_right_iff.mpr (fun h ↦ by cases h), hsingle false true, hsingle_k true]
      rw [show (1 / 2 : ℝ) * ((1 - (19 / 20 : ℝ) ^ k) / 2) - 1 / 2 * (1 / 2) =
          -((1 / 4 : ℝ) * (19 / 20 : ℝ) ^ k) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
      nlinarith
    · change |P.real {x | x 0 = false ∧ x k = false} -
          P.real {x | x 0 = false} * P.real {x | x k = false}| ≤ _
      rw [twoState_markov_pair_prob, twoStateKappa_pow_real,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsingle false false, hsingle_k false]
      rw [show (1 / 2 : ℝ) * ((1 + (19 / 20 : ℝ) ^ k) / 2) - 1 / 2 * (1 / 2) =
          (1 / 4 : ℝ) * (19 / 20 : ℝ) ^ k by ring,
        abs_of_nonneg (by positivity)]
      nlinarith

/-- **Counterexample to literal Lemma 2** (`main.tex` lines 620–626): for the stationary
symmetric 2-state Markov chain with flip probability $1/40$, $\alpha(k) \le (19/20)^k$, and
$Z_j \in \{-1, 1\}$ with $\mathbb{E}[Z_j] = 0$ and $|Z_j| = 1$, no constant $L \ge 1$ independent
of $n$ can satisfy the literal Bernstein bound without a $\log(n + 2)$ or mixing-rate factor in
the exponential denominator. -/
theorem not_lemma2_literal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℕ → Ω → ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (a ρ d ε : ℝ),
      IsStationaryProcess Y P ∧
      (∀ j : ℕ, Measurable (Y j)) ∧
      0 < a ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ k : ℕ, natProcessAlphaMixing Y P k ≤ a * ρ ^ k) ∧
      Measurable ψ₁ ∧ Measurable ψ₂ ∧
      (∀ j : ℕ, ∫ ω, ((ψ₁ (Y j ω) : ℂ) + (ψ₂ (Y j ω) : ℂ) * I) ∂P = 0) ∧
      (∀ j : ℕ, ∀ ω : Ω, ‖(ψ₁ (Y j ω) : ℂ) + (ψ₂ (Y j ω) : ℂ) * I‖ ≤ d) ∧
      0 < ε ∧
      ¬ ∃ L : ℝ, 1 ≤ L ∧ ∀ n : ℕ, 1 ≤ n →
        P.real {ω | ε ≤ (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.range n,
            ((ψ₁ (Y j ω) : ℂ) + (ψ₂ (Y j ω) : ℂ) * I)‖} ≤
          2 * (1 + 4 * a * Real.exp (-2) * L) *
            Real.exp (-(ε ^ 2 * (n : ℝ)) /
              (4 * ((∫ ω, ‖(ψ₁ (Y 0 ω) : ℂ) + (ψ₂ (Y 0 ω) : ℂ) * I‖ ^ 2 ∂P) +
                Real.sqrt 2 * ε * d / 6))) := by
  let P := markovChainLaw twoStateNu twoStateKappa
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X0 : ℕ → (ℕ → Bool) → Bool := fun j x ↦ x j
  let Y : ℕ → (ℕ → Bool) → ℝ := fun j x ↦ φ (x j)
  have hφ_meas : Measurable φ := measurable_from_top
  have hY_meas : ∀ j : ℕ, Measurable (Y j) := fun j ↦ hφ_meas.comp (measurable_pi_apply j)
  have hX_stat : IsStationaryProcess X0 P :=
    (isStationaryProcess_markovChainLaw_iff twoStateNu twoStateKappa).mpr twoStateKappa_invariant
  have hY_stat : IsStationaryProcess Y P := hX_stat.comp_measurable hφ_meas
  have hY_mix : ∀ k : ℕ, natProcessAlphaMixing Y P k ≤ 1 * (19 / 20 : ℝ) ^ k := by
    intro k
    rw [one_mul]
    refine le_trans (natProcessAlphaMixing_le_iff.mpr fun t ↦ ?_) (twoState_alphaMixing_le k)
    have hpast : natPastSigma Y t ≤ natPastSigma X0 t :=
      sSup_le fun m ⟨s, hs, hm⟩ ↦ hm ▸ by
        rw [show Y s = φ ∘ X0 s from rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hφ_meas.comap_le |>.trans (le_sSup ⟨s, hs, rfl⟩)
    have hfut : natFutureSigma Y (t + k) ≤ natFutureSigma X0 (t + k) :=
      sSup_le fun m ⟨s, hs, hm⟩ ↦ hm ▸ by
        rw [show Y s = φ ∘ X0 s from rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hφ_meas.comap_le |>.trans (le_sSup ⟨s, hs, rfl⟩)
    exact (alphaMixing_mono hpast hfut).trans (alphaMixing_natPastSigma_natFutureSigma_le X0 P t k)
  have hmean : ∀ j : ℕ, ∫ ω, ((Y j ω : ℂ) + ((0 : ℝ) : ℂ) * I) ∂P = 0 := fun j ↦ by
    have hlaw : P.map (X0 j) = twoStateNu := by
      have hid := (hX_stat.identDistrib_coord j).map_eq
      rwa [show P.map (X0 0) = twoStateNu from markovChainLaw_map_eval_zero _ _] at hid
    have hre_int : ∫ ω, Y j ω ∂P = 0 := by
      change ∫ ω, φ (X0 j ω) ∂P = 0
      rw [← integral_map (measurable_pi_apply j).aemeasurable hφ_meas.aestronglyMeasurable, hlaw]
      dsimp only [twoStateNu]
      rw [integral_add_measure, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      · simp [φ]
      · exact (Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (.of_forall fun b ↦ by
          cases b <;> simp [φ])).smul_measure (by norm_num)
      · exact (Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (.of_forall fun b ↦ by
          cases b <;> simp [φ])).smul_measure (by norm_num)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, integral_complex_ofReal, hre_int]
  have hbdd : ∀ j ω, ‖((Y j ω : ℂ) + ((0 : ℝ) : ℂ) * I)‖ ≤ 1 := fun j ω ↦ by
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs]
    cases h : ω j <;> simp [Y, φ, h]
  have hvar : (∫ ω, ‖((Y 0 ω : ℂ) + ((0 : ℝ) : ℂ) * I)‖ ^ 2 ∂P) = 1 := by
    have heq : (fun ω : ℕ → Bool ↦ ‖((Y 0 ω : ℂ) + ((0 : ℝ) : ℂ) * I)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω
      simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs]
      cases ω 0 <;> simp [Y, φ]
    rw [heq, integral_const, probReal_univ, smul_eq_mul, mul_one]
  refine ⟨ℕ → Bool, inferInstance, P, inferInstance, Y, id, fun _ ↦ 0, 1, 19 / 20, 1, 1,
    hY_stat, hY_meas, zero_lt_one, by norm_num, by norm_num, hY_mix, measurable_id,
    measurable_const, hmean, hbdd, zero_lt_one, ?_⟩
  rintro ⟨L, hL1, hbound⟩
  have hlow : ∀ n : ℕ, 1 ≤ n →
      (1 / 2 : ℝ) * (39 / 40 : ℝ) ^ (n - 1) ≤
        P.real {ω | (1 : ℝ) ≤ (n : ℝ)⁻¹ *
          ‖∑ j ∈ Finset.range n, ((Y j ω : ℂ) + ((0 : ℝ) : ℂ) * I)‖} := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hsub : ((fun x : ℕ → Bool ↦ fun i : Fin (m + 1) ↦ x i.1) ⁻¹' {fun _ ↦ true}) ⊆
        {ω | (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ *
          ‖∑ j ∈ Finset.range (m + 1), ((Y j ω : ℂ) + ((0 : ℝ) : ℂ) * I)‖} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff] at hω
      simp only [Set.mem_ofPred_eq, Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_sum,
        Complex.norm_real, Real.norm_eq_abs]
      have hsum : ∑ j ∈ Finset.range (m + 1), Y j ω = ((m + 1 : ℕ) : ℝ) := by
        calc ∑ j ∈ Finset.range (m + 1), Y j ω
            = ∑ _j ∈ Finset.range (m + 1), (1 : ℝ) :=
              Finset.sum_congr rfl fun j hj ↦ by
                have := hω ⟨j, Finset.mem_range.mp hj⟩
                simp [Y, φ, this]
          _ = ((m + 1 : ℕ) : ℝ) := by simp
      rw [hsum, abs_of_nonneg (Nat.cast_nonneg _),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
    have hm_set : P.real ((fun x : ℕ → Bool ↦ fun i : Fin (m + 1) ↦ x i.1) ⁻¹'
        {fun _ ↦ true}) = (1 / 2 : ℝ) * (39 / 40 : ℝ) ^ m := by
      rw [Measure.real, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
        markovChainLaw_map_prefix_apply_singleton, twoStateNu_apply_singleton]
      have hprod : (∏ _i : Fin m, twoStateKappa true {true}) = (39 / 40 : ℝ≥0∞) ^ m := by
        simp [twoStateKappa_apply]
      rw [hprod, ENNReal.toReal_mul, ENNReal.toReal_pow]
      simp [show (39 / 40 : ℝ≥0∞).toReal = 39 / 40 by norm_num]
    simpa [Nat.succ_sub_one, hm_set] using measureReal_mono (μ := P) hsub
  have hexp_le : ∀ n : ℕ, 1 ≤ n →
      Real.exp (-(1 ^ 2 * (n : ℝ)) /
          (4 * (1 + Real.sqrt 2 * 1 * 1 / 6))) ≤ (6 / 7 : ℝ) ^ n := fun n hn ↦ by
    have hsq2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hden : 4 * (1 + Real.sqrt 2 * 1 * 1 / 6) < 6 := by linarith
    have hexp1 : Real.exp (-(1 / 6 : ℝ)) ≤ 6 / 7 := by
      have h1 := Real.add_one_le_exp (1 / 6 : ℝ)
      rw [Real.exp_neg]
      calc (Real.exp (1 / 6 : ℝ))⁻¹ ≤ (1 / 6 + 1 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
        _ = 6 / 7 := by norm_num
    rw [one_pow, one_mul]
    calc Real.exp (-(n : ℝ) / (4 * (1 + Real.sqrt 2 * 1 * 1 / 6)))
        ≤ Real.exp (-(n : ℝ) / 6) := by
          refine Real.exp_le_exp.mpr ?_
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hden.le
      _ = (Real.exp (-(1 / 6 : ℝ))) ^ n := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (6 / 7 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hexp1 n
  have htend : Tendsto (fun n : ℕ ↦
      ((4 * (1 + 4 * 1 * Real.exp (-2) * L)) * (39 / 40 : ℝ)) *
        ((240 / 273 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num :
      (240 / 273 : ℝ) < 1)).const_mul _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let n := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have h1 := hlow n hn1
  have h2 := hbound n hn1
  simp only [id_eq, hvar, mul_one] at h2
  have h3 := (h1.trans h2).trans
    (mul_le_mul_of_nonneg_left (by simpa using hexp_le n hn1) (by positivity))
  have h4 := hN n (le_max_left N 1)
  have hpos_p : 0 < (1 / 2 : ℝ) * (39 / 40 : ℝ) ^ (n - 1) := by positivity
  have hpow_eq : (39 / 40 : ℝ) ^ n = (39 / 40 : ℝ) * (39 / 40 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hratio : (6 / 7 : ℝ) ^ n / (39 / 40 : ℝ) ^ (n - 1) =
      (39 / 40 : ℝ) * (240 / 273 : ℝ) ^ n := by
    calc (6 / 7 : ℝ) ^ n / (39 / 40 : ℝ) ^ (n - 1)
        = (39 / 40 : ℝ) * ((6 / 7 : ℝ) ^ n / ((39 / 40 : ℝ) * (39 / 40 : ℝ) ^ (n - 1))) := by
          ring
      _ = (39 / 40 : ℝ) * ((6 / 7 : ℝ) ^ n / (39 / 40 : ℝ) ^ n) := by rw [← hpow_eq]
      _ = (39 / 40 : ℝ) * (((6 / 7 : ℝ) / (39 / 40 : ℝ)) ^ n) := by rw [← div_pow]
      _ = (39 / 40 : ℝ) * ((240 / 273 : ℝ) ^ n) := by norm_num
  have h5 : (1 / 2 : ℝ) * (39 / 40 : ℝ) ^ (n - 1) <
      (1 / 2 : ℝ) * (39 / 40 : ℝ) ^ (n - 1) := by
    calc (1 / 2 : ℝ) * (39 / 40 : ℝ) ^ (n - 1)
        ≤ 2 * (1 + 4 * Real.exp (-2) * L) * (6 / 7 : ℝ) ^ n := h3
      _ = ((4 * (1 + 4 * 1 * Real.exp (-2) * L)) * ((6 / 7 : ℝ) ^ n /
            (39 / 40 : ℝ) ^ (n - 1))) * ((1 / 2 : ℝ) * (39 / 40 : ℝ) ^ (n - 1)) := by
          field_simp [show (39 / 40 : ℝ) ^ (n - 1) ≠ 0 by positivity]; ring
      _ = ((4 * (1 + 4 * 1 * Real.exp (-2) * L)) * (39 / 40 : ℝ) * (240 / 273 : ℝ) ^ n) *
            ((1 / 2 : ℝ) * (39 / 40 : ℝ) ^ (n - 1)) := by rw [hratio]; ring
      _ < 1 * ((1 / 2 : ℝ) * (39 / 40 : ℝ) ^ (n - 1)) :=
          mul_lt_mul_of_pos_right h4 hpos_p
      _ = (1 / 2 : ℝ) * (39 / 40 : ℝ) ^ (n - 1) := one_mul _
  exact lt_irrefl _ h5

end Lemma2Erratum

end Papers.arxiv_2403_13410
