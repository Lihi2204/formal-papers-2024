module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Kucharski, "Dimension-free estimates
   for positivity-preserving Riesz transforms related to Schr\"odinger operators with certain
   potentials", arXiv:2405.01415, https://arxiv.org/abs/2405.01415 (DOI:
   https://doi.org/10.4064/sm250507-8-1, Studia Mathematica). Original paper copyright (c)
   2026 Maciej Kucharski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2405_01415.Definitions

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Factorization, $L^1$ Potential Splitting, and Brownian-Shift Submultiplicativity

This module formalizes the semigroup factorization results from Sections 2 and 5 of Maciej
Kucharski, *Dimension-free estimates for positivity-preserving Riesz transforms related to
Schrödinger operators with certain potentials* (`arXiv:2405.01415`):

1. **Sequential 1D composition and inductive factorization (`\label{eq:fact_ind}`,
   `\label{lem:schrodinger_dimfree_fact}`, `\label{eq:fact1}`)**:
   `prodSemigroup1D`, `prodSemigroup1D_eq_partialExpectation`,
   `schrodingerSemigroup_eq_prodSemigroup1D`, and `schrodingerSemigroup_one_eq_prod`.
2. **Complementary `(d - 1)`-dimensional product semigroup (`e^{-t L^i} 1`)**:
   `schrodingerSemigroupCompl` together with nonnegativity, sub-Markovianity (`≤ 1`), product
   recombination, and time antitonicity.
3. **Unconditional Gaussian-moment integrability and `$L^1$` potential factorization
   (`\label{eq:factL1}`)**:
   `integrable_abs_add_piGluedWienerProcess_rpow`, `integrable_schrodingerSemigroup_totalPotential`,
   `integrable_schrodingerSemigroup_rpow_totalPotential`, `schrodingerSemigroup_coordFn_eq_mul`,
   `schrodingerSemigroup_totalPotential_eq_sum`, and the Hölder/Jensen power inequality
   `schrodingerSemigroup_rpow_totalPotential_le` (`0 < a ≤ 1`).
4. **Brownian-shift submultiplicativity**:
   `schrodingerSemigroup1D_add_coordFn_le` and `schrodingerSemigroup1D_add_one_le`, proved from
   the weak Markov property `IsPreBrownianReal.indepFun_shift` and `IsBrownianReal.shift`.

## Main declarations

* `Papers.«arxiv-2405.01415».prodSemigroup1D`,
  `Papers.«arxiv-2405.01415».prodSemigroup1D_eq_partialExpectation`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroup_eq_prodSemigroup1D`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroup_one_eq_prod`.
* `Papers.«arxiv-2405.01415».schrodingerSemigroupCompl`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroupCompl_mul_eq`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroupCompl_antitone`.
* `Papers.«arxiv-2405.01415».schrodingerSemigroup_coordFn_eq_mul`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroup_totalPotential_eq_sum`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroup_rpow_totalPotential_le`.
* `Papers.«arxiv-2405.01415».schrodingerSemigroup1D_add_coordFn_le`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroup1D_add_one_le`.

## Source correspondence

* `schrodinger_dimfree5.tex`:
  `\label{lem:schrodinger_dimfree_fact}`, `\label{eq:fact1}`, `\label{eq:fact_ind}` (Sec. 2);
  `\label{eq:factL1}` and Hölder/submultiplicativity steps in the proof of `\label{thm2'}`
  (Sec. 5, lines 471–500).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_01415

section Helpers

private lemma measurable_piGluedWienerProcess_eval (d : ℕ) (i : Fin d) (t : ℝ≥0) :
    Measurable (fun ω : Fin d → ℕ → C(unitInterval, ℝ) ↦
      piGluedWienerProcess (Fin d) i t ω) := by
  have hfun : (fun ω : Fin d → ℕ → C(unitInterval, ℝ) ↦
      piGluedWienerProcess (Fin d) i t ω) =
      fun ω ↦ gluedWienerProcess t (ω i) := by
    ext ω; exact piGluedWienerProcess_apply (Fin d) i t ω
  rw [hfun]
  exact (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)

private lemma measurable_totalPathIntegral_at {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun ω : Fin d → ℕ → C(unitInterval, ℝ) ↦
      ∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω)) := by
  have hm_joint : Measurable (fun q : ℝ × (Fin d → ℕ → C(unitInterval, ℝ)) ↦
      totalPotential Vᵢ (WithLp.toLp 2 fun j : Fin d ↦
        x j + piGluedWienerProcess (Fin d) j q.1.toNNReal q.2)) := by
    refine hV.measurable_totalPotential.comp
      ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp
        (Measurable.of_eval fun j ↦ measurable_const.add ?_))
    have hfun : (fun q : ℝ × (Fin d → ℕ → C(unitInterval, ℝ)) ↦
        piGluedWienerProcess (Fin d) j q.1.toNNReal q.2) =
        fun q ↦ gluedWienerProcess q.1.toNNReal (q.2 j) := by
      ext q; exact piGluedWienerProcess_apply (Fin d) j q.1.toNNReal q.2
    rw [hfun]
    exact measurable_uncurry_gluedWienerProcess.comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
  exact measurable_intervalIntegral_left
    (f := fun s (ω : Fin d → ℕ → C(unitInterval, ℝ)) ↦
      totalPotential Vᵢ (WithLp.toLp 2 fun j : Fin d ↦
        x j + piGluedWienerProcess (Fin d) j s.toNNReal ω))
    hm_joint 0 t

private lemma measurable_terminal_piGlued {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun ω : Fin d → ℕ → C(unitInterval, ℝ) ↦
      WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j t.toNNReal ω) :=
  (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp
    (Measurable.of_eval fun j ↦
      measurable_const.add (measurable_piGluedWienerProcess_eval d j t.toNNReal))

end Helpers

section SequentialSemigroup

variable {d : ℕ}

/-- Sequential composition `∏_{i=1}^k e^{-tL_i}` of the first `k` one-dimensional coordinate
Feynman–Kac semigroups on `EuclideanSpace ℝ (Fin d)`. -/
def prodSemigroup1D (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  Nat.rec f (fun n acc ↦
    if hn : n < d then schrodingerSemigroup1D Vᵢ ⟨n, hn⟩ t acc else acc) k

/-- Definitional unfolding of `prodSemigroup1D`. -/
theorem prodSemigroup1D_def (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    prodSemigroup1D Vᵢ t k f =
      Nat.rec f (fun n acc ↦
        if hn : n < d then schrodingerSemigroup1D Vᵢ ⟨n, hn⟩ t acc else acc) k := rfl

/-- Zero-step sequential composition is the identity operator. -/
@[simp]
theorem prodSemigroup1D_zero (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    prodSemigroup1D Vᵢ t 0 f = f := rfl

/-- Inductive step of `prodSemigroup1D` for `k < d`. -/
theorem prodSemigroup1D_succ_of_lt (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    {k : ℕ} (hk : k < d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    prodSemigroup1D Vᵢ t (k + 1) f =
      schrodingerSemigroup1D Vᵢ ⟨k, hk⟩ t (prodSemigroup1D Vᵢ t k f) := by
  simp [prodSemigroup1D_def, hk]

/-- Stabilization of `prodSemigroup1D` beyond dimension `d`. -/
theorem prodSemigroup1D_succ_of_ge (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    {k : ℕ} (hk : d ≤ k) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    prodSemigroup1D Vᵢ t (k + 1) f = prodSemigroup1D Vᵢ t k f := by
  simp [prodSemigroup1D_def, Nat.not_lt.mpr hk]

/-- Borel measurability of `x ↦ schrodingerSemigroup1D Vᵢ i t f x` for measurable `f`. -/
theorem measurable_schrodingerSemigroup1D {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α) (i : Fin d) (t : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    Measurable (schrodingerSemigroup1D Vᵢ i t f) := by
  have hfun : schrodingerSemigroup1D Vᵢ i t f = fun x ↦
      ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
        EuclideanSpace.coordUpdateSlice f x i (x i + gluedWienerProcess t.toNNReal ω)
          ∂stdWienerInfinitePi := by
    ext x; exact schrodingerSemigroup1D_def Vᵢ i t f x
  rw [hfun]
  exact ((measurable_schrodingerSemigroup1D_integrand hV i t hf).stronglyMeasurable
    |>.integral_prod_right').measurable

/-- Borel measurability of `x ↦ prodSemigroup1D Vᵢ t k f x` for measurable `f`. -/
theorem measurable_prodSemigroup1D {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α) (t : ℝ) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    Measurable (prodSemigroup1D Vᵢ t k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    by_cases hk : k < d
    · rw [prodSemigroup1D_succ_of_lt Vᵢ t hk f]
      exact measurable_schrodingerSemigroup1D hV ⟨k, hk⟩ t ih
    · rw [prodSemigroup1D_succ_of_ge Vᵢ t (Nat.le_of_not_lt hk) f]
      exact ih

/-- Uniform `L^∞` contraction of `schrodingerSemigroup1D` for `0 ≤ m` and `0 ≤ t`. -/
theorem abs_schrodingerSemigroup1D_le {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (i : Fin d)
    {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {B : ℝ} (hf_bd : ∀ y, |f y| ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    |schrodingerSemigroup1D Vᵢ i t f x| ≤ B := by
  have hm_int : Measurable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
        EuclideanSpace.coordUpdateSlice f x i (x i + gluedWienerProcess t.toNNReal ω)) :=
    (measurable_schrodingerSemigroup1D_integrand hV i t hf).comp
      ((measurable_const : Measurable (fun _ ↦ x)).prodMk measurable_id)
  have hbd : ∀ ω, ‖Real.exp (-(∫ s in (0 : ℝ)..t,
      coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
      EuclideanSpace.coordUpdateSlice f x i (x i + gluedWienerProcess t.toNNReal ω)‖ ≤ B := by
    intro ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (pathIntegral_nonneg (hV.coordPotentialVal_nonneg hm i) (gluedWienerProcess · ω) ht))
    exact (mul_le_mul hexp (hf_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hint : Integrable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
        EuclideanSpace.coordUpdateSlice f x i (x i + gluedWienerProcess t.toNNReal ω))
      stdWienerInfinitePi :=
    Integrable.of_bound hm_int.aestronglyMeasurable B (Filter.Eventually.of_forall hbd)
  rw [schrodingerSemigroup1D_def]
  calc |∫ ω, Real.exp (-(∫ s in (0 : ℝ)..t,
          coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
        EuclideanSpace.coordUpdateSlice f x i (x i + gluedWienerProcess t.toNNReal ω)
        ∂stdWienerInfinitePi|
      = ‖∫ ω, Real.exp (-(∫ s in (0 : ℝ)..t,
          coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
        EuclideanSpace.coordUpdateSlice f x i (x i + gluedWienerProcess t.toNNReal ω)
        ∂stdWienerInfinitePi‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖Real.exp (-(∫ s in (0 : ℝ)..t,
          coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
        EuclideanSpace.coordUpdateSlice f x i (x i + gluedWienerProcess t.toNNReal ω)‖
        ∂stdWienerInfinitePi := norm_integral_le_integral_norm _
    _ ≤ ∫ _ω, B ∂stdWienerInfinitePi := integral_mono hint.norm (integrable_const B) hbd
    _ = B := by simp

/-- Uniform `L^∞` contraction of `prodSemigroup1D` for `0 ≤ m` and `0 ≤ t`. -/
theorem abs_prodSemigroup1D_le {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) {t : ℝ} (ht : 0 ≤ t)
    (k : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {B : ℝ} (hf_bd : ∀ y, |f y| ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    |prodSemigroup1D Vᵢ t k f x| ≤ B := by
  induction k generalizing x with
  | zero => simpa using hf_bd x
  | succ k ih =>
    by_cases hk : k < d
    · rw [prodSemigroup1D_succ_of_lt Vᵢ t hk f]
      exact abs_schrodingerSemigroup1D_le hV hm ⟨k, hk⟩ ht
        (measurable_prodSemigroup1D hV t k hf) ih x
    · rw [prodSemigroup1D_succ_of_ge Vᵢ t (Nat.le_of_not_lt hk) f]
      exact ih x

end SequentialSemigroup

section Factorization

private lemma measurePreserving_updateCoord (d : ℕ) (i₀ : Fin d) :
    MeasurePreserving
      (fun p : (ℕ → C(unitInterval, ℝ)) × (Fin d → ℕ → C(unitInterval, ℝ)) ↦
        Function.update p.2 i₀ p.1)
      (stdWienerInfinitePi.prod (piGluedWienerMeasure (Fin d)))
      (piGluedWienerMeasure (Fin d)) := by
  classical
  let Φ : (ℕ → C(unitInterval, ℝ)) × (Fin d → ℕ → C(unitInterval, ℝ)) →
      Fin d → ℕ → C(unitInterval, ℝ) := fun p ↦ Function.update p.2 i₀ p.1
  have hmeas : Measurable Φ := by
    refine Measurable.of_eval fun j ↦ ?_
    by_cases hj : j = i₀
    · subst hj
      have heq : (fun p : (ℕ → C(unitInterval, ℝ)) × (Fin d → ℕ → C(unitInterval, ℝ)) ↦
          Φ p j) = Prod.fst := by ext p; simp [Φ]
      rw [heq]; exact measurable_fst
    · have heq : (fun p : (ℕ → C(unitInterval, ℝ)) × (Fin d → ℕ → C(unitInterval, ℝ)) ↦
          Φ p j) = fun p ↦ p.2 j := by ext p; simp [Φ, Function.update_of_ne hj]
      rw [heq]; exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hmeas, ?_⟩
  rw [piGluedWienerMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : Φ ⁻¹' Set.pi Set.univ s =
      s i₀ ×ˢ Set.pi Set.univ (fun j ↦ if j = i₀ then Set.univ else s j) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_prod]
    refine ⟨fun hp ↦ ⟨by simpa [Φ] using hp i₀, fun j ↦ ?_⟩, fun ⟨h1, h2⟩ j ↦ ?_⟩
    · by_cases hj : j = i₀
      · simp [hj]
      · simpa [Φ, hj] using hp j
    · by_cases hj : j = i₀
      · subst hj; simpa [Φ] using h1
      · simpa [Φ, hj] using h2 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi (fun _ : Fin d ↦ stdWienerInfinitePi)]
  have hprod : (∏ j : Fin d, stdWienerInfinitePi (if j = i₀ then Set.univ else s j)) =
      ∏ j ∈ Finset.univ.erase i₀, stdWienerInfinitePi (s j) := by
    have hite : (∏ j : Fin d, stdWienerInfinitePi (if j = i₀ then Set.univ else s j)) =
        ∏ j : Fin d, (if j = i₀ then 1 else stdWienerInfinitePi (s j)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hite, ← Finset.mul_prod_erase Finset.univ
      (fun j ↦ if j = i₀ then 1 else stdWienerInfinitePi (s j)) (Finset.mem_univ i₀)]
    simp only [ite_true, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
  rw [hprod, ← Finset.mul_prod_erase Finset.univ
    (fun j ↦ stdWienerInfinitePi (s j)) (Finset.mem_univ i₀)]

/-- **Inductive partial-expectation factorization (`\label{eq:fact_ind}`)**: for `k ≤ d`,
composing the first `k` 1D Feynman–Kac semigroups equals the multidimensional expectation over
independent Brownian motions in the first `k` coordinates with the remaining coordinates frozen. -/
theorem prodSemigroup1D_eq_partialExpectation {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) {t : ℝ} (ht : 0 ≤ t)
    {k : ℕ} (hk : k ≤ d) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {B : ℝ} (hf_bd : ∀ y, |f y| ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    prodSemigroup1D Vᵢ t k f x =
      ∫ ω, Real.exp (-(∑ i : Fin d, if (i : ℕ) < k then
          ∫ s in (0 : ℝ)..t,
            coordPotentialVal Vᵢ i (x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)
        else 0)) *
        f (WithLp.toLp 2 fun i : Fin d ↦
          if (i : ℕ) < k then x i + piGluedWienerProcess (Fin d) i t.toNNReal ω else x i)
        ∂piGluedWienerMeasure (Fin d) := by
  induction k generalizing x with
  | zero =>
    simp only [prodSemigroup1D_zero, Nat.not_lt_zero, ite_false, Finset.sum_const_zero, neg_zero,
      Real.exp_zero, one_mul]
    have hx : (WithLp.toLp 2 fun i : Fin d ↦ x i) = x := by ext i; rfl
    simp [hx]
  | succ k ih =>
    have hk_lt : k < d := hk
    let i₀ : Fin d := ⟨k, hk_lt⟩
    let Φ : (ℕ → C(unitInterval, ℝ)) × (Fin d → ℕ → C(unitInterval, ℝ)) →
        Fin d → ℕ → C(unitInterval, ℝ) := fun p ↦ Function.update p.2 i₀ p.1
    have hmp := measurePreserving_updateCoord d i₀
    let G : (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦
      Real.exp (-(∑ i : Fin d, if (i : ℕ) < k + 1 then
          ∫ s in (0 : ℝ)..t,
            coordPotentialVal Vᵢ i (x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)
        else 0)) *
        f (WithLp.toLp 2 fun i : Fin d ↦
          if (i : ℕ) < k + 1 then x i + piGluedWienerProcess (Fin d) i t.toNNReal ω else x i)
    have hG_meas : Measurable G := by
      have hm_int (i : Fin d) : Measurable (fun ω : Fin d → ℕ → C(unitInterval, ℝ) ↦
          ∫ s in (0 : ℝ)..t,
            coordPotentialVal Vᵢ i (x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)) := by
        have hfun : (fun ω : Fin d → ℕ → C(unitInterval, ℝ) ↦
            ∫ s in (0 : ℝ)..t,
              coordPotentialVal Vᵢ i (x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)) =
            fun ω ↦ ∫ s in (0 : ℝ)..t,
              coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal (ω i)) := by
          ext ω; simp only [piGluedWienerProcess_apply]
        rw [hfun]
        exact (measurable_pathIntegral_prod (hV.measurable_coordPotentialVal i) t).comp
          (measurable_const.prodMk (measurable_pi_apply i))
      have hm_sum : Measurable (fun ω ↦ ∑ i : Fin d, if (i : ℕ) < k + 1 then
          ∫ s in (0 : ℝ)..t,
            coordPotentialVal Vᵢ i (x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)
        else 0) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ by
          by_cases hi : (i : ℕ) < k + 1
          · simp only [hi, ite_true]; exact hm_int i
          · simp [hi]
      have hm_end : Measurable (fun ω : Fin d → ℕ → C(unitInterval, ℝ) ↦
          f (WithLp.toLp 2 fun i : Fin d ↦
            if (i : ℕ) < k + 1 then x i + piGluedWienerProcess (Fin d) i t.toNNReal ω
            else x i)) := by
        refine hf.comp ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp ?_)
        refine Measurable.of_eval fun i ↦ ?_
        by_cases hi : (i : ℕ) < k + 1
        · simp only [hi, ite_true]
          exact measurable_const.add (measurable_piGluedWienerProcess_eval d i t.toNNReal)
        · simp [hi]
      exact (Real.continuous_exp.measurable.comp hm_sum.neg).mul hm_end
    have hG_bd : ∀ ω, ‖G ω‖ ≤ B := by
      intro ω
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hsum_nn : 0 ≤ ∑ i : Fin d, if (i : ℕ) < k + 1 then
          ∫ s in (0 : ℝ)..t,
            coordPotentialVal Vᵢ i (x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)
        else 0 := by
        refine Finset.sum_nonneg fun i _ ↦ ?_
        split_ifs
        · exact pathIntegral_nonneg (hV.coordPotentialVal_nonneg hm i)
            (fun r ↦ piGluedWienerProcess (Fin d) i r ω) ht
        · exact le_rfl
      exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsum_nn))
        (hf_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
    have hG_prod_int : Integrable (fun p ↦ G (Φ p))
        (stdWienerInfinitePi.prod (piGluedWienerMeasure (Fin d))) :=
      Integrable.of_bound (hG_meas.comp hmp.measurable).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun p ↦ hG_bd (Φ p))
    have hsplit (η : ℕ → C(unitInterval, ℝ)) (ω : Fin d → ℕ → C(unitInterval, ℝ)) :
        G (Φ (η, ω)) =
          Real.exp (-(∫ s in (0 : ℝ)..t,
            coordPotentialVal Vᵢ i₀ (x i₀ + gluedWienerProcess s.toNNReal η))) *
          (Real.exp (-(∑ i : Fin d, if (i : ℕ) < k then
              ∫ s in (0 : ℝ)..t, coordPotentialVal Vᵢ i
                (WithLp.toLp 2 (Function.update x.ofLp i₀
                  (x i₀ + gluedWienerProcess t.toNNReal η)) i +
                  piGluedWienerProcess (Fin d) i s.toNNReal ω)
            else 0)) *
            f (WithLp.toLp 2 fun i : Fin d ↦
              if (i : ℕ) < k then
                WithLp.toLp 2 (Function.update x.ofLp i₀
                  (x i₀ + gluedWienerProcess t.toNNReal η)) i +
                  piGluedWienerProcess (Fin d) i t.toNNReal ω
              else
                WithLp.toLp 2 (Function.update x.ofLp i₀
                  (x i₀ + gluedWienerProcess t.toNNReal η)) i)) := by
      let y := WithLp.toLp 2 (Function.update x.ofLp i₀
        (x i₀ + gluedWienerProcess t.toNNReal η))
      have hy_lt (i : Fin d) (hi : (i : ℕ) < k) : y i = x i := by
        have hne : i ≠ i₀ := fun h ↦ by simp [i₀, h] at hi
        simp [y, Function.update_of_ne hne]
      have hy_i₀ : y i₀ = x i₀ + gluedWienerProcess t.toNNReal η := by simp [y]
      have hsum_eq : (∑ i : Fin d, if (i : ℕ) < k + 1 then
            ∫ s in (0 : ℝ)..t, coordPotentialVal Vᵢ i
              (x i + piGluedWienerProcess (Fin d) i s.toNNReal (Φ (η, ω)))
          else 0) =
          (∫ s in (0 : ℝ)..t,
            coordPotentialVal Vᵢ i₀ (x i₀ + gluedWienerProcess s.toNNReal η)) +
          ∑ i : Fin d, if (i : ℕ) < k then
            ∫ s in (0 : ℝ)..t, coordPotentialVal Vᵢ i
              (y i + piGluedWienerProcess (Fin d) i s.toNNReal ω)
          else 0 := by
        have hterm (i : Fin d) :
            (if (i : ℕ) < k + 1 then
              ∫ s in (0 : ℝ)..t, coordPotentialVal Vᵢ i
                (x i + piGluedWienerProcess (Fin d) i s.toNNReal (Φ (η, ω)))
            else 0) =
            (if i = i₀ then
              ∫ s in (0 : ℝ)..t,
                coordPotentialVal Vᵢ i₀ (x i₀ + gluedWienerProcess s.toNNReal η)
            else 0) +
            (if (i : ℕ) < k then
              ∫ s in (0 : ℝ)..t, coordPotentialVal Vᵢ i
                (y i + piGluedWienerProcess (Fin d) i s.toNNReal ω)
            else 0) := by
          by_cases hi_eq : i = i₀
          · subst hi_eq
            have hupd : Φ (η, ω) i₀ = η := by simp [Φ]
            simp [i₀, piGluedWienerProcess_apply, hupd]
          · have hlt_iff : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by
              have hval : (i : ℕ) ≠ k := fun h ↦ hi_eq (Fin.ext h)
              omega
            by_cases hi : (i : ℕ) < k
            · have hi1 : (i : ℕ) < k + 1 := hlt_iff.mpr hi
              have hupd : Φ (η, ω) i = ω i := by simp [Φ, Function.update_of_ne hi_eq]
              simp only [hi1, ite_true, hi_eq, ite_false, hi, zero_add, hy_lt i hi,
                piGluedWienerProcess_apply, hupd]
            · simp [mt hlt_iff.mp hi, hi_eq, hi]
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      have hend_eq : (WithLp.toLp 2 fun i : Fin d ↦
            if (i : ℕ) < k + 1 then
              x i + piGluedWienerProcess (Fin d) i t.toNNReal (Φ (η, ω))
            else x i) =
          WithLp.toLp 2 fun i : Fin d ↦
            if (i : ℕ) < k then y i + piGluedWienerProcess (Fin d) i t.toNNReal ω else y i := by
        ext i
        by_cases hi_eq : i = i₀
        · subst hi_eq
          have hupd : Φ (η, ω) i₀ = η := by simp [Φ]
          simp [i₀, piGluedWienerProcess_apply, hupd, hy_i₀]
        · have hlt_iff : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by
            have hval : (i : ℕ) ≠ k := fun h ↦ hi_eq (Fin.ext h)
            omega
          by_cases hi : (i : ℕ) < k
          · have hi1 : (i : ℕ) < k + 1 := hlt_iff.mpr hi
            have hupd : Φ (η, ω) i = ω i := by simp [Φ, Function.update_of_ne hi_eq]
            simp [hi1, hi, piGluedWienerProcess_apply, hupd, hy_lt i hi]
          · simp [mt hlt_iff.mp hi, hi, y, Function.update_of_ne hi_eq]
      change Real.exp (-(∑ i : Fin d, if (i : ℕ) < k + 1 then
            ∫ s in (0 : ℝ)..t, coordPotentialVal Vᵢ i
              (x i + piGluedWienerProcess (Fin d) i s.toNNReal (Φ (η, ω)))
          else 0)) *
          f (WithLp.toLp 2 fun i : Fin d ↦ if (i : ℕ) < k + 1 then
            x i + piGluedWienerProcess (Fin d) i t.toNNReal (Φ (η, ω)) else x i) = _
      rw [hsum_eq, hend_eq, neg_add, Real.exp_add, mul_assoc]
    calc prodSemigroup1D Vᵢ t (k + 1) f x
        = schrodingerSemigroup1D Vᵢ i₀ t (prodSemigroup1D Vᵢ t k f) x := by
            rw [prodSemigroup1D_succ_of_lt Vᵢ t hk_lt f]
      _ = ∫ η, Real.exp (-(∫ s in (0 : ℝ)..t,
              coordPotentialVal Vᵢ i₀ (x i₀ + gluedWienerProcess s.toNNReal η))) *
            prodSemigroup1D Vᵢ t k f (WithLp.toLp 2 (Function.update x.ofLp i₀
              (x i₀ + gluedWienerProcess t.toNNReal η))) ∂stdWienerInfinitePi := by
            rw [schrodingerSemigroup1D_def]
            refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
            dsimp only
            rw [EuclideanSpace.coordUpdateSlice_def]
            convert rfl
      _ = ∫ η, Real.exp (-(∫ s in (0 : ℝ)..t,
              coordPotentialVal Vᵢ i₀ (x i₀ + gluedWienerProcess s.toNNReal η))) *
            ∫ ω, Real.exp (-(∑ i : Fin d, if (i : ℕ) < k then
                ∫ s in (0 : ℝ)..t, coordPotentialVal Vᵢ i
                  (WithLp.toLp 2 (Function.update x.ofLp i₀
                    (x i₀ + gluedWienerProcess t.toNNReal η)) i +
                    piGluedWienerProcess (Fin d) i s.toNNReal ω)
              else 0)) *
              f (WithLp.toLp 2 fun i : Fin d ↦
                if (i : ℕ) < k then
                  WithLp.toLp 2 (Function.update x.ofLp i₀
                    (x i₀ + gluedWienerProcess t.toNNReal η)) i +
                    piGluedWienerProcess (Fin d) i t.toNNReal ω
                else
                  WithLp.toLp 2 (Function.update x.ofLp i₀
                    (x i₀ + gluedWienerProcess t.toNNReal η)) i)
              ∂piGluedWienerMeasure (Fin d) ∂stdWienerInfinitePi := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
            dsimp only
            rw [ih (Nat.le_of_succ_le hk)]
      _ = ∫ η, ∫ ω, G (Φ (η, ω)) ∂piGluedWienerMeasure (Fin d) ∂stdWienerInfinitePi := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
            dsimp only
            rw [← integral_const_mul]
            exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (hsplit η ω).symm)
      _ = ∫ p, G (Φ p) ∂(stdWienerInfinitePi.prod (piGluedWienerMeasure (Fin d))) :=
            (integral_prod (fun p ↦ G (Φ p)) hG_prod_int).symm
      _ = ∫ ω, G ω
            ∂(Measure.map Φ (stdWienerInfinitePi.prod (piGluedWienerMeasure (Fin d)))) :=
            (integral_map hmp.measurable.aemeasurable hG_meas.aestronglyMeasurable).symm
      _ = ∫ ω, G ω ∂piGluedWienerMeasure (Fin d) := by rw [hmp.map_eq]

private lemma totalPathIntegral_eq_sum {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ω : Fin d → ℕ → C(unitInterval, ℝ)) :
    (∫ s in (0 : ℝ)..t, totalPotential Vᵢ
      (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)) =
      ∑ i : Fin d, ∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal (ω i)) := by
  have hfun : (fun s : ℝ ↦ totalPotential Vᵢ
      (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)) =
      fun s ↦ ∑ i : Fin d, coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal (ω i)) := by
    ext s
    rw [totalPotential_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hV.eq_coordPotentialVal i]
    simp [piGluedWienerProcess_apply]
  rw [hfun]
  exact intervalIntegral.integral_finsetSum fun i _ ↦
    intervalIntegrable_along_continuousPath (hV.measurable_coordPotentialVal i) hM hα
      (hV.coordPotentialVal_nonneg hm i) (hV.coordPotentialVal_upper i)
      (continuous_gluedWienerProcess (ω i)) (x i) 0 t

/-- **Full semigroup factorization (`\label{lem:schrodinger_dimfree_fact}`, `\label{eq:fact1}`
part 1)**: `e^{-tL} f(x) = (∏_{i=1}^d e^{-tL_i}) f(x)` for bounded measurable `f`. -/
theorem schrodingerSemigroup_eq_prodSemigroup1D {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α)
    {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {B : ℝ} (hf_bd : ∀ y, |f y| ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroup Vᵢ t f x = prodSemigroup1D Vᵢ t d f x := by
  rw [prodSemigroup1D_eq_partialExpectation hV hm ht le_rfl hf hf_bd x, schrodingerSemigroup_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hsum : (∑ i : Fin d, if (i : ℕ) < d then
        ∫ s in (0 : ℝ)..t,
          coordPotentialVal Vᵢ i (x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)
      else 0) =
      ∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω) := by
    rw [totalPathIntegral_eq_sum hV hm hM hα t x ω]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [i.isLt, piGluedWienerProcess_apply]
  have hend : (WithLp.toLp 2 fun i : Fin d ↦
      if (i : ℕ) < d then x i + piGluedWienerProcess (Fin d) i t.toNNReal ω else x i) =
      WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω := by
    ext i; simp [i.isLt]
  rw [hsum, hend]

/-- **Factorization on constant `1` (`\label{eq:fact1}` part 2)**:
`e^{-tL}(1)(x) = ∏ i, e^{-tL_i}(1)(x)`. -/
theorem schrodingerSemigroup_one_eq_prod {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x =
      ∏ i : Fin d, schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x := by
  rw [schrodingerSemigroup_def, piGluedWienerMeasure_def]
  have heq : (fun ω : Fin d → ℕ → C(unitInterval, ℝ) ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) * 1) =
      fun ω ↦ ∏ i : Fin d, Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal (ω i)))) := by
    ext ω
    rw [mul_one, totalPathIntegral_eq_sum hV hm hM hα t x ω, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [heq, integral_fintype_prod_eq_prod
    (fun i η ↦ Real.exp (-(∫ s in (0 : ℝ)..t,
      coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal η))))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [schrodingerSemigroup1D_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  simp [EuclideanSpace.coordUpdateSlice_def]

end Factorization

section ComplementarySemigroup

variable {d : ℕ}

/-- Complementary `(d - 1)`-dimensional product semigroup `e^{-tL^i}(1)(x)` defined as
`∏ j ∈ Finset.univ.erase i, e^{-tL_j}(1)(x)`. -/
def schrodingerSemigroupCompl (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, schrodingerSemigroup1D Vᵢ j t (fun _ ↦ 1) x

/-- Definitional unfolding of `schrodingerSemigroupCompl`. -/
theorem schrodingerSemigroupCompl_def (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin d) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroupCompl Vᵢ i t x =
      ∏ j ∈ Finset.univ.erase i, schrodingerSemigroup1D Vᵢ j t (fun _ ↦ 1) x := rfl

/-- Nonnegativity of `schrodingerSemigroupCompl`. -/
theorem schrodingerSemigroupCompl_nonneg (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin d) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ schrodingerSemigroupCompl Vᵢ i t x := by
  rw [schrodingerSemigroupCompl_def]
  exact Finset.prod_nonneg fun j _ ↦ schrodingerSemigroup1D_nonneg Vᵢ j t (fun _ ↦ zero_le_one) x

/-- Sub-Markovian bound `schrodingerSemigroupCompl Vᵢ i t x ≤ 1` for `0 ≤ m`, `0 ≤ t`. -/
theorem schrodingerSemigroupCompl_le_one {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (i : Fin d)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroupCompl Vᵢ i t x ≤ 1 := by
  rw [schrodingerSemigroupCompl_def]
  exact Finset.prod_le_one₀
    (fun j _ ↦ schrodingerSemigroup1D_nonneg Vᵢ j t (fun _ ↦ zero_le_one) x)
    (fun j _ ↦ schrodingerSemigroup1D_one_le_one hV hm j ht x)

/-- Recombination identity `e^{-tL^i}(1)(x) * e^{-tL_i}(1)(x) = e^{-tL}(1)(x)`. -/
theorem schrodingerSemigroupCompl_mul_eq {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α)
    (i : Fin d) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroupCompl Vᵢ i t x * schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x =
      schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x := by
  rw [schrodingerSemigroupCompl_def, mul_comm,
    Finset.mul_prod_erase Finset.univ
      (fun j ↦ schrodingerSemigroup1D Vᵢ j t (fun _ ↦ 1) x) (Finset.mem_univ i),
    schrodingerSemigroup_one_eq_prod hV hm hM hα]

/-- Time antitonicity of `t ↦ e^{-tL^i}(1)(x)` for `0 ≤ t₁ ≤ t₂`. -/
theorem schrodingerSemigroupCompl_antitone {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α)
    (i : Fin d) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroupCompl Vᵢ i t₂ x ≤ schrodingerSemigroupCompl Vᵢ i t₁ x := by
  rw [schrodingerSemigroupCompl_def, schrodingerSemigroupCompl_def]
  exact Finset.prod_le_prod₀
    (fun j _ ↦ schrodingerSemigroup1D_nonneg Vᵢ j t₂ (fun _ ↦ zero_le_one) x)
    (fun j _ ↦ schrodingerSemigroup1D_one_antitone hV hm hM hα j ht₁ ht₁₂ x)

end ComplementarySemigroup

section UnconditionalIntegrabilityAndL1Splitting

variable {d : ℕ}

/-- Unconditional moment integrability of `|r + B_t|^p` under `stdWienerInfinitePi` for `0 ≤ p`,
proved from `ProbabilityTheory.memLp_id_gaussianReal'`. -/
private lemma integrable_abs_add_gluedWienerProcess_rpow_aux (r t : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun ω ↦ |r + gluedWienerProcess t.toNNReal ω| ^ p) stdWienerInfinitePi := by
  have hlaw : HasLaw (gluedWienerProcess t.toNNReal) (gaussianReal 0 t.toNNReal)
      stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.hasLaw_eval t.toNNReal
  have hmem_id : MemLp id (ENNReal.ofReal p) (gaussianReal 0 t.toNNReal) :=
    memLp_id_gaussianReal' (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hmem_add : MemLp (fun ω ↦ r + gluedWienerProcess t.toNNReal ω) (ENNReal.ofReal p)
      stdWienerInfinitePi :=
    (memLp_const r).add (hlaw.memLp hmem_id)
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp] using hmem_add.integrable_norm_rpow'

/-- Unconditional moment integrability of `|r + W_t^i|^p` under `piGluedWienerMeasure (Fin d)`
for `0 ≤ p`. -/
theorem integrable_abs_add_piGluedWienerProcess_rpow (i : Fin d) (r t : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun ω ↦ |r + piGluedWienerProcess (Fin d) i t.toNNReal ω| ^ p)
      (piGluedWienerMeasure (Fin d)) := by
  rw [piGluedWienerMeasure_def]
  have h : Integrable (fun ω : Fin d → ℕ → C(unitInterval, ℝ) ↦
      |r + gluedWienerProcess t.toNNReal (ω i)| ^ p)
      (Measure.pi fun _ : Fin d ↦ stdWienerInfinitePi) :=
    MeasureTheory.integrable_comp_eval
      (X := fun _ : Fin d ↦ ℕ → C(unitInterval, ℝ))
      (μ := fun _ : Fin d ↦ stdWienerInfinitePi) (i := i)
      (f := fun η ↦ |r + gluedWienerProcess t.toNNReal η| ^ p)
      (integrable_abs_add_gluedWienerProcess_rpow_aux r t hp)
  simpa only [piGluedWienerProcess_apply] using h

/-- Unconditional integrability of the 1D Feynman–Kac integrand for `(coordPotentialVal Vᵢ i)^a`
(`0 ≤ a`) when `0 ≤ m`, `0 ≤ M`, `0 < α`, `0 ≤ t`. -/
theorem integrable_schrodingerSemigroup1D_coordPotentialVal_rpow
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α)
    (i : Fin d) {t : ℝ} (ht : 0 ≤ t) {a : ℝ} (ha : 0 ≤ a) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
      coordPotentialVal Vᵢ i (x i + gluedWienerProcess t.toNNReal ω) ^ a) stdWienerInfinitePi := by
  have hm_int : Measurable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
      coordPotentialVal Vᵢ i (x i + gluedWienerProcess t.toNNReal ω) ^ a) :=
    (Real.continuous_exp.measurable.comp
      ((measurable_pathIntegral_prod (hV.measurable_coordPotentialVal i) t).comp
        (measurable_const.prodMk measurable_id)).neg).mul
      (((hV.measurable_coordPotentialVal i).comp
        (measurable_const.add (measurable_gluedWienerProcess t.toNNReal))).pow_const a)
  have hdom : Integrable (fun ω ↦
      M ^ a * |x i + gluedWienerProcess t.toNNReal ω| ^ (α * a)) stdWienerInfinitePi :=
    (integrable_abs_add_gluedWienerProcess_rpow_aux (x i) t
      (mul_nonneg hα.le ha)).const_mul (M ^ a)
  refine Integrable.mono' hdom hm_int.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnn_val := hV.coordPotentialVal_nonneg hm i (x i + gluedWienerProcess t.toNNReal ω)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hnn_val a))]
  have hexp : Real.exp (-(∫ s in (0 : ℝ)..t,
      coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (pathIntegral_nonneg (hV.coordPotentialVal_nonneg hm i) (gluedWienerProcess · ω) ht))
  have hrpow : coordPotentialVal Vᵢ i (x i + gluedWienerProcess t.toNNReal ω) ^ a ≤
      M ^ a * |x i + gluedWienerProcess t.toNNReal ω| ^ (α * a) := by
    calc coordPotentialVal Vᵢ i (x i + gluedWienerProcess t.toNNReal ω) ^ a
        ≤ (M * |x i + gluedWienerProcess t.toNNReal ω| ^ α) ^ a :=
          Real.rpow_le_rpow hnn_val (hV.coordPotentialVal_upper i _) ha
      _ = M ^ a * |x i + gluedWienerProcess t.toNNReal ω| ^ (α * a) := by
          rw [Real.mul_rpow hM (Real.rpow_nonneg (abs_nonneg _) α), ← Real.rpow_mul (abs_nonneg _)]
  exact (mul_le_mul hexp hrpow (Real.rpow_nonneg hnn_val a) zero_le_one).trans_eq (one_mul _)

/-- Unconditional integrability of the 1D Feynman–Kac integrand for `Vᵢ i`. -/
theorem integrable_schrodingerSemigroup1D_Vᵢ
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α)
    (i : Fin d) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
      EuclideanSpace.coordUpdateSlice (Vᵢ i) x i (x i + gluedWienerProcess t.toNNReal ω))
      stdWienerInfinitePi := by
  have heq : (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
      EuclideanSpace.coordUpdateSlice (Vᵢ i) x i (x i + gluedWienerProcess t.toNNReal ω)) =
      fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
      coordPotentialVal Vᵢ i (x i + gluedWienerProcess t.toNNReal ω) ^ (1 : ℝ) := by
    ext ω
    rw [Real.rpow_one, EuclideanSpace.coordUpdateSlice_def, hV.eq_coordPotentialVal i]
    simp
  rw [heq]
  exact integrable_schrodingerSemigroup1D_coordPotentialVal_rpow hV hm hM hα i ht zero_le_one x

/-- Unconditional integrability of the `d`-dimensional Feynman–Kac integrand for `Vᵢ i`. -/
theorem integrable_schrodingerSemigroup_Vᵢ
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hα : 0 < α)
    (i : Fin d) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω))) *
      Vᵢ i (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j t.toNNReal ω))
      (piGluedWienerMeasure (Fin d)) := by
  have hm_int : Measurable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω))) *
      Vᵢ i (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j t.toNNReal ω)) :=
    (Real.continuous_exp.measurable.comp (measurable_totalPathIntegral_at hV t x).neg).mul
      ((hV.measurable i).comp (measurable_terminal_piGlued t x))
  have hdom : Integrable (fun ω ↦
      M * |x i + piGluedWienerProcess (Fin d) i t.toNNReal ω| ^ α)
      (piGluedWienerMeasure (Fin d)) :=
    (integrable_abs_add_piGluedWienerProcess_rpow i (x i) t hα.le).const_mul M
  refine Integrable.mono' hdom hm_int.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hV.nonneg hm i _))]
  have hexp : Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
      (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (intervalIntegral.integral_nonneg ht fun _ _ ↦ hV.totalPotential_nonneg hm _))
  have hV_ub : Vᵢ i (WithLp.toLp 2 fun j : Fin d ↦
      x j + piGluedWienerProcess (Fin d) j t.toNNReal ω) ≤
      M * |x i + piGluedWienerProcess (Fin d) i t.toNNReal ω| ^ α := by
    simpa using hV.upper_bound i
      (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j t.toNNReal ω)
  exact (mul_le_mul hexp hV_ub (hV.nonneg hm i _) zero_le_one).trans_eq (one_mul _)

/-- Unconditional integrability of the `d`-dimensional Feynman–Kac integrand for
`(totalPotential Vᵢ)^a` (`0 ≤ a`). -/
theorem integrable_schrodingerSemigroup_rpow_totalPotential
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α)
    {t : ℝ} (ht : 0 ≤ t) {a : ℝ} (ha : 0 ≤ a) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω))) *
      totalPotential Vᵢ
        (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j t.toNNReal ω) ^ a)
      (piGluedWienerMeasure (Fin d)) := by
  have hm_int : Measurable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω))) *
      totalPotential Vᵢ
        (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j t.toNNReal ω) ^ a) :=
    (Real.continuous_exp.measurable.comp (measurable_totalPathIntegral_at hV t x).neg).mul
      ((hV.measurable_totalPotential.pow_const a).comp (measurable_terminal_piGlued t x))
  have hdom : Integrable (fun ω ↦ (M * (d : ℝ)) ^ a * ∑ i : Fin d,
      |x i + piGluedWienerProcess (Fin d) i t.toNNReal ω| ^ (α * a))
      (piGluedWienerMeasure (Fin d)) :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      integrable_abs_add_piGluedWienerProcess_rpow i (x i) t (mul_nonneg hα.le ha)).const_mul _
  by_cases hd : d = 0
  · subst hd
    have hconst : (fun ω : Fin 0 → ℕ → C(unitInterval, ℝ) ↦
        Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun j : Fin 0 ↦ x j + piGluedWienerProcess (Fin 0) j s.toNNReal ω))) *
        totalPotential Vᵢ (WithLp.toLp 2 fun j : Fin 0 ↦
          x j + piGluedWienerProcess (Fin 0) j t.toNNReal ω) ^ a) =
        fun _ ↦ (0 : ℝ) ^ a := by ext ω; simp [totalPotential_apply]
    rw [hconst]
    exact integrable_const _
  · have hdn : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    refine Integrable.mono' hdom hm_int.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    let y : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j t.toNNReal ω
    have h_val_nn : 0 ≤ totalPotential Vᵢ y ^ a :=
      Real.rpow_nonneg (hV.totalPotential_nonneg hm y) a
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le h_val_nn)]
    have hexp : Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (intervalIntegral.integral_nonneg ht fun _ _ ↦ hV.totalPotential_nonneg hm _))
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d ↦ |y i| ^ α) hdn
    have htot_le : totalPotential Vᵢ y ≤ M * (d : ℝ) * |y i₀| ^ α := by
      calc totalPotential Vᵢ y
          = ∑ i : Fin d, Vᵢ i y := totalPotential_apply Vᵢ y
        _ ≤ ∑ i : Fin d, M * |y i| ^ α := Finset.sum_le_sum fun i _ ↦ hV.upper_bound i y
        _ ≤ ∑ _i : Fin d, M * |y i₀| ^ α :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hi₀ i hi) hM
        _ = M * (d : ℝ) * |y i₀| ^ α := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hrpow : totalPotential Vᵢ y ^ a ≤
        (M * (d : ℝ)) ^ a * ∑ i : Fin d, |y i| ^ (α * a) := by
      calc totalPotential Vᵢ y ^ a
          ≤ (M * (d : ℝ) * |y i₀| ^ α) ^ a :=
            Real.rpow_le_rpow (hV.totalPotential_nonneg hm y) htot_le ha
        _ = (M * (d : ℝ)) ^ a * |y i₀| ^ (α * a) := by
            rw [Real.mul_rpow (mul_nonneg hM (Nat.cast_nonneg d))
              (Real.rpow_nonneg (abs_nonneg _) α), ← Real.rpow_mul (abs_nonneg _)]
        _ ≤ (M * (d : ℝ)) ^ a * ∑ i : Fin d, |y i| ^ (α * a) :=
            mul_le_mul_of_nonneg_left (Finset.single_le_sum
              (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i₀))
              (Real.rpow_nonneg (mul_nonneg hM (Nat.cast_nonneg d)) a)
    exact (mul_le_mul hexp hrpow h_val_nn zero_le_one).trans_eq (one_mul _)

/-- Unconditional integrability of the `d`-dimensional Feynman–Kac integrand for
`totalPotential Vᵢ`. -/
theorem integrable_schrodingerSemigroup_totalPotential
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω))) *
      totalPotential Vᵢ
        (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j t.toNNReal ω))
      (piGluedWienerMeasure (Fin d)) := by
  simpa only [Real.rpow_one] using
    integrable_schrodingerSemigroup_rpow_totalPotential hV hm hM hα ht zero_le_one x

/-- Factorization of `e^{-tL}` on a function depending on a single coordinate `i`:
`e^{-tL}(y ↦ g (y i))(x) = e^{-tL^i}(1)(x) * e^{-tL_i}(y ↦ g (y i))(x)`. -/
theorem schrodingerSemigroup_coordFn_eq_mul
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α)
    (i : Fin d) (t : ℝ) (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroup Vᵢ t (fun y ↦ g (y i)) x =
      schrodingerSemigroupCompl Vᵢ i t x *
        schrodingerSemigroup1D Vᵢ i t (fun y ↦ g (y i)) x := by
  classical
  rw [schrodingerSemigroup_def, piGluedWienerMeasure_def]
  let F : Fin d → (ℕ → C(unitInterval, ℝ)) → ℝ := fun j η ↦
    if j = i then
      Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal η))) *
        g (x i + gluedWienerProcess t.toNNReal η)
    else
      Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ j (x j + gluedWienerProcess s.toNNReal η)))
  have heq : (fun ω : Fin d → ℕ → C(unitInterval, ℝ) ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω))) *
      g ((WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j t.toNNReal ω) i)) =
      fun ω ↦ ∏ j : Fin d, F j (ω j) := by
    ext ω
    rw [totalPathIntegral_eq_sum hV hm hM hα t x ω, ← Finset.sum_neg_distrib, Real.exp_sum,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ F j (ω j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ j (x j + gluedWienerProcess s.toNNReal (ω j))))) (Finset.mem_univ i)]
    have hprod : (∏ j ∈ Finset.univ.erase i, F j (ω j)) =
        ∏ j ∈ Finset.univ.erase i, Real.exp (-(∫ s in (0 : ℝ)..t,
          coordPotentialVal Vᵢ j (x j + gluedWienerProcess s.toNNReal (ω j)))) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [F, ite_eq_right (Finset.ne_of_mem_erase hj)]
    simp only [F, ite_true, hprod, piGluedWienerProcess_apply]
    ring
  rw [heq, integral_fintype_prod_eq_prod F,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ ∫ η, F j η ∂stdWienerInfinitePi)
      (Finset.mem_univ i)]
  have hprod : (∏ j ∈ Finset.univ.erase i, ∫ η, F j η ∂stdWienerInfinitePi) =
      schrodingerSemigroupCompl Vᵢ i t x := by
    rw [schrodingerSemigroupCompl_def]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [F, ite_eq_right (Finset.ne_of_mem_erase hj), schrodingerSemigroup1D_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    simp [EuclideanSpace.coordUpdateSlice_def]
  have hi_eq : (∫ η, F i η ∂stdWienerInfinitePi) =
      schrodingerSemigroup1D Vᵢ i t (fun y ↦ g (y i)) x := by
    rw [schrodingerSemigroup1D_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    simp [F, EuclideanSpace.coordUpdateSlice_def]
  rw [hprod, hi_eq, mul_comm]

/-- **$L^1$ potential factorization (`\label{eq:factL1}`)**:
`e^{-tL}(V)(x) = ∑ i : Fin d, e^{-tL^i}(1)(x) * e^{-tL_i}(V_i)(x)`. -/
theorem schrodingerSemigroup_totalPotential_eq_sum
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroup Vᵢ t (totalPotential Vᵢ) x =
      ∑ i : Fin d,
        schrodingerSemigroupCompl Vᵢ i t x * schrodingerSemigroup1D Vᵢ i t (Vᵢ i) x := by
  rw [schrodingerSemigroup_def]
  have hsum : (fun ω : Fin d → ℕ → C(unitInterval, ℝ) ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω))) *
      totalPotential Vᵢ
        (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j t.toNNReal ω)) =
      fun ω ↦ ∑ i : Fin d,
        Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω))) *
        Vᵢ i (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j t.toNNReal ω) := by
    ext ω; rw [totalPotential_apply, Finset.mul_sum]
  rw [hsum, MeasureTheory.integral_finsetSum Finset.univ
    (fun i _ ↦ integrable_schrodingerSemigroup_Vᵢ hV hm hα i ht x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hV_coord (y : EuclideanSpace ℝ (Fin d)) : Vᵢ i y = coordPotentialVal Vᵢ i (y i) :=
    hV.eq_coordPotentialVal i y
  calc (∫ ω, Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω))) *
        Vᵢ i (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j t.toNNReal ω)
        ∂piGluedWienerMeasure (Fin d))
      = schrodingerSemigroup Vᵢ t (fun y ↦ coordPotentialVal Vᵢ i (y i)) x := by
          rw [schrodingerSemigroup_def]; simp_rw [hV_coord]
    _ = schrodingerSemigroupCompl Vᵢ i t x *
          schrodingerSemigroup1D Vᵢ i t (fun y ↦ coordPotentialVal Vᵢ i (y i)) x :=
          schrodingerSemigroup_coordFn_eq_mul hV hm hM hα i t (coordPotentialVal Vᵢ i) x
    _ = schrodingerSemigroupCompl Vᵢ i t x * schrodingerSemigroup1D Vᵢ i t (Vᵢ i) x := by
          rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ coordPotentialVal Vᵢ i (y i)) = Vᵢ i from
            funext fun y ↦ (hV_coord y).symm]

/-- **Sub-Markovian Hölder/Jensen inequality**: for `0 < a ≤ 1`,
`e^{-tL}(V^a)(x) ≤ (e^{-tL}(V)(x))^a`. -/
theorem schrodingerSemigroup_rpow_totalPotential_le
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α)
    {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (ha1 : a ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x ≤
      schrodingerSemigroup Vᵢ t (totalPotential Vᵢ) x ^ a := by
  let P := piGluedWienerMeasure (Fin d)
  let E : (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦
    Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
      (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω)))
  let U : (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦
    totalPotential Vᵢ
      (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j t.toNNReal ω)
  have hE_meas : Measurable E :=
    Real.continuous_exp.measurable.comp (measurable_totalPathIntegral_at hV t x).neg
  have hU_meas : Measurable U :=
    hV.measurable_totalPotential.comp (measurable_terminal_piGlued t x)
  have hE_pos : ∀ ω, 0 < E ω := fun ω ↦ Real.exp_pos _
  have hU_nn : ∀ ω, 0 ≤ U ω := fun ω ↦ hV.totalPotential_nonneg hm _
  have h_eq : ∀ ω, ENNReal.ofReal (E ω * U ω ^ a) =
      ENNReal.ofReal (E ω * U ω) ^ a * ENNReal.ofReal (E ω) ^ (1 - a) := fun ω ↦ by
    have hsplit : E ω * U ω ^ a = (E ω * U ω) ^ a * E ω ^ (1 - a) := by
      rw [Real.mul_rpow (hE_pos ω).le (hU_nn ω), mul_right_comm,
        ← Real.rpow_add (hE_pos ω), add_sub_cancel, Real.rpow_one]
    rw [hsplit, ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (hE_pos ω).le (hU_nn ω)) a),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hE_pos ω).le (hU_nn ω)) ha.le,
      ENNReal.ofReal_rpow_of_nonneg (hE_pos ω).le (sub_nonneg.mpr ha1)]
  have hint_Ea : Integrable (fun ω ↦ E ω * U ω ^ a) P :=
    integrable_schrodingerSemigroup_rpow_totalPotential hV hm hM hα ht ha.le x
  have hint_E : Integrable (fun ω ↦ E ω * U ω) P :=
    integrable_schrodingerSemigroup_totalPotential hV hm hM hα ht x
  have hint_one : Integrable E P := by
    simpa only [mul_one] using integrable_schrodingerSemigroup_one hV hm ht x
  have hE_int_le_one : ∫ ω, E ω ∂P ≤ 1 := by
    have h := schrodingerSemigroup_one_le_one hV hm ht x
    rw [schrodingerSemigroup_def] at h
    simpa only [mul_one] using h
  have h_holder : ∫⁻ ω, ENNReal.ofReal (E ω * U ω ^ a) ∂P ≤
      (∫⁻ ω, ENNReal.ofReal (E ω * U ω) ∂P) ^ a *
      (∫⁻ ω, ENNReal.ofReal (E ω) ∂P) ^ (1 - a) := by
    calc ∫⁻ ω, ENNReal.ofReal (E ω * U ω ^ a) ∂P
        = ∫⁻ ω, ENNReal.ofReal (E ω * U ω) ^ a * ENNReal.ofReal (E ω) ^ (1 - a) ∂P :=
          lintegral_congr h_eq
      _ ≤ (∫⁻ ω, ENNReal.ofReal (E ω * U ω) ∂P) ^ a *
            (∫⁻ ω, ENNReal.ofReal (E ω) ∂P) ^ (1 - a) :=
          ENNReal.lintegral_mul_norm_pow_le
            (ENNReal.measurable_ofReal.comp (hE_meas.mul hU_meas)).aemeasurable
            (ENNReal.measurable_ofReal.comp hE_meas).aemeasurable ha.le (sub_nonneg.mpr ha1)
            (add_sub_cancel a 1)
  have h_lhs : ENNReal.ofReal (schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x) =
      ∫⁻ ω, ENNReal.ofReal (E ω * U ω ^ a) ∂P := by
    rw [schrodingerSemigroup_def]
    exact ofReal_integral_eq_lintegral_ofReal hint_Ea
      (Filter.Eventually.of_forall fun ω ↦ mul_nonneg (hE_pos ω).le (Real.rpow_nonneg (hU_nn ω) a))
  have h_rhs1 : ∫⁻ ω, ENNReal.ofReal (E ω * U ω) ∂P =
      ENNReal.ofReal (schrodingerSemigroup Vᵢ t (totalPotential Vᵢ) x) := by
    rw [schrodingerSemigroup_def]
    exact (ofReal_integral_eq_lintegral_ofReal hint_E
      (Filter.Eventually.of_forall fun ω ↦ mul_nonneg (hE_pos ω).le (hU_nn ω))).symm
  have h_rhs2 : (∫⁻ ω, ENNReal.ofReal (E ω) ∂P) ^ (1 - a) ≤ 1 := by
    have h2 : ∫⁻ ω, ENNReal.ofReal (E ω) ∂P ≤ 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_one
        (Filter.Eventually.of_forall fun ω ↦ (hE_pos ω).le)]
      exact ENNReal.ofReal_le_one.mpr hE_int_le_one
    calc (∫⁻ ω, ENNReal.ofReal (E ω) ∂P) ^ (1 - a)
        ≤ (1 : ℝ≥0∞) ^ (1 - a) := ENNReal.rpow_le_rpow h2 (sub_nonneg.mpr ha1)
      _ = 1 := ENNReal.one_rpow _
  have h_enn : ENNReal.ofReal (schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x) ≤
      ENNReal.ofReal (schrodingerSemigroup Vᵢ t (totalPotential Vᵢ) x ^ a) := by
    have hV_nn : 0 ≤ schrodingerSemigroup Vᵢ t (totalPotential Vᵢ) x :=
      schrodingerSemigroup_nonneg Vᵢ t (hV.totalPotential_nonneg hm) x
    rw [h_lhs]
    calc ∫⁻ ω, ENNReal.ofReal (E ω * U ω ^ a) ∂P
        ≤ (∫⁻ ω, ENNReal.ofReal (E ω * U ω) ∂P) ^ a *
            (∫⁻ ω, ENNReal.ofReal (E ω) ∂P) ^ (1 - a) := h_holder
      _ ≤ (∫⁻ ω, ENNReal.ofReal (E ω * U ω) ∂P) ^ a * 1 := mul_le_mul_right h_rhs2 _
      _ = ENNReal.ofReal (schrodingerSemigroup Vᵢ t (totalPotential Vᵢ) x ^ a) := by
          rw [mul_one, h_rhs1, ENNReal.ofReal_rpow_of_nonneg hV_nn ha.le]
  have h_final := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn
  have h_nn1 : 0 ≤ schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x :=
    schrodingerSemigroup_nonneg Vᵢ t
      (fun y ↦ Real.rpow_nonneg (hV.totalPotential_nonneg hm y) a) x
  have h_nn2 : 0 ≤ schrodingerSemigroup Vᵢ t (totalPotential Vᵢ) x ^ a :=
    Real.rpow_nonneg (schrodingerSemigroup_nonneg Vᵢ t (hV.totalPotential_nonneg hm) x) a
  rwa [ENNReal.toReal_ofReal h_nn1, ENNReal.toReal_ofReal h_nn2] at h_final

end UnconditionalIntegrabilityAndL1Splitting

section BrownianShiftSubmultiplicativity

variable {d : ℕ}

private lemma map_continuousRestrict_eq_std {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hcont : ∀ ω, Continuous (B · ω))
    (hmB : ∀ t, Measurable (B t)) (T : ℝ) :
    let R₁ : Ω → C(Set.Icc (0 : ℝ) T, ℝ) := fun ω ↦
      ⟨fun s ↦ B s.1.toNNReal ω,
        (hcont ω).comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩
    let R₂ : (ℕ → C(unitInterval, ℝ)) → C(Set.Icc (0 : ℝ) T, ℝ) := fun ω ↦
      ⟨fun s ↦ gluedWienerProcess s.1.toNNReal ω,
        (continuous_gluedWienerProcess ω).comp
          (continuous_real_toNNReal.comp continuous_subtype_val)⟩
    P.map R₁ = stdWienerInfinitePi.map R₂ := by
  classical
  intro R₁ R₂
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmR₁ : Measurable R₁ :=
    (ContinuousMap.measurable_iff_eval_of_dense
      (dense_univ : Dense (Set.univ : Set (Icc 0 T)))).mpr
      fun s _ ↦ hmB s.1.toNNReal
  have hmR₂ : Measurable R₂ :=
    (ContinuousMap.measurable_iff_eval_of_dense
      (dense_univ : Dense (Set.univ : Set (Icc 0 T)))).mpr
      fun s _ ↦ measurable_gluedWienerProcess s.1.toNNReal
  have : IsProbabilityMeasure (P.map R₁) :=
    ⟨by rw [Measure.map_apply hmR₁ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun J ↦ ?_
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset J) hmR₁,
    Measure.map_map (ContinuousMap.measurable_evalFinset J) hmR₂]
  let I : Finset ℝ≥0 := J.image (fun s : Set.Icc (0 : ℝ) T ↦ s.1.toNNReal)
  let ψ : (I → ℝ) → (J → ℝ) := fun y s ↦ y ⟨s.1.1.toNNReal, Finset.mem_image_of_mem _ s.2⟩
  have hψ : Measurable ψ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hm_r₁ : Measurable (fun ω ↦ I.restrict fun u ↦ B u ω) :=
    (Finset.measurable_restrict I).comp (Measurable.of_eval hmB)
  have hm_r₂ : Measurable (fun ω ↦ I.restrict fun u ↦ gluedWienerProcess u ω) :=
    (Finset.measurable_restrict I).comp
      (Measurable.of_eval fun u ↦ measurable_gluedWienerProcess u)
  have hc1 : ContinuousMap.evalFinset J ∘ R₁ = ψ ∘ (fun ω ↦ I.restrict fun u ↦ B u ω) := by
    ext ω s; simp [ContinuousMap.evalFinset_apply, ψ, R₁]
  have hc2 : ContinuousMap.evalFinset J ∘ R₂ =
      ψ ∘ (fun ω ↦ I.restrict fun u ↦ gluedWienerProcess u ω) := by
    ext ω s; simp [ContinuousMap.evalFinset_apply, ψ, R₂]
  rw [hc1, hc2, ← Measure.map_map hψ hm_r₁, ← Measure.map_map hψ hm_r₂,
    (hB.hasLaw I).map_eq, (isPreBrownianReal_gluedWienerProcess.hasLaw I).map_eq]

private def gluedRestrictIcc (T : ℝ) (ω : ℕ → C(unitInterval, ℝ)) :
    C(Set.Icc (0 : ℝ) T, ℝ) where
  toFun r := gluedWienerProcess r.1.toNNReal ω
  continuous_toFun :=
    (continuous_gluedWienerProcess ω).comp
      (continuous_real_toNNReal.comp continuous_subtype_val)

private lemma gluedRestrictIcc_apply (T : ℝ) (ω : ℕ → C(unitInterval, ℝ))
    (r : Set.Icc (0 : ℝ) T) :
    gluedRestrictIcc T ω r = gluedWienerProcess r.1.toNNReal ω := rfl

private lemma measurable_gluedRestrictIcc (T : ℝ) : Measurable (gluedRestrictIcc T) :=
  (ContinuousMap.measurable_iff_eval_of_dense
    (dense_univ : Dense (Set.univ : Set (Icc 0 T)))).mpr
    fun r _ ↦ measurable_gluedWienerProcess r.1.toNNReal

private def gluedShiftIcc (s u : ℝ) (ω : ℕ → C(unitInterval, ℝ)) :
    C(Set.Icc (0 : ℝ) u, ℝ) where
  toFun r :=
    gluedWienerProcess (s.toNNReal + r.1.toNNReal) ω - gluedWienerProcess s.toNNReal ω
  continuous_toFun :=
    ((continuous_gluedWienerProcess ω).comp
      (continuous_const.add (continuous_real_toNNReal.comp continuous_subtype_val))).sub
      continuous_const

private lemma gluedShiftIcc_apply (s u : ℝ) (ω : ℕ → C(unitInterval, ℝ))
    (r : Set.Icc (0 : ℝ) u) :
    gluedShiftIcc s u ω r =
      gluedWienerProcess (s.toNNReal + r.1.toNNReal) ω -
        gluedWienerProcess s.toNNReal ω := rfl

private lemma measurable_gluedShiftIcc (s u : ℝ) : Measurable (gluedShiftIcc s u) :=
  (ContinuousMap.measurable_iff_eval_of_dense
    (dense_univ : Dense (Set.univ : Set (Icc 0 u)))).mpr fun r _ ↦
    (measurable_gluedWienerProcess (s.toNNReal + r.1.toNNReal)).sub
      (measurable_gluedWienerProcess s.toNNReal)

private lemma map_gluedShiftIcc_eq (s u : ℝ) :
    stdWienerInfinitePi.map (gluedShiftIcc s u) =
      stdWienerInfinitePi.map (gluedRestrictIcc u) :=
  map_continuousRestrict_eq_std
    (isBrownianReal_gluedWienerProcess.shift s.toNNReal).toIsPreBrownianReal
    (fun ω ↦ ((continuous_gluedWienerProcess ω).comp
      (continuous_const.add continuous_id)).sub continuous_const)
    (fun t ↦ (measurable_gluedWienerProcess (s.toNNReal + t)).sub
      (measurable_gluedWienerProcess s.toNNReal)) u

private lemma indepFun_past_shift (s u : ℝ) :
    IndepFun (gluedRestrictIcc s) (gluedShiftIcc s u) stdWienerInfinitePi := by
  have hind := (isPreBrownianReal_gluedWienerProcess.indepFun_shift s.toNNReal).symm
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro A B hA hB
  let Us : Set (Set.Icc (0 : ℝ) s) := Set.univ
  let Uu : Set (Set.Icc (0 : ℝ) u) := Set.univ
  have hBs : (ContinuousMap.measurableSpace : MeasurableSpace C(Set.Icc (0 : ℝ) s, ℝ)) =
      MeasurableSpace.comap (fun γ : C(Set.Icc (0 : ℝ) s, ℝ) ↦ Us.domRestrict γ)
        MeasurableSpace.pi :=
    ContinuousMap.measurableSpace_eq_comap_domRestrict_of_dense dense_univ
  have hBu : (ContinuousMap.measurableSpace : MeasurableSpace C(Set.Icc (0 : ℝ) u, ℝ)) =
      MeasurableSpace.comap (fun γ : C(Set.Icc (0 : ℝ) u, ℝ) ↦ Uu.domRestrict γ)
        MeasurableSpace.pi :=
    ContinuousMap.measurableSpace_eq_comap_domRestrict_of_dense dense_univ
  obtain ⟨A', hA'_meas, hA_eq⟩ := MeasurableSpace.measurableSet_comap.mp (hBs ▸ hA)
  obtain ⟨B', hB'_meas, hB_eq⟩ := MeasurableSpace.measurableSet_comap.mp (hBu ▸ hB)
  let ψs : (Set.Iic s.toNNReal → ℝ) → (Us → ℝ) :=
    fun f r ↦ f ⟨r.1.1.toNNReal, Real.toNNReal_le_toNNReal r.1.2.2⟩
  let ψu : (ℝ≥0 → ℝ) → (Uu → ℝ) := fun f r ↦ f r.1.1.toNNReal
  have hψs : Measurable ψs := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hψu : Measurable ψu := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hpreA : (gluedRestrictIcc s) ⁻¹' A =
      (fun ω (t : Set.Iic s.toNNReal) ↦ gluedWienerProcess t ω) ⁻¹' (ψs ⁻¹' A') := by
    rw [← hA_eq]; ext ω; rfl
  have hpreB : (gluedShiftIcc s u) ⁻¹' B =
      (fun ω (t : ℝ≥0) ↦
        gluedWienerProcess (s.toNNReal + t) ω - gluedWienerProcess s.toNNReal ω) ⁻¹'
      (ψu ⁻¹' B') := by
    rw [← hB_eq]; ext ω; rfl
  rw [hpreA, hpreB]
  exact hind (ψs ⁻¹' A') (ψu ⁻¹' B') (hψs hA'_meas) (hψu hB'_meas)

private def fkPastFactor (v : ℝ → ℝ) (x₀ s : ℝ) (hs : 0 ≤ s)
    (γ₁ : C(Set.Icc (0 : ℝ) s, ℝ)) : ℝ :=
  Real.exp (-(∫ r in (0 : ℝ)..s, v (x₀ + γ₁ (Set.projIcc 0 s hs r))))

private lemma fkPastFactor_nonneg (v : ℝ → ℝ) (x₀ s : ℝ) (hs : 0 ≤ s)
    (γ₁ : C(Set.Icc (0 : ℝ) s, ℝ)) : 0 ≤ fkPastFactor v x₀ s hs γ₁ :=
  (Real.exp_pos _).le

private lemma measurable_fkPastFactor {v : ℝ → ℝ} (hv : Measurable v)
    (x₀ s : ℝ) (hs : 0 ≤ s) : Measurable (fkPastFactor v x₀ s hs) := by
  have hcont : Continuous (fun q : ℝ × C(Set.Icc (0 : ℝ) s, ℝ) ↦
      q.2 (Set.projIcc 0 s hs q.1)) :=
    ContinuousEval.continuous_eval.comp (continuous_snd.prodMk
      ((continuous_projIcc (a := (0 : ℝ)) (b := s) (h := hs)).comp continuous_fst))
  have hm_ev : Measurable (Function.uncurry fun (r : ℝ) (γ₁ : C(Set.Icc (0 : ℝ) s, ℝ)) ↦
      v (x₀ + γ₁ (Set.projIcc 0 s hs r))) :=
    hv.comp (measurable_const.add hcont.measurable)
  exact Real.continuous_exp.measurable.comp (measurable_intervalIntegral_left hm_ev 0 s).neg

private lemma fkPastFactor_comp (v : ℝ → ℝ) (x₀ s : ℝ) (hs : 0 ≤ s)
    (ω : ℕ → C(unitInterval, ℝ)) :
    fkPastFactor v x₀ s hs (gluedRestrictIcc s ω) =
      Real.exp (-(∫ r in (0 : ℝ)..s, v (x₀ + gluedWienerProcess r.toNNReal ω))) := by
  simp only [fkPastFactor]
  congr 2
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hs] at hr
  simp [gluedRestrictIcc_apply, Set.projIcc_of_mem hs hr]

private def fkFutFactor (v g : ℝ → ℝ) (x₀ s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (γ₁ : C(Set.Icc (0 : ℝ) s, ℝ)) (γ₂ : C(Set.Icc (0 : ℝ) u, ℝ)) : ℝ :=
  Real.exp (-(∫ r in (0 : ℝ)..u,
    v ((x₀ + γ₁ ⟨s, hs, le_rfl⟩) + γ₂ (Set.projIcc 0 u hu r)))) *
    g ((x₀ + γ₁ ⟨s, hs, le_rfl⟩) + γ₂ ⟨u, hu, le_rfl⟩)

private lemma fkFutFactor_nonneg (v : ℝ → ℝ) {g : ℝ → ℝ} (hg_nn : ∀ r, 0 ≤ g r)
    (x₀ s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (γ₁ : C(Set.Icc (0 : ℝ) s, ℝ)) (γ₂ : C(Set.Icc (0 : ℝ) u, ℝ)) :
    0 ≤ fkFutFactor v g x₀ s u hs hu γ₁ γ₂ :=
  mul_nonneg (Real.exp_pos _).le (hg_nn _)

private lemma measurable_fkFutFactor {v g : ℝ → ℝ} (hv : Measurable v) (hg : Measurable g)
    (x₀ s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    Measurable (fun p : C(Set.Icc (0 : ℝ) s, ℝ) × C(Set.Icc (0 : ℝ) u, ℝ) ↦
      fkFutFactor v g x₀ s u hs hu p.1 p.2) := by
  have hcont₁ : Continuous (fun q : ℝ × (C(Set.Icc (0 : ℝ) s, ℝ) × C(Set.Icc (0 : ℝ) u, ℝ)) ↦
      q.2.1 ⟨s, hs, le_rfl⟩) :=
    ContinuousEval.continuous_eval.comp
      ((continuous_fst.comp continuous_snd).prodMk continuous_const)
  have hcont₂ : Continuous (fun q : ℝ × (C(Set.Icc (0 : ℝ) s, ℝ) × C(Set.Icc (0 : ℝ) u, ℝ)) ↦
      q.2.2 (Set.projIcc 0 u hu q.1)) :=
    ContinuousEval.continuous_eval.comp (Continuous.prodMk (continuous_snd.comp continuous_snd)
      ((continuous_projIcc (a := (0 : ℝ)) (b := u) (h := hu)).comp continuous_fst))
  have hm_ev : Measurable (Function.uncurry fun (r : ℝ)
      (p : C(Set.Icc (0 : ℝ) s, ℝ) × C(Set.Icc (0 : ℝ) u, ℝ)) ↦
      v ((x₀ + p.1 ⟨s, hs, le_rfl⟩) + p.2 (Set.projIcc 0 u hu r))) :=
    hv.comp ((measurable_const.add hcont₁.measurable).add hcont₂.measurable)
  exact (Real.continuous_exp.measurable.comp (measurable_intervalIntegral_left hm_ev 0 u).neg).mul
    (hg.comp ((measurable_const.add ((ContinuousMap.measurable_eval
      (⟨s, hs, le_rfl⟩ : Set.Icc (0 : ℝ) s)).comp measurable_fst)).add
      ((ContinuousMap.measurable_eval
        (⟨u, hu, le_rfl⟩ : Set.Icc (0 : ℝ) u)).comp measurable_snd)))

private lemma fkFutFactor_comp_restrict (v g : ℝ → ℝ) (x₀ s u : ℝ)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (γ₁ : C(Set.Icc (0 : ℝ) s, ℝ))
    (ω : ℕ → C(unitInterval, ℝ)) :
    fkFutFactor v g x₀ s u hs hu γ₁ (gluedRestrictIcc u ω) =
      Real.exp (-(∫ r in (0 : ℝ)..u,
        v ((x₀ + γ₁ ⟨s, hs, le_rfl⟩) + gluedWienerProcess r.toNNReal ω))) *
      g ((x₀ + γ₁ ⟨s, hs, le_rfl⟩) + gluedWienerProcess u.toNNReal ω) := by
  simp only [fkFutFactor, gluedRestrictIcc_apply]
  have hint : (∫ r in (0 : ℝ)..u, v ((x₀ + γ₁ ⟨s, hs, le_rfl⟩) +
      gluedWienerProcess (Set.projIcc 0 u hu r).1.toNNReal ω)) =
      ∫ r in (0 : ℝ)..u, v ((x₀ + γ₁ ⟨s, hs, le_rfl⟩) + gluedWienerProcess r.toNNReal ω) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hu] at hr
    simp [Set.projIcc_of_mem hu hr]
  rw [hint]

private lemma fkPast_mul_fkFut_eq {v : ℝ → ℝ} (g : ℝ → ℝ)
    (hv_meas : Measurable v) (hv_nn : ∀ r, 0 ≤ v r)
    {M α : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hv_ub : ∀ r, v r ≤ M * |r| ^ α)
    (x₀ s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) (ω : ℕ → C(unitInterval, ℝ)) :
    Real.exp (-(∫ r in (0 : ℝ)..(s + u), v (x₀ + gluedWienerProcess r.toNNReal ω))) *
      g (x₀ + gluedWienerProcess (s + u).toNNReal ω) =
      fkPastFactor v x₀ s hs (gluedRestrictIcc s ω) *
        fkFutFactor v g x₀ s u hs hu (gluedRestrictIcc s ω) (gluedShiftIcc s u ω) := by
  have h_int1 := intervalIntegrable_along_continuousPath hv_meas hM hα hv_nn hv_ub
    (continuous_gluedWienerProcess ω) x₀ 0 s
  have h_int2 := intervalIntegrable_along_continuousPath hv_meas hM hα hv_nn hv_ub
    (continuous_gluedWienerProcess ω) x₀ s (s + u)
  have hpast : gluedRestrictIcc s ω ⟨s, hs, le_rfl⟩ = gluedWienerProcess s.toNNReal ω := rfl
  have h_split : (∫ r in (0 : ℝ)..(s + u), v (x₀ + gluedWienerProcess r.toNNReal ω)) =
      (∫ r in (0 : ℝ)..s,
        v (x₀ + gluedRestrictIcc s ω (Set.projIcc 0 s hs r))) +
      ∫ r in (0 : ℝ)..u,
        v ((x₀ + gluedRestrictIcc s ω ⟨s, hs, le_rfl⟩) +
          gluedShiftIcc s u ω (Set.projIcc 0 u hu r)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2]
    congr 1
    · refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hs] at hr
      simp [gluedRestrictIcc_apply, Set.projIcc_of_mem hs hr]
    · rw [show (∫ r in s..(s + u), v (x₀ + gluedWienerProcess r.toNNReal ω)) =
          ∫ r in (s + 0)..(s + u), v (x₀ + gluedWienerProcess r.toNNReal ω) by rw [add_zero],
        ← intervalIntegral.integral_comp_add_left
          (fun r ↦ v (x₀ + gluedWienerProcess r.toNNReal ω)) s]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hu] at hr
      have hnn : (s + r).toNNReal = s.toNNReal + r.toNNReal := Real.toNNReal_add hs hr.1
      have hfut : gluedShiftIcc s u ω (Set.projIcc 0 u hu r) =
          gluedWienerProcess (s.toNNReal + r.toNNReal) ω - gluedWienerProcess s.toNNReal ω := by
        simp [gluedShiftIcc_apply, Set.projIcc_of_mem hu hr]
      rw [hnn, hfut, hpast]; ring_nf
  have h_end : x₀ + gluedWienerProcess (s + u).toNNReal ω =
      (x₀ + gluedRestrictIcc s ω ⟨s, hs, le_rfl⟩) + gluedShiftIcc s u ω ⟨u, hu, le_rfl⟩ := by
    have hnn : (s + u).toNNReal = s.toNNReal + u.toNNReal := Real.toNNReal_add hs hu
    have hfut : gluedShiftIcc s u ω ⟨u, hu, le_rfl⟩ =
        gluedWienerProcess (s.toNNReal + u.toNNReal) ω - gluedWienerProcess s.toNNReal ω := rfl
    rw [hnn, hpast, hfut]; ring
  rw [fkPastFactor, fkFutFactor, h_split, h_end, neg_add, Real.exp_add, mul_assoc]

private lemma measurable_fkProd_comp {v g : ℝ → ℝ} (hv : Measurable v) (hg : Measurable g)
    (x₀ s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    Measurable (fun ω : ℕ → C(unitInterval, ℝ) ↦
      fkPastFactor v x₀ s hs (gluedRestrictIcc s ω) *
        fkFutFactor v g x₀ s u hs hu (gluedRestrictIcc s ω) (gluedShiftIcc s u ω)) :=
  ((measurable_fkPastFactor hv x₀ s hs).comp (measurable_gluedRestrictIcc s)).mul
    ((measurable_fkFutFactor hv hg x₀ s u hs hu).comp
      ((measurable_gluedRestrictIcc s).prodMk (measurable_gluedShiftIcc s u)))

/-- **Brownian-shift submultiplicativity on a 1D coordinate function**:
for `0 ≤ s`, `0 ≤ u`, and `g : ℝ → ℝ` nonnegative measurable with integrable `u`-step integrand
and `∀ y, e^{-u L_i}(y ↦ g (y i))(y) ≤ B`,
`e^{-(s + u) L_i}(y ↦ g (y i))(x) ≤ e^{-s L_i}(1)(x) * B`
(automatically proving integrability of the `(s + u)` integrand from `lintegral_prod < ⊤`). -/
theorem schrodingerSemigroup1D_add_coordFn_le
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α)
    (i : Fin d) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u)
    {g : ℝ → ℝ} (hg : Measurable g) (hg_nn : ∀ r, 0 ≤ g r)
    {B : ℝ} (hB : ∀ y : EuclideanSpace ℝ (Fin d),
      schrodingerSemigroup1D Vᵢ i u (fun z ↦ g (z i)) y ≤ B)
    (hint : ∀ y : EuclideanSpace ℝ (Fin d), Integrable (fun ω ↦
      Real.exp (-(∫ r in (0 : ℝ)..u,
        coordPotentialVal Vᵢ i (y i + gluedWienerProcess r.toNNReal ω))) *
      g (y i + gluedWienerProcess u.toNNReal ω)) stdWienerInfinitePi)
    (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroup1D Vᵢ i (s + u) (fun z ↦ g (z i)) x ≤
      schrodingerSemigroup1D Vᵢ i s (fun _ ↦ 1) x * B := by
  have hB_nn : 0 ≤ B :=
    (schrodingerSemigroup1D_nonneg Vᵢ i u (fun z ↦ hg_nn (z i)) x).trans (hB x)
  have hm_E₁ := measurable_fkPastFactor (hV.measurable_coordPotentialVal i) (x i) s hs
  have hm_E₂ := measurable_fkFutFactor (hV.measurable_coordPotentialVal i) hg (x i) s u hs hu
  have h_inner_bd (γ₁ : C(Set.Icc (0 : ℝ) s, ℝ)) :
      ∫⁻ γ₂, ENNReal.ofReal (fkFutFactor (coordPotentialVal Vᵢ i) g (x i) s u hs hu γ₁ γ₂)
        ∂(stdWienerInfinitePi.map (gluedShiftIcc s u)) ≤ ENNReal.ofReal B := by
    let y : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (Function.update x.ofLp i (x i + γ₁ ⟨s, hs, le_rfl⟩))
    have hyi : y i = x i + γ₁ ⟨s, hs, le_rfl⟩ := by simp [y]
    have hm_slice : Measurable (fun γ₂ : C(Set.Icc (0 : ℝ) u, ℝ) ↦
        ENNReal.ofReal (fkFutFactor (coordPotentialVal Vᵢ i) g (x i) s u hs hu γ₁ γ₂)) :=
      ENNReal.measurable_ofReal.comp (hm_E₂.comp (measurable_const.prodMk measurable_id))
    rw [map_gluedShiftIcc_eq s u, lintegral_map hm_slice (measurable_gluedRestrictIcc u)]
    simp_rw [fkFutFactor_comp_restrict, ← hyi]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint y)
      (Filter.Eventually.of_forall fun ω ↦ mul_nonneg (Real.exp_pos _).le (hg_nn _))]
    have hsem_eq : (∫ ω, Real.exp (-(∫ v in (0 : ℝ)..u,
          coordPotentialVal Vᵢ i (y i + gluedWienerProcess v.toNNReal ω))) *
        g (y i + gluedWienerProcess u.toNNReal ω) ∂stdWienerInfinitePi) =
        schrodingerSemigroup1D Vᵢ i u (fun z ↦ g (z i)) y := by
      rw [schrodingerSemigroup1D_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp [EuclideanSpace.coordUpdateSlice_def]
    rw [hsem_eq]
    exact ENNReal.ofReal_le_ofReal (hB y)
  have h_past_int :
      ∫⁻ γ₁, ENNReal.ofReal (fkPastFactor (coordPotentialVal Vᵢ i) (x i) s hs γ₁)
        ∂(stdWienerInfinitePi.map (gluedRestrictIcc s)) =
      ENNReal.ofReal (schrodingerSemigroup1D Vᵢ i s (fun _ ↦ 1) x) := by
    have hm_slice : Measurable (fun γ₁ : C(Set.Icc (0 : ℝ) s, ℝ) ↦
        ENNReal.ofReal (fkPastFactor (coordPotentialVal Vᵢ i) (x i) s hs γ₁)) :=
      ENNReal.measurable_ofReal.comp hm_E₁
    rw [lintegral_map hm_slice (measurable_gluedRestrictIcc s)]
    simp_rw [fkPastFactor_comp]
    have hm_s : Measurable (fun ω ↦ Real.exp (-(∫ r in (0 : ℝ)..s,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess r.toNNReal ω)))) :=
      Real.continuous_exp.measurable.comp
        ((measurable_pathIntegral_prod (hV.measurable_coordPotentialVal i) s).comp
          (measurable_const.prodMk measurable_id)).neg
    have hint_s : Integrable (fun ω ↦ Real.exp (-(∫ r in (0 : ℝ)..s,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess r.toNNReal ω)))) stdWienerInfinitePi := by
      refine Integrable.of_bound hm_s.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (pathIntegral_nonneg (hV.coordPotentialVal_nonneg hm i) (gluedWienerProcess · ω) hs))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), schrodingerSemigroup1D_def]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [EuclideanSpace.coordUpdateSlice_def]
  have h_lint_le :
      ∫⁻ ω, ENNReal.ofReal
        (fkPastFactor (coordPotentialVal Vᵢ i) (x i) s hs (gluedRestrictIcc s ω) *
         fkFutFactor (coordPotentialVal Vᵢ i) g (x i) s u hs hu
           (gluedRestrictIcc s ω) (gluedShiftIcc s u ω)) ∂stdWienerInfinitePi ≤
      ENNReal.ofReal (schrodingerSemigroup1D Vᵢ i s (fun _ ↦ 1) x * B) := by
    have hm_prod : Measurable (fun p : C(Set.Icc (0 : ℝ) s, ℝ) × C(Set.Icc (0 : ℝ) u, ℝ) ↦
        ENNReal.ofReal (fkPastFactor (coordPotentialVal Vᵢ i) (x i) s hs p.1 *
          fkFutFactor (coordPotentialVal Vᵢ i) g (x i) s u hs hu p.1 p.2)) :=
      ENNReal.measurable_ofReal.comp ((hm_E₁.comp measurable_fst).mul hm_E₂)
    calc ∫⁻ ω, ENNReal.ofReal
          (fkPastFactor (coordPotentialVal Vᵢ i) (x i) s hs (gluedRestrictIcc s ω) *
           fkFutFactor (coordPotentialVal Vᵢ i) g (x i) s u hs hu
             (gluedRestrictIcc s ω) (gluedShiftIcc s u ω)) ∂stdWienerInfinitePi
        = ∫⁻ p, ENNReal.ofReal (fkPastFactor (coordPotentialVal Vᵢ i) (x i) s hs p.1 *
            fkFutFactor (coordPotentialVal Vᵢ i) g (x i) s u hs hu p.1 p.2)
            ∂(stdWienerInfinitePi.map (fun ω ↦ (gluedRestrictIcc s ω, gluedShiftIcc s u ω))) :=
          (lintegral_map hm_prod
            ((measurable_gluedRestrictIcc s).prodMk (measurable_gluedShiftIcc s u))).symm
      _ = ∫⁻ p, ENNReal.ofReal (fkPastFactor (coordPotentialVal Vᵢ i) (x i) s hs p.1 *
            fkFutFactor (coordPotentialVal Vᵢ i) g (x i) s u hs hu p.1 p.2)
            ∂((stdWienerInfinitePi.map (gluedRestrictIcc s)).prod
              (stdWienerInfinitePi.map (gluedShiftIcc s u))) := by
          rw [(indepFun_past_shift s u).map_prod_eq_prod_map_map
            (measurable_gluedRestrictIcc s).aemeasurable
            (measurable_gluedShiftIcc s u).aemeasurable]
      _ = ∫⁻ γ₁, ∫⁻ γ₂, ENNReal.ofReal
            (fkPastFactor (coordPotentialVal Vᵢ i) (x i) s hs γ₁ *
             fkFutFactor (coordPotentialVal Vᵢ i) g (x i) s u hs hu γ₁ γ₂)
            ∂(stdWienerInfinitePi.map (gluedShiftIcc s u))
            ∂(stdWienerInfinitePi.map (gluedRestrictIcc s)) :=
          lintegral_prod _ hm_prod.aemeasurable
      _ = ∫⁻ γ₁, ENNReal.ofReal (fkPastFactor (coordPotentialVal Vᵢ i) (x i) s hs γ₁) *
            ∫⁻ γ₂, ENNReal.ofReal
              (fkFutFactor (coordPotentialVal Vᵢ i) g (x i) s u hs hu γ₁ γ₂)
              ∂(stdWienerInfinitePi.map (gluedShiftIcc s u))
            ∂(stdWienerInfinitePi.map (gluedRestrictIcc s)) := by
          refine lintegral_congr fun γ₁ ↦ ?_
          simp_rw [ENNReal.ofReal_mul (fkPastFactor_nonneg _ (x i) s hs γ₁)]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∫⁻ γ₁, ENNReal.ofReal (fkPastFactor (coordPotentialVal Vᵢ i) (x i) s hs γ₁) *
            ENNReal.ofReal B ∂(stdWienerInfinitePi.map (gluedRestrictIcc s)) :=
          lintegral_mono fun γ₁ ↦ mul_le_mul_right (h_inner_bd γ₁) _
      _ = (∫⁻ γ₁, ENNReal.ofReal (fkPastFactor (coordPotentialVal Vᵢ i) (x i) s hs γ₁)
            ∂(stdWienerInfinitePi.map (gluedRestrictIcc s))) * ENNReal.ofReal B :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (schrodingerSemigroup1D Vᵢ i s (fun _ ↦ 1) x * B) := by
          rw [h_past_int, ← ENNReal.ofReal_mul
            (schrodingerSemigroup1D_nonneg Vᵢ i s (fun _ ↦ zero_le_one) x)]
  have hint_su : Integrable (fun ω ↦
      fkPastFactor (coordPotentialVal Vᵢ i) (x i) s hs (gluedRestrictIcc s ω) *
      fkFutFactor (coordPotentialVal Vᵢ i) g (x i) s u hs hu
        (gluedRestrictIcc s ω) (gluedShiftIcc s u ω)) stdWienerInfinitePi := by
    refine ⟨(measurable_fkProd_comp (hV.measurable_coordPotentialVal i) hg
      (x i) s u hs hu).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have henorm (ω) : ‖fkPastFactor (coordPotentialVal Vᵢ i) (x i) s hs (gluedRestrictIcc s ω) *
        fkFutFactor (coordPotentialVal Vᵢ i) g (x i) s u hs hu
          (gluedRestrictIcc s ω) (gluedShiftIcc s u ω)‖ₑ =
        ENNReal.ofReal (fkPastFactor (coordPotentialVal Vᵢ i) (x i) s hs
          (gluedRestrictIcc s ω) *
        fkFutFactor (coordPotentialVal Vᵢ i) g (x i) s u hs hu
          (gluedRestrictIcc s ω) (gluedShiftIcc s u ω)) := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg
        (fkPastFactor_nonneg _ (x i) s hs _) (fkFutFactor_nonneg _ hg_nn (x i) s u hs hu _ _))]
    simp_rw [henorm]
    exact h_lint_le.trans_lt ENNReal.ofReal_lt_top
  rw [schrodingerSemigroup1D_def]
  have h_int_eq : (∫ ω, Real.exp (-(∫ r in (0 : ℝ)..(s + u),
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess r.toNNReal ω))) *
      EuclideanSpace.coordUpdateSlice (fun z ↦ g (z i)) x i
        (x i + gluedWienerProcess (s + u).toNNReal ω) ∂stdWienerInfinitePi) =
      ∫ ω, fkPastFactor (coordPotentialVal Vᵢ i) (x i) s hs (gluedRestrictIcc s ω) *
        fkFutFactor (coordPotentialVal Vᵢ i) g (x i) s u hs hu
          (gluedRestrictIcc s ω) (gluedShiftIcc s u ω) ∂stdWienerInfinitePi := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simpa only [EuclideanSpace.coordUpdateSlice_def, Function.update_self] using
      fkPast_mul_fkFut_eq g (hV.measurable_coordPotentialVal i)
        (hV.coordPotentialVal_nonneg hm i) hM hα (hV.coordPotentialVal_upper i)
        (x i) s u hs hu ω
  rw [h_int_eq, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω ↦ mul_nonneg
      (fkPastFactor_nonneg _ (x i) s hs _) (fkFutFactor_nonneg _ hg_nn (x i) s u hs hu _ _))
    hint_su.aestronglyMeasurable]
  have h_res := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_lint_le
  rwa [ENNReal.toReal_ofReal (mul_nonneg
    (schrodingerSemigroup1D_nonneg Vᵢ i s (fun _ ↦ zero_le_one) x) hB_nn)] at h_res

/-- **Brownian-shift submultiplicativity on `1`**:
for `0 ≤ s`, `0 ≤ u`, if `∀ y, e^{-u L_i}(1)(y) ≤ B`, then
`e^{-(s + u) L_i}(1)(x) ≤ e^{-s L_i}(1)(x) * B`. -/
theorem schrodingerSemigroup1D_add_one_le
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α)
    (i : Fin d) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u)
    {B : ℝ} (hB : ∀ y, schrodingerSemigroup1D Vᵢ i u (fun _ ↦ 1) y ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroup1D Vᵢ i (s + u) (fun _ ↦ 1) x ≤
      schrodingerSemigroup1D Vᵢ i s (fun _ ↦ 1) x * B := by
  refine schrodingerSemigroup1D_add_coordFn_le hV hm hM hα i hs hu
    (g := fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) hB (fun y ↦ ?_) x
  have hm_int : Measurable (fun ω ↦
      Real.exp (-(∫ r in (0 : ℝ)..u,
        coordPotentialVal Vᵢ i (y i + gluedWienerProcess r.toNNReal ω))) * (1 : ℝ)) :=
    (measurable_schrodingerSemigroup1D_integrand hV i u
      (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) measurable_const).comp
      ((measurable_const : Measurable (fun _ ↦ y)).prodMk measurable_id)
  refine Integrable.of_bound hm_int.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (pathIntegral_nonneg (hV.coordPotentialVal_nonneg hm i) (gluedWienerProcess · ω) hu))

end BrownianShiftSubmultiplicativity

end Papers.arxiv_2405_01415
