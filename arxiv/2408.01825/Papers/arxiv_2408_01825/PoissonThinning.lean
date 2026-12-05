module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "On a planar random motion with asymptotically correlated components", arXiv:2408.01825,
   https://arxiv.org/abs/2408.01825. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2408_01825.InteriorCharFunc
public import Papers.arxiv_2408_01825.Process
public import Papers.arxiv_2408_01825.TelegraphLaw
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Poisson–Bernoulli Thinning, Marginal Telegraph Laws, and Independence of `U(t)` and `V(t)`

Formalization of the probabilistic decomposition in Section 2, Section 3
(`Theorem 4`), and Section 4 (`Theorem 7`) of Marchione and Orsingher,
*On a planar random motion with asymptotically correlated components* (`arXiv:2408.01825`):

* Canonical Poisson–Uniform representation `(poissonUniformLaw mu t, telegraph1DPath v t)` of
  Kac's one-dimensional telegraph process and equality of its characteristic function and
  pushforward law with `telegraphLaw mu v t`;
* Exact joint Poisson–Bernoulli thinning distribution of the diagonal switch counts
  `(plusCountAt t, minusCountAt t)` under `motionMeasure lam p t`;
* Exact marginal telegraph laws and mutual independence (`IndepFun`) of the coupled diagonal
  processes `telegraphU c t` and `telegraphV c t`;
* Exact telegraph law of the vertical velocity integral `verticalTelegraph t` (`Section 4`).

## Main declarations

* `Papers.arxiv_2408_01825.telegraph1DPath`, `Papers.arxiv_2408_01825.poissonUniformLaw`,
  `Papers.arxiv_2408_01825.charFun_map_telegraph1DPath`,
  `Papers.arxiv_2408_01825.map_telegraph1DPath_eq_telegraphLaw`: canonical 1D telegraph
  representation and characteristic function identity.
* `Papers.arxiv_2408_01825.prob_no_switches`,
  `Papers.arxiv_2408_01825.motionMeasure_plusCountAt_and_minusCountAt`: Poisson–Bernoulli
  splitting of switch counts.
* `Papers.arxiv_2408_01825.map_telegraphU_eq_telegraphLaw`,
  `Papers.arxiv_2408_01825.map_telegraphV_eq_telegraphLaw`,
  `Papers.arxiv_2408_01825.indepFun_telegraphU_telegraphV`: marginal laws and independence of
  `U(t)` and `V(t)`.
* `Papers.arxiv_2408_01825.verticalTelegraph`,
  `Papers.arxiv_2408_01825.map_verticalTelegraph_eq_telegraphLaw`: exact 1D telegraph law for the
  vertical direction sign integral.

## Source correspondence

* `MarchioneOrsingher_-_Arxiv.tex` (`arXiv:2408.01825`):
  - Section 2, Theorem 2: `charFun_map_telegraph1DPath`,
    `map_telegraph1DPath_eq_telegraphLaw`, `map_telegraphU_eq_telegraphLaw`,
    `map_telegraphV_eq_telegraphLaw`, `indepFun_telegraphU_telegraphV`.
  - Section 3: `prob_no_switches`,
    `motionMeasure_plusCountAt_and_minusCountAt`.
  - Section 4: `verticalTelegraph`,
    `map_verticalTelegraph_eq_telegraphLaw`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_01825

/-! ### 1. Canonical 1D Poisson–Uniform telegraph functional and law -/

/-- Canonical one-dimensional telegraph displacement `v ∫_0^t σ(0) (-1)^{N(s)} ds` driven by a
symmetric initial sign `b : Bool`, a Poisson jump count `n : ℕ`, and arrival times `u : ℕ → ℝ`. -/
@[expose] def telegraph1DPath (v t : ℝ) (x : Bool × ℕ × (ℕ → ℝ)) : ℝ :=
  v * ∫ s in (0 : ℝ)..t,
    signVal x.1 * (-1 : ℝ) ^ ((Finset.range x.2.1).filter fun k ↦ x.2.2 k ≤ s).card

/-- Definitional unfolding of `telegraph1DPath`. -/
theorem telegraph1DPath_def (v t : ℝ) (x : Bool × ℕ × (ℕ → ℝ)) :
    telegraph1DPath v t x =
      v * ∫ s in (0 : ℝ)..t,
        signVal x.1 * (-1 : ℝ) ^ ((Finset.range x.2.1).filter fun k ↦ x.2.2 k ≤ s).card := rfl

/-- Canonical product probability law on `Bool × ℕ × (ℕ → ℝ)` with fair initial sign,
`Poisson(mu * t)` switch count, and i.i.d. `Uniform(0, t)` arrival times. -/
@[expose] def poissonUniformLaw (mu t : ℝ) : Measure (Bool × ℕ × (ℕ → ℝ)) :=
  ((1 / 2 : ℝ≥0∞) • Measure.count).prod
    ((poissonMeasure (mu * t).toNNReal).prod
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 t))

/-- Definitional unfolding of `poissonUniformLaw`. -/
theorem poissonUniformLaw_def (mu t : ℝ) :
    poissonUniformLaw mu t =
      ((1 / 2 : ℝ≥0∞) • Measure.count).prod
        ((poissonMeasure (mu * t).toNNReal).prod
          (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 t)) := rfl

/-- Real-valued Poisson probability mass function `e^{-r} r^k / k!`. -/
@[expose] def poissonPMFReal (r : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-r) * r ^ k / (k.factorial : ℝ)

/-- Definitional unfolding of `poissonPMFReal`. -/
theorem poissonPMFReal_def (r : ℝ) (k : ℕ) :
    poissonPMFReal r k = Real.exp (-r) * r ^ k / (k.factorial : ℝ) := rfl

/-- Alternating velocity sign integral `∫_0^t (-σ_+(s) σ_-(s)) ds` governing the vertical
occupation time `T(t) = (t + verticalTelegraph t ω) / 2`. -/
@[expose] def verticalTelegraph (t : ℝ) (ω : MotionSampleSpace) : ℝ :=
  ∫ s in (0 : ℝ)..t, (-(plusSign s ω * minusSign s ω))

/-- Definitional unfolding of `verticalTelegraph`. -/
theorem verticalTelegraph_def (t : ℝ) (ω : MotionSampleSpace) :
    verticalTelegraph t ω = ∫ s in (0 : ℝ)..t, (-(plusSign s ω * minusSign s ω)) := rfl

private lemma isProbabilityMeasure_fairBool :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • (Measure.count : Measure Bool)) where
  measure_univ := by
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool,
      smul_eq_mul, Nat.cast_ofNat, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)

/-- `poissonUniformLaw mu t` is a probability measure whenever `0 < t`. -/
theorem isProbabilityMeasure_poissonUniformLaw (mu : ℝ) {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (poissonUniformLaw mu t) := by
  have _ : IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • (Measure.count : Measure Bool)) :=
    isProbabilityMeasure_fairBool
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 t) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure ht
  rw [poissonUniformLaw_def]
  infer_instance

/-! ### 2. Simplex iteration and order-statistics evaluation -/

/-- Iterated simplex integral `I_n(α, t)` arising from `n` ordered switch times in `(0, t)`. -/
@[expose] def simplexIter (α : ℂ) : ℕ → ℝ → ℂ
  | 0, t => Complex.exp (α * t)
  | n + 1, t =>
      ∫ u in (0 : ℝ)..t, simplexIter α n u * Complex.exp (α * (-1 : ℂ) ^ (n + 1) * (t - u))

@[simp]
theorem simplexIter_zero (α : ℂ) (t : ℝ) :
    simplexIter α 0 t = Complex.exp (α * t) := rfl

theorem simplexIter_succ (α : ℂ) (n : ℕ) (t : ℝ) :
    simplexIter α (n + 1) t =
      ∫ u in (0 : ℝ)..t, simplexIter α n u * Complex.exp (α * (-1 : ℂ) ^ (n + 1) * (t - u)) :=
  rfl

private lemma simplexIter_at_zero (α : ℂ) (n : ℕ) :
    simplexIter α (n + 1) 0 = 0 := by
  simp [simplexIter_succ]

private lemma simplexIter_succ_eq_mul_integral (α : ℂ) (n : ℕ) (t : ℝ) :
    simplexIter α (n + 1) t =
      Complex.exp (α * (-1 : ℂ) ^ (n + 1) * t) *
        ∫ u in (0 : ℝ)..t, simplexIter α n u * Complex.exp (-(α * (-1 : ℂ) ^ (n + 1) * u)) := by
  rw [simplexIter_succ, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

private lemma continuous_and_hasDerivAt_simplexIter (α : ℂ) :
    ∀ n : ℕ, Continuous (simplexIter α n) ∧
      (∀ m : ℕ, n = m + 1 → ∀ t : ℝ,
        HasDerivAt (simplexIter α n)
          (α * (-1 : ℂ) ^ n * simplexIter α n t + simplexIter α m t) t)
  | 0 => by
      refine ⟨?_, fun m h _ ↦ by omega⟩
      have hfn : simplexIter α 0 = fun t : ℝ ↦ Complex.exp (α * t) :=
        funext (simplexIter_zero α)
      rw [hfn]
      fun_prop
  | n + 1 => by
      obtain ⟨hcont_n, _⟩ := continuous_and_hasDerivAt_simplexIter α n
      let β : ℂ := α * (-1 : ℂ) ^ (n + 1)
      let g : ℝ → ℂ := fun u ↦ simplexIter α n u * Complex.exp (-(β * u))
      have hg_cont : Continuous g := hcont_n.mul (by fun_prop)
      have hderiv_int : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, g u) (g t) t :=
        fun t ↦ intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
          (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
      have hderiv_all : ∀ t : ℝ,
          HasDerivAt (simplexIter α (n + 1))
            (β * simplexIter α (n + 1) t + simplexIter α n t) t := by
        intro t
        have hfn : simplexIter α (n + 1) =
            fun s : ℝ ↦ Complex.exp (β * s) * ∫ u in (0 : ℝ)..s, g u :=
          funext fun s ↦ simplexIter_succ_eq_mul_integral α n s
        rw [hfn]
        have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (β * s)) (β * Complex.exp (β * t)) t := by
          have hin : HasDerivAt (fun s : ℝ ↦ β * (s : ℂ)) β t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul β
          simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp (β * t)).comp t hin
        refine (hexp.mul (hderiv_int t)).congr_deriv ?_
        have hval : Complex.exp (β * t) * ∫ u in (0 : ℝ)..t, g u = simplexIter α (n + 1) t :=
          (simplexIter_succ_eq_mul_integral α n t).symm
        dsimp only
        rw [mul_assoc, hval]
        dsimp only [g]
        rw [show Complex.exp (β * t) * (simplexIter α n t * Complex.exp (-(β * t))) =
            simplexIter α n t * (Complex.exp (β * t) * Complex.exp (-(β * t))) by ring,
          ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      refine ⟨Differentiable.continuous fun t ↦ (hderiv_all t).differentiableAt, ?_⟩
      intro m hm t
      obtain rfl : m = n := by omega
      exact hderiv_all t

private lemma continuous_simplexIter (α : ℂ) (n : ℕ) : Continuous (simplexIter α n) :=
  (continuous_and_hasDerivAt_simplexIter α n).1

/-- Time derivative of `simplexIter α (n + 1)` with respect to `t`. -/
theorem hasDerivAt_simplexIter_succ (α : ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (simplexIter α (n + 1))
      (α * (-1 : ℂ) ^ (n + 1) * simplexIter α (n + 1) t + simplexIter α n t) t :=
  (continuous_and_hasDerivAt_simplexIter α (n + 1)).2 n rfl t

/-- Norm bound `‖simplexIter (I * r) n t‖ ≤ |t|^n / n!` for real `r` and `t`. -/
theorem norm_simplexIter_le_abs {r : ℝ} (n : ℕ) (t : ℝ) :
    ‖simplexIter (Complex.I * r) n t‖ ≤ |t| ^ n / (n.factorial : ℝ) := by
  induction n generalizing t with
  | zero =>
      rw [simplexIter_zero,
        show Complex.I * (r : ℂ) * (t : ℂ) = ((r * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
      simp
  | succ n ih =>
      rw [simplexIter_succ]
      have hbound_fn : ∀ u : ℝ,
          ‖simplexIter (Complex.I * r) n u *
            Complex.exp (Complex.I * r * (-1 : ℂ) ^ (n + 1) * (t - u))‖ ≤
            |u| ^ n / (n.factorial : ℝ) := by
        intro u
        rw [norm_mul]
        have hexp_norm :
            ‖Complex.exp (Complex.I * r * (-1 : ℂ) ^ (n + 1) * (t - u))‖ = 1 := by
          have hreal : Complex.I * (r : ℂ) * (-1 : ℂ) ^ (n + 1) * ((t : ℂ) - (u : ℂ)) =
              ((r * (-1 : ℝ) ^ (n + 1) * (t - u) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [hreal, Complex.norm_exp_ofReal_mul_I]
        rw [hexp_norm, mul_one]
        exact ih u
      have hint_abs : IntervalIntegrable (fun u : ℝ ↦ |u| ^ n / (n.factorial : ℝ)) volume 0 t :=
        ((continuous_abs.pow n).div_const (n.factorial : ℝ)).intervalIntegrable 0 t
      rcases le_total 0 t with ht | ht
      · calc ‖∫ u in (0 : ℝ)..t, simplexIter (Complex.I * r) n u *
                Complex.exp (Complex.I * r * (-1 : ℂ) ^ (n + 1) * (t - u))‖
            ≤ ∫ u in (0 : ℝ)..t, |u| ^ n / (n.factorial : ℝ) :=
              intervalIntegral.norm_integral_le_of_norm_le ht
                (Filter.Eventually.of_forall fun u _ ↦ hbound_fn u) hint_abs
          _ = (∫ u in (0 : ℝ)..t, u ^ n) / (n.factorial : ℝ) := by
              rw [intervalIntegral.integral_div]
              congr 1
              refine intervalIntegral.integral_congr fun u hu ↦ ?_
              rw [uIcc_of_le ht] at hu
              rw [abs_of_nonneg hu.1]
          _ = |t| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
              rw [integral_pow, abs_of_nonneg ht, Nat.factorial_succ,
                Nat.cast_mul, Nat.cast_add, Nat.cast_one]
              simp only [zero_pow (Nat.succ_ne_zero n), sub_zero]
              field_simp
      · rw [intervalIntegral.integral_symm, norm_neg]
        calc ‖∫ u in t..(0 : ℝ), simplexIter (Complex.I * r) n u *
                Complex.exp (Complex.I * r * (-1 : ℂ) ^ (n + 1) * (t - u))‖
            ≤ ∫ u in t..(0 : ℝ), |u| ^ n / (n.factorial : ℝ) :=
              intervalIntegral.norm_integral_le_of_norm_le ht
                (Filter.Eventually.of_forall fun u _ ↦ hbound_fn u) hint_abs.symm
          _ = (∫ u in t..(0 : ℝ), (-u) ^ n) / (n.factorial : ℝ) := by
              rw [intervalIntegral.integral_div]
              congr 1
              refine intervalIntegral.integral_congr fun u hu ↦ ?_
              rw [uIcc_of_le ht] at hu
              rw [abs_of_nonpos hu.2]
          _ = |t| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
              have hsub : ∫ u in t..(0 : ℝ), (-u) ^ n = ∫ y in (0 : ℝ)..(-t), y ^ n := by
                simpa using intervalIntegral.integral_comp_neg (fun y : ℝ ↦ y ^ n)
                  (a := t) (b := (0 : ℝ))
              rw [hsub, integral_pow, abs_of_nonpos ht, Nat.factorial_succ,
                Nat.cast_mul, Nat.cast_add, Nat.cast_one]
              simp only [zero_pow (Nat.succ_ne_zero n), sub_zero]
              field_simp

private def finPathIntegral (n : ℕ) (w : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (-1 : ℝ) ^ (Finset.univ.filter fun k : Fin n ↦ w k ≤ s).card

private lemma measurable_finPathIntegral_integrand (n : ℕ) (w : Fin n → ℝ) :
    Measurable fun s : ℝ ↦ (-1 : ℝ) ^ (Finset.univ.filter fun k : Fin n ↦ w k ≤ s).card := by
  have hcard : Measurable fun s : ℝ ↦
      (Finset.univ.filter fun k : Fin n ↦ w k ≤ s).card := by
    have heq : (fun s : ℝ ↦ (Finset.univ.filter fun k : Fin n ↦ w k ≤ s).card) =
        fun s : ℝ ↦ ∑ k : Fin n, if w k ≤ s then 1 else 0 := by
      ext s; rw [Finset.card_filter]
    rw [heq]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  exact (Measurable.of_discrete (f := fun m : ℕ ↦ (-1 : ℝ) ^ m)).comp hcard

private lemma intervalIntegrable_finPathIntegral_integrand (n : ℕ) (w : Fin n → ℝ) (a b : ℝ) :
    IntervalIntegrable
      (fun s : ℝ ↦ (-1 : ℝ) ^ (Finset.univ.filter fun k : Fin n ↦ w k ≤ s).card) volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (measurable_finPathIntegral_integrand n w).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ by simp)

private lemma measurable_finPathIntegral (n : ℕ) (t : ℝ) :
    Measurable fun w : Fin n → ℝ ↦ finPathIntegral n w t := by
  have heq : (fun w : Fin n → ℝ ↦ finPathIntegral n w t) =
      fun w : Fin n → ℝ ↦
        ∫ s in (0 : ℝ)..t,
          (-1 : ℝ) ^ (∑ k : Fin n, if w k ≤ s then (1 : ℕ) else 0) := by
    ext w
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Finset.card_filter]
  rw [heq]
  have hmeas_pair : Measurable fun p : (Fin n → ℝ) × ℝ ↦
      (-1 : ℝ) ^ (∑ k : Fin n, if p.1 k ≤ p.2 then (1 : ℕ) else 0) := by
    refine (Measurable.of_discrete (f := fun m : ℕ ↦ (-1 : ℝ) ^ m)).comp ?_
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    have hset : MeasurableSet {p : (Fin n → ℝ) × ℝ | p.1 k ≤ p.2} :=
      measurableSet_le ((measurable_pi_apply k).comp measurable_fst) measurable_snd
    exact Measurable.ite hset measurable_const measurable_const
  simp only [intervalIntegral]
  exact (hmeas_pair.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 t))).measurable.sub
    (hmeas_pair.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc t 0))).measurable

private lemma abs_finPathIntegral_le (n : ℕ) (w : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |finPathIntegral n w t| ≤ t := by
  calc |finPathIntegral n w t|
      ≤ ∫ s in (0 : ℝ)..t,
          ‖(-1 : ℝ) ^ (Finset.univ.filter fun k : Fin n ↦ w k ≤ s).card‖ :=
        intervalIntegral.abs_integral_le_integral_abs ht
    _ = t := by simp

private lemma finPathIntegral_comp_perm (n : ℕ) (σ : Equiv.Perm (Fin n))
    (w : Fin n → ℝ) (t : ℝ) :
    finPathIntegral n (w ∘ σ) t = finPathIntegral n w t := by
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  congr 1
  refine Finset.card_bij (fun k _ ↦ σ k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
    exact hk
  · intro k₁ _ k₂ _ h
    exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp [hj]

private lemma finPathIntegral_snoc_of_mem_simplex {n : ℕ} {w : Fin n → ℝ} {u t : ℝ}
    (hu0 : 0 ≤ u) (hw : ∀ k : Fin n, w k ≤ u) (hut : u ≤ t) :
    finPathIntegral (n + 1) (Fin.snoc w u) t =
      finPathIntegral n w u + (-1 : ℝ) ^ (n + 1) * (t - u) := by
  rw [finPathIntegral, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_finPathIntegral_integrand (n + 1) (Fin.snoc w u) 0 u)
    (intervalIntegrable_finPathIntegral_integrand (n + 1) (Fin.snoc w u) u t)]
  congr 1
  · rw [finPathIntegral, intervalIntegral.integral_of_le hu0,
      intervalIntegral.integral_of_le hu0,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    congr 1
    refine (Finset.card_bij (fun k _ ↦ k.castSucc) ?_ ?_ ?_).symm
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_castSucc] at hk ⊢
      exact hk
    · intro k₁ _ k₂ _ h
      exact Fin.castSucc_inj.mp h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      revert hj
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · intro hj
        simp only [Fin.snoc_last] at hj
        linarith [hs.2]
      · intro hj
        simp only [Fin.snoc_castSucc] at hj
        exact ⟨k, by simp [hj], rfl⟩
  · rw [intervalIntegral.integral_of_le hut, integral_Ioc_eq_integral_Ioo]
    have hcongr : (∫ s in Ioo u t,
        (-1 : ℝ) ^ (Finset.univ.filter fun k : Fin (n + 1) ↦
          (Fin.snoc w u : Fin (n + 1) → ℝ) k ≤ s).card) =
        ∫ _ in Ioo u t, (-1 : ℝ) ^ (n + 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hcard : (Finset.univ.filter fun k : Fin (n + 1) ↦
          (Fin.snoc w u : Fin (n + 1) → ℝ) k ≤ s).card = n + 1 := by
        have huniv : (Finset.univ.filter fun k : Fin (n + 1) ↦
            (Fin.snoc w u : Fin (n + 1) → ℝ) k ≤ s) = Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          refine Fin.lastCases ?_ (fun k ↦ ?_) j
          · simp [hs.1.le]
          · simp only [Fin.snoc_castSucc]
            exact (hw k).trans hs.1.le
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      rw [hcard]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, setIntegral_const, Measure.real,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hut), smul_eq_mul, mul_comm]

private def sortedSimplex (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {w | (∀ k : Fin n, w k ∈ Ioc 0 t) ∧ StrictMono w}

private lemma measurableSet_sortedSimplex (n : ℕ) (t : ℝ) :
    MeasurableSet (sortedSimplex n t) := by
  have heq : sortedSimplex n t =
      (⋂ k : Fin n, (fun w : Fin n → ℝ ↦ w k) ⁻¹' Ioc 0 t) ∩
        (⋂ (i : Fin n) (j : Fin n) (_ : i < j), {w : Fin n → ℝ | w i < w j}) := by
    ext w
    simp only [sortedSimplex, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, StrictMono]
  rw [heq]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun k ↦ measurableSet_Ioc.preimage (measurable_pi_apply k)) ?_
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

private lemma setIntegral_sortedSimplex (α : ℂ) :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t →
      (∫ w in sortedSimplex n t, Complex.exp (α * finPathIntegral n w t)) = simplexIter α n t
  | 0, t, _ => by
      have huniv : sortedSimplex 0 t = Set.univ := by
        ext w
        simp [sortedSimplex, StrictMono]
      rw [huniv, setIntegral_univ]
      have hfn : (fun w : Fin 0 → ℝ ↦ Complex.exp (α * finPathIntegral 0 w t)) =
          fun _ ↦ Complex.exp (α * t) := by
        ext w; simp [finPathIntegral]
      have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 :=
        Measure.pi_empty_univ (fun _ : Fin 0 ↦ (volume : Measure ℝ))
      rw [hfn, integral_const, Measure.real, hvol, ENNReal.toReal_one, one_smul,
        simplexIter_zero]
  | n + 1, t, ht => by
      let e1 : (Fin (n + 1) → ℝ) ≃ᵐ (Option (Fin n) → ℝ) :=
        MeasurableEquiv.piCongrLeft (fun _ : Option (Fin n) ↦ ℝ) finSuccEquivLast
      let e2 : (Option (Fin n) → ℝ) ≃ᵐ (Fin n → ℝ) × ℝ :=
        MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) ↦ ℝ)
      let e : (Fin (n + 1) → ℝ) ≃ᵐ (Fin n → ℝ) × ℝ := e1.trans e2
      have he_mp : MeasurePreserving e volume (volume.prod volume) := by
        have h1 : MeasurePreserving e1 volume volume :=
          volume_measurePreserving_piCongrLeft (fun _ : Option (Fin n) ↦ ℝ) finSuccEquivLast
        have h2 : MeasurePreserving e2 volume (volume.prod volume) :=
          (MeasurePreserving.symm e2.symm ⟨e2.symm.measurable,
            Measure.pi_map_piOptionEquivProd (fun _ : Option (Fin n) ↦ (volume : Measure ℝ))⟩)
        exact h2.comp h1
      have he_symm_eq : ∀ p : (Fin n → ℝ) × ℝ, e.symm p = Fin.snoc p.1 p.2 := by
        intro p
        rw [e.symm_apply_eq]
        ext <;> simp [e, e1, e2, MeasurableEquiv.piOptionEquivProd, MeasurableEquiv.piCongrLeft,
          Equiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.prodCongr,
          MeasurableEquiv.piUnique, Equiv.piUnique]
      let targetSet : Set ((Fin n → ℝ) × ℝ) :=
        {p | p.2 ∈ Ioc 0 t ∧ p.1 ∈ sortedSimplex n p.2}
      have htarget_meas : MeasurableSet targetSet := by
        have heq : targetSet =
            ((Prod.snd ⁻¹' Ioc 0 t) ∩
              (⋂ k : Fin n, {p : (Fin n → ℝ) × ℝ | p.1 k ≤ p.2})) ∩
              (Prod.fst ⁻¹' sortedSimplex n t) := by
          ext ⟨w', u⟩
          simp only [targetSet, sortedSimplex, mem_ofPred_eq, mem_inter_iff, mem_preimage,
            mem_iInter, mem_Ioc]
          constructor
          · rintro ⟨⟨hu0, hut⟩, hw_ioc, hw_mono⟩
            exact ⟨⟨⟨hu0, hut⟩, fun k ↦ (hw_ioc k).2⟩,
              ⟨fun k ↦ ⟨(hw_ioc k).1, (hw_ioc k).2.trans hut⟩, hw_mono⟩⟩
          · rintro ⟨⟨⟨hu0, hut⟩, hw_le⟩, ⟨hw_ioc, hw_mono⟩⟩
            exact ⟨⟨hu0, hut⟩, ⟨fun k ↦ ⟨(hw_ioc k).1, hw_le k⟩, hw_mono⟩⟩
        rw [heq]
        refine ((measurableSet_Ioc.preimage measurable_snd).inter
          (MeasurableSet.iInter fun k ↦
            measurableSet_le ((measurable_pi_apply k).comp measurable_fst) measurable_snd)).inter
          ((measurableSet_sortedSimplex n t).preimage measurable_fst)
      have hae_set : (e.symm ⁻¹' sortedSimplex (n + 1) t) =ᵐ[volume.prod volume] targetSet := by
        have hdiff : symmDiff (e.symm ⁻¹' sortedSimplex (n + 1) t) targetSet ⊆
            ⋃ k : Fin n, {p : (Fin n → ℝ) × ℝ | p.1 k = p.2} := by
          intro ⟨w', u⟩ hp
          rw [mem_symmDiff] at hp
          simp only [mem_preimage, he_symm_eq, sortedSimplex, targetSet, mem_ofPred_eq,
            mem_Ioc] at hp
          rcases hp with ⟨⟨hall, hmono⟩, hnot⟩ | ⟨⟨⟨hu0, hut⟩, hw_ioc, hw_mono⟩, hnot⟩
          · exfalso
            apply hnot
            refine ⟨by simpa using hall (Fin.last n), ?_, fun i j hij ↦ ?_⟩
            · intro k
              have hk0 : 0 < w' k := by simpa using (hall k.castSucc).1
              have hku : w' k < u := by simpa using hmono (Fin.castSucc_lt_last k)
              exact ⟨hk0, hku.le⟩
            · simpa using hmono (Fin.castSucc_lt_castSucc_iff.mpr hij)
          · by_cases hex : ∃ k : Fin n, w' k = u
            · rcases hex with ⟨k, hk⟩
              exact mem_iUnion.mpr ⟨k, hk⟩
            · push Not at hex
              exfalso
              apply hnot
              refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
              · refine Fin.lastCases ?_ (fun k ↦ ?_) j
                · simp [hu0, hut]
                · simp only [Fin.snoc_castSucc]
                  exact ⟨(hw_ioc k).1, (hw_ioc k).2.trans hut⟩
              · revert hij
                refine Fin.lastCases ?_ (fun j' ↦ ?_) j
                · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
                  · intro hij; omega
                  · intro _
                    simp only [Fin.snoc_castSucc, Fin.snoc_last]
                    exact lt_of_le_of_ne (hw_ioc i').2 (hex i')
                · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
                  · intro hij
                    have := j'.isLt
                    simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hij
                    omega
                  · intro hij
                    simp only [Fin.snoc_castSucc]
                    exact hw_mono (Fin.castSucc_lt_castSucc_iff.mp hij)
        have hnull : (volume.prod volume)
            (symmDiff (e.symm ⁻¹' sortedSimplex (n + 1) t) targetSet) = 0 := by
          refine measure_mono_null hdiff (measure_iUnion_null fun k ↦ ?_)
          have hmeas_eq : MeasurableSet {p : (Fin n → ℝ) × ℝ | p.1 k = p.2} :=
            measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst) measurable_snd
          rw [Measure.prod_apply hmeas_eq]
          have hzero_fn : (fun w' : Fin n → ℝ ↦
              volume (Prod.mk w' ⁻¹' {p : (Fin n → ℝ) × ℝ | p.1 k = p.2})) = fun _ ↦ 0 := by
            ext w'
            have hpre : Prod.mk w' ⁻¹' {p : (Fin n → ℝ) × ℝ | p.1 k = p.2} = {w' k} := by
              ext u; simp [eq_comm]
            rw [hpre, Real.volume_singleton]
          rw [hzero_fn, lintegral_zero]
        refine ae_eq_set.mpr ⟨measure_mono_null (fun x hx ↦ Or.inl hx) hnull,
          measure_mono_null (fun x hx ↦ Or.inr hx) hnull⟩
      have hpull :
          (∫ w in sortedSimplex (n + 1) t, Complex.exp (α * finPathIntegral (n + 1) w t)) =
          ∫ p in e.symm ⁻¹' sortedSimplex (n + 1) t,
            Complex.exp (α * finPathIntegral (n + 1) (e.symm p) t) ∂(volume.prod volume) :=
        (he_mp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding
          (fun w ↦ Complex.exp (α * finPathIntegral (n + 1) w t))
          (sortedSimplex (n + 1) t)).symm
      rw [hpull, setIntegral_congr_set hae_set,
        ← integral_indicator htarget_meas, MeasureTheory.integral_prod_symm]
      swap
      · have hfin_meas : (volume.prod volume)
            (Set.univ.pi (fun _ : Fin n ↦ Ioc 0 t) ×ˢ Ioc 0 t) < ⊤ := by
          rw [Measure.prod_prod]
          have hbox_lt : (volume : Measure (Fin n → ℝ))
              (Set.univ.pi fun _ : Fin n ↦ Ioc 0 t) < ⊤ := by
            change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) _ < ⊤
            rw [Measure.pi_pi]
            exact ENNReal.prod_lt_top fun _ _ ↦ by simp
          exact ENNReal.mul_lt_top hbox_lt (by simp)
        have hmeas_f : Measurable fun p : (Fin n → ℝ) × ℝ ↦
            Complex.exp (α * finPathIntegral (n + 1) (e.symm p) t) :=
          Complex.continuous_exp.measurable.comp
            (measurable_const.mul
              (Complex.measurable_ofReal.comp
                ((measurable_finPathIntegral (n + 1) t).comp e.symm.measurable)))
        have hbound : ∀ p ∈ Set.univ.pi (fun _ : Fin n ↦ Ioc 0 t) ×ˢ Ioc 0 t,
            ‖Complex.exp (α * finPathIntegral (n + 1) (e.symm p) t)‖ ≤
              Real.exp (‖α‖ * (t + 1)) := by
          intro p _
          rw [Complex.norm_exp]
          refine Real.exp_le_exp.mpr ?_
          have hre : (α * finPathIntegral (n + 1) (e.symm p) t).re ≤
              ‖α‖ * |finPathIntegral (n + 1) (e.symm p) t| := by
            calc (α * finPathIntegral (n + 1) (e.symm p) t).re
                ≤ ‖α * finPathIntegral (n + 1) (e.symm p) t‖ := Complex.re_le_norm _
              _ = ‖α‖ * |finPathIntegral (n + 1) (e.symm p) t| := by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hpath_le := abs_finPathIntegral_le (n + 1) (e.symm p) ht
          nlinarith [norm_nonneg α]
        have hint_vol : IntegrableOn
            (fun p : (Fin n → ℝ) × ℝ ↦
              Complex.exp (α * finPathIntegral (n + 1) (e.symm p) t))
            (Set.univ.pi (fun _ : Fin n ↦ Ioc 0 t) ×ˢ Ioc 0 t) (volume.prod volume) :=
          IntegrableOn.of_bound hfin_meas hmeas_f.aestronglyMeasurable
            (Real.exp (‖α‖ * (t + 1))) (ae_restrict_of_forall_mem
              ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).prod measurableSet_Ioc) hbound)
        exact (hint_vol.mono_set (fun ⟨w', u⟩ ⟨⟨hu0, hut⟩, hw_ioc, _⟩ ↦
          ⟨fun k _ ↦ ⟨(hw_ioc k).1, (hw_ioc k).2.trans hut⟩, ⟨hu0, hut⟩⟩)).integrable_indicator
          htarget_meas
      have houter : (∫ y : ℝ, ∫ x : Fin n → ℝ,
          targetSet.indicator (fun p : (Fin n → ℝ) × ℝ ↦
            Complex.exp (α * finPathIntegral (n + 1) (e.symm p) t)) (x, y)) =
          ∫ y in Ioc 0 t, ∫ x : Fin n → ℝ,
            targetSet.indicator (fun p : (Fin n → ℝ) × ℝ ↦
              Complex.exp (α * finPathIntegral (n + 1) (e.symm p) t)) (x, y) := by
        rw [← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ Ioc 0 t
        · simp [hy]
        · have hzero_x : ∀ x : Fin n → ℝ,
              targetSet.indicator (fun p : (Fin n → ℝ) × ℝ ↦
                Complex.exp (α * finPathIntegral (n + 1) (e.symm p) t)) (x, y) = 0 := by
            intro x
            have hnot : (x, y) ∉ targetSet := fun h ↦ hy h.1
            simp [hnot]
          simp [hy, hzero_x]
      rw [houter, integral_Ioc_eq_integral_Ioo,
        simplexIter_succ, intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hu_ioc : u ∈ Ioc 0 t := Ioo_subset_Ioc_self hu
      have hslice : (fun w' : Fin n → ℝ ↦
          targetSet.indicator (fun p : (Fin n → ℝ) × ℝ ↦
            Complex.exp (α * finPathIntegral (n + 1) (e.symm p) t)) (w', u)) =
          (sortedSimplex n u).indicator (fun w' : Fin n → ℝ ↦
            Complex.exp (α * finPathIntegral n w' u) *
              Complex.exp (α * (-1 : ℂ) ^ (n + 1) * (t - u))) := by
        ext w'
        by_cases hw' : w' ∈ sortedSimplex n u
        · have hmem : (w', u) ∈ targetSet := ⟨hu_ioc, hw'⟩
          simp only [hmem, indicator_of_mem, hw', he_symm_eq]
          rw [finPathIntegral_snoc_of_mem_simplex hu.1.le (fun k ↦ (hw'.1 k).2) hu.2.le]
          push_cast
          rw [show α * ((finPathIntegral n w' u : ℂ) + (-1 : ℂ) ^ (n + 1) * ((t : ℂ) - u)) =
              α * finPathIntegral n w' u + α * (-1 : ℂ) ^ (n + 1) * ((t : ℂ) - u) by ring,
            Complex.exp_add]
        · have hnot : (w', u) ∉ targetSet := fun h ↦ hw' h.2
          simp [hnot, hw']
      rw [hslice, integral_indicator (measurableSet_sortedSimplex n u),
        integral_mul_const, setIntegral_sortedSimplex α n hu.1.le]

private lemma strictMono_comp_perm_unique {n : ℕ} {w : Fin n → ℝ}
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (h1 : StrictMono (w ∘ σ₁)) (h2 : StrictMono (w ∘ σ₂)) :
    σ₁ = σ₂ := by
  by_contra hne
  have hex : ∃ m : ℕ, ∃ hm : m < n, σ₁ ⟨m, hm⟩ ≠ σ₂ ⟨m, hm⟩ := by
    by_contra hall
    push Not at hall
    apply hne
    ext ⟨m, hm⟩
    exact congrArg Fin.val (hall m hm)
  classical
  let m₀ : ℕ := Nat.find hex
  have hm₀_spec : ∃ hm : m₀ < n, σ₁ ⟨m₀, hm⟩ ≠ σ₂ ⟨m₀, hm⟩ := Nat.find_spec hex
  rcases hm₀_spec with ⟨hm₀, hneq⟩
  have hmin : ∀ i < m₀, ∀ hi : i < n, σ₁ ⟨i, hi⟩ = σ₂ ⟨i, hi⟩ := by
    intro i hi hni
    by_contra hne_i
    exact Nat.find_min hex hi ⟨hni, hne_i⟩
  let k : Fin n := ⟨m₀, hm₀⟩
  let j₁ : Fin n := σ₂.symm (σ₁ k)
  have hj₁_eq : σ₂ j₁ = σ₁ k := σ₂.apply_symm_apply _
  have hj₁_ne_k : j₁ ≠ k := fun h ↦ hneq (by rw [← hj₁_eq, h])
  have hk_lt_j₁ : k < j₁ := by
    refine lt_of_le_of_ne (not_lt.mp fun hlt ↦ ?_) hj₁_ne_k.symm
    have heq := hmin j₁.1 hlt j₁.2
    rw [Fin.mk_val] at heq
    have : σ₁ k = σ₁ j₁ := by rw [← hj₁_eq, heq]
    exact hj₁_ne_k (σ₁.injective this.symm)
  let j₂ : Fin n := σ₁.symm (σ₂ k)
  have hj₂_eq : σ₁ j₂ = σ₂ k := σ₁.apply_symm_apply _
  have hj₂_ne_k : j₂ ≠ k := fun h ↦ hneq (by rw [← hj₂_eq, h])
  have hk_lt_j₂ : k < j₂ := by
    refine lt_of_le_of_ne (not_lt.mp fun hlt ↦ ?_) hj₂_ne_k.symm
    have heq := hmin j₂.1 hlt j₂.2
    rw [Fin.mk_val] at heq
    have : σ₂ k = σ₂ j₂ := by rw [← hj₂_eq, heq]
    exact hj₂_ne_k (σ₂.injective this.symm)
  have hlt1 : w (σ₂ k) < w (σ₁ k) := by
    rw [← hj₁_eq]; exact h2 hk_lt_j₁
  have hlt2 : w (σ₁ k) < w (σ₂ k) := by
    rw [← hj₂_eq]; exact h1 hk_lt_j₂
  linarith

private lemma setIntegral_box_eq_factorial_mul_simplexIter (α : ℂ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ w in Set.univ.pi (fun _ : Fin n ↦ Ioc 0 t), Complex.exp (α * finPathIntegral n w t)) =
      (n.factorial : ℂ) * simplexIter α n t := by
  let chamber : Equiv.Perm (Fin n) → Set (Fin n → ℝ) :=
    fun σ ↦ (fun w ↦ w ∘ σ) ⁻¹' sortedSimplex n t
  have hchamber_meas : ∀ σ : Equiv.Perm (Fin n), MeasurableSet (chamber σ) := by
    intro σ
    have heq : (fun w : Fin n → ℝ ↦ w ∘ σ) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm) := by
      ext w k
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    change MeasurableSet ((fun w ↦ w ∘ σ) ⁻¹' sortedSimplex n t)
    rw [heq]
    exact (measurableSet_sortedSimplex n t).preimage
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm).measurable
  have hchamber_disj : Pairwise fun σ₁ σ₂ ↦ Disjoint (chamber σ₁) (chamber σ₂) := by
    intro σ₁ σ₂ hne
    rw [Set.disjoint_left]
    intro w h1 h2
    exact hne (strictMono_comp_perm_unique h1.2 h2.2)
  have hae_box : (⋃ σ : Equiv.Perm (Fin n), chamber σ) =ᵐ[volume]
      Set.univ.pi (fun _ : Fin n ↦ Ioc 0 t) := by
    have hdiff : symmDiff (⋃ σ : Equiv.Perm (Fin n), chamber σ)
        (Set.univ.pi (fun _ : Fin n ↦ Ioc 0 t)) ⊆
        ⋃ (i : Fin n) (j : Fin n) (_ : i ≠ j), {w : Fin n → ℝ | w i = w j} := by
      intro w hw
      rw [mem_symmDiff] at hw
      rcases hw with ⟨hu, hnot⟩ | ⟨hbox, hnot⟩
      · exfalso
        apply hnot
        rcases mem_iUnion.mp hu with ⟨σ, hσ⟩
        intro k _
        simpa using hσ.1 (σ.symm k)
      · by_cases hinj : Function.Injective w
        · exfalso
          apply hnot
          refine mem_iUnion.mpr ⟨Tuple.sort w, ?_⟩
          refine ⟨fun k ↦ hbox (Tuple.sort w k) trivial, ?_⟩
          exact (Tuple.monotone_sort w).strictMono_of_injective (hinj.comp (Tuple.sort w).injective)
        · unfold Function.Injective at hinj
          push Not at hinj
          rcases hinj with ⟨i, j, hij_eq, hij_ne⟩
          exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hij_ne, hij_eq⟩⟩⟩
    have hnull : volume (symmDiff (⋃ σ : Equiv.Perm (Fin n), chamber σ)
        (Set.univ.pi (fun _ : Fin n ↦ Ioc 0 t))) = 0 := by
      refine measure_mono_null hdiff (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
        measure_iUnion_null fun hij_ne ↦ ?_)
      have hmeas_eq : MeasurableSet {w : Fin n → ℝ | w i = w j} :=
        measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
      let e_opt : (Fin n → ℝ) ≃ᵐ (Option {k : Fin n // k ≠ i} → ℝ) :=
        MeasurableEquiv.piCongrLeft (fun _ : Option {k : Fin n // k ≠ i} ↦ ℝ)
          (Equiv.optionSubtypeNe i).symm
      let e_prod : (Option {k : Fin n // k ≠ i} → ℝ) ≃ᵐ ({k : Fin n // k ≠ i} → ℝ) × ℝ :=
        MeasurableEquiv.piOptionEquivProd (fun _ : Option {k : Fin n // k ≠ i} ↦ ℝ)
      let e : (Fin n → ℝ) ≃ᵐ ({k : Fin n // k ≠ i} → ℝ) × ℝ := e_opt.trans e_prod
      have he_mp : MeasurePreserving e volume (volume.prod volume) := by
        have h1 : MeasurePreserving e_opt volume volume :=
          volume_measurePreserving_piCongrLeft
            (fun _ : Option {k : Fin n // k ≠ i} ↦ ℝ) (Equiv.optionSubtypeNe i).symm
        have h2 : MeasurePreserving e_prod volume (volume.prod volume) :=
          (MeasurePreserving.symm e_prod.symm ⟨e_prod.symm.measurable,
            Measure.pi_map_piOptionEquivProd
              (fun _ : Option {k : Fin n // k ≠ i} ↦ (volume : Measure ℝ))⟩)
        exact h2.comp h1
      have himg_meas : MeasurableSet (e '' {w : Fin n → ℝ | w i = w j}) :=
        e.measurableEmbedding.measurableSet_image.mpr hmeas_eq
      have he_pre : e ⁻¹' (e '' {w : Fin n → ℝ | w i = w j}) = {w : Fin n → ℝ | w i = w j} :=
        e.preimage_image _
      rw [← he_pre, he_mp.measure_preimage himg_meas.nullMeasurableSet,
        Measure.prod_apply himg_meas]
      have he_snd : ∀ w : Fin n → ℝ, (e w).2 = w i := fun w ↦ by
        simp [e, e_opt, e_prod, MeasurableEquiv.piOptionEquivProd, MeasurableEquiv.piCongrLeft,
          Equiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.prodCongr,
          MeasurableEquiv.piUnique, Equiv.piUnique]
      have he_fst : ∀ (w : Fin n → ℝ) (k : {k : Fin n // k ≠ i}), (e w).1 k = w k.1 := fun w k ↦ by
        simp [e, e_opt, e_prod, MeasurableEquiv.piOptionEquivProd, MeasurableEquiv.piCongrLeft,
          Equiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.prodCongr,
          MeasurableEquiv.piUnique, Equiv.piUnique]
      have hzero_fn : (fun w' : {k : Fin n // k ≠ i} → ℝ ↦
          volume (Prod.mk w' ⁻¹' (e '' {w : Fin n → ℝ | w i = w j}))) = fun _ ↦ 0 := by
        ext w'
        have hpre : Prod.mk w' ⁻¹' (e '' {w : Fin n → ℝ | w i = w j}) =
            {w' ⟨j, hij_ne.symm⟩} := by
          ext x
          simp only [mem_preimage, mem_image, mem_ofPred_eq, mem_singleton_iff]
          constructor
          · rintro ⟨w, hwij, hwx⟩
            have hwi : w i = x := by rw [← he_snd w]; exact congrArg Prod.snd hwx
            have hwj : w j = w' ⟨j, hij_ne.symm⟩ := by
              rw [← he_fst w ⟨j, hij_ne.symm⟩]
              exact congrFun (congrArg Prod.fst hwx) ⟨j, hij_ne.symm⟩
            rw [← hwi, hwij, hwj]
          · rintro rfl
            let w0 : Fin n → ℝ := e.symm (w', w' ⟨j, hij_ne.symm⟩)
            have hew0 : e w0 = (w', w' ⟨j, hij_ne.symm⟩) := e.apply_symm_apply _
            refine ⟨w0, ?_, hew0⟩
            rw [← he_snd w0, ← he_fst w0 ⟨j, hij_ne.symm⟩, hew0]
        rw [hpre, Real.volume_singleton]
      rw [hzero_fn, lintegral_zero]
    refine ae_eq_set.mpr ⟨measure_mono_null (fun x hx ↦ Or.inl hx) hnull,
      measure_mono_null (fun x hx ↦ Or.inr hx) hnull⟩
  have hfin_meas : volume (Set.univ.pi (fun _ : Fin n ↦ Ioc 0 t)) < ⊤ := by
    change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) _ < ⊤
    rw [Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ by simp
  have hmeas_f : Measurable fun w : Fin n → ℝ ↦ Complex.exp (α * finPathIntegral n w t) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_finPathIntegral n t)))
  have hbound : ∀ w ∈ Set.univ.pi (fun _ : Fin n ↦ Ioc 0 t),
      ‖Complex.exp (α * finPathIntegral n w t)‖ ≤ Real.exp (‖α‖ * (t + 1)) := by
    intro w _
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (α * finPathIntegral n w t).re ≤ ‖α‖ * |finPathIntegral n w t| := by
      calc (α * finPathIntegral n w t).re
          ≤ ‖α * finPathIntegral n w t‖ := Complex.re_le_norm _
        _ = ‖α‖ * |finPathIntegral n w t| := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpath_le := abs_finPathIntegral_le n w ht
    nlinarith [norm_nonneg α]
  have hint_box : IntegrableOn (fun w : Fin n → ℝ ↦ Complex.exp (α * finPathIntegral n w t))
      (Set.univ.pi (fun _ : Fin n ↦ Ioc 0 t)) volume :=
    IntegrableOn.of_bound hfin_meas hmeas_f.aestronglyMeasurable
      (Real.exp (‖α‖ * (t + 1)))
      (ae_restrict_of_forall_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hbound)
  have hunion_eq : (⋃ σ : Equiv.Perm (Fin n), chamber σ) =
      ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), chamber σ := by simp
  rw [← setIntegral_congr_set hae_box, hunion_eq,
    integral_biUnion_finset Finset.univ (fun σ _ ↦ hchamber_meas σ)
      (fun σ₁ _ σ₂ _ hne ↦ hchamber_disj hne)
      (fun σ _ ↦ hint_box.mono_set fun w hw k _ ↦ by simpa using hw.1 (σ.symm k))]
  have hperm_val : ∀ σ : Equiv.Perm (Fin n),
      (∫ w in chamber σ, Complex.exp (α * finPathIntegral n w t)) = simplexIter α n t := by
    intro σ
    let eσ : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm
    have heσ_mp : MeasurePreserving eσ volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm
    have heσ_w : ∀ w : Fin n → ℝ, eσ.symm w = w ∘ σ.symm := fun w ↦ by
      ext k
      simp [eσ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have hpre_eq : sortedSimplex n t = eσ.symm ⁻¹' chamber σ := by
      ext w
      simp [chamber, heσ_w, Function.comp_assoc]
    rw [← (heσ_mp.symm.setIntegral_preimage_emb eσ.symm.measurableEmbedding
      (fun w ↦ Complex.exp (α * finPathIntegral n w t)) (chamber σ)), ← hpre_eq]
    have hcongr : ∫ w in sortedSimplex n t, Complex.exp (α * finPathIntegral n (eσ.symm w) t) =
        ∫ w in sortedSimplex n t, Complex.exp (α * finPathIntegral n w t) := by
      refine setIntegral_congr_fun (measurableSet_sortedSimplex n t) fun w _ ↦ ?_
      rw [heσ_w, finPathIntegral_comp_perm]
    rw [hcongr, setIntegral_sortedSimplex α n ht]
  simp [hperm_val, Fintype.card_perm, Fintype.card_fin]

/-- Expected exponential path integral over `n` i.i.d. `Uniform(0, t)` switch times (`0 < t`),
evaluated via symmetry across the `n!` order-statistic chambers. -/
theorem integral_cexp_finPathIntegral_pi_uniform (α : ℂ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ w : Fin n → ℝ,
        Complex.exp (α * ∫ s in (0 : ℝ)..t,
          (-1 : ℝ) ^ (Finset.univ.filter fun k : Fin n ↦ w k ≤ s).card)
      ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 t)) =
      ((n.factorial : ℂ) / (t : ℂ) ^ n) * simplexIter α n t := by
  change (∫ w : Fin n → ℝ, Complex.exp (α * finPathIntegral n w t)
      ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 t)) =
    ((n.factorial : ℂ) / (t : ℂ) ^ n) * simplexIter α n t
  have hpi_eq : Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 t) =
      ((ENNReal.ofReal t)⁻¹ ^ n) • volume.restrict (Set.univ.pi fun _ : Fin n ↦ Ioc 0 t) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hinter : Set.univ.pi s ∩ Set.univ.pi (fun _ : Fin n ↦ Ioc 0 t) =
        Set.univ.pi (fun k : Fin n ↦ s k ∩ Ioc 0 t) := by
      ext w
      simp only [mem_inter_iff, Set.mem_pi, mem_univ, forall_true_left]
      exact ⟨fun h k ↦ ⟨h.1 k, h.2 k⟩, fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩⟩
    rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), hinter, smul_eq_mul]
    change (ENNReal.ofReal t)⁻¹ ^ n *
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))
        (Set.univ.pi fun k : Fin n ↦ s k ∩ Ioc 0 t) =
      ∏ k : Fin n, TauCeti.Probability.uniformMeasure 0 t (s k)
    rw [Measure.pi_pi]
    simp only [TauCeti.Probability.uniformMeasure_apply, sub_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpi_eq, integral_smul_measure, setIntegral_box_eq_factorial_mul_simplexIter α n ht.le]
  have htoReal : (((ENNReal.ofReal t)⁻¹ ^ n : ℝ≥0∞)).toReal = (t⁻¹) ^ n := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofReal ht.le]
  rw [Complex.real_smul, htoReal]
  push_cast
  rw [div_eq_mul_inv, inv_pow]
  ring

end Papers.arxiv_2408_01825

end
