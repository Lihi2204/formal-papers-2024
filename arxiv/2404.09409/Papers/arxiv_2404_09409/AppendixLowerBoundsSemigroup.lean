module

/- Source paper attribution (adapted work):
   Adapted from: Wei-Kuo Chen, Heejune Kim, and Arnab Sen, "Disorder Chaos in Short-Range,
   Diluted, and Lévy Spin Glasses", arXiv:2404.09409v2 (2025-04-09),
   https://arxiv.org/abs/2404.09409v2. Original paper copyright (c) 2025 Wei-Kuo Chen,
   Heejune Kim, and Arnab Sen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2404_09409.Defs
public import Papers.arxiv_2404_09409.HermiteSemigroup
public import PaperLib.Probability.Malliavin.DerivativeSkorokhod.Basic
public import PaperLib.Probability.Malliavin.DerivativeSkorokhod.HermiteSobolev
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Probability.Malliavin.HermiteIBP
import PaperLib.Probability.StatisticalMechanics.IsingCorrelation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Appendix A Semigroup Comparison and Gibbs Derivative Bounds

This module formalizes the discrete lower bound, Chatterjee's improved Gaussian Poincaré
inequality, the discrete-to-continuous Hermite semigroup comparison, and finite-temperature Gibbs
expectation derivative bounds from Appendix A of Chen, Kim, and Sen (`arXiv:2404.09409`,
2025-04-08) under standard Lean axioms:

1. **Discrete perturbation lower bound**: `discPerturbedOverlapSq_ge_exp_neg_one_of_mul_le_one`
   and `discPerturbedOverlapSq_ge_exp_neg_one` for `0 ≤ t ≤ |E|⁻¹`.
2. **Improved Gaussian Poincaré inequality**: `hasMalliavinDerivative_of_differentiable`,
   `improved_poincare_gaussianPi_of_hasMalliavinDerivative`, and
   `improved_poincare_gaussianPi` (Chatterjee's Eq. (6.3) inequality).
3. **Discrete-to-continuous Hermite semigroup comparison**: `discSemigroupSum`,
   `contSemigroupSum`, `hermiteCoeff_coordPartial`, and `discSemigroupSum_le_contSemigroupSum`.
4. **Gibbs expectation derivative bounds**: `gibbsExpect`, `contDiff_gibbsExpect`,
   `coordPartial_gibbsExpect`, `abs_coordPartial_gibbsExpect_le`,
   `abs_coordPartial2_gibbsExpect_le`, `gibbsThirdDerivBound`, and
   `abs_coordPartial3_gibbsExpect_le`.

## Source correspondence

In `output.tex` (`arXiv:2404.09409`, 2025-04-08), Appendix A:
- Discrete perturbation proposition: `discPerturbedOverlapSq_ge_exp_neg_one`.
- `\label{lem: improved Poincare}`: `improved_poincare_gaussianPi`.
- `\label{prop: discrete and continuous}`: `discSemigroupSum_le_contSemigroupSum`.
- Derivative bounds for Proposition A.2: `gibbsExpect`, `coordPartial_gibbsExpect`,
  `abs_coordPartial_gibbsExpect_le`, `abs_coordPartial2_gibbsExpect_le`,
  `gibbsThirdDerivBound`, `abs_coordPartial3_gibbsExpect_le`.

## Formalization notes

See `Papers/arxiv-2404.09409/AppendixLowerBounds.lean` for formalizations of the Proposition A.2
counterexamples and repaired bounds.
-/

@[expose] public section

namespace Papers.arxiv_2404_09409

open Finset Filter Hypergraph MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

section DiscreteLowerBound

private lemma integral_discPerturb_prod_eq' {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t)
    (i j : Fin N) :
    (∫ p : (E → Bool) × (E → ℝ) × (E → ℝ),
        twoSpinCorr β (mixedSpinHamiltonian E ρ p.2.1) i j *
          twoSpinCorr β (mixedSpinHamiltonian E ρ (discPerturb p.1 p.2.1 p.2.2)) i j
        ∂((bernoulliHomMeasure E (expNegUnitInterval t ht)).prod
          ((gaussianPi E).prod (gaussianPi E)))) =
      ∫ b : E → Bool, ∫ q : (E → ℝ) × (E → ℝ),
        twoSpinCorr β (mixedSpinHamiltonian E ρ q.1) i j *
          twoSpinCorr β
            (mixedSpinHamiltonian E ρ (fun e ↦ if b e then q.1 e else q.2 e)) i j
        ∂((gaussianPi E).prod (gaussianPi E))
        ∂(bernoulliHomMeasure E
          ⟨Real.exp (-t), (Real.exp_pos (-t)).le,
            Real.exp_le_one_iff.mpr (by linarith)⟩) := by
  have hmeas₁ : Measurable (fun p : (E → Bool) × (E → ℝ) × (E → ℝ) ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  have hint : Integrable (fun p : (E → Bool) × (E → ℝ) × (E → ℝ) ↦
      twoSpinCorr β (mixedSpinHamiltonian E ρ p.2.1) i j *
        twoSpinCorr β (mixedSpinHamiltonian E ρ (discPerturb p.1 p.2.1 p.2.2)) i j)
      ((bernoulliHomMeasure E (expNegUnitInterval t ht)).prod
        ((gaussianPi E).prod (gaussianPi E))) := by
    refine Integrable.of_bound
      ((((measurable_twoSpinCorr E hρ β i j).comp hmeas₁).mul
        ((measurable_twoSpinCorr E hρ β i j).comp
          measurable_discPerturb)).aestronglyMeasurable)
      1 (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_twoSpinCorr_le_one _ _ _ _)
      (abs_twoSpinCorr_le_one _ _ _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [integral_prod _ hint]; rfl

/-- **Discrete perturbation lower bound** (Appendix A, multiplicative condition `t * |E| ≤ 1`):
whenever `0 ≤ t` and `t * (E.card : ℝ) ≤ 1`,
`Real.exp (-1) * unperturbedOverlapSq E ρ β ≤ discPerturbedOverlapSq E ρ β t`.
This covers both `t ≤ |E|⁻¹` for nonempty `E` and arbitrary `t ≥ 0` when `E = ∅`. -/
theorem discPerturbedOverlapSq_ge_exp_neg_one_of_mul_le_one {N : ℕ}
    (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p))
    (β : ℝ≥0∞) {t : ℝ} (ht0 : 0 ≤ t) (htE : t * (E.card : ℝ) ≤ 1) :
    Real.exp (-1) * unperturbedOverlapSq E ρ β ≤ discPerturbedOverlapSq E ρ β t := by
  rw [unperturbedOverlapSq_eq_sum_twoSpinCorr E hρ β,
    discPerturbedOverlapSq_eq_sum_twoSpinCorr E hρ β ht0, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let φ : (E → ℝ) → ℝ := fun J ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j
  have hφ : MemLp φ 2 (Measure.pi fun _ : E ↦ (gaussianReal 0 1 : Measure ℝ)) := by
    rw [← gaussianPi_def]
    exact memLp_two_twoSpinCorr E hρ β i j
  rw [integral_discPerturb_prod_eq' E hρ β ht0 i j, gaussianPi_def,
    integral_mul_discPerturb_eq_tsum ht0 hφ, ← tsum_hermiteCoeff_sq_eq_integral_sq hφ,
    ← tsum_mul_left]
  have hsumm : Summable (fun n : E → ℕ ↦
      Real.exp (-((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) * t) *
        hermiteCoeff φ n ^ 2) := by
    refine (summable_hermiteCoeff_sq hφ).of_nonneg_of_le
      (fun n ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (fun n ↦ ?_)
    have hexp : Real.exp (-((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hmul : 0 ≤ ((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) * t :=
        mul_nonneg (Nat.cast_nonneg _) ht0
      linarith
    exact (mul_le_mul_of_nonneg_right hexp (sq_nonneg _)).trans_eq (one_mul _)
  refine ((summable_hermiteCoeff_sq hφ).mul_left _).tsum_le_tsum (fun n ↦ ?_) hsumm
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  have hcard : ((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) ≤ (E.card : ℝ) := by
    exact_mod_cast
      (Finset.card_filter_le (Finset.univ : Finset E) _).trans_eq (Fintype.card_coe E)
  have hprod : ((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) * t ≤ 1 :=
    (mul_le_mul_of_nonneg_right hcard ht0).trans (by linarith)
  linarith

/-- **Discrete perturbation lower bound** (Appendix A, Proposition A.1 of `arXiv:2404.09409`):
under the discrete Bernoulli perturbation, if `0 ≤ t ≤ (E.card : ℝ)⁻¹`, then
`Real.exp (-1) * unperturbedOverlapSq E ρ β ≤ discPerturbedOverlapSq E ρ β t`. -/
theorem discPerturbedOverlapSq_ge_exp_neg_one {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) {t : ℝ}
    (ht0 : 0 ≤ t) (htE : t ≤ (E.card : ℝ)⁻¹) :
    Real.exp (-1) * unperturbedOverlapSq E ρ β ≤ discPerturbedOverlapSq E ρ β t := by
  refine discPerturbedOverlapSq_ge_exp_neg_one_of_mul_le_one E hρ β ht0 ?_
  by_cases hE : E.card = 0
  · simp [hE]
  · have hpos : (0 : ℝ) < E.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hE)
    exact (mul_le_mul_of_nonneg_right htE hpos.le).trans_eq (inv_mul_cancel₀ hpos.ne')

end DiscreteLowerBound

section ImprovedPoincare

/-- Every globally differentiable function `F ∈ L²(γ^ι)` whose coordinate partial derivatives
`coordPartial i F` all lie in `L²(γ^ι)` admits weak Malliavin derivative
`i ↦ [coordPartial i F]_{L²}`. -/
theorem hasMalliavinDerivative_of_differentiable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF_diff : Differentiable ℝ F)
    (hF_lp : MemLp F 2 (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)))
    (hdF_lp : ∀ i, MemLp (coordPartial i F) 2
      (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))) :
    HasMalliavinDerivative (hF_lp.toLp F) (fun i ↦ (hdF_lp i).toLp (coordPartial i F)) := by
  intro u hu
  refine sum_eq_integral_mul_classicalSkorokhodDiv hF_lp hu (fun i ↦ ?_) |>.trans ?_
  · have hleft :
        ∫ x, ((hdF_lp i).toLp (coordPartial i F)) x * u i x
          ∂(Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) =
        ∫ x, coordPartial i F x * u i x
          ∂(Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) :=
      integral_congr_ae <| (hdF_lp i).coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]
    rw [hleft]
    exact integral_coordPartial_mul_eq_integral_mul_sub_coordPartial i hF_diff
      ((hu i).contDiff.differentiable (by simp)) hF_lp (hu i).memLp_two_pi_gaussianReal
      (hdF_lp i) ((hu i).memLp_coordPartial_two_pi_gaussianReal i)
      ((hu i).memLp_eval_mul_two_pi_gaussianReal i)
  · refine integral_congr_ae ?_
    filter_upwards [hF_lp.coeFn_toLp] with x hx
    rw [hx]

/-- **Improved Gaussian Poincaré inequality** (Chatterjee Eq. (6.3), Malliavin–Sobolev form):
for `φ ∈ L²(γ^ι)` admitting weak Malliavin derivative `coordPartial a φ ∈ L²(γ^ι)` and `m > 0`,
`∑' n, (if m ≤ ∑ a, n a then hermiteCoeff φ n ^ 2 else 0) ≤ (∑ a, ∫ (∂_a φ)^2 dγ^ι) / m`. -/
theorem improved_poincare_gaussianPi_of_hasMalliavinDerivative {ι : Type*} [Fintype ι]
    [DecidableEq ι] {φ : (ι → ℝ) → ℝ}
    (hφ_lp : MemLp φ 2 (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)))
    (hd_lp : ∀ a, MemLp (coordPartial a φ) 2
      (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)))
    (hFG : HasMalliavinDerivative (hφ_lp.toLp φ)
      (fun a ↦ (hd_lp a).toLp (coordPartial a φ)))
    {m : ℝ} (hm : 0 < m) :
    (∑' n : ι → ℕ, if m ≤ (∑ a : ι, (n a : ℝ)) then hermiteCoeff φ n ^ 2 else 0) ≤
      (∑ a : ι, ∫ x, coordPartial a φ x ^ 2 ∂gaussianPi ι) / m := by
  rw [gaussianPi_def]
  have hsum_dir : ∑ a : ι, ‖(hd_lp a).toLp (coordPartial a φ)‖ ^ 2 =
      ∑' n : ι → ℕ, (∑ a : ι, (n a : ℝ)) * hermiteCoeff φ n ^ 2 := by
    rw [hFG.sum_norm_sq_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [← hermiteCoeff_eq_repr hφ_lp n, Real.norm_eq_abs, sq_abs]
  have hnorm_eq : ∀ a : ι, ‖(hd_lp a).toLp (coordPartial a φ)‖ ^ 2 =
      ∫ x, coordPartial a φ x ^ 2
        ∂(Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) := fun a ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(hd_lp a).coeFn_toLp] with x hx
    rw [Real.norm_eq_abs, sq_abs, hx]
  have htsum_eq :
      ∑ a : ι, ∫ x, coordPartial a φ x ^ 2
          ∂(Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) =
        ∑' n : ι → ℕ, (∑ a : ι, (n a : ℝ)) * hermiteCoeff φ n ^ 2 := by
    rw [← hsum_dir]
    exact Finset.sum_congr rfl fun a _ ↦ (hnorm_eq a).symm
  have hsumm_deg : Summable (fun n : ι → ℕ ↦ (∑ a : ι, (n a : ℝ)) * hermiteCoeff φ n ^ 2) := by
    refine hFG.summable_degree_mul_norm_sq.congr fun n ↦ ?_
    rw [← hermiteCoeff_eq_repr hφ_lp n, Real.norm_eq_abs, sq_abs]
  have hsumm_ind : Summable (fun n : ι → ℕ ↦
      if m ≤ (∑ a : ι, (n a : ℝ)) then hermiteCoeff φ n ^ 2 else 0) := by
    refine (summable_hermiteCoeff_sq hφ_lp).of_nonneg_of_le
      (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs <;> [exact le_rfl; positivity])
  rw [le_div_iff₀ hm, ← tsum_mul_right, htsum_eq]
  refine (hsumm_ind.mul_right m).tsum_le_tsum (fun n ↦ ?_) hsumm_deg
  split_ifs with hn
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
  · rw [zero_mul]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (sq_nonneg _)

/-- **Improved Gaussian Poincaré inequality** (Lemma `lem: improved Poincare`, Chatterjee
Eq. (6.3)): for any differentiable `φ : (ι → ℝ) → ℝ` with `φ ∈ L²(γ^ι)`,
`coordPartial a φ ∈ L²(γ^ι)` for all `a`, and `0 < m`,
`∑' n, (if m ≤ |n| then hermiteCoeff φ n ^ 2 else 0) ≤ (∑ a, ∫ (∂_a φ)^2 dγ^ι) / m`. -/
theorem improved_poincare_gaussianPi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : (ι → ℝ) → ℝ} (hφ_diff : Differentiable ℝ φ) (hφ_lp : MemLp φ 2 (gaussianPi ι))
    (hd_lp : ∀ a, MemLp (coordPartial a φ) 2 (gaussianPi ι)) {m : ℝ} (hm : 0 < m) :
    (∑' n : ι → ℕ, if m ≤ (∑ a : ι, (n a : ℝ)) then hermiteCoeff φ n ^ 2 else 0) ≤
      (∑ a : ι, ∫ x, coordPartial a φ x ^ 2 ∂gaussianPi ι) / m := by
  have hφ_lp' : MemLp φ 2 (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) := by
    rwa [← gaussianPi_def]
  have hd_lp' : ∀ a, MemLp (coordPartial a φ) 2
      (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) := fun a ↦ by
    rw [← gaussianPi_def]; exact hd_lp a
  exact improved_poincare_gaussianPi_of_hasMalliavinDerivative hφ_lp' hd_lp'
    (hasMalliavinDerivative_of_differentiable hφ_diff hφ_lp' hd_lp') hm

end ImprovedPoincare

section DiscreteToContinuousSemigroup

/-- Discrete-perturbation Hermite semigroup sum
`f(t) = ∑' n, exp(-|{e : n e > 0}| * t) * hermiteCoeff φ n ^ 2`. -/
noncomputable def discSemigroupSum {ι : Type*} [Fintype ι] (φ : (ι → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ι → ℕ,
    Real.exp (-((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) * t) * hermiteCoeff φ n ^ 2

/-- Definitional expansion of `discSemigroupSum`. -/
lemma discSemigroupSum_def {ι : Type*} [Fintype ι] (φ : (ι → ℝ) → ℝ) (t : ℝ) :
    discSemigroupSum φ t =
      ∑' n : ι → ℕ,
        Real.exp (-((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) * t) *
          hermiteCoeff φ n ^ 2 := rfl

/-- Continuous-perturbation Hermite semigroup sum
`g(t) = ∑' n, exp(-(∑ e, n e) * t) * hermiteCoeff φ n ^ 2`. -/
noncomputable def contSemigroupSum {ι : Type*} [Fintype ι] (φ : (ι → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ι → ℕ, Real.exp (-(∑ e : ι, (n e : ℝ)) * t) * hermiteCoeff φ n ^ 2

/-- Definitional expansion of `contSemigroupSum`. -/
lemma contSemigroupSum_def {ι : Type*} [Fintype ι] (φ : (ι → ℝ) → ℝ) (t : ℝ) :
    contSemigroupSum φ t =
      ∑' n : ι → ℕ, Real.exp (-(∑ e : ι, (n e : ℝ)) * t) * hermiteCoeff φ n ^ 2 := rfl

/-- Single-coordinate Hermite lowering/raising shift formula:
`hermiteCoeff (coordPartial a F) b = √(b a + 1) * hermiteCoeff F (Function.update b a (b a + 1))`.
-/
theorem hermiteCoeff_coordPartial {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι)
    {F : (ι → ℝ) → ℝ} (hF_diff : Differentiable ℝ F) (hF_lp : MemLp F 2 (gaussianPi ι))
    (hdF_lp : MemLp (coordPartial a F) 2 (gaussianPi ι)) (b : ι → ℕ) :
    hermiteCoeff (coordPartial a F) b =
      Real.sqrt ((b a + 1 : ℕ) : ℝ) * hermiteCoeff F (Function.update b a (b a + 1)) := by
  rw [gaussianPi_def] at hF_lp hdF_lp
  have hbas : IsAdmissibleObservable (hermitePiFun b) := isAdmissibleObservable_hermitePiFun b
  rw [hermiteCoeff_def, hermiteCoeff_def, show
      ∫ x, hermitePiFun b x * coordPartial a F x
        ∂(Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) =
      ∫ x, coordPartial a F x * hermitePiFun b x
        ∂(Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) from
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _),
    integral_coordPartial_mul_eq_integral_mul_sub_coordPartial a hF_diff
      (hbas.contDiff.differentiable (by simp)) hF_lp hbas.memLp_two_pi_gaussianReal hdF_lp
      (hbas.memLp_coordPartial_two_pi_gaussianReal a)
      (hbas.memLp_eval_mul_two_pi_gaussianReal a),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hraise := classicalSkorokhodDiv_single_hermitePiFun a b x
  rw [classicalSkorokhodDiv_apply, Finset.sum_eq_single a (fun j _ hj ↦ by simp [hj])
    (fun ha ↦ False.elim (ha (Finset.mem_univ a)))] at hraise
  simp only [↓reduceIte] at hraise
  change F x * (x a * hermitePiFun b x - coordPartial a (hermitePiFun b) x) = _
  rw [hraise]; ring

private lemma injective_update_add_two {ι : Type*} [DecidableEq ι] (a : ι) :
    Function.Injective (fun k : ι → ℕ ↦ Function.update k a (k a + 2)) := by
  intro k₁ k₂ h
  ext j
  by_cases hj : j = a
  · subst hj
    have h0 := congrFun h j
    simp only [Function.update_self] at h0
    omega
  · have h0 := congrFun h j
    simpa only [Function.update_of_ne hj] using h0

/-- **Discrete-to-continuous semigroup comparison** (Lemma `prop: discrete and continuous`,
Appendix A of `arXiv:2404.09409`): for `0 < γ < 2⁻¹`, `0 < m` with `2 * γ * m < 1`, `0 ≤ t`,
and `φ ∈ C³(ℝ^ι)` with `∫ φ² dγ^ι ≤ 1` and square-integrable partials up to third order,
`discSemigroupSum φ t ≤ contSemigroupSum φ (γ * t) + (((γ * m)⁻¹ - 1) * (γ⁻¹ - 2))⁻¹ *
∑ a, ∑ b, ∫ (∂_b ∂_a² φ)² dγ^ι + exp (-t * m)`. -/
theorem discSemigroupSum_le_contSemigroupSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : (ι → ℝ) → ℝ} (hφ_cd : ContDiff ℝ 3 φ) (hφ_lp : MemLp φ 2 (gaussianPi ι))
    (hd1_lp : ∀ a, MemLp (coordPartial a φ) 2 (gaussianPi ι))
    (hd2_lp : ∀ a, MemLp (coordPartial a (coordPartial a φ)) 2 (gaussianPi ι))
    (hd3_lp : ∀ a b, MemLp (coordPartial b (coordPartial a (coordPartial a φ))) 2 (gaussianPi ι))
    (hnorm : ∫ x, φ x ^ 2 ∂gaussianPi ι ≤ 1)
    {γ m t : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2⁻¹) (hm0 : 0 < m)
    (h2γm : 2 * γ * m < 1) (ht : 0 ≤ t) :
    discSemigroupSum φ t ≤
      contSemigroupSum φ (γ * t) +
        (((γ * m)⁻¹ - 1) * (γ⁻¹ - 2))⁻¹ *
          ∑ a : ι, ∑ b : ι,
            ∫ x, coordPartial b (coordPartial a (coordPartial a φ)) x ^ 2 ∂gaussianPi ι +
        Real.exp (-t * m) := by
  classical
  have hφ_lp' : MemLp φ 2 (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) := by
    rwa [← gaussianPi_def]
  have hd2_lp' : ∀ a, MemLp (coordPartial a (coordPartial a φ)) 2
      (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) := fun a ↦ by
    rw [← gaussianPi_def]; exact hd2_lp a
  let supp : (ι → ℕ) → ℝ := fun n ↦ ((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ)
  let deg : (ι → ℕ) → ℝ := fun n ↦ ∑ e : ι, (n e : ℝ)
  let w : (ι → ℕ) → ℝ := fun n ↦ hermiteCoeff φ n ^ 2
  have hw_nn : ∀ n, 0 ≤ w n := fun n ↦ sq_nonneg _
  have hw_sum : Summable w := summable_hermiteCoeff_sq hφ_lp'
  have hsumm_le : ∀ {f : (ι → ℕ) → ℝ}, (∀ n, 0 ≤ f n) → (∀ n, f n ≤ w n) → Summable f :=
    fun hf0 hfle ↦ hw_sum.of_nonneg_of_le hf0 hfle
  let A : (ι → ℕ) → ℝ := fun n ↦
    if γ * deg n ≤ supp n then Real.exp (-supp n * t) * w n else 0
  let B : (ι → ℕ) → ℝ := fun n ↦
    if ¬ γ * deg n ≤ supp n ∧ supp n ≤ m then Real.exp (-supp n * t) * w n else 0
  let C : (ι → ℕ) → ℝ := fun n ↦
    if ¬ γ * deg n ≤ supp n ∧ ¬ supp n ≤ m then Real.exp (-supp n * t) * w n else 0
  have hA_le : ∀ n, A n ≤ w n := fun n ↦ by
    dsimp only [A]; split_ifs
    · have hexp : Real.exp (-supp n * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ supp n * t := mul_nonneg (Nat.cast_nonneg _) ht
        linarith
      exact (mul_le_mul_of_nonneg_right hexp (hw_nn n)).trans_eq (one_mul _)
    · exact hw_nn n
  have hB_le : ∀ n, B n ≤ w n := fun n ↦ by
    dsimp only [B]; split_ifs
    · have hexp : Real.exp (-supp n * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ supp n * t := mul_nonneg (Nat.cast_nonneg _) ht
        linarith
      exact (mul_le_mul_of_nonneg_right hexp (hw_nn n)).trans_eq (one_mul _)
    · exact hw_nn n
  have hC_le : ∀ n, C n ≤ w n := fun n ↦ by
    dsimp only [C]; split_ifs
    · have hexp : Real.exp (-supp n * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ supp n * t := mul_nonneg (Nat.cast_nonneg _) ht
        linarith
      exact (mul_le_mul_of_nonneg_right hexp (hw_nn n)).trans_eq (one_mul _)
    · exact hw_nn n
  have hA_sum := hsumm_le (fun n ↦ by dsimp only [A]; split_ifs <;> positivity) hA_le
  have hB_sum := hsumm_le (fun n ↦ by dsimp only [B]; split_ifs <;> positivity) hB_le
  have hC_sum := hsumm_le (fun n ↦ by dsimp only [C]; split_ifs <;> positivity) hC_le
  have hdisc_split : discSemigroupSum φ t = (∑' n, A n) + (∑' n, B n) + (∑' n, C n) := by
    rw [discSemigroupSum_def, ← hA_sum.tsum_add hB_sum, ← (hA_sum.add hB_sum).tsum_add hC_sum]
    refine tsum_congr fun n ↦ ?_
    dsimp only [A, B, C, supp, w]
    by_cases h1 : γ * deg n ≤ ((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h1 h.1,
        ite_eq_right_iff.mpr fun h ↦ absurd h1 h.1, add_zero, add_zero]
    · by_cases h2 : ((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) ≤ m
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h,
          ite_eq_right_iff.mpr fun h ↦ absurd h2 h.2, zero_add, add_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 h2,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h, zero_add, zero_add]
  have hA_bound : (∑' n, A n) ≤ contSemigroupSum φ (γ * t) := by
    rw [contSemigroupSum_def]
    have hcont_sum : Summable (fun n : ι → ℕ ↦ Real.exp (-deg n * (γ * t)) * w n) :=
      hsumm_le (fun n ↦ mul_nonneg (Real.exp_pos _).le (hw_nn n)) (fun n ↦ by
        have hexp : Real.exp (-deg n * (γ * t)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ deg n * (γ * t) :=
            mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (mul_nonneg hγ0.le ht)
          linarith
        exact (mul_le_mul_of_nonneg_right hexp (hw_nn n)).trans_eq (one_mul _))
    refine hA_sum.tsum_le_tsum (fun n ↦ ?_) hcont_sum
    dsimp only [A]; split_ifs with h1
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hw_nn n)
      nlinarith
    · exact mul_nonneg (Real.exp_pos _).le (hw_nn n)
  have hC_bound : (∑' n, C n) ≤ Real.exp (-t * m) := by
    calc (∑' n, C n) ≤ ∑' n, Real.exp (-t * m) * w n := by
          refine hC_sum.tsum_le_tsum (fun n ↦ ?_) (hw_sum.mul_left _)
          dsimp only [C]; split_ifs with h1
          · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hw_nn n)
            have hlt : m < supp n := lt_of_not_ge h1.2
            nlinarith
          · exact mul_nonneg (Real.exp_pos _).le (hw_nn n)
      _ = Real.exp (-t * m) *
            ∫ x, φ x ^ 2 ∂(Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) := by
          rw [tsum_mul_left, tsum_hermiteCoeff_sq_eq_integral_sq hφ_lp']
      _ ≤ Real.exp (-t * m) * 1 := by
          rw [← gaussianPi_def]; exact mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
      _ = Real.exp (-t * m) := mul_one _
  have hγm_pos : 0 < γ * m := mul_pos hγ0 hm0
  have hγm_inv_gt2 : 2 < (γ * m)⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hγm_pos]; linarith
  have hγ_inv_gt2 : 2 < γ⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hγ0]; exact hγ2
  have hden1 : 0 < (γ * m)⁻¹ - 1 := by linarith
  have hden2 : 0 < γ⁻¹ - 2 := by linarith
  have hpig : ∀ n : ι → ℕ, ¬ γ * deg n ≤ supp n → supp n ≤ m →
      γ⁻¹ ≤ deg n ∧ ∃ a : ι, (γ * m)⁻¹ ≤ (n a : ℝ) := by
    intro n hlt hmle
    have hlt' : supp n < γ * deg n := lt_of_not_ge hlt
    have hsupp_pos : 1 ≤ supp n := by
      by_contra h0
      dsimp only [supp] at h0
      have hcard0 : (Finset.univ.filter (fun e ↦ 0 < n e)).card = 0 := by
        have hlt1 : (Finset.univ.filter (fun e ↦ 0 < n e)).card < 1 := by
          exact_mod_cast lt_of_not_ge h0
        omega
      have hn0 : ∀ e, n e = 0 := fun e ↦ by
        by_contra hne
        have hemem : e ∈ Finset.univ.filter (fun e ↦ 0 < n e) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, Nat.pos_of_ne_zero hne⟩
        have hpos : 0 < (Finset.univ.filter (fun e ↦ 0 < n e)).card :=
          Finset.card_pos.mpr ⟨e, hemem⟩
        omega
      have hdeg0 : deg n = 0 := Finset.sum_eq_zero fun e _ ↦ by simp [hn0 e]
      have hsupp0 : supp n = 0 := by dsimp only [supp]; rw [hcard0]; simp
      rw [hdeg0, hsupp0, mul_zero] at hlt'
      exact lt_irrefl 0 hlt'
    have hdeg_gt : γ⁻¹ < deg n := by
      have h1 : 1 < γ * deg n := lt_of_le_of_lt hsupp_pos hlt'
      rw [inv_lt_iff_one_lt_mul₀' hγ0]; exact h1
    refine ⟨hdeg_gt.le, ?_⟩
    by_contra hall
    push Not at hall
    have hdeg_sum : deg n = ∑ e ∈ Finset.univ.filter (fun e ↦ 0 < n e), (n e : ℝ) := by
      dsimp only [deg]
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      intro e _ he
      have he0 : n e = 0 := by
        by_contra hne
        exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Nat.pos_of_ne_zero hne⟩)
      simp [he0]
    have hne_supp : (Finset.univ.filter (fun e ↦ 0 < n e)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hem
      have hsupp0 : supp n = 0 := by dsimp only [supp]; rw [hem]; simp
      linarith
    have hsum_lt : deg n < supp n * (γ * m)⁻¹ := by
      rw [hdeg_sum]
      dsimp only [supp]
      calc ∑ e ∈ Finset.univ.filter (fun e ↦ 0 < n e), (n e : ℝ)
          < ∑ _e ∈ Finset.univ.filter (fun e ↦ 0 < n e), (γ * m)⁻¹ :=
            Finset.sum_lt_sum (fun e _ ↦ (hall e).le)
              (let ⟨e₀, he₀⟩ := hne_supp; ⟨e₀, he₀, hall e₀⟩)
        _ = ((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) * (γ * m)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hle_inv : supp n * (γ * m)⁻¹ ≤ γ⁻¹ := by
      calc supp n * (γ * m)⁻¹ ≤ m * (γ * m)⁻¹ :=
            mul_le_mul_of_nonneg_right hmle (by positivity)
        _ = γ⁻¹ := by field_simp
    linarith
  have hB_coord : ∀ a : ι,
      (∑' n : ι → ℕ, if γ⁻¹ ≤ deg n ∧ (γ * m)⁻¹ ≤ (n a : ℝ) then w n else 0) ≤
        (((γ * m)⁻¹ - 1) * (γ⁻¹ - 2))⁻¹ *
          ∑ b : ι,
            ∫ x, coordPartial b (coordPartial a (coordPartial a φ)) x ^ 2 ∂gaussianPi ι := by
    intro a
    let f : (ι → ℕ) → (ι → ℕ) := fun k ↦ Function.update k a (k a + 2)
    have hf_inj : Function.Injective f := injective_update_add_two a
    let term : (ι → ℕ) → ℝ := fun n ↦ if γ⁻¹ ≤ deg n ∧ (γ * m)⁻¹ ≤ (n a : ℝ) then w n else 0
    have hsupp_range : Function.support term ⊆ Set.range f := by
      intro n hn
      rw [Function.mem_support] at hn
      dsimp only [term] at hn
      split_ifs at hn with hc
      · have hna : 2 ≤ n a := by
          have : (2 : ℝ) < (n a : ℝ) := lt_of_lt_of_le hγm_inv_gt2 hc.2
          exact_mod_cast (by linarith : (2 : ℝ) ≤ (n a : ℝ))
        refine ⟨Function.update n a (n a - 2), ?_⟩
        ext j; by_cases hj : j = a
        · subst hj; simp only [f, Function.update_self]; omega
        · simp [f, Function.update_of_ne hj]
      · exact False.elim (hn rfl)
    have hφ_diff : Differentiable ℝ φ :=
      (hφ_cd.of_le (by norm_num)).differentiable one_ne_zero
    have hφ1_cd : ContDiff ℝ 2 (coordPartial a φ) :=
      contDiff_coordPartial_of_succ a (m := 2) (by simpa using hφ_cd)
    have hφ1_diff : Differentiable ℝ (coordPartial a φ) :=
      (hφ1_cd.of_le (by norm_num)).differentiable one_ne_zero
    have hφ2_cd : ContDiff ℝ 1 (coordPartial a (coordPartial a φ)) :=
      contDiff_coordPartial_of_succ a (m := 1) (by simpa using hφ1_cd)
    have hφ2_diff : Differentiable ℝ (coordPartial a (coordPartial a φ)) :=
      hφ2_cd.differentiable one_ne_zero
    have hshift : ∀ k : ι → ℕ,
        hermiteCoeff (coordPartial a (coordPartial a φ)) k ^ 2 =
          ((k a + 1 : ℕ) : ℝ) * ((k a + 2 : ℕ) : ℝ) * w (f k) := fun k ↦ by
      have h1 := hermiteCoeff_coordPartial a hφ1_diff (hd1_lp a) (hd2_lp a) k
      have h2 := hermiteCoeff_coordPartial a hφ_diff hφ_lp (hd1_lp a)
        (Function.update k a (k a + 1))
      rw [Function.update_self, Function.update_idem] at h2
      change hermiteCoeff (coordPartial a (coordPartial a φ)) k ^ 2 = _
      rw [h1, h2]
      have hsq1 : Real.sqrt ((k a + 1 : ℕ) : ℝ) ^ 2 = ((k a + 1 : ℕ) : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      have hsq2 : Real.sqrt ((k a + 1 + 1 : ℕ) : ℝ) ^ 2 = ((k a + 2 : ℕ) : ℝ) := by
        simpa [Nat.add_assoc] using Real.sq_sqrt (Nat.cast_nonneg (k a + 2))
      dsimp only [w, f]
      calc (Real.sqrt ((k a + 1 : ℕ) : ℝ) *
              (Real.sqrt ((k a + 1 + 1 : ℕ) : ℝ) *
                hermiteCoeff φ (Function.update k a (k a + 1 + 1)))) ^ 2
          = Real.sqrt ((k a + 1 : ℕ) : ℝ) ^ 2 *
              Real.sqrt ((k a + 1 + 1 : ℕ) : ℝ) ^ 2 *
                hermiteCoeff φ (Function.update k a (k a + 2)) ^ 2 := by
            rw [show k a + 1 + 1 = k a + 2 from rfl]; ring
        _ = ((k a + 1 : ℕ) : ℝ) * ((k a + 2 : ℕ) : ℝ) *
              hermiteCoeff φ (Function.update k a (k a + 2)) ^ 2 := by
            rw [hsq1, hsq2]
    have htsum_eq : ∑' n : ι → ℕ, term n = ∑' k : ι → ℕ, term (f k) :=
      (hf_inj.tsum_eq hsupp_range).symm
    have hsumm_fk : Summable (fun k : ι → ℕ ↦ term (f k)) := by
      have hterm_sum : Summable term := hsumm_le
        (fun n ↦ by dsimp only [term]; split_ifs <;> positivity)
        (fun n ↦ by dsimp only [term]; split_ifs <;> [exact le_rfl; positivity])
      exact (hf_inj.summable_iff fun n hn ↦
        Function.notMem_support.mp (fun h ↦ hn (hsupp_range h))).mpr hterm_sum
    have hsumm_poinc : Summable (fun k : ι → ℕ ↦
        if γ⁻¹ - 2 ≤ deg k then
          hermiteCoeff (coordPartial a (coordPartial a φ)) k ^ 2 else 0) :=
      (summable_hermiteCoeff_sq (hd2_lp' a)).of_nonneg_of_le
        (fun k ↦ by split_ifs <;> positivity)
        (fun k ↦ by split_ifs <;> [exact le_rfl; positivity])
    have hdeg_fk : ∀ k : ι → ℕ, deg (f k) = deg k + 2 := fun k ↦ by
      dsimp only [deg, f]
      rw [← Finset.add_sum_erase (Finset.univ : Finset ι)
          (fun x ↦ (Function.update k a (k a + 2) x : ℝ)) (Finset.mem_univ a),
        Function.update_self,
        ← Finset.add_sum_erase (Finset.univ : Finset ι)
          (fun x ↦ (k x : ℝ)) (Finset.mem_univ a)]
      have hcongr : ∑ j ∈ Finset.univ.erase a, (Function.update k a (k a + 2) j : ℝ) =
          ∑ j ∈ Finset.univ.erase a, (k j : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hcongr]; push_cast; ring
    have hle_poinc : (∑' k : ι → ℕ, term (f k)) ≤
        ((γ * m)⁻¹ - 1)⁻¹ * ∑' k : ι → ℕ,
          if γ⁻¹ - 2 ≤ deg k then
            hermiteCoeff (coordPartial a (coordPartial a φ)) k ^ 2 else 0 := by
      rw [← tsum_mul_left]
      refine hsumm_fk.tsum_le_tsum (fun k ↦ ?_) (hsumm_poinc.mul_left _)
      dsimp only [term]
      split_ifs with hfk hdegk
      · have hka : (γ * m)⁻¹ - 1 ≤ ((k a + 1 : ℕ) : ℝ) := by
          have h1 : (γ * m)⁻¹ ≤ (f k a : ℝ) := hfk.2
          simp only [f, Function.update_self] at h1
          push_cast at h1 ⊢; linarith
        have hka2 : (1 : ℝ) ≤ ((k a + 2 : ℕ) : ℝ) := by
          have : (2 : ℕ) ≤ k a + 2 := by omega
          exact_mod_cast le_trans (by norm_num : 1 ≤ 2) this
        have hmul_ge : ((γ * m)⁻¹ - 1) * w (f k) ≤
            hermiteCoeff (coordPartial a (coordPartial a φ)) k ^ 2 := by
          rw [hshift k]
          have h12 : ((γ * m)⁻¹ - 1) ≤ ((k a + 1 : ℕ) : ℝ) * ((k a + 2 : ℕ) : ℝ) := by
            calc ((γ * m)⁻¹ - 1) = ((γ * m)⁻¹ - 1) * 1 := (mul_one _).symm
              _ ≤ ((k a + 1 : ℕ) : ℝ) * ((k a + 2 : ℕ) : ℝ) :=
                mul_le_mul hka hka2 zero_le_one (by positivity)
          exact mul_le_mul_of_nonneg_right h12 (hw_nn (f k))
        rw [le_inv_mul_iff₀ hden1]; exact hmul_ge
      · exfalso; apply hdegk; have := hfk.1; rw [hdeg_fk] at this; linarith
      · positivity
      · positivity
    have hpoinc := improved_poincare_gaussianPi hφ2_diff (hd2_lp a) (hd3_lp a) hden2
    calc ∑' n : ι → ℕ, term n
        = ∑' k : ι → ℕ, term (f k) := htsum_eq
      _ ≤ ((γ * m)⁻¹ - 1)⁻¹ * ∑' k : ι → ℕ,
            if γ⁻¹ - 2 ≤ deg k then
              hermiteCoeff (coordPartial a (coordPartial a φ)) k ^ 2 else 0 := hle_poinc
      _ ≤ ((γ * m)⁻¹ - 1)⁻¹ *
            ((∑ b : ι,
              ∫ x, coordPartial b (coordPartial a (coordPartial a φ)) x ^ 2 ∂gaussianPi ι) /
              (γ⁻¹ - 2)) :=
          mul_le_mul_of_nonneg_left hpoinc (inv_nonneg.mpr hden1.le)
      _ = (((γ * m)⁻¹ - 1) * (γ⁻¹ - 2))⁻¹ *
            ∑ b : ι,
              ∫ x, coordPartial b (coordPartial a (coordPartial a φ)) x ^ 2 ∂gaussianPi ι := by
          rw [div_eq_mul_inv, mul_comm (∑ b : ι, _), ← mul_assoc, ← mul_inv]
  have hB_bound : (∑' n, B n) ≤
      (((γ * m)⁻¹ - 1) * (γ⁻¹ - 2))⁻¹ *
        ∑ a : ι, ∑ b : ι,
          ∫ x, coordPartial b (coordPartial a (coordPartial a φ)) x ^ 2 ∂gaussianPi ι := by
    have hsumm_a : ∀ a : ι, Summable (fun n : ι → ℕ ↦
        if γ⁻¹ ≤ deg n ∧ (γ * m)⁻¹ ≤ (n a : ℝ) then w n else 0) :=
      fun a ↦ hsumm_le (fun n ↦ by split_ifs <;> positivity)
        (fun n ↦ by split_ifs <;> [exact le_rfl; positivity])
    have hB_pt : ∀ n : ι → ℕ, B n ≤ ∑ a : ι,
        if γ⁻¹ ≤ deg n ∧ (γ * m)⁻¹ ≤ (n a : ℝ) then w n else 0 := fun n ↦ by
      dsimp only [B]; split_ifs with hn
      · obtain ⟨hdeg_ge, a₀, ha₀⟩ := hpig n hn.1 hn.2
        have hexp : Real.exp (-supp n * t) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ supp n * t := mul_nonneg (Nat.cast_nonneg _) ht
          linarith
        have hw_le : Real.exp (-supp n * t) * w n ≤ w n :=
          (mul_le_mul_of_nonneg_right hexp (hw_nn n)).trans_eq (one_mul _)
        refine hw_le.trans ?_
        have hterm_eq : w n =
            if γ⁻¹ ≤ deg n ∧ (γ * m)⁻¹ ≤ (n a₀ : ℝ) then w n else 0 :=
          (ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hdeg_ge, ha₀⟩ hnot).symm
        conv_lhs => rw [hterm_eq]
        exact Finset.single_le_sum
          (f := fun a : ι ↦ if γ⁻¹ ≤ deg n ∧ (γ * m)⁻¹ ≤ (n a : ℝ) then w n else 0)
          (fun a _ ↦ by split_ifs <;> positivity) (Finset.mem_univ a₀)
      · exact Finset.sum_nonneg fun a _ ↦ by split_ifs <;> positivity
    calc ∑' n, B n
        ≤ ∑' n, ∑ a : ι, if γ⁻¹ ≤ deg n ∧ (γ * m)⁻¹ ≤ (n a : ℝ) then w n else 0 :=
          hB_sum.tsum_le_tsum hB_pt (summable_sum fun a _ ↦ hsumm_a a)
      _ = ∑ a : ι, ∑' n, if γ⁻¹ ≤ deg n ∧ (γ * m)⁻¹ ≤ (n a : ℝ) then w n else 0 :=
          Summable.tsum_finsetSum fun a _ ↦ hsumm_a a
      _ ≤ ∑ a : ι, (((γ * m)⁻¹ - 1) * (γ⁻¹ - 2))⁻¹ *
            ∑ b : ι, ∫ x, coordPartial b (coordPartial a (coordPartial a φ)) x ^ 2 ∂gaussianPi ι :=
          Finset.sum_le_sum fun a _ ↦ hB_coord a
      _ = (((γ * m)⁻¹ - 1) * (γ⁻¹ - 2))⁻¹ * ∑ a : ι, ∑ b : ι,
            ∫ x, coordPartial b (coordPartial a (coordPartial a φ)) x ^ 2 ∂gaussianPi ι := by
          rw [← Finset.mul_sum]
  rw [hdisc_split]
  linarith

end DiscreteToContinuousSemigroup

section GibbsDerivatives

/-- Expectation `∫ σ, f σ ∂mixedGibbsMeasure (ENNReal.ofReal b) (mixedSpinHamiltonian E ρ J)`
under the finite-temperature mixed $p$-spin Gibbs measure. -/
noncomputable def gibbsExpect {N : ℕ} (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ)
    (b : ℝ) (f : (Fin N → Bool) → ℝ) (J : E → ℝ) : ℝ :=
  ∫ σ, f σ ∂mixedGibbsMeasure (ENNReal.ofReal b) (mixedSpinHamiltonian E ρ J)

/-- Definitional expansion of `gibbsExpect`. -/
lemma gibbsExpect_def {N : ℕ} (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ)
    (b : ℝ) (f : (Fin N → Bool) → ℝ) (J : E → ℝ) :
    gibbsExpect E ρ b f J =
      ∫ σ, f σ ∂mixedGibbsMeasure (ENNReal.ofReal b) (mixedSpinHamiltonian E ρ J) := rfl

/-- Explicit Boltzmann ratio formula for `gibbsExpect` when `0 ≤ b`. -/
theorem gibbsExpect_eq_div {N : ℕ} (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (f : (Fin N → Bool) → ℝ) (J : E → ℝ) :
    gibbsExpect E ρ b f J =
      (∑ σ : Fin N → Bool, mixedBoltzmannWeight b (mixedSpinHamiltonian E ρ J) σ * f σ) /
        mixedPartition b (mixedSpinHamiltonian E ρ J) := by
  rw [gibbsExpect_def, integral_mixedGibbsMeasure]
  simp_rw [mixedGibbsMeasure_real_singleton_ofReal hb, div_mul_eq_mul_div, ← Finset.sum_div]

/-- Uniform bound on `gibbsExpect` from a pointwise bound on `f`. -/
theorem abs_gibbsExpect_le {N : ℕ} (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ)
    (b : ℝ) {f : (Fin N → Bool) → ℝ} {C : ℝ} (hC : ∀ σ, |f σ| ≤ C) (J : E → ℝ) :
    |gibbsExpect E ρ b f J| ≤ C := by
  rw [gibbsExpect_def]
  calc |∫ σ, f σ ∂mixedGibbsMeasure (ENNReal.ofReal b) (mixedSpinHamiltonian E ρ J)|
      ≤ ∫ σ, |f σ| ∂mixedGibbsMeasure (ENNReal.ofReal b) (mixedSpinHamiltonian E ρ J) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _, C ∂mixedGibbsMeasure (ENNReal.ofReal b) (mixedSpinHamiltonian E ρ J) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C)
          (ae_of_all _ hC)
    _ = C := by simp

/-- Regularity preservation: if every `ρ p` is `C^n` and `0 ≤ b`, then `J ↦ gibbsExpect E ρ b f J`
is `C^n` on `E → ℝ`. -/
theorem contDiff_gibbsExpect {N : ℕ} (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ}
    {n : WithTop ℕ∞} (hρ : ∀ p, ContDiff ℝ n (ρ p)) {b : ℝ} (hb : 0 ≤ b)
    (f : (Fin N → Bool) → ℝ) :
    ContDiff ℝ n (gibbsExpect E ρ b f) := by
  have hfun : gibbsExpect E ρ b f = fun J ↦
      (∑ σ : Fin N → Bool, Real.exp (b * mixedSpinHamiltonian E ρ J σ) * f σ) /
        (∑ σ : Fin N → Bool, Real.exp (b * mixedSpinHamiltonian E ρ J σ)) :=
    funext fun J ↦ gibbsExpect_eq_div E ρ hb f J
  rw [hfun]
  have hH : ∀ σ : Fin N → Bool,
      ContDiff ℝ n (fun J : E → ℝ ↦ mixedSpinHamiltonian E ρ J σ) := fun σ ↦ by
    simp_rw [mixedSpinHamiltonian_def]
    exact ContDiff.sum fun e _ ↦
      ((hρ e.1.card).comp (contDiff_apply ℝ (fun _ : E ↦ ℝ) e)).mul contDiff_const
  have hw : ∀ σ : Fin N → Bool,
      ContDiff ℝ n (fun J : E → ℝ ↦ Real.exp (b * mixedSpinHamiltonian E ρ J σ)) :=
    fun σ ↦ (contDiff_const.mul (hH σ)).exp
  refine ContDiff.div
    (ContDiff.sum fun σ _ ↦ (hw σ).mul contDiff_const)
    (ContDiff.sum fun σ _ ↦ hw σ)
    (fun J ↦ (mixedPartition_pos b (mixedSpinHamiltonian E ρ J)).ne')

private lemma coordPartial_add_of_differentiableAt {ι : Type*} [Finite ι] [DecidableEq ι]
    (i : ι) {F G : (ι → ℝ) → ℝ} {x : ι → ℝ} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    coordPartial i (fun y ↦ F y + G y) x = coordPartial i F x + coordPartial i G x := by
  cases nonempty_fintype ι
  have hd : HasDerivAt (fun t : ℝ ↦ F (x + t • Pi.single i 1) + G (x + t • Pi.single i 1))
      (lineDeriv ℝ F x (Pi.single i 1) + lineDeriv ℝ G x (Pi.single i 1)) 0 :=
    (hF.lineDifferentiableAt (v := Pi.single i 1)).hasLineDerivAt.add
      (hG.lineDifferentiableAt (v := Pi.single i 1)).hasLineDerivAt
  rw [coordPartial_apply, lineDeriv, hd.deriv, coordPartial_apply, coordPartial_apply]

/-- First coordinate partial derivative of a Gibbs expectation:
`∂_a ⟨f⟩ = b * ρ_{|a|}'(J_a) * (⟨f s_a⟩ - ⟨f⟩ ⟨s_a⟩)`. -/
theorem coordPartial_gibbsExpect {N : ℕ} (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ}
    (hρ : ∀ p, Differentiable ℝ (ρ p)) {b : ℝ} (hb : 0 ≤ b) (f : (Fin N → Bool) → ℝ)
    (a : E) (J : E → ℝ) :
    coordPartial a (gibbsExpect E ρ b f) J =
      b * deriv (ρ a.1.card) (J a) *
        (gibbsExpect E ρ b (fun σ ↦ f σ * isingSpinProd a.1 σ) J -
          gibbsExpect E ρ b f J * gibbsExpect E ρ b (fun σ ↦ isingSpinProd a.1 σ) J) := by
  rw [coordPartial_eq_deriv_update]
  have hfn : (fun t : ℝ ↦ gibbsExpect E ρ b f (Function.update J a t)) =
      (fun t : ℝ ↦
        ∑ σ : Fin N → Bool,
          mixedBoltzmannWeight b (mixedSpinHamiltonian E ρ (Function.update J a t)) σ * f σ) /
      (fun t : ℝ ↦ mixedPartition b (mixedSpinHamiltonian E ρ (Function.update J a t))) :=
    funext fun t ↦ gibbsExpect_eq_div E ρ hb f (Function.update J a t)
  have hH_deriv : ∀ σ : Fin N → Bool,
      HasDerivAt (fun t : ℝ ↦ mixedSpinHamiltonian E ρ (Function.update J a t) σ)
        (deriv (ρ a.1.card) (J a) * isingSpinProd a.1 σ) (J a) := fun σ ↦ by
    have hsplit : (fun t : ℝ ↦ mixedSpinHamiltonian E ρ (Function.update J a t) σ) =
        fun t ↦ ρ a.1.card t * isingSpinProd a.1 σ +
          ∑ e ∈ Finset.univ.erase a, ρ e.1.card (J e) * isingSpinProd e.1 σ := by
      ext t
      rw [mixedSpinHamiltonian_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
        Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun e he ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
    rw [hsplit]
    exact (((hρ a.1.card (J a)).hasDerivAt.mul_const _).add_const _)
  have hw_deriv : ∀ σ : Fin N → Bool,
      HasDerivAt (fun t : ℝ ↦
          mixedBoltzmannWeight b (mixedSpinHamiltonian E ρ (Function.update J a t)) σ)
        (mixedBoltzmannWeight b (mixedSpinHamiltonian E ρ J) σ *
          (b * (deriv (ρ a.1.card) (J a) * isingSpinProd a.1 σ))) (J a) := fun σ ↦ by
    have h1 := ((hH_deriv σ).const_mul b).exp
    simpa [mixedBoltzmannWeight_def, Function.update_eq_self] using h1
  have hnum_deriv : HasDerivAt
      (fun t : ℝ ↦ ∑ σ : Fin N → Bool,
        mixedBoltzmannWeight b (mixedSpinHamiltonian E ρ (Function.update J a t)) σ * f σ)
      (∑ σ : Fin N → Bool,
        (mixedBoltzmannWeight b (mixedSpinHamiltonian E ρ J) σ *
          (b * (deriv (ρ a.1.card) (J a) * isingSpinProd a.1 σ))) * f σ) (J a) :=
    HasDerivAt.fun_sum fun σ _ ↦ (hw_deriv σ).mul_const (f σ)
  have hden_deriv : HasDerivAt
      (fun t : ℝ ↦ mixedPartition b (mixedSpinHamiltonian E ρ (Function.update J a t)))
      (∑ σ : Fin N → Bool,
        mixedBoltzmannWeight b (mixedSpinHamiltonian E ρ J) σ *
          (b * (deriv (ρ a.1.card) (J a) * isingSpinProd a.1 σ))) (J a) := by
    simp_rw [mixedPartition_def]
    exact HasDerivAt.fun_sum fun σ _ ↦ hw_deriv σ
  have hdiv := hnum_deriv.div hden_deriv
    (by simpa [Function.update_eq_self] using
      (mixedPartition_pos b (mixedSpinHamiltonian E ρ J)).ne')
  rw [hfn, hdiv.deriv]
  simp only [Function.update_eq_self]
  set Z : ℝ := mixedPartition b (mixedSpinHamiltonian E ρ J)
  have hZ : Z ≠ 0 := (mixedPartition_pos b (mixedSpinHamiltonian E ρ J)).ne'
  set num1 : ℝ := ∑ σ : Fin N → Bool,
    mixedBoltzmannWeight b (mixedSpinHamiltonian E ρ J) σ * (f σ * isingSpinProd a.1 σ)
  set num0 : ℝ := ∑ σ : Fin N → Bool,
    mixedBoltzmannWeight b (mixedSpinHamiltonian E ρ J) σ * f σ
  set nums : ℝ := ∑ σ : Fin N → Bool,
    mixedBoltzmannWeight b (mixedSpinHamiltonian E ρ J) σ * isingSpinProd a.1 σ
  have hnum'_eq : (∑ σ : Fin N → Bool,
      (mixedBoltzmannWeight b (mixedSpinHamiltonian E ρ J) σ *
        (b * (deriv (ρ a.1.card) (J a) * isingSpinProd a.1 σ))) * f σ) =
      b * deriv (ρ a.1.card) (J a) * num1 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
  have hden'_eq : (∑ σ : Fin N → Bool,
      mixedBoltzmannWeight b (mixedSpinHamiltonian E ρ J) σ *
        (b * (deriv (ρ a.1.card) (J a) * isingSpinProd a.1 σ))) =
      b * deriv (ρ a.1.card) (J a) * nums := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [hnum'_eq, hden'_eq, gibbsExpect_eq_div E ρ hb _ J, gibbsExpect_eq_div E ρ hb f J,
    gibbsExpect_eq_div E ρ hb _ J]
  change (b * deriv (ρ a.1.card) (J a) * num1 * Z -
      num0 * (b * deriv (ρ a.1.card) (J a) * nums)) / Z ^ 2 =
      b * deriv (ρ a.1.card) (J a) * (num1 / Z - (num0 / Z) * (nums / Z))
  field_simp [hZ]

/-- Uniform bound on first coordinate partial derivatives of `gibbsExpect`:
`|∂_a ⟨f⟩| ≤ 2 b M` when `|f| ≤ 1` and `|ρ'| ≤ M`. -/
theorem abs_coordPartial_gibbsExpect_le {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ_cd : ∀ p, ContDiff ℝ 1 (ρ p)) {M : ℝ}
    (hρ_bd : ∀ p x, |deriv (ρ p) x| ≤ M) {b : ℝ} (hb : 0 ≤ b)
    {f : (Fin N → Bool) → ℝ} (hf : ∀ σ, |f σ| ≤ 1) (a : E) (J : E → ℝ) :
    |coordPartial a (gibbsExpect E ρ b f) J| ≤ 2 * (b * M) := by
  have hρ_diff : ∀ p, Differentiable ℝ (ρ p) := fun p ↦ (hρ_cd p).differentiable one_ne_zero
  rw [coordPartial_gibbsExpect E hρ_diff hb f a J, abs_mul, abs_mul]
  have hf_s : ∀ σ, |f σ * isingSpinProd a.1 σ| ≤ 1 := fun σ ↦ by
    rw [abs_mul, abs_isingSpinProd, mul_one]; exact hf σ
  have hs : ∀ σ, |isingSpinProd a.1 σ| ≤ 1 := fun σ ↦ (abs_isingSpinProd a.1 σ).le
  have hcov : |gibbsExpect E ρ b (fun σ ↦ f σ * isingSpinProd a.1 σ) J -
      gibbsExpect E ρ b f J * gibbsExpect E ρ b (fun σ ↦ isingSpinProd a.1 σ) J| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h1 := abs_gibbsExpect_le E ρ b hf_s J
    have h2 := abs_gibbsExpect_le E ρ b hf J
    have h3 := abs_gibbsExpect_le E ρ b hs J
    nlinarith [abs_nonneg (gibbsExpect E ρ b f J),
      abs_nonneg (gibbsExpect E ρ b (fun σ ↦ isingSpinProd a.1 σ) J)]
  have hbM : |b| * |deriv (ρ a.1.card) (J a)| ≤ b * M := by
    rw [abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (hρ_bd a.1.card (J a)) hb
  calc |b| * |deriv (ρ a.1.card) (J a)| *
        |gibbsExpect E ρ b (fun σ ↦ f σ * isingSpinProd a.1 σ) J -
          gibbsExpect E ρ b f J * gibbsExpect E ρ b (fun σ ↦ isingSpinProd a.1 σ) J|
      ≤ (b * M) * 2 := mul_le_mul hbM hcov (abs_nonneg _) (mul_nonneg hb
          ((abs_nonneg _).trans (hρ_bd 0 0)))
    _ = 2 * (b * M) := by ring

private lemma abs_coordPartial_gibbsCov_le {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ_cd : ∀ p, ContDiff ℝ 1 (ρ p)) {M : ℝ}
    (hρ_bd : ∀ p x, |deriv (ρ p) x| ≤ M) {b : ℝ} (hb : 0 ≤ b)
    {f g : (Fin N → Bool) → ℝ} (hf : ∀ σ, |f σ| ≤ 1) (hg : ∀ σ, |g σ| ≤ 1)
    (c : E) (J : E → ℝ) :
    |coordPartial c (fun J' ↦ gibbsExpect E ρ b (fun σ ↦ f σ * g σ) J' -
        gibbsExpect E ρ b f J' * gibbsExpect E ρ b g J') J| ≤ 6 * (b * M) := by
  have hEfg := (contDiff_gibbsExpect E hρ_cd hb (fun σ ↦ f σ * g σ)).differentiable one_ne_zero
  have hEf := (contDiff_gibbsExpect E hρ_cd hb f).differentiable one_ne_zero
  have hEg := (contDiff_gibbsExpect E hρ_cd hb g).differentiable one_ne_zero
  rw [coordPartial_sub_of_differentiableAt c
      (G := fun J' ↦ gibbsExpect E ρ b f J' * gibbsExpect E ρ b g J')
      (hEfg J) ((hEf J).mul (hEg J)),
    coordPartial_mul_of_differentiableAt c (hEf J) (hEg J)]
  have hfg : ∀ σ, |f σ * g σ| ≤ 1 := fun σ ↦ by
    rw [abs_mul]; exact (mul_le_mul (hf σ) (hg σ) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h1 := abs_coordPartial_gibbsExpect_le E hρ_cd hρ_bd hb hfg c J
  have h2 := abs_coordPartial_gibbsExpect_le E hρ_cd hρ_bd hb hf c J
  have h3 := abs_coordPartial_gibbsExpect_le E hρ_cd hρ_bd hb hg c J
  have h4 := abs_gibbsExpect_le E ρ b hf J
  have h5 := abs_gibbsExpect_le E ρ b hg J
  have hm1 : |coordPartial c (gibbsExpect E ρ b f) J * gibbsExpect E ρ b g J| ≤ 2 * (b * M) := by
    rw [abs_mul]
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hρ_bd 0 0)
    exact (mul_le_mul h2 h5 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hm2 : |gibbsExpect E ρ b f J * coordPartial c (gibbsExpect E ρ b g) J| ≤ 2 * (b * M) := by
    rw [abs_mul]
    exact (mul_le_mul h4 h3 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (abs_sub _ _).trans ?_
  refine (add_le_add h1 ((abs_add_le _ _).trans (add_le_add hm1 hm2))).trans_eq (by ring)

private lemma abs_coordPartial_coeff_le {ι : Type*} [DecidableEq ι] {ρ : ℕ → ℝ → ℝ}
    (hρ_cd : ∀ p, ContDiff ℝ 2 (ρ p)) {M : ℝ} (hρ_bd2 : ∀ p x, |iteratedDeriv 2 (ρ p) x| ≤ M)
    (b : ℝ) (hb : 0 ≤ b) (p : ℕ) (a c : ι) (J : ι → ℝ) :
    |coordPartial c (fun J' ↦ b * deriv (ρ p) (J' a)) J| ≤ b * M := by
  rw [coordPartial_eq_deriv_update]
  by_cases hca : c = a
  · subst hca
    simp_rw [Function.update_self]
    have hd : DifferentiableAt ℝ (deriv (ρ p)) (J c) :=
      ((hρ_cd p).iterate_deriv' 1 1).differentiable one_ne_zero (J c)
    rw [deriv_const_mul _ hd, abs_mul, abs_of_nonneg hb,
      show deriv (deriv (ρ p)) (J c) = iteratedDeriv 2 (ρ p) (J c) by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact mul_le_mul_of_nonneg_left (hρ_bd2 p (J c)) hb
  · have hconst : (fun t : ℝ ↦ b * deriv (ρ p) (Function.update J c t a)) =
        fun _ ↦ b * deriv (ρ p) (J a) :=
      funext fun t ↦ by rw [Function.update_of_ne (Ne.symm hca)]
    rw [hconst, deriv_const', abs_zero]
    exact mul_nonneg hb ((abs_nonneg _).trans (hρ_bd2 0 0))

private lemma abs_coordPartial2_coeff_le {ι : Type*} [DecidableEq ι] {ρ : ℕ → ℝ → ℝ}
    (hρ_cd : ∀ p, ContDiff ℝ 3 (ρ p)) {M : ℝ} (hρ_bd3 : ∀ p x, |iteratedDeriv 3 (ρ p) x| ≤ M)
    (b : ℝ) (hb : 0 ≤ b) (p : ℕ) (a c d : ι) (J : ι → ℝ) :
    |coordPartial d (coordPartial c (fun J' ↦ b * deriv (ρ p) (J' a))) J| ≤ b * M := by
  have h1 : coordPartial c (fun J' ↦ b * deriv (ρ p) (J' a)) =
      fun J' ↦ if c = a then b * iteratedDeriv 2 (ρ p) (J' a) else 0 := by
    ext J'
    rw [coordPartial_eq_deriv_update]
    by_cases hca : c = a
    · subst hca
      simp_rw [Function.update_self]
      simp only [↓reduceIte]
      have hd : DifferentiableAt ℝ (deriv (ρ p)) (J' c) :=
        ((hρ_cd p).of_le (by norm_num) |>.iterate_deriv' 1 1).differentiable one_ne_zero (J' c)
      rw [deriv_const_mul _ hd, show deriv (deriv (ρ p)) (J' c) = iteratedDeriv 2 (ρ p) (J' c) by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
    · simp only [hca, ↓reduceIte]
      have hconst : (fun t : ℝ ↦ b * deriv (ρ p) (Function.update J' c t a)) =
          fun _ ↦ b * deriv (ρ p) (J' a) :=
        funext fun t ↦ by rw [Function.update_of_ne (Ne.symm hca)]
      rw [hconst, deriv_const']
  rw [h1]
  by_cases hca : c = a
  · simp only [hca, ↓reduceIte]
    rw [coordPartial_eq_deriv_update]
    by_cases hda : d = a
    · subst hda
      simp_rw [Function.update_self]
      have hd : DifferentiableAt ℝ (iteratedDeriv 2 (ρ p)) (J d) := by
        rw [iteratedDeriv_eq_iterate]
        exact ((hρ_cd p).iterate_deriv' 1 2).differentiable one_ne_zero (J d)
      rw [deriv_const_mul _ hd, abs_mul, abs_of_nonneg hb, ← iteratedDeriv_succ]
      exact mul_le_mul_of_nonneg_left (hρ_bd3 p (J d)) hb
    · have hconst : (fun t : ℝ ↦ b * iteratedDeriv 2 (ρ p) (Function.update J d t a)) =
          fun _ ↦ b * iteratedDeriv 2 (ρ p) (J a) :=
        funext fun t ↦ by rw [Function.update_of_ne (Ne.symm hda)]
      rw [hconst, deriv_const', abs_zero]
      exact mul_nonneg hb ((abs_nonneg _).trans (hρ_bd3 0 0))
  · simp only [hca, ↓reduceIte, coordPartial_const, abs_zero]
    exact mul_nonneg hb ((abs_nonneg _).trans (hρ_bd3 0 0))

/-- Uniform bound on second coordinate partial derivatives of `gibbsExpect`:
`|∂_d ∂_c ⟨f⟩| ≤ 2 (b M) + 6 (b M)^2` when `|f| ≤ 1` and `|ρ'|, |ρ''| ≤ M`. -/
theorem abs_coordPartial2_gibbsExpect_le {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ_cd : ∀ p, ContDiff ℝ 2 (ρ p)) {M : ℝ}
    (hρ_bd1 : ∀ p x, |deriv (ρ p) x| ≤ M) (hρ_bd2 : ∀ p x, |iteratedDeriv 2 (ρ p) x| ≤ M)
    {b : ℝ} (hb : 0 ≤ b) {f : (Fin N → Bool) → ℝ} (hf : ∀ σ, |f σ| ≤ 1)
    (c d : E) (J : E → ℝ) :
    |coordPartial d (coordPartial c (gibbsExpect E ρ b f)) J| ≤
      2 * (b * M) + 6 * (b * M) ^ 2 := by
  have hρ_cd1 : ∀ p, ContDiff ℝ 1 (ρ p) := fun p ↦ (hρ_cd p).of_le (by norm_num)
  have hρ_diff : ∀ p, Differentiable ℝ (ρ p) := fun p ↦ (hρ_cd1 p).differentiable one_ne_zero
  let A : (E → ℝ) → ℝ := fun J' ↦ b * deriv (ρ c.1.card) (J' c)
  let B : (E → ℝ) → ℝ := fun J' ↦
    gibbsExpect E ρ b (fun σ ↦ f σ * isingSpinProd c.1 σ) J' -
      gibbsExpect E ρ b f J' * gibbsExpect E ρ b (fun σ ↦ isingSpinProd c.1 σ) J'
  have hsplit : coordPartial c (gibbsExpect E ρ b f) = fun J' ↦ A J' * B J' :=
    funext fun J' ↦ coordPartial_gibbsExpect E hρ_diff hb f c J'
  have hA_cd : ContDiff ℝ 1 A :=
    contDiff_const.mul
      (((hρ_cd c.1.card).iterate_deriv' 1 1).comp (contDiff_apply ℝ (fun _ : E ↦ ℝ) c))
  have hA_diff : Differentiable ℝ A := hA_cd.differentiable one_ne_zero
  have hB_cd : ContDiff ℝ 1 B :=
    (contDiff_gibbsExpect E hρ_cd1 hb _).sub
      ((contDiff_gibbsExpect E hρ_cd1 hb _).mul (contDiff_gibbsExpect E hρ_cd1 hb _))
  have hB_diff : Differentiable ℝ B := hB_cd.differentiable one_ne_zero
  rw [hsplit, coordPartial_mul_of_differentiableAt d (hA_diff J) (hB_diff J)]
  have hf_s : ∀ σ, |f σ * isingSpinProd c.1 σ| ≤ 1 := fun σ ↦ by
    rw [abs_mul, abs_isingSpinProd, mul_one]; exact hf σ
  have hs : ∀ σ, |isingSpinProd c.1 σ| ≤ 1 := fun σ ↦ (abs_isingSpinProd c.1 σ).le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hρ_bd1 0 0)
  have hA_bd : |A J| ≤ b * M := by
    dsimp only [A]; rw [abs_mul, abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (hρ_bd1 c.1.card (J c)) hb
  have hdA_bd : |coordPartial d A J| ≤ b * M :=
    abs_coordPartial_coeff_le hρ_cd hρ_bd2 b hb c.1.card c d J
  have hB_bd : |B J| ≤ 2 := by
    dsimp only [B]; refine (abs_sub _ _).trans ?_; rw [abs_mul]
    have h1 := abs_gibbsExpect_le E ρ b hf_s J
    have h2 := abs_gibbsExpect_le E ρ b hf J
    have h3 := abs_gibbsExpect_le E ρ b hs J
    nlinarith [abs_nonneg (gibbsExpect E ρ b f J),
      abs_nonneg (gibbsExpect E ρ b (fun σ ↦ isingSpinProd c.1 σ) J)]
  have hdB_bd : |coordPartial d B J| ≤ 6 * (b * M) :=
    abs_coordPartial_gibbsCov_le E hρ_cd1 hρ_bd1 hb hf hs d J
  refine (abs_add_le _ _).trans ?_
  calc |coordPartial d A J * B J| + |A J * coordPartial d B J|
      = |coordPartial d A J| * |B J| + |A J| * |coordPartial d B J| := by rw [abs_mul, abs_mul]
    _ ≤ (b * M) * 2 + (b * M) * (6 * (b * M)) :=
        add_le_add (mul_le_mul hdA_bd hB_bd (abs_nonneg _) (mul_nonneg hb hM0))
          (mul_le_mul hA_bd hdB_bd (abs_nonneg _) (mul_nonneg hb hM0))
    _ = 2 * (b * M) + 6 * (b * M) ^ 2 := by ring

private lemma abs_coordPartial2_gibbsCov_le {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ_cd : ∀ p, ContDiff ℝ 2 (ρ p)) {M : ℝ}
    (hρ_bd1 : ∀ p x, |deriv (ρ p) x| ≤ M) (hρ_bd2 : ∀ p x, |iteratedDeriv 2 (ρ p) x| ≤ M)
    {b : ℝ} (hb : 0 ≤ b) {f g : (Fin N → Bool) → ℝ} (hf : ∀ σ, |f σ| ≤ 1)
    (hg : ∀ σ, |g σ| ≤ 1) (c d : E) (J : E → ℝ) :
    |coordPartial d (coordPartial c (fun J' ↦ gibbsExpect E ρ b (fun σ ↦ f σ * g σ) J' -
        gibbsExpect E ρ b f J' * gibbsExpect E ρ b g J')) J| ≤
      6 * (b * M) + 26 * (b * M) ^ 2 := by
  have hEfg_cd : ContDiff ℝ 2 (gibbsExpect E ρ b (fun σ ↦ f σ * g σ)) :=
    contDiff_gibbsExpect E hρ_cd hb _
  have hEf_cd : ContDiff ℝ 2 (gibbsExpect E ρ b f) := contDiff_gibbsExpect E hρ_cd hb f
  have hEg_cd : ContDiff ℝ 2 (gibbsExpect E ρ b g) := contDiff_gibbsExpect E hρ_cd hb g
  have h1 : coordPartial c (fun J' ↦ gibbsExpect E ρ b (fun σ ↦ f σ * g σ) J' -
        gibbsExpect E ρ b f J' * gibbsExpect E ρ b g J') =
      fun J' ↦ coordPartial c (gibbsExpect E ρ b (fun σ ↦ f σ * g σ)) J' -
        (coordPartial c (gibbsExpect E ρ b f) J' * gibbsExpect E ρ b g J' +
          gibbsExpect E ρ b f J' * coordPartial c (gibbsExpect E ρ b g) J') := by
    ext J'
    rw [coordPartial_sub_of_differentiableAt c
        (G := fun J' ↦ gibbsExpect E ρ b f J' * gibbsExpect E ρ b g J')
        ((hEfg_cd.differentiable (by norm_num)) J')
        (((hEf_cd.differentiable (by norm_num)) J').mul
          ((hEg_cd.differentiable (by norm_num)) J')),
      coordPartial_mul_of_differentiableAt c
        ((hEf_cd.differentiable (by norm_num)) J')
        ((hEg_cd.differentiable (by norm_num)) J')]
  have hd_Efg := contDiff_coordPartial_of_succ c (m := 1) (by simpa using hEfg_cd)
  have hd_Ef := contDiff_coordPartial_of_succ c (m := 1) (by simpa using hEf_cd)
  have hd_Eg := contDiff_coordPartial_of_succ c (m := 1) (by simpa using hEg_cd)
  have hd1_Efg := hd_Efg.differentiable one_ne_zero
  have hd1_Ef := hd_Ef.differentiable one_ne_zero
  have hd1_Eg := hd_Eg.differentiable one_ne_zero
  have hEf_d := hEf_cd.differentiable (by norm_num)
  have hEg_d := hEg_cd.differentiable (by norm_num)
  rw [h1, coordPartial_sub_of_differentiableAt d
      (G := fun J' ↦ coordPartial c (gibbsExpect E ρ b f) J' * gibbsExpect E ρ b g J' +
        gibbsExpect E ρ b f J' * coordPartial c (gibbsExpect E ρ b g) J')
      (hd1_Efg J) (((hd1_Ef J).mul (hEg_d J)).add ((hEf_d J).mul (hd1_Eg J))),
    coordPartial_add_of_differentiableAt d
      (F := fun J' ↦ coordPartial c (gibbsExpect E ρ b f) J' * gibbsExpect E ρ b g J')
      (G := fun J' ↦ gibbsExpect E ρ b f J' * coordPartial c (gibbsExpect E ρ b g) J')
      ((hd1_Ef J).mul (hEg_d J)) ((hEf_d J).mul (hd1_Eg J)),
    coordPartial_mul_of_differentiableAt d (hd1_Ef J) (hEg_d J),
    coordPartial_mul_of_differentiableAt d (hEf_d J) (hd1_Eg J)]
  have hfg : ∀ σ, |f σ * g σ| ≤ 1 := fun σ ↦ by
    rw [abs_mul]; exact (mul_le_mul (hf σ) (hg σ) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hρ_bd1 0 0)
  have hbM0 : 0 ≤ b * M := mul_nonneg hb hM0
  have hρ_cd1 : ∀ p, ContDiff ℝ 1 (ρ p) := fun p ↦ (hρ_cd p).of_le (by norm_num)
  have ha := abs_coordPartial2_gibbsExpect_le E hρ_cd hρ_bd1 hρ_bd2 hb hfg c d J
  have hb1 := abs_coordPartial2_gibbsExpect_le E hρ_cd hρ_bd1 hρ_bd2 hb hf c d J
  have hb2 := abs_coordPartial2_gibbsExpect_le E hρ_cd hρ_bd1 hρ_bd2 hb hg c d J
  have hc1 := abs_coordPartial_gibbsExpect_le E hρ_cd1 hρ_bd1 hb hf c J
  have hc2 := abs_coordPartial_gibbsExpect_le E hρ_cd1 hρ_bd1 hb hg d J
  have hd1 := abs_coordPartial_gibbsExpect_le E hρ_cd1 hρ_bd1 hb hf d J
  have hd2 := abs_coordPartial_gibbsExpect_le E hρ_cd1 hρ_bd1 hb hg c J
  have he1 := abs_gibbsExpect_le E ρ b hf J
  have he2 := abs_gibbsExpect_le E ρ b hg J
  have hm1 : |coordPartial d (coordPartial c (gibbsExpect E ρ b f)) J * gibbsExpect E ρ b g J| ≤
      (2 * (b * M) + 6 * (b * M) ^ 2) * 1 := by
    rw [abs_mul]; exact mul_le_mul hb1 he2 (abs_nonneg _) (by positivity)
  have hm2 : |coordPartial c (gibbsExpect E ρ b f) J * coordPartial d (gibbsExpect E ρ b g) J| ≤
      (2 * (b * M)) * (2 * (b * M)) := by
    rw [abs_mul]; exact mul_le_mul hc1 hc2 (abs_nonneg _) (by positivity)
  have hm3 : |coordPartial d (gibbsExpect E ρ b f) J * coordPartial c (gibbsExpect E ρ b g) J| ≤
      (2 * (b * M)) * (2 * (b * M)) := by
    rw [abs_mul]; exact mul_le_mul hd1 hd2 (abs_nonneg _) (by positivity)
  have hm4 : |gibbsExpect E ρ b f J * coordPartial d (coordPartial c (gibbsExpect E ρ b g)) J| ≤
      1 * (2 * (b * M) + 6 * (b * M) ^ 2) := by
    rw [abs_mul]; exact mul_le_mul he1 hb2 (abs_nonneg _) zero_le_one
  refine (abs_sub _ _).trans ?_
  have hprod_sum :
      |coordPartial d (coordPartial c (gibbsExpect E ρ b f)) J * gibbsExpect E ρ b g J +
          coordPartial c (gibbsExpect E ρ b f) J * coordPartial d (gibbsExpect E ρ b g) J +
        (coordPartial d (gibbsExpect E ρ b f) J * coordPartial c (gibbsExpect E ρ b g) J +
          gibbsExpect E ρ b f J * coordPartial d (coordPartial c (gibbsExpect E ρ b g)) J)| ≤
        4 * (b * M) + 20 * (b * M) ^ 2 := by
    refine ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hm1 hm2))
      ((abs_add_le _ _).trans (add_le_add hm3 hm4)))).trans_eq (by ring)
  linarith

/-- Polynomial upper bound `2u + 18u² + 26u³` controlling third-order partial derivatives of
Gibbs expectations in `β * M`. -/
def gibbsThirdDerivBound (u : ℝ) : ℝ := 2 * u + 18 * u ^ 2 + 26 * u ^ 3

/-- Definitional expansion of `gibbsThirdDerivBound`. -/
lemma gibbsThirdDerivBound_def (u : ℝ) :
    gibbsThirdDerivBound u = 2 * u + 18 * u ^ 2 + 26 * u ^ 3 := rfl

/-- Nonnegativity of `gibbsThirdDerivBound u` for `0 ≤ u`. -/
lemma gibbsThirdDerivBound_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ gibbsThirdDerivBound u := by
  rw [gibbsThirdDerivBound_def]; positivity

/-- Uniform bound on third-order coordinate partial derivatives of `gibbsExpect`:
`|∂_c ∂_a² ⟨f⟩| ≤ gibbsThirdDerivBound (b * M)` when `|f| ≤ 1` and `|ρ'|, |ρ''|, |ρ'''| ≤ M`.
-/
theorem abs_coordPartial3_gibbsExpect_le {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ_cd : ∀ p, ContDiff ℝ 3 (ρ p)) {M : ℝ}
    (hρ_bd1 : ∀ p x, |deriv (ρ p) x| ≤ M)
    (hρ_bd2 : ∀ p x, |iteratedDeriv 2 (ρ p) x| ≤ M)
    (hρ_bd3 : ∀ p x, |iteratedDeriv 3 (ρ p) x| ≤ M)
    {b : ℝ} (hb : 0 ≤ b) {f : (Fin N → Bool) → ℝ} (hf : ∀ σ, |f σ| ≤ 1)
    (a c : E) (J : E → ℝ) :
    |coordPartial c (coordPartial a (coordPartial a (gibbsExpect E ρ b f))) J| ≤
      gibbsThirdDerivBound (b * M) := by
  have hρ_cd2 : ∀ p, ContDiff ℝ 2 (ρ p) := fun p ↦ (hρ_cd p).of_le (by norm_num)
  have hρ_cd1 : ∀ p, ContDiff ℝ 1 (ρ p) := fun p ↦ (hρ_cd p).of_le (by norm_num)
  have hρ_diff : ∀ p, Differentiable ℝ (ρ p) := fun p ↦ (hρ_cd1 p).differentiable one_ne_zero
  let A : (E → ℝ) → ℝ := fun J' ↦ b * deriv (ρ a.1.card) (J' a)
  let B : (E → ℝ) → ℝ := fun J' ↦
    gibbsExpect E ρ b (fun σ ↦ f σ * isingSpinProd a.1 σ) J' -
      gibbsExpect E ρ b f J' * gibbsExpect E ρ b (fun σ ↦ isingSpinProd a.1 σ) J'
  have hsplit : coordPartial a (gibbsExpect E ρ b f) = fun J' ↦ A J' * B J' :=
    funext fun J' ↦ coordPartial_gibbsExpect E hρ_diff hb f a J'
  have hA_cd2 : ContDiff ℝ 2 A :=
    contDiff_const.mul
      (((hρ_cd a.1.card).iterate_deriv' 2 1).comp (contDiff_apply ℝ (fun _ : E ↦ ℝ) a))
  have hB_cd2 : ContDiff ℝ 2 B :=
    (contDiff_gibbsExpect E hρ_cd2 hb _).sub
      ((contDiff_gibbsExpect E hρ_cd2 hb _).mul (contDiff_gibbsExpect E hρ_cd2 hb _))
  have hA_diff := hA_cd2.differentiable (by norm_num)
  have hB_diff := hB_cd2.differentiable (by norm_num)
  have hdA_cd1 : ContDiff ℝ 1 (coordPartial a A) :=
    contDiff_coordPartial_of_succ a (m := 1) (by simpa using hA_cd2)
  have hdB_cd1 : ContDiff ℝ 1 (coordPartial a B) :=
    contDiff_coordPartial_of_succ a (m := 1) (by simpa using hB_cd2)
  have hdA_diff := hdA_cd1.differentiable one_ne_zero
  have hdB_diff := hdB_cd1.differentiable one_ne_zero
  have hsplit2 : coordPartial a (coordPartial a (gibbsExpect E ρ b f)) =
      fun J' ↦ coordPartial a A J' * B J' + A J' * coordPartial a B J' := by
    ext J'; rw [hsplit, coordPartial_mul_of_differentiableAt a (hA_diff J') (hB_diff J')]
  rw [hsplit2, coordPartial_add_of_differentiableAt c
      (F := fun J' ↦ coordPartial a A J' * B J')
      (G := fun J' ↦ A J' * coordPartial a B J')
      ((hdA_diff J).mul (hB_diff J)) ((hA_diff J).mul (hdB_diff J)),
    coordPartial_mul_of_differentiableAt c (hdA_diff J) (hB_diff J),
    coordPartial_mul_of_differentiableAt c (hA_diff J) (hdB_diff J)]
  have hf_s : ∀ σ, |f σ * isingSpinProd a.1 σ| ≤ 1 := fun σ ↦ by
    rw [abs_mul, abs_isingSpinProd, mul_one]; exact hf σ
  have hs : ∀ σ, |isingSpinProd a.1 σ| ≤ 1 := fun σ ↦ (abs_isingSpinProd a.1 σ).le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hρ_bd1 0 0)
  have hbM0 : 0 ≤ b * M := mul_nonneg hb hM0
  have hA_bd : |A J| ≤ b * M := by
    dsimp only [A]; rw [abs_mul, abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (hρ_bd1 a.1.card (J a)) hb
  have hdA_a_bd : |coordPartial a A J| ≤ b * M :=
    abs_coordPartial_coeff_le hρ_cd2 hρ_bd2 b hb a.1.card a a J
  have hdA_c_bd : |coordPartial c A J| ≤ b * M :=
    abs_coordPartial_coeff_le hρ_cd2 hρ_bd2 b hb a.1.card a c J
  have hddA_bd : |coordPartial c (coordPartial a A) J| ≤ b * M :=
    abs_coordPartial2_coeff_le hρ_cd hρ_bd3 b hb a.1.card a a c J
  have hB_bd : |B J| ≤ 2 := by
    dsimp only [B]; refine (abs_sub _ _).trans ?_; rw [abs_mul]
    have h1 := abs_gibbsExpect_le E ρ b hf_s J
    have h2 := abs_gibbsExpect_le E ρ b hf J
    have h3 := abs_gibbsExpect_le E ρ b hs J
    nlinarith [abs_nonneg (gibbsExpect E ρ b f J),
      abs_nonneg (gibbsExpect E ρ b (fun σ ↦ isingSpinProd a.1 σ) J)]
  have hdB_a_bd : |coordPartial a B J| ≤ 6 * (b * M) :=
    abs_coordPartial_gibbsCov_le E hρ_cd1 hρ_bd1 hb hf hs a J
  have hdB_c_bd : |coordPartial c B J| ≤ 6 * (b * M) :=
    abs_coordPartial_gibbsCov_le E hρ_cd1 hρ_bd1 hb hf hs c J
  have hddB_bd : |coordPartial c (coordPartial a B) J| ≤ 6 * (b * M) + 26 * (b * M) ^ 2 :=
    abs_coordPartial2_gibbsCov_le E hρ_cd2 hρ_bd1 hρ_bd2 hb hf hs a c J
  have ht1 : |coordPartial c (coordPartial a A) J * B J| ≤ (b * M) * 2 := by
    rw [abs_mul]; exact mul_le_mul hddA_bd hB_bd (abs_nonneg _) hbM0
  have ht2 : |coordPartial a A J * coordPartial c B J| ≤ (b * M) * (6 * (b * M)) := by
    rw [abs_mul]; exact mul_le_mul hdA_a_bd hdB_c_bd (abs_nonneg _) hbM0
  have ht3 : |coordPartial c A J * coordPartial a B J| ≤ (b * M) * (6 * (b * M)) := by
    rw [abs_mul]; exact mul_le_mul hdA_c_bd hdB_a_bd (abs_nonneg _) hbM0
  have ht4 : |A J * coordPartial c (coordPartial a B) J| ≤
      (b * M) * (6 * (b * M) + 26 * (b * M) ^ 2) := by
    rw [abs_mul]; exact mul_le_mul hA_bd hddB_bd (abs_nonneg _) hbM0
  rw [gibbsThirdDerivBound_def]
  refine ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ht1 ht2))
    ((abs_add_le _ _).trans (add_le_add ht3 ht4)))).trans_eq (by ring)

end GibbsDerivatives

end Papers.arxiv_2404_09409
