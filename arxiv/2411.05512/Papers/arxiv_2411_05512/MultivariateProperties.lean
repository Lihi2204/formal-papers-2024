module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismihan Bayramoglu, Pelin Ersin, "The
   multivariate local dependence function", arXiv:2411.05512 (arXiv:2411.05512v1),
   https://arxiv.org/abs/2411.05512. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2411_05512.Gaussian
public import Papers.arxiv_2411_05512.Multivariate
public import Papers.arxiv_2411_05512.Predictor

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.EuclideanSpace

/-!
# Structural Properties and Extremal Examples of Multivariate Local Dependence

This module formalizes under standard Lean axioms Theorem 3 (Parts 2–4), sharp repaired
magnitude bounds, equicorrelated Gaussian counterexamples to $|H| \le 1$ in every dimension
$n \ge 3$, four-variate argument-slip witnesses, and $(n - 1)$-wise independent Rademacher parity
tuple witnesses from Section 4 of Bayramoglu and Ersin,
*The multivariate local dependence function* (`arXiv:2411.05512v1`), building on
`Papers.«arxiv-2411.05512».Multivariate` and `Papers.«arxiv-2411.05512».Gaussian`.

## Main declarations

* `Papers.«arxiv-2411.05512».abs_multivLocalDep_le_sqrt_one_add_sum_sq`,
  `Papers.«arxiv-2411.05512».abs_multivLocalDepNum_le_prod_rpow`: universal Cauchy–Schwarz and
  $L^n$ Hölder bounds for `multivLocalDep` and `multivLocalDepNum`.
* `Papers.«arxiv-2411.05512».equicorrGaussianLocalDep`,
  `Papers.«arxiv-2411.05512».multivLocalDep_equicorrGaussian_ae_eq`,
  `Papers.«arxiv-2411.05512».one_lt_equicorrGaussianLocalDep_three_fourths`,
  `Papers.«arxiv-2411.05512».not_ae_abs_multivLocalDep_le_one_volume`,
  `Papers.«arxiv-2411.05512».not_ae_abs_multivLocalDep_le_one_gaussian`: closed-form equicorrelated
  Gaussian local dependence and failure of $|H| \le 1$ in every dimension $n \ge 3$.
* `Papers.«arxiv-2411.05512».argSlipGaussianFour`,
  `Papers.«arxiv-2411.05512».equicorrGaussianLocalDep_four_half_ne_arg_slip`,
  `Papers.«arxiv-2411.05512».not_multivLocalDep_four_half_ae_eq_arg_slip`: pointwise and
  measure-theoretic refutations of the four-variate line-1014 argument slip.
* `Papers.«arxiv-2411.05512».multivLocalDep_eq_of_subtuple_iIndepFun`,
  `Papers.«arxiv-2411.05512».scaledParityTuple`,
  `Papers.«arxiv-2411.05512».iIndepFun_subtuple_scaledParityTuple`,
  `Papers.«arxiv-2411.05512».multivLocalDep_scaledParityTuple_two_ne_unnormalized`,
  `Papers.«arxiv-2411.05512».multivLocalDep_eq_multivCorr_of_condExpAt_eq_integral`:
  $(n - 1)$-wise independence simplification, Rademacher parity tuple witnesses for all $n \ge 3$,
  unnormalized-correlation counterexample, and stationary-point evaluation.

## Source correspondence

* Section 4 (line 1014) and Section 4.1, Theorem 3, Parts 2–4 (lines 1043–1072) of
  `arXiv:2411.05512v1`: `abs_multivLocalDep_le_sqrt_one_add_sum_sq`,
  `abs_multivLocalDepNum_le_prod_rpow`, `equicorrGaussianLocalDep`,
  `quasiMeasurePreserving_leaveOneOutPt_volume`, `multivLocalDep_equicorrGaussian_ae_eq`,
  `argSlipGaussianFour`, `equicorrGaussianLocalDep_four_half_ne_arg_slip`,
  `not_multivLocalDep_four_half_ae_eq_arg_slip`, `one_lt_equicorrGaussianLocalDep_three_fourths`,
  `not_ae_abs_multivLocalDep_le_one_volume`, `not_ae_abs_multivLocalDep_le_one_gaussian`,
  `multivLocalDep_eq_of_subtuple_iIndepFun`, `scaledParityTuple`,
  `iIndepFun_leaveOneOut_scaledParityTuple`, `iIndepFun_subtuple_scaledParityTuple`,
  `multivCorr_scaledParityTuple`, `not_iIndepFun_scaledParityTuple`,
  `multivLocalDep_eq_multivCorr_of_condExpAt_eq_integral`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2411_05512

private lemma sum_powerset_split_two_le {n : ℕ} {f : Finset (Fin n) → ℝ}
    (h1 : ∀ i : Fin n, f {i} = 0) : (∑ S : Finset (Fin n), f S) =
      f ∅ + ∑ S ∈ Finset.univ.powerset.filter (fun S ↦ 2 ≤ S.card), f S := by
  rw [← Finset.powerset_univ, ← Finset.sum_filter_add_sum_filter_not Finset.univ.powerset
    (fun S : Finset (Fin n) ↦ 2 ≤ S.card), add_comm]
  congr 1
  have hempty : (∅ : Finset (Fin n)) ∈
      Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ ¬ 2 ≤ S.card) := by simp
  rw [Finset.sum_eq_single ∅]
  · intro S hS hSne
    rw [Finset.mem_filter] at hS
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
    exact h1 i
  · exact fun hnot ↦ (hnot hempty).elim


/-! ### 4. Sharp Repaired Bounds, Equicorrelated Gaussians, and Failure of $|H| \le 1$ -/

section BoundsAndGaussianCounterexample

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Sharp standardized moment-tensor Cauchy–Schwarz bound**: for `2 ≤ n`,
`∀ i, MemLp (X i) n P`, and `∀ i, Var[X i; P] ≠ 0`,
$|H(x_1, \dots, x_n)| \le \sqrt{1 + \sum_{|S| \ge 2} \rho_S^2}$. -/
theorem abs_multivLocalDep_le_sqrt_one_add_sum_sq {n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i : Fin n, MemLp (X i) n P) (hV : ∀ i : Fin n, Var[X i; P] ≠ 0) (x : Fin n → ℝ) :
    |multivLocalDep X P x| ≤
      √(1 + ∑ S ∈ Finset.univ.powerset.filter (fun S ↦ 2 ≤ S.card), multivSubCorr X P S ^ 2) := by
  let φ : Fin n → ℝ := fun i ↦ multivStdResid X P i x
  let D : ℝ := ∏ i : Fin n, √(1 + φ i ^ 2)
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (by positivity)
  have hD_sq : D ^ 2 = ∑ S : Finset (Fin n), (∏ i ∈ Sᶜ, φ i) ^ 2 := by
    dsimp only [D]; rw [← Finset.prod_pow]
    simp_rw [show ∀ i : Fin n, √(1 + φ i ^ 2) ^ 2 = 1 + φ i ^ 2 from
      fun _ ↦ Real.sq_sqrt (by positivity)]
    rw [Finset.prod_add (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ φ i ^ 2) Finset.univ,
      Finset.powerset_univ]
    exact Finset.sum_congr rfl fun S _ ↦ by
      rw [Finset.prod_const_one, one_mul, ← Finset.compl_eq_univ_sdiff, Finset.prod_pow]
  have hXi (i : Fin n) : Integrable (X i) P :=
    (hX i).integrable (by exact_mod_cast (by omega : 1 ≤ n))
  have hcorr_sq : (∑ S : Finset (Fin n), multivSubCorr X P S ^ 2) =
      1 + ∑ S ∈ Finset.univ.powerset.filter (fun S ↦ 2 ≤ S.card), multivSubCorr X P S ^ 2 := by
    rw [sum_powerset_split_two_le
      (fun i ↦ by rw [multivSubCorr_singleton i (hXi i), sq, zero_mul])]; simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun S : Finset (Fin n) ↦ multivSubCorr X P S) (fun S ↦ ∏ i ∈ Sᶜ, φ i)
  rw [hcorr_sq, ← hD_sq] at hcs
  rw [multivLocalDep_eq_sum_univ_div hn hX hV x]
  change |(∑ S : Finset (Fin n), multivSubCorr X P S * (∏ i ∈ Sᶜ, φ i)) / D| ≤ _
  rw [abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos, ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_sq (by positivity : 0 ≤ _ * D)]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hcs

/-- **Sharp $L^n$ Hölder bound on `multivLocalDepNum`**. -/
theorem abs_multivLocalDepNum_le_prod_rpow {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ}
    {P : Measure Ω} [IsFiniteMeasure P] (hX : ∀ i : Fin n, MemLp (X i) n P) (x : Fin n → ℝ) :
    |multivLocalDepNum X P x| ≤
      ∏ i : Fin n,
        (∫ ω, |X i ω - condExpAt (X i) (leaveOneOut X i) P (leaveOneOutPt x i)| ^ n ∂P) ^
          ((1 : ℝ) / n) := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let c : Fin n → ℝ := fun i ↦ condExpAt (X i) (leaveOneOut X i) P (leaveOneOutPt x i)
  let V : Fin n → Ω → ℝ := fun i ω ↦ X i ω - c i
  let U : Fin n → Ω → ℝ := fun i ω ↦ |V i ω|
  have hV_lp (i : Fin n) : MemLp (V i) n P := (hX i).sub (memLp_const (c i))
  have hUn_int (i : Fin n) : Integrable (fun ω ↦ U i ω ^ n) P := by
    simpa only [Real.norm_eq_abs] using (hV_lp i).integrable_norm_pow'
  let J : Fin n → ℝ := fun i ↦ ∫ ω, U i ω ^ n ∂P
  let I : Fin n → ℝ := fun i ↦ (J i) ^ ((1 : ℝ) / n)
  have hJ_nn (i : Fin n) : 0 ≤ J i := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) n
  have habs_le : |multivLocalDepNum X P x| ≤ ∫ ω, (∏ i : Fin n, U i ω) ∂P := by
    rw [multivLocalDepNum_def]
    exact abs_integral_le_integral_abs.trans_eq
      (integral_congr_ae (.of_forall fun ω ↦ Finset.abs_prod Finset.univ (fun i ↦ V i ω)))
  by_cases hzero : ∃ i : Fin n, J i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hUn0 : (fun ω ↦ U i₀ ω ^ n) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ pow_nonneg (abs_nonneg _) n) (hUn_int i₀)).mp hi₀
    have hprod0 : ∫ ω, (∏ i : Fin n, U i ω) ∂P = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hUn0] with ω hω
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) ((pow_eq_zero_iff hn0).mp hω)
    have hI0 : I i₀ = 0 := by
      dsimp only [I]; rw [hi₀, Real.zero_rpow (one_div_ne_zero hn_pos.ne')]
    exact habs_le.trans (by rw [hprod0, Finset.prod_eq_zero (Finset.mem_univ i₀) hI0])
  · push Not at hzero
    have hJ_pos (i : Fin n) : 0 < J i := (hJ_nn i).lt_of_ne' (hzero i)
    have hI_pos (i : Fin n) : 0 < I i := Real.rpow_pos_of_pos (hJ_pos i) _
    have hIn (i : Fin n) : I i ^ n = J i := by
      dsimp only [I]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hJ_pos i).le, one_div_mul_cancel hn_pos.ne',
        Real.rpow_one]
    have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), ((1 : ℝ) / n) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hn_pos.ne']
    have hpt (ω : Ω) : (∏ i : Fin n, U i ω) / (∏ i : Fin n, I i) ≤
        ∑ i : Fin n, ((1 : ℝ) / n) * (U i ω ^ n / J i) := by
      have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin n ↦ (1 : ℝ) / n) (fun i : Fin n ↦ (U i ω / I i) ^ n)
        (fun _ _ ↦ by positivity) hw_sum
        (fun i _ ↦ pow_nonneg (div_nonneg (abs_nonneg _) (hI_pos i).le) n)
      have hlhs : (∏ i : Fin n, ((U i ω / I i) ^ n) ^ ((1 : ℝ) / n)) =
          (∏ i : Fin n, U i ω) / (∏ i : Fin n, I i) := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [← Real.rpow_natCast (U i ω / I i) n,
            ← Real.rpow_mul (div_nonneg (abs_nonneg _) (hI_pos i).le),
            mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      rwa [hlhs, Finset.sum_congr rfl (fun i _ ↦ by rw [div_pow, hIn i] :
        ∀ i ∈ (Finset.univ : Finset (Fin n)),
          ((1 : ℝ) / n) * (U i ω / I i) ^ n = ((1 : ℝ) / n) * (U i ω ^ n / J i))] at hamgm
    have hint_le := integral_mono
      ((integrable_finset_prod_of_memLp (fun i ↦ (hV_lp i).abs) Finset.univ).div_const _)
      (integrable_finsetSum Finset.univ fun i _ ↦ ((hUn_int i).div_const _).const_mul _) hpt
    rw [integral_div, integral_finsetSum Finset.univ
      (fun i _ ↦ ((hUn_int i).div_const _).const_mul _)] at hint_le
    simp_rw [show ∀ i : Fin n, ∫ ω, ((1 : ℝ) / n) * (U i ω ^ n / J i) ∂P = (1 : ℝ) / n from
      fun i ↦ by
        rw [integral_const_mul, integral_div]
        change ((1 : ℝ) / n) * (J i / J i) = (1 : ℝ) / n
        rw [div_self (hJ_pos i).ne', mul_one]] at hint_le
    rw [hw_sum, div_le_one (Finset.prod_pos fun i _ ↦ hI_pos i)] at hint_le
    exact habs_le.trans hint_le

/-- Closed-form local dependence function of `multivariateGaussian 0 (equicorrMatrix n ρ)`
evaluated via `equicorrCondMean`. -/
def equicorrGaussianLocalDep (n : ℕ) (ρ : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ S : Finset (Fin n),
    (∫ v : EuclideanSpace ℝ (Fin n), (∏ j ∈ S, v j)
      ∂multivariateGaussian 0 (equicorrMatrix n ρ)) *
      (∏ j ∈ Sᶜ, (-equicorrCondMean n ρ (leaveOneOutPt x j)))) /
    (∏ i : Fin n, √(1 + (-equicorrCondMean n ρ (leaveOneOutPt x i)) ^ 2))

/-- Definitional unfolding of `equicorrGaussianLocalDep`. -/
theorem equicorrGaussianLocalDep_def (n : ℕ) (ρ : ℝ) (x : Fin n → ℝ) :
    equicorrGaussianLocalDep n ρ x =
      (∑ S : Finset (Fin n),
        (∫ v : EuclideanSpace ℝ (Fin n), (∏ j ∈ S, v j)
          ∂multivariateGaussian 0 (equicorrMatrix n ρ)) *
          (∏ j ∈ Sᶜ, (-equicorrCondMean n ρ (leaveOneOutPt x j)))) /
        (∏ i : Fin n, √(1 + (-equicorrCondMean n ρ (leaveOneOutPt x i)) ^ 2)) := by rfl

/-- Continuity of `equicorrGaussianLocalDep n ρ` on `Fin n → ℝ`. -/
@[fun_prop]
theorem continuous_equicorrGaussianLocalDep (n : ℕ) (ρ : ℝ) :
    Continuous (equicorrGaussianLocalDep n ρ) := by
  rw [show equicorrGaussianLocalDep n ρ = fun x ↦ equicorrGaussianLocalDep n ρ x from rfl]
  simp_rw [equicorrGaussianLocalDep_def]
  have hcm (j : Fin n) : Continuous (fun x : Fin n → ℝ ↦
      -equicorrCondMean n ρ (leaveOneOutPt x j)) :=
    ((continuous_equicorrCondMean n ρ j).comp (continuous_leaveOneOutPt j)).neg
  refine Continuous.div ?_ ?_ fun _ ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  · exact continuous_finsetSum Finset.univ fun S _ ↦
      continuous_const.mul (continuous_finsetProd Sᶜ fun j _ ↦ hcm j)
  · exact continuous_finsetProd Finset.univ fun i _ ↦
      (continuous_const.add ((hcm i).pow 2)).sqrt

/-- Leave-one-out coordinate projection `x ↦ leaveOneOutPt x i` is `QuasiMeasurePreserving` with
respect to `volume`. -/
theorem quasiMeasurePreserving_leaveOneOutPt_volume {n : ℕ} (i : Fin n) :
    QuasiMeasurePreserving (fun x : Fin n → ℝ ↦ leaveOneOutPt x i) volume volume := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hinj : Function.Injective (fun k : Fin m ↦
        (⟨i.succAbove k, Fin.succAbove_ne i k⟩ : {j : Fin (m + 1) // j ≠ i})) :=
      fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h)
    let σ : Fin m ≃ {j : Fin (m + 1) // j ≠ i} := Equiv.ofBijective _
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hinj, by simp [Fintype.card_subtype_compl]⟩)
    have hσ_val (k : Fin m) : (σ k).1 = i.succAbove k := rfl
    let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
    let e₂ := MeasurableEquiv.piCongrLeft (fun _ : {j : Fin (m + 1) // j ≠ i} ↦ ℝ) σ
    have he₁ : MeasurePreserving e₁ volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
    have he₂ : MeasurePreserving e₂ volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : {j : Fin (m + 1) // j ≠ i} ↦ ℝ) σ
    rw [show (fun x : Fin (m + 1) → ℝ ↦ leaveOneOutPt x i) = e₂ ∘ Prod.snd ∘ e₁ by
      ext x j; obtain ⟨k, rfl⟩ := σ.surjective j
      rw [leaveOneOutPt_apply, Function.comp_apply, Function.comp_apply,
        MeasurableEquiv.piCongrLeft_apply_apply]
      simp [e₁, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.removeNth, hσ_val]]
    exact (he₂.quasiMeasurePreserving.comp Measure.quasiMeasurePreserving_snd).comp
      he₁.quasiMeasurePreserving

/-- **Almost-everywhere agreement of `multivLocalDep` with `equicorrGaussianLocalDep`** for
`2 ≤ n` and `0 < ρ < 1`. -/
theorem multivLocalDep_equicorrGaussian_ae_eq {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    multivLocalDep (fun i (v : EuclideanSpace ℝ (Fin n)) ↦ v i)
      (multivariateGaussian 0 (equicorrMatrix n ρ)) =ᵐ[volume] equicorrGaussianLocalDep n ρ := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (equicorrMatrix n ρ)
  let X : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i v ↦ v i
  have hPD : (equicorrMatrix n ρ).PosDef := posDef_equicorrMatrix n hρ₀ hρ₁
  have hX_lp (i : Fin n) : MemLp (X i) n P :=
    memLp_eval_multivariateGaussian 0 (equicorrMatrix n ρ) i (ENNReal.natCast_ne_top n)
  have hmean (i : Fin n) : ∫ v, X i v ∂P = 0 := by
    calc
      ∫ v, X i v ∂P = (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ v, v ∂P) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm IsGaussian.integrable_id
      _ = 0 := by rw [integral_id_multivariateGaussian]; simp
  have hvar (i : Fin n) : Var[X i; P] = 1 := by
    rw [variance_eval_multivariateGaussian_eq 0 hPD.posSemidef i, equicorrMatrix_apply_self]
  have hV_ne (i : Fin n) : Var[X i; P] ≠ 0 := by rw [hvar i]; exact one_ne_zero
  have hcond_ae (i : Fin n) : ∀ᵐ x : Fin n → ℝ ∂volume,
      condExpAt (X i) (leaveOneOut X i) P (leaveOneOutPt x i) =
        equicorrCondMean n ρ (leaveOneOutPt x i) := by
    refine (quasiMeasurePreserving_leaveOneOutPt_volume i).ae_eq_comp ?_
    filter_upwards [condDistrib_integral_equicorrMatrix_ae_eq hρ₀ hρ₁ i] with w hw
    rw [condExpAt_def, equicorrCondMean_apply, funext (leaveOneOut_def X i)]; exact hw
  filter_upwards [ae_all_iff.mpr hcond_ae] with x hx
  rw [multivLocalDep_eq_sum_univ_div hn hX_lp hV_ne x, equicorrGaussianLocalDep_def]
  have hstd (j : Fin n) : multivStdResid X P j x = -equicorrCondMean n ρ (leaveOneOutPt x j) := by
    rw [multivStdResid_def, multivResid_def, hmean j, hx j, hvar j, Real.sqrt_one, zero_sub,
      div_one]
  have hcorr (S : Finset (Fin n)) : multivSubCorr X P S = ∫ v, (∏ j ∈ S, v j) ∂P := by
    rw [multivSubCorr_def,
      Finset.prod_eq_one (fun j _ ↦ by rw [hvar j, Real.sqrt_one] : ∀ j ∈ S, √Var[X j; P] = 1),
      div_one]
    exact integral_congr_ae (.of_forall fun v ↦ Finset.prod_congr rfl fun j _ ↦ by
      rw [hmean j, sub_zero])
  simp_rw [hstd, hcorr]; rfl

/-- Four-variate equicorrelated Gaussian ($\rho = 1 / 2$) $12$-term ratio with `(x 0, x 1, x 3)`
substituted for `(x 0, x 2, x 3)` in the `{0, 2}` summand (as printed on line 1014 of
`arXiv:2411.05512v1`). -/
def argSlipGaussianFour (x : Fin 4 → ℝ) : ℝ :=
  ((∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).erase {0, 2},
      (∫ v : EuclideanSpace ℝ (Fin 4), (∏ j ∈ S, v j)
        ∂multivariateGaussian 0 (equicorrMatrix 4 (1 / 2))) *
        (∏ j ∈ Sᶜ, (-equicorrCondMean 4 (1 / 2) (leaveOneOutPt x j)))) +
    (1 / 2 : ℝ) *
      (-equicorrCondMean 4 (1 / 2) (leaveOneOutPt ![x 0, x 1, x 1, x 3] 1)) *
      (-equicorrCondMean 4 (1 / 2) (leaveOneOutPt x 3))) /
    (∏ i : Fin 4, √(1 + (-equicorrCondMean 4 (1 / 2) (leaveOneOutPt x i)) ^ 2))

/-- Definitional unfolding of `argSlipGaussianFour`. -/
theorem argSlipGaussianFour_def (x : Fin 4 → ℝ) : argSlipGaussianFour x =
    ((∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).erase {0, 2},
        (∫ v : EuclideanSpace ℝ (Fin 4), (∏ j ∈ S, v j)
          ∂multivariateGaussian 0 (equicorrMatrix 4 (1 / 2))) *
          (∏ j ∈ Sᶜ, (-equicorrCondMean 4 (1 / 2) (leaveOneOutPt x j)))) +
      (1 / 2 : ℝ) *
        (-equicorrCondMean 4 (1 / 2) (leaveOneOutPt ![x 0, x 1, x 1, x 3] 1)) *
        (-equicorrCondMean 4 (1 / 2) (leaveOneOutPt x 3))) /
      (∏ i : Fin 4, √(1 + (-equicorrCondMean 4 (1 / 2) (leaveOneOutPt x i)) ^ 2)) := by rfl

/-- **Pointwise $12$-term discrepancy from the line-1014 argument slip** at `![0, 0, 3, 0]`. -/
theorem equicorrGaussianLocalDep_four_half_ne_arg_slip :
    let x : Fin 4 → ℝ := ![0, 0, 3, 0]
    equicorrCondMean 4 (1 / 2) (leaveOneOutPt x 1) = 3 / 4 ∧
      equicorrCondMean 4 (1 / 2) (leaveOneOutPt ![x 0, x 1, x 1, x 3] 1) = 0 ∧
      equicorrGaussianLocalDep 4 (1 / 2) x ≠ argSlipGaussianFour x := by
  intro x
  let φ : Fin 4 → ℝ := fun i ↦ -equicorrCondMean 4 (1 / 2) (leaveOneOutPt x i)
  have hsum1 (w : Fin 4 → ℝ) :
      (∑ j : {j : Fin 4 // j ≠ 1}, leaveOneOutPt w 1 j) = w 0 + w 2 + w 3 := by
    rw [show (Finset.univ : Finset {j : Fin 4 // j ≠ 1}) =
        {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [add_assoc]
  have hcm1 : equicorrCondMean 4 (1 / 2) (leaveOneOutPt x 1) = 3 / 4 := by
    rw [equicorrCondMean_apply, hsum1]; norm_num [x]
  have hcms : equicorrCondMean 4 (1 / 2) (leaveOneOutPt ![x 0, x 1, x 1, x 3] 1) = 0 := by
    rw [equicorrCondMean_apply, hsum1]; norm_num [x]
  refine ⟨hcm1, hcms, fun hbad ↦ ?_⟩
  have hφ3 : φ 3 = -(3 / 4) := by
    dsimp only [φ, x]
    rw [equicorrCondMean_apply, show (Finset.univ : Finset {j : Fin 4 // j ≠ 3}) =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
  have hden_pos : 0 < ∏ i : Fin 4, √(1 + φ i ^ 2) :=
    Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (by positivity)
  have h02_int : (∫ v : EuclideanSpace ℝ (Fin 4), (∏ j ∈ ({0, 2} : Finset (Fin 4)), v j)
      ∂multivariateGaussian 0 (equicorrMatrix 4 (1 / 2))) = 1 / 2 := by
    rw [integral_prod_equicorrMatrix_two_mul (by norm_num) (by norm_num)
      (by decide : ({0, 2} : Finset (Fin 4)).card = 2 * 1)]; norm_num
  have h02_compl : (∏ j ∈ ({0, 2} : Finset (Fin 4))ᶜ, φ j) = φ 1 * φ 3 := by
    rw [show ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} by decide, Finset.prod_pair (by decide)]
  rw [equicorrGaussianLocalDep_def, argSlipGaussianFour_def] at hbad
  change (_ / (∏ i : Fin 4, √(1 + φ i ^ 2))) =
    ((∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).erase {0, 2},
        (∫ v : EuclideanSpace ℝ (Fin 4), (∏ j ∈ S, v j)
          ∂multivariateGaussian 0 (equicorrMatrix 4 (1 / 2))) * (∏ j ∈ Sᶜ, φ j)) +
      (1 / 2 : ℝ) * (-equicorrCondMean 4 (1 / 2) (leaveOneOutPt ![x 0, x 1, x 1, x 3] 1)) * φ 3) /
      (∏ i : Fin 4, √(1 + φ i ^ 2)) at hbad
  have hnum_eq := (div_left_inj₀ hden_pos.ne').mp hbad
  have hφ1 : φ 1 = -(3 / 4) := by dsimp only [φ]; rw [hcm1]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ({0, 2} : Finset (Fin 4))),
    h02_int, h02_compl, hφ1, hcms, hφ3] at hnum_eq
  linarith

/-- **Measure-theoretic refutation of the line-1014 argument slip** under `volume`. -/
theorem not_multivLocalDep_four_half_ae_eq_arg_slip :
    ¬ (multivLocalDep (fun i (v : EuclideanSpace ℝ (Fin 4)) ↦ v i)
        (multivariateGaussian 0 (equicorrMatrix 4 (1 / 2))) =ᵐ[volume] argSlipGaussianFour) := by
  intro hbad
  have heq_ae : equicorrGaussianLocalDep 4 (1 / 2) =ᵐ[volume] argSlipGaussianFour :=
    (multivLocalDep_equicorrGaussian_ae_eq (by decide : 2 ≤ 4)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).symm.trans hbad
  have hcm (j : Fin 4) : Continuous (fun x : Fin 4 → ℝ ↦
      -equicorrCondMean 4 (1 / 2) (leaveOneOutPt x j)) :=
    ((continuous_equicorrCondMean 4 (1 / 2) j).comp (continuous_leaveOneOutPt j)).neg
  have hslip_pt : Continuous (fun x : Fin 4 → ℝ ↦ ![x 0, x 1, x 1, x 3]) := by
    refine continuous_pi fun k ↦ ?_
    fin_cases k
    · simpa using continuous_apply 0
    · simpa using continuous_apply 1
    · simpa using continuous_apply 1
    · simpa using continuous_apply 3
  have hcont_rhs : Continuous argSlipGaussianFour := by
    rw [funext argSlipGaussianFour_def]
    refine Continuous.div ?_ ?_ fun _ ↦
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    · exact (continuous_finsetSum _ fun S _ ↦
        continuous_const.mul (continuous_finsetProd Sᶜ fun j _ ↦ hcm j)).add
        ((continuous_const.mul ((hcm 1).comp hslip_pt)).mul (hcm 3))
    · exact continuous_finsetProd Finset.univ fun i _ ↦
        (continuous_const.add ((hcm i).pow 2)).sqrt
  have hfun := (Continuous.ae_eq_iff_eq volume
    (continuous_equicorrGaussianLocalDep 4 (1 / 2)) hcont_rhs).mp heq_ae
  exact equicorrGaussianLocalDep_four_half_ne_arg_slip.2.2 (congr_fun hfun ![0, 0, 3, 0])

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add]
    cases m with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel] at ih ⊢; linarith

/-- **Universal violation `1 < equicorrGaussianLocalDep n (3 / 4) x₀` for every $n \ge 3$**. -/
theorem one_lt_equicorrGaussianLocalDep_three_fourths {n : ℕ} (hn : 3 ≤ n) :
    1 < equicorrGaussianLocalDep n (3 / 4)
      (fun _ ↦ -(n : ℝ) * (1 + ((n : ℝ) - 2) * (3 / 4)) / (((n : ℝ) - 1) * (3 / 4))) := by
  have hn1 : 1 ≤ n := by omega
  have hn3_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set A : ℝ := 1 + ((n : ℝ) - 2) * (3 / 4) with hA_def
  set B : ℝ := ((n : ℝ) - 1) * (3 / 4) with hB_def
  have hA_pos : 0 < A := by rw [hA_def]; linarith
  have hB_pos : 0 < B := by rw [hB_def]; linarith
  let c : ℝ := -(n : ℝ) * A / B
  let x₀ : Fin n → ℝ := fun _ ↦ c
  change 1 < equicorrGaussianLocalDep n (3 / 4) x₀
  have hφ (i : Fin n) : -equicorrCondMean n (3 / 4) (leaveOneOutPt x₀ i) = (n : ℝ) := by
    have hcard : (Fintype.card {j : Fin n // j ≠ i} : ℝ) = (n : ℝ) - 1 := by
      rw [show Fintype.card {j : Fin n // j ≠ i} = n - 1 by simp [Fintype.card_subtype_compl],
        Nat.cast_sub hn1, Nat.cast_one]
    rw [equicorrCondMean_apply, ← hA_def]
    simp only [leaveOneOutPt_apply, x₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    rw [show (3 / 4 / A) * (((n : ℝ) - 1) * c) = (B / A) * c by rw [hB_def]; ring]
    dsimp only [c]; field_simp [hA_pos.ne', hB_pos.ne']
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (equicorrMatrix n (3 / 4))
  let term : Finset (Fin n) → ℝ := fun S ↦ (∫ v, (∏ j ∈ S, v j) ∂P) * ((n : ℝ) ^ Sᶜ.card)
  have hterm_nn (S : Finset (Fin n)) : 0 ≤ term S :=
    mul_nonneg (integral_prod_equicorrMatrix_nonneg (by norm_num) (by norm_num) S)
      (pow_nonneg hn_pos.le _)
  let Pairs : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hnum_ge : (5 / 4 : ℝ) * (n : ℝ) ^ n ≤ ∑ S : Finset (Fin n), term S := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (insert (∅ : Finset (Fin n)) Pairs)) (fun S _ _ ↦ hterm_nn S)
    rw [Finset.sum_insert (by simp [Pairs])] at hsub
    have hterm_empty : term ∅ = (n : ℝ) ^ n := by dsimp only [term]; simp [P]
    have hterm_pair : ∀ S ∈ Pairs, term S = (3 / 4 : ℝ) * (n : ℝ) ^ (n - 2) := fun S hS ↦ by
      have hScard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
      dsimp only [term]
      rw [integral_prod_equicorrMatrix_two_mul (by norm_num) (by norm_num)
        (by omega : S.card = 2 * 1), Finset.card_compl, Fintype.card_fin, hScard]; norm_num
    have hPairs_card : (Pairs.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hc : Pairs.card = n.choose 2 := by simp [Pairs]
      have h2 := congrArg (Nat.cast (R := ℝ)) (two_mul_choose_two n)
      rw [Nat.cast_mul, Nat.cast_ofNat, ← hc, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one] at h2
      linarith
    have hpairs_sum : ∑ S ∈ Pairs, term S =
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * ((3 / 4 : ℝ) * (n : ℝ) ^ (n - 2)) := by
      rw [Finset.sum_congr rfl hterm_pair, Finset.sum_const, nsmul_eq_mul, hPairs_card]
    have hpown : (n : ℝ) ^ n = (n : ℝ) ^ (n - 2) * (n : ℝ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ n)]
    have hpairs_ge : (1 / 4 : ℝ) * (n : ℝ) ^ n ≤ ∑ S ∈ Pairs, term S := by
      rw [hpairs_sum, hpown]
      nlinarith [show 2 * (n : ℝ) ≤ 3 * ((n : ℝ) - 1) by linarith,
        show 0 ≤ (1 / 8 : ℝ) * (n : ℝ) * (n : ℝ) ^ (n - 2) by positivity]
    linarith
  have hden_lt : (∏ _i : Fin n, √(1 + (n : ℝ) ^ 2)) < (5 / 4 : ℝ) * (n : ℝ) ^ n := by
    let D := ∏ _i : Fin n, √(1 + (n : ℝ) ^ 2)
    have hD_pos : 0 < D := Finset.prod_pos fun _ _ ↦ Real.sqrt_pos.mpr (by positivity)
    have hD_sq : D ^ 2 = ((n : ℝ) ^ n) ^ 2 * (1 + 1 / (n : ℝ) ^ 2) ^ n := by
      dsimp only [D]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm n 2,
        pow_mul, Real.sq_sqrt (by positivity),
        show 1 + (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * (1 + 1 / (n : ℝ) ^ 2) by
          field_simp [hn_pos.ne']; ring,
        mul_pow, pow_right_comm]
    have hprod_le_one : (1 + 1 / (n : ℝ) ^ 2) * (1 - 1 / (3 * (n : ℝ))) ≤ 1 := by
      have hd : 1 - (1 + 1 / (n : ℝ) ^ 2) * (1 - 1 / (3 * (n : ℝ))) =
          ((n : ℝ) * ((n : ℝ) - 3) + 1) / (3 * (n : ℝ) ^ 3) := by field_simp [hn_pos.ne']; ring
      linarith [show 0 ≤ ((n : ℝ) * ((n : ℝ) - 3) + 1) / (3 * (n : ℝ) ^ 3) from
        div_nonneg (by nlinarith) (by positivity)]
    have hpow_prod_le_one : (1 + 1 / (n : ℝ) ^ 2) ^ n * (1 - 1 / (3 * (n : ℝ))) ^ n ≤ 1 := by
      have h1_nn : 0 ≤ 1 - 1 / (3 * (n : ℝ)) :=
        sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
      rw [← mul_pow]; exact pow_le_one₀ (mul_nonneg (by positivity) h1_nn) hprod_le_one
    have hbernoulli : (2 / 3 : ℝ) ≤ (1 - 1 / (3 * (n : ℝ))) ^ n := by
      have ha : (-2 : ℝ) ≤ -(1 / (3 * (n : ℝ))) := by
        have : 1 / (3 * (n : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      have hb := one_add_mul_le_pow ha n
      rwa [show 1 + (n : ℝ) * -(1 / (3 * (n : ℝ))) = 2 / 3 by field_simp [hn_pos.ne']; ring,
        show 1 + -(1 / (3 * (n : ℝ))) = 1 - 1 / (3 * (n : ℝ)) by ring] at hb
    have hexp_le : (1 + 1 / (n : ℝ) ^ 2) ^ n ≤ 3 / 2 := by
      nlinarith [show 0 ≤ (1 + 1 / (n : ℝ) ^ 2) ^ n by positivity]
    have hD_sq_lt : D ^ 2 < ((5 / 4 : ℝ) * (n : ℝ) ^ n) ^ 2 := by
      rw [hD_sq, mul_pow]; nlinarith [sq_pos_of_pos (pow_pos hn_pos n)]
    exact (sq_lt_sq₀ hD_pos.le (by positivity)).mp hD_sq_lt
  rw [equicorrGaussianLocalDep_def]; simp_rw [hφ]
  rw [Finset.sum_congr rfl (fun S _ ↦ by rw [Finset.prod_const] :
      ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
        (∫ v, (∏ j ∈ S, v j) ∂P) * (∏ _j ∈ Sᶜ, (n : ℝ)) = term S),
    one_lt_div (Finset.prod_pos fun _ _ ↦ Real.sqrt_pos.mpr (by positivity))]
  exact hden_lt.trans_le hnum_ge

/-- **Failure of `|H(x_1, ..., x_n)| ≤ 1` under Lebesgue measure for every $n \ge 3$**. -/
theorem not_ae_abs_multivLocalDep_le_one_volume {n : ℕ} (hn : 3 ≤ n) :
    ¬ (∀ᵐ x ∂(volume : Measure (Fin n → ℝ)),
      |multivLocalDep (fun i (v : EuclideanSpace ℝ (Fin n)) ↦ v i)
        (multivariateGaussian 0 (equicorrMatrix n (3 / 4))) x| ≤ 1) := by
  intro hbad
  have hae_eq := multivLocalDep_equicorrGaussian_ae_eq (by omega : 2 ≤ n)
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
  have hae_le : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)),
      |equicorrGaussianLocalDep n (3 / 4) x| ≤ 1 := by
    filter_upwards [hbad, hae_eq] with x hx heq; rwa [← heq]
  have hU_pos : (volume : Measure (Fin n → ℝ))
      {x | 1 < equicorrGaussianLocalDep n (3 / 4) x} ≠ 0 :=
    (isOpen_Ioi.preimage (continuous_equicorrGaussianLocalDep n (3 / 4))).measure_ne_zero volume
      ⟨_, one_lt_equicorrGaussianLocalDep_three_fourths hn⟩
  exact hU_pos (measure_mono_null (fun x (hx : 1 < equicorrGaussianLocalDep n (3 / 4) x) ↦
    not_le.mpr (hx.trans_le (le_abs_self _))) (ae_iff.mp hae_le))

/-- **Failure of `|H(x_1, ..., x_n)| ≤ 1` under the joint Gaussian law for every $n \ge 3$**. -/
theorem not_ae_abs_multivLocalDep_le_one_gaussian {n : ℕ} (hn : 3 ≤ n) :
    ¬ (∀ᵐ v ∂multivariateGaussian 0 (equicorrMatrix n (3 / 4)),
      |multivLocalDep (fun i (u : EuclideanSpace ℝ (Fin n)) ↦ u i)
        (multivariateGaussian 0 (equicorrMatrix n (3 / 4))) (fun i ↦ v i)| ≤ 1) := by
  intro hbad
  let S := equicorrMatrix n (3 / 4)
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
  have hPD : S.PosDef := posDef_equicorrMatrix n (by norm_num) (by norm_num)
  let ψ : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hψ_vol : MeasurePreserving ψ volume volume := PiLp.volume_preserving_ofLp (Fin n)
  have hP_map : P.map ψ = (volume : Measure (Fin n → ℝ)).withDensity fun x ↦
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 S (ψ.symm x)) := by
    dsimp only [P]
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hPD 0,
      MeasurableEquiv.map_withDensity ψ volume (TauCeti.Probability.multivariateGaussianPDF 0 S),
      hψ_vol.map_eq]
    exact withDensity_congr_ae (.of_forall fun x ↦
      congrFun (TauCeti.Probability.multivariateGaussianPDF_def 0 S) (ψ.symm x))
  have hmap_ac_vol : P.map ψ ≪ (volume : Measure (Fin n → ℝ)) :=
    hP_map ▸ withDensity_absolutelyContinuous _ _
  have hvol_ac_map : (volume : Measure (Fin n → ℝ)) ≪ P.map ψ :=
    hP_map ▸ MeasureTheory.absolutelyContinuous_withDensity_ofReal
      ((TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S).comp
        ψ.symm.measurable).aemeasurable
      (.of_forall fun _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos hPD.det_pos 0 _)
  have hae_vol := multivLocalDep_equicorrGaussian_ae_eq (by omega : 2 ≤ n)
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
  have hmp_P : MeasurePreserving ψ P (P.map ψ) := ⟨ψ.measurable, rfl⟩
  have hae_gauss_le : ∀ᵐ v ∂P, |equicorrGaussianLocalDep n (3 / 4) (ψ v)| ≤ 1 := by
    filter_upwards [hbad, hmp_P.quasiMeasurePreserving.ae_eq_comp (hmap_ac_vol.ae_eq hae_vol)]
      with v hv heq
    change |equicorrGaussianLocalDep n (3 / 4) (fun i ↦ v i)| ≤ 1
    change multivLocalDep (fun i u ↦ u i) P (fun i ↦ v i) =
      equicorrGaussianLocalDep n (3 / 4) (fun i ↦ v i) at heq
    rwa [← heq]
  have hae_map_le : ∀ᵐ x ∂P.map ψ, |equicorrGaussianLocalDep n (3 / 4) x| ≤ 1 :=
    (ae_map_iff ψ.measurable.aemeasurable (isClosed_Iic.measurableSet.preimage
      (continuous_equicorrGaussianLocalDep n (3 / 4)).abs.measurable)).mpr hae_gauss_le
  refine not_ae_abs_multivLocalDep_le_one_volume hn ?_
  filter_upwards [ae_iff.mpr (hvol_ac_map (ae_iff.mp hae_map_le)), hae_vol] with x hx heq
  rwa [heq]

end BoundsAndGaussianCounterexample

/-! ### 5. $(n - 1)$-wise Independence, Rademacher Parity Tuples, and Stationary Points -/

section SubtupleIndependenceAndStationary

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Simplification of `multivLocalDep` under $(n - 1)$-wise independence**. -/
theorem multivLocalDep_eq_of_subtuple_iIndepFun {n : ℕ} (hn : 3 ≤ n)
    {X : Fin n → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i : Fin n, MemLp (X i) n P) (hV : ∀ i : Fin n, Var[X i; P] ≠ 0)
    (hind : ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ n - 1 →
      iIndepFun (fun j : S ↦ X j.1) P) (x : Fin n → ℝ) :
    multivLocalDep X P x =
      (multivCorr X P + ∏ i : Fin n, multivStdResid X P i x) /
        (∏ i : Fin n, √(1 + multivStdResid X P i x ^ 2)) := by
  have hn2 : 2 ≤ n := by omega
  have hXi (i : Fin n) : Integrable (X i) P :=
    (hX i).integrable (by exact_mod_cast (by omega : 1 ≤ n))
  rw [multivLocalDep_eq_stdResid_div hn2 hX hV x, add_comm]; congr 2
  have huniv_mem : (Finset.univ : Finset (Fin n)) ∈
      Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ 2 ≤ S.card) := by
    simp [Fintype.card_fin, hn2]
  rw [Finset.sum_eq_single Finset.univ]
  · rw [Finset.compl_univ, Finset.prod_empty, mul_one, multivCorr_def]
  · intro S hS hSne
    rw [Finset.mem_filter] at hS
    have hlt : S.card < n := by
      simpa [Fintype.card_fin] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSne)
    rw [multivSubCorr_eq_zero_of_iIndepFun_subtype (Finset.card_pos.mp (by omega))
      (hind S hS.2 (by omega)) (fun j _ ↦ hXi j), zero_mul]
  · exact fun hnot ↦ (hnot huniv_mem).elim

/-- **Scaled Rademacher parity tuple** on `Fin (n - 1) → Bool`. -/
def scaledParityTuple (n : ℕ) (σ : ℝ) (i : Fin n) (ω : Fin (n - 1) → Bool) : ℝ :=
  if h : i.1 < n - 1 then σ * ProbabilityTheory.rademacherBool (ω ⟨i.1, h⟩)
  else σ * ∏ j : Fin (n - 1), ProbabilityTheory.rademacherBool (ω j)

/-- Definitional unfolding of `scaledParityTuple`. -/
theorem scaledParityTuple_def (n : ℕ) (σ : ℝ) (i : Fin n) (ω : Fin (n - 1) → Bool) :
    scaledParityTuple n σ i ω =
      if h : i.1 < n - 1 then σ * ProbabilityTheory.rademacherBool (ω ⟨i.1, h⟩)
      else σ * ∏ j : Fin (n - 1), ProbabilityTheory.rademacherBool (ω j) := by rfl

/-- Pointwise evaluation of `scaledParityTuple`. -/
@[simp, grind =]
theorem scaledParityTuple_apply (n : ℕ) (σ : ℝ) (i : Fin n) (ω : Fin (n - 1) → Bool) :
    scaledParityTuple n σ i ω =
      if h : i.1 < n - 1 then σ * ProbabilityTheory.rademacherBool (ω ⟨i.1, h⟩)
      else σ * ∏ j : Fin (n - 1), ProbabilityTheory.rademacherBool (ω j) := by rfl

/-- Measurability of `scaledParityTuple n σ i` on `Fin (n - 1) → Bool`. -/
@[fun_prop]
theorem measurable_scaledParityTuple (n : ℕ) (σ : ℝ) (i : Fin n) :
    Measurable (scaledParityTuple n σ i) := Measurable.of_discrete

/-- Every coordinate of `scaledParityTuple n σ` belongs to $L^p$ for all `p`. -/
theorem memLp_scaledParityTuple (n : ℕ) (σ : ℝ) (i : Fin n) (p : ℝ≥0∞) :
    MemLp (scaledParityTuple n σ i) p
      (Measure.pi (fun _ : Fin (n - 1) ↦ ProbabilityTheory.fairBoolMeasure)) := by
  refine MemLp.of_bound (measurable_scaledParityTuple n σ i).aestronglyMeasurable |σ|
    (.of_forall fun ω ↦ ?_)
  have hr_abs (b : Bool) : |ProbabilityTheory.rademacherBool b| = 1 := by cases b <;> simp
  rw [Real.norm_eq_abs, scaledParityTuple_apply]; split_ifs
  · rw [abs_mul, hr_abs, mul_one]
  · rw [abs_mul, Finset.abs_prod, Finset.prod_eq_one (fun j _ ↦ hr_abs (ω j)), mul_one]

private lemma rademacherBool_sq (b : Bool) : ProbabilityTheory.rademacherBool b ^ 2 = 1 := by
  cases b <;> simp

private lemma rademacherBool_injective : Function.Injective ProbabilityTheory.rademacherBool
  | false, false, _ => rfl
  | true, true, _ => rfl
  | false, true, h => absurd (by simpa using h : (-1 : ℝ) = 1) (by norm_num)
  | true, false, h => absurd (by simpa using h : (1 : ℝ) = -1) (by norm_num)

private def parityBool {m : ℕ} (ω : Fin m → Bool) : Bool :=
  decide (∏ j : Fin m, ProbabilityTheory.rademacherBool (ω j) = 1)

private lemma rademacherBool_parityBool {m : ℕ} (ω : Fin m → Bool) :
    ProbabilityTheory.rademacherBool (parityBool ω) =
      ∏ j : Fin m, ProbabilityTheory.rademacherBool (ω j) := by
  have hsq : (∏ j : Fin m, ProbabilityTheory.rademacherBool (ω j)) ^ 2 = 1 := by
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun j _ ↦ rademacherBool_sq (ω j)
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · simp [parityBool, h1]
  · simp [parityBool, hm1, (by norm_num : (-1 : ℝ) ≠ 1)]

private lemma involutive_update_parityBool {m : ℕ} (k₀ : Fin m) :
    Function.Involutive (fun ω : Fin m → Bool ↦ Function.update ω k₀ (parityBool ω)) := by
  intro ω; ext j; by_cases hj : j = k₀
  · subst hj; simp only [Function.update_self]; apply rademacherBool_injective
    rw [rademacherBool_parityBool,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
      rademacherBool_parityBool,
      Finset.prod_congr rfl (fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)] :
        ∀ k ∈ Finset.univ.erase j,
          ProbabilityTheory.rademacherBool (Function.update ω j (parityBool ω) k) =
            ProbabilityTheory.rademacherBool (ω k)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      mul_assoc, ← sq, ← Finset.prod_pow,
      Finset.prod_eq_one (fun k _ ↦ rademacherBool_sq (ω k)), mul_one]
  · simp [hj]

private def swapParityEquiv {m : ℕ} (k₀ : Fin m) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun ω := Function.update ω k₀ (parityBool ω)
  invFun ω := Function.update ω k₀ (parityBool ω)
  left_inv := involutive_update_parityBool k₀
  right_inv := involutive_update_parityBool k₀

private lemma pi_fairBoolMeasure_singleton {m : ℕ} (ω : Fin m → Bool) :
    (Measure.pi (fun _ : Fin m ↦ ProbabilityTheory.fairBoolMeasure)) {ω} = (2⁻¹ : ℝ≥0∞) ^ m := by
  have hb (b : Bool) : ProbabilityTheory.fairBoolMeasure {b} = (2⁻¹ : ℝ≥0∞) := by
    rw [ProbabilityTheory.fairBoolMeasure_def]; cases b <;> simp
  rw [show ({ω} : Set (Fin m → Bool)) = Set.univ.pi fun j ↦ {ω j} by ext ω'; simp [funext_iff],
    Measure.pi_pi]; simp [hb]

private lemma measurePreserving_equiv_pi_fairBoolMeasure {m : ℕ}
    (e : (Fin m → Bool) ≃ (Fin m → Bool)) :
    MeasurePreserving e (Measure.pi (fun _ : Fin m ↦ ProbabilityTheory.fairBoolMeasure))
      (Measure.pi (fun _ : Fin m ↦ ProbabilityTheory.fairBoolMeasure)) := by
  refine ⟨Measurable.of_discrete, Measure.ext_of_singleton fun ω ↦ ?_⟩
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    show e ⁻¹' {ω} = {e.symm ω} by ext ω'; simp [e.eq_symm_apply],
    pi_fairBoolMeasure_singleton, pi_fairBoolMeasure_singleton]

/-- Every coordinate of `scaledParityTuple n σ` has mean `0` for `2 ≤ n`. -/
theorem integral_scaledParityTuple {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) (i : Fin n) :
    ∫ ω, scaledParityTuple n σ i ω
      ∂Measure.pi (fun _ : Fin (n - 1) ↦ ProbabilityTheory.fairBoolMeasure) = 0 := by
  let P := Measure.pi (fun _ : Fin (n - 1) ↦ ProbabilityTheory.fairBoolMeasure)
  have heval (k : Fin (n - 1)) : ∫ ω, ProbabilityTheory.rademacherBool (ω k) ∂P = 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin (n - 1) ↦ ProbabilityTheory.fairBoolMeasure) k
    rw [← integral_map (measurable_pi_apply k).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, hmp.map_eq,
      ProbabilityTheory.integral_rademacherBool]
  by_cases h : i.1 < n - 1
  · simp only [scaledParityTuple_apply, h, ↓reduceDIte]
    rw [integral_const_mul, heval ⟨i.1, h⟩, mul_zero]
  · simp only [scaledParityTuple_apply, h, ↓reduceDIte]
    have hind : iIndepFun (fun j (ω : Fin (n - 1) → Bool) ↦
        ProbabilityTheory.rademacherBool (ω j)) P :=
      iIndepFun_pi (X := fun (_ : Fin (n - 1)) ↦ ProbabilityTheory.rademacherBool)
        fun _ ↦ Measurable.of_discrete.aemeasurable
    rw [integral_const_mul,
      hind.integral_fun_prod_eq_prod_integral (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable),
      Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (n - 1))) (heval _), mul_zero]

/-- Every coordinate of `scaledParityTuple n σ` has variance `σ ^ 2` for `2 ≤ n`. -/
theorem variance_scaledParityTuple {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) (i : Fin n) :
    Var[scaledParityTuple n σ i;
      Measure.pi (fun _ : Fin (n - 1) ↦ ProbabilityTheory.fairBoolMeasure)] = σ ^ 2 := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, integral_scaledParityTuple hn σ i]
  have hsq (ω : Fin (n - 1) → Bool) : (scaledParityTuple n σ i ω - 0) ^ 2 = σ ^ 2 := by
    rw [sub_zero, scaledParityTuple_apply]; split_ifs
    · rw [mul_pow, rademacherBool_sq, mul_one]
    · rw [mul_pow, ← Finset.prod_pow, Finset.prod_eq_one (fun j _ ↦ rademacherBool_sq (ω j)),
        mul_one]
  simp_rw [hsq]; rw [integral_const, probReal_univ, one_smul]

/-- For `2 ≤ n` and `0 < σ`, every coordinate of `scaledParityTuple n σ` has nonzero variance. -/
theorem variance_scaledParityTuple_ne_zero {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    (i : Fin n) : Var[scaledParityTuple n σ i;
      Measure.pi (fun _ : Fin (n - 1) ↦ ProbabilityTheory.fairBoolMeasure)] ≠ 0 := by
  rw [variance_scaledParityTuple hn σ i]; exact (sq_pos_of_pos hσ).ne'

/-- **Mutual independence of every `(n - 1)`-coordinate leave-one-out subtuple of
`scaledParityTuple`**. -/
theorem iIndepFun_leaveOneOut_scaledParityTuple (n : ℕ) (σ : ℝ) (i₀ : Fin n) :
    iIndepFun (fun j : {j : Fin n // j ≠ i₀} ↦ scaledParityTuple n σ j.1)
      (Measure.pi (fun _ : Fin (n - 1) ↦ ProbabilityTheory.fairBoolMeasure)) := by
  let P := Measure.pi (fun _ : Fin (n - 1) ↦ ProbabilityTheory.fairBoolMeasure)
  have hbase : iIndepFun (fun k (ω : Fin (n - 1) → Bool) ↦
      σ * ProbabilityTheory.rademacherBool (ω k)) P :=
    iIndepFun_pi (X := fun (_ : Fin (n - 1)) (b : Bool) ↦ σ * ProbabilityTheory.rademacherBool b)
      fun _ ↦ Measurable.of_discrete.aemeasurable
  by_cases hi₀ : i₀.1 < n - 1
  · let k₀ : Fin (n - 1) := ⟨i₀.1, hi₀⟩
    let Φ := swapParityEquiv k₀
    have hmp : MeasurePreserving Φ P P := measurePreserving_equiv_pi_fairBoolMeasure Φ
    let idx : {j : Fin n // j ≠ i₀} → Fin (n - 1) :=
      fun j ↦ if hj : j.1 < n - 1 then ⟨j.1, hj⟩ else k₀
    have hidx_inj : Function.Injective idx := by
      intro j₁ j₂ heq; dsimp only [idx] at heq; split_ifs at heq with h₁ h₂
      · exact Subtype.ext (Fin.ext (congrArg (fun u : Fin (n - 1) ↦ u.1) heq))
      · exact (j₁.2 (Fin.ext (congrArg (fun u : Fin (n - 1) ↦ u.1) heq))).elim
      · exact (j₂.2 (Fin.ext (congrArg (fun u : Fin (n - 1) ↦ u.1) heq).symm)).elim
      · exact Subtype.ext (Fin.ext (by omega))
    have hident (j : {j : Fin n // j ≠ i₀}) (ω : Fin (n - 1) → Bool) :
        scaledParityTuple n σ j.1 (Φ ω) = σ * ProbabilityTheory.rademacherBool (ω (idx j)) := by
      rw [scaledParityTuple_apply]; dsimp only [idx]; split_ifs with hj
      · have hne : (⟨j.1.1, hj⟩ : Fin (n - 1)) ≠ k₀ := fun h ↦
          j.2 (Fin.ext (congrArg (fun u : Fin (n - 1) ↦ u.1) h))
        change σ * ProbabilityTheory.rademacherBool (Function.update ω k₀ (parityBool ω)
          ⟨j.1.1, hj⟩) = _
        rw [Function.update_of_ne hne]
      · rw [← rademacherBool_parityBool (Φ ω)]
        have h := congr_fun (Φ.apply_symm_apply ω) k₀
        change Function.update (Φ ω) k₀ (parityBool (Φ ω)) k₀ = ω k₀ at h
        rw [Function.update_self] at h; rw [h]
    change iIndepFun (fun j : {j : Fin n // j ≠ i₀} ↦ scaledParityTuple n σ j.1) P
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun _ ↦ Measurable.of_discrete.aemeasurable)]
    have hpre_eq := (iIndepFun_iff_map_fun_eq_pi_map
      (fun _ ↦ Measurable.of_discrete.aemeasurable)).mp (hbase.precomp hidx_inj)
    have hmap_lhs : P.map (fun ω (j : {j : Fin n // j ≠ i₀}) ↦ scaledParityTuple n σ j.1 ω) =
        P.map (fun ω j ↦ σ * ProbabilityTheory.rademacherBool (ω (idx j))) := by
      conv_lhs => rw [← hmp.map_eq, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1; ext ω j; exact hident j ω
    have hmap_coord (j : {j : Fin n // j ≠ i₀}) : P.map (scaledParityTuple n σ j.1) =
        P.map (fun ω ↦ σ * ProbabilityTheory.rademacherBool (ω (idx j))) := by
      conv_lhs => rw [← hmp.map_eq, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1; ext ω; exact hident j ω
    rw [hmap_lhs, hpre_eq]; congr 1; funext j; exact (hmap_coord j).symm
  · have hj_lt (j : {j : Fin n // j ≠ i₀}) : j.1.1 < n - 1 := by
      have hne : j.1.1 ≠ n - 1 := fun h ↦ j.2 (Fin.ext (by omega)); omega
    let idx : {j : Fin n // j ≠ i₀} → Fin (n - 1) := fun j ↦ ⟨j.1.1, hj_lt j⟩
    have hidx_inj : Function.Injective idx := fun _ _ h ↦
      Subtype.ext (Fin.ext (congrArg (fun u : Fin (n - 1) ↦ u.1) h))
    exact (hbase.precomp hidx_inj).congr (fun j ↦ .of_forall fun ω ↦ by
      rw [scaledParityTuple_apply]; split_ifs with h; exacts [rfl, (h (hj_lt j)).elim])

/-- **`(n - 1)`-wise mutual independence of `scaledParityTuple`** for `2 ≤ S.card ≤ n - 1`. -/
theorem iIndepFun_subtuple_scaledParityTuple {n : ℕ} (S : Finset (Fin n))
    (hS2 : 2 ≤ S.card) (hSn1 : S.card ≤ n - 1) (σ : ℝ) :
    iIndepFun (fun j : S ↦ scaledParityTuple n σ j.1)
      (Measure.pi (fun _ : Fin (n - 1) ↦ ProbabilityTheory.fairBoolMeasure)) := by
  obtain ⟨s₀, _⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt s₀.isLt)
  have hlt : S.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨i₀, _, hi₀S⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let emb : S → {j : Fin n // j ≠ i₀} := fun j ↦ ⟨j.1, fun h ↦ hi₀S (h ▸ j.2)⟩
  have hemb : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (congrArg (fun u : {j : Fin n // j ≠ i₀} ↦ u.1) h)
  exact (iIndepFun_leaveOneOut_scaledParityTuple n σ i₀).precomp hemb

/-- Full $n$-way product expectation of `scaledParityTuple n σ` equals `σ ^ n` for `1 ≤ n`. -/
theorem integral_prod_scaledParityTuple {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    (∫ ω, (∏ i : Fin n, scaledParityTuple n σ i ω)
      ∂Measure.pi (fun _ : Fin (n - 1) ↦ ProbabilityTheory.fairBoolMeasure)) = σ ^ n := by
  have hpt (ω : Fin (n - 1) → Bool) : (∏ i : Fin n, scaledParityTuple n σ i ω) = σ ^ n := by
    let last : Fin n := ⟨n - 1, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
    have hlast : scaledParityTuple n σ last ω =
        σ * ∏ j : Fin (n - 1), ProbabilityTheory.rademacherBool (ω j) := by
      rw [scaledParityTuple_apply]; split_ifs with h
      · dsimp only [last] at h; omega
      · rfl
    let e : Fin (n - 1) ≃ {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)).erase last} :=
      { toFun := fun j ↦ ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr
          ⟨fun h ↦ j.isLt.ne (congrArg Fin.val h), Finset.mem_univ _⟩⟩
        invFun := fun i ↦ ⟨i.1.1, by
          have hne : i.1.1 ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp i.2).1 (Fin.ext h); omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have herase : (∏ i ∈ Finset.univ.erase last, scaledParityTuple n σ i ω) =
        σ ^ (n - 1) * ∏ j : Fin (n - 1), ProbabilityTheory.rademacherBool (ω j) := by
      rw [← Finset.prod_coe_sort, ← Equiv.prod_comp e]
      simp_rw [show ∀ j : Fin (n - 1), scaledParityTuple n σ (e j).1 ω =
          σ * ProbabilityTheory.rademacherBool (ω j) from fun j ↦ by
        rw [scaledParityTuple_apply]; split_ifs with h; exacts [rfl, (h j.isLt).elim]]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hlast, herase,
      show (σ * ∏ j : Fin (n - 1), ProbabilityTheory.rademacherBool (ω j)) *
          (σ ^ (n - 1) * ∏ j : Fin (n - 1), ProbabilityTheory.rademacherBool (ω j)) =
        (σ * σ ^ (n - 1)) * (∏ j : Fin (n - 1), ProbabilityTheory.rademacherBool (ω j)) ^ 2 by ring,
      ← Finset.prod_pow, Finset.prod_eq_one (fun j _ ↦ rademacherBool_sq (ω j)), mul_one,
      ← pow_succ', show n - 1 + 1 = n by omega]
  simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]

/-- For `3 ≤ n` and `0 < σ`, `multivCorr` of `scaledParityTuple n σ` equals `1`. -/
theorem multivCorr_scaledParityTuple {n : ℕ} (hn : 3 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    multivCorr (scaledParityTuple n σ)
      (Measure.pi (fun _ : Fin (n - 1) ↦ ProbabilityTheory.fairBoolMeasure)) = 1 := by
  have hn2 : 2 ≤ n := by omega
  rw [multivCorr_def, multivSubCorr_def]
  simp_rw [integral_scaledParityTuple hn2 σ, sub_zero, variance_scaledParityTuple hn2 σ,
    Real.sqrt_sq hσ.le]
  rw [integral_prod_scaledParityTuple (by omega : 1 ≤ n) σ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, div_self (pow_ne_zero n hσ.ne')]

/-- For `3 ≤ n` and `0 < σ`, `scaledParityTuple n σ` is not mutually `n`-wise independent. -/
theorem not_iIndepFun_scaledParityTuple {n : ℕ} (hn : 3 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    ¬ iIndepFun (scaledParityTuple n σ)
      (Measure.pi (fun _ : Fin (n - 1) ↦ ProbabilityTheory.fairBoolMeasure)) := by
  intro hind
  have h0 := multivSubCorr_eq_zero_of_iIndepFun_subtype
    (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
    (hind.precomp Subtype.val_injective)
    (fun j _ ↦ (memLp_scaledParityTuple n σ j 1).integrable le_rfl)
  rw [← multivCorr_def, multivCorr_scaledParityTuple hn hσ] at h0
  exact one_ne_zero h0

/-- The atom `{fun _ ↦ 2}` has positive product-marginal probability under `scaledParityTuple n 2`.
-/
theorem multivParityAtom_pos (n : ℕ) :
    (Measure.pi fun i : Fin n ↦
      (Measure.pi (fun _ : Fin (n - 1) ↦ ProbabilityTheory.fairBoolMeasure)).map
        (scaledParityTuple n 2 i)) {fun _ ↦ (2 : ℝ)} ≠ 0 := by
  let P := Measure.pi (fun _ : Fin (n - 1) ↦ ProbabilityTheory.fairBoolMeasure)
  rw [show ({fun _ : Fin n ↦ (2 : ℝ)} : Set (Fin n → ℝ)) = Set.univ.pi fun _ ↦ {2} by
    ext x; simp [funext_iff], Measure.pi_pi]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  rw [Measure.map_apply (measurable_scaledParityTuple n 2 i) (measurableSet_singleton 2)]
  have hmem : (fun _ : Fin (n - 1) ↦ true) ∈ scaledParityTuple n 2 i ⁻¹' {2} := by
    change scaledParityTuple n 2 i (fun _ ↦ true) = 2
    rw [scaledParityTuple_apply]; split_ifs <;> simp
  have hle : P {fun _ : Fin (n - 1) ↦ true} ≤ P (scaledParityTuple n 2 i ⁻¹' {2}) :=
    measure_mono (Set.singleton_subset_iff.mpr hmem)
  rw [pi_fairBoolMeasure_singleton] at hle
  exact ((ENNReal.pow_pos (by simp) (n - 1)).trans_le hle).ne'

/-- **Counterexample to the unnormalized line-1054 formula for every $n \ge 3$**. -/
theorem multivLocalDep_scaledParityTuple_two_ne_unnormalized {n : ℕ} (hn : 3 ≤ n) :
    let P := Measure.pi (fun _ : Fin (n - 1) ↦ ProbabilityTheory.fairBoolMeasure)
    let X := scaledParityTuple n 2
    let x : Fin n → ℝ := fun _ ↦ 2
    multivLocalDep X P x ≠
      ((∫ ω, (∏ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)) ∂P) +
        ∏ i : Fin n, multivStdResid X P i x) /
        (∏ i : Fin n, √(1 + multivStdResid X P i x ^ 2)) := by
  intro P X x hbad
  have hn2 : 2 ≤ n := by omega
  have hσ : (0 : ℝ) < 2 := by norm_num
  have htrue := multivLocalDep_eq_of_subtuple_iIndepFun hn
    (fun i ↦ memLp_scaledParityTuple n 2 i n)
    (fun i ↦ variance_scaledParityTuple_ne_zero hn2 hσ i)
    (fun S hS2 hSn1 ↦ iIndepFun_subtuple_scaledParityTuple S hS2 hSn1 2) x
  rw [htrue, multivCorr_scaledParityTuple hn hσ] at hbad
  have hden_pos : 0 < ∏ i : Fin n, √(1 + multivStdResid X P i x ^ 2) :=
    Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (by positivity)
  have hraw : (∫ ω, (∏ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)) ∂P) = (2 : ℝ) ^ n := by
    dsimp only [X, P]; simp_rw [integral_scaledParityTuple hn2 2, sub_zero]
    exact integral_prod_scaledParityTuple (by omega : 1 ≤ n) 2
  rw [hraw] at hbad
  have hnum := (div_left_inj₀ hden_pos.ne').mp hbad
  have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ n :=
    (show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hn
  linarith

/-- **Stationary-point recovery of `multivCorr`** when
$\mathbb{E}[X_i \mid X_{\ne i} = x_{\ne i}] = \mathbb{E}[X_i]$ for all $i$. -/
theorem multivLocalDep_eq_multivCorr_of_condExpAt_eq_integral {n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i : Fin n, MemLp (X i) n P) (hV : ∀ i : Fin n, Var[X i; P] ≠ 0) {x : Fin n → ℝ}
    (hsys : ∀ i : Fin n,
      condExpAt (X i) (leaveOneOut X i) P (leaveOneOutPt x i) = ∫ ω, X i ω ∂P) :
    multivLocalDep X P x = multivCorr X P := by
  have hstd0 (i : Fin n) : multivStdResid X P i x = 0 := by
    rw [multivStdResid_def, multivResid_def, hsys i, sub_self, zero_div]
  rw [multivLocalDep_eq_stdResid_div hn hX hV x]; simp_rw [hstd0]
  have hprod0 : (∏ _i : Fin n, (0 : ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin n)) rfl
  have hden1 : (∏ _i : Fin n, √(1 + (0 : ℝ) ^ 2)) = 1 := Finset.prod_eq_one fun _ _ ↦ by simp
  have huniv_mem : (Finset.univ : Finset (Fin n)) ∈
      Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ 2 ≤ S.card) := by
    simp [Fintype.card_fin, hn]
  rw [hprod0, zero_add, hden1, div_one, Finset.sum_eq_single Finset.univ]
  · rw [Finset.compl_univ, Finset.prod_empty, mul_one, multivCorr_def]
  · intro S _ hSne
    have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSne)
    obtain ⟨j, _, hjS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.prod_eq_zero (Finset.mem_compl.mpr hjS) rfl, mul_zero]
  · exact fun hnot ↦ (hnot huniv_mem).elim

end SubtupleIndependenceAndStationary

end Papers.arxiv_2411_05512

end

end
