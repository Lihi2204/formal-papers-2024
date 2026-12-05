module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Borghi, Hui Huang, Jinniao Qiu, "A
   Particle Consensus Approach to Solving Nonconvex-Nonconcave Min-Max Problems",
   arXiv:2407.17373v1, https://arxiv.org/abs/2407.17373, DOI: https://doi.org/10.1137/25m1766760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2407_17373.Laplace
public import Papers.arxiv_2407_17373.MeanField

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.StochasticInterval

/-!
# Variance Evolution, Fourth-Moment Grönwall Bound, and Dynamic Outer Laplace Principle

Proves the exact variance increment identities, the repaired variance differential and integral
evolution inequalities (Lemma 3.1), the exponential fourth-moment Grönwall bound for the outer
mean-field CBO process, and the resulting dynamic quantitative Laplace principle for the outer
consensus point (Proposition 3.2) with a $\beta$- and $t$-independent perturbation constant.

## Main declarations

- **Variance evolution and repaired Lemma 3.1**:
  - `Papers.«arxiv-2407.17373».IsMeanFieldCBO.continuous_innerConsensus_err_sq`
  - `Papers.«arxiv-2407.17373».IsMeanFieldCBO.varianceX_sub_eq`,
    `Papers.«arxiv-2407.17373».IsMeanFieldCBO.varianceY_sub_eq`
  - `Papers.«arxiv-2407.17373».IsMeanFieldCBO.varianceX_sub_le`,
    `Papers.«arxiv-2407.17373».IsMeanFieldCBO.varianceY_sub_le`,
    `Papers.«arxiv-2407.17373».IsMeanFieldCBO.variance_sub_le`
  - `Papers.«arxiv-2407.17373».IsMeanFieldCBO.hasDerivWithinAt_variance`,
    `Papers.«arxiv-2407.17373».IsMeanFieldCBO.hasDerivAt_variance`,
    `Papers.«arxiv-2407.17373».IsMeanFieldCBO.deriv_variance_le`
- **Fourth-moment bound and dynamic outer Laplace principle**:
  - `Papers.«arxiv-2407.17373».IsMeanFieldCBO.fourthMomentX_le_exp`
  - `Papers.«arxiv-2407.17373».outerPerturbConstDyn`, `outerPerturbConstDyn_def`,
    `outerPerturbConstDyn_pos`
  - `Papers.«arxiv-2407.17373».IsMeanFieldCBO.norm_xStar_sub_outerConsensus_le`

## Source correspondence

- `lemV` (`CBO_for_MinMax_Problems.tex`, Lemma 3.1, lines 524--548):
  `varianceX_sub_eq`, `varianceY_sub_eq`, `varianceX_sub_le`, `varianceY_sub_le`,
  `variance_sub_le`, `hasDerivWithinAt_variance`, `hasDerivAt_variance`, `deriv_variance_le`.
- `propX` (`CBO_for_MinMax_Problems.tex`, Proposition 3.2, lines 622--690):
  `fourthMomentX_le_exp` (fourth-moment Grönwall step, lines 670--682), `outerPerturbConstDyn`,
  `IsMeanFieldCBO.norm_xStar_sub_outerConsensus_le`.

## Formalization notes

In `lemV` (`CBO_for_MinMax_Problems.tex`, lines 528 and 545), the cross term for the inner
consensus point is stated with the $L^1$ expectation
$\mathbb{E}[|y^* - Y_\beta(\rho_t^Y, \bar X_t)|]$; because $Y_\beta(\rho_t^Y, \bar X_t)$ is
random and coupled to $\bar Y_t$, Cauchy--Schwarz yields the $L^2$ norm
$(\mathbb{E}[|y^* - Y_\beta(\rho_t^Y, \bar X_t)|^2])^{1/2}$, formalized here in
`IsMeanFieldCBO.varianceY_sub_le`, `IsMeanFieldCBO.variance_sub_le`, and
`IsMeanFieldCBO.deriv_variance_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_17373

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma timeMeasure_eq_nnvolume_restrict (t : ℝ≥0) :
    timeMeasure t = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [timeMeasure_def, ← nnvolume_def]

private lemma norm_sq_eq_sum_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ k : Fin d, (v k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma inner_eq_sum_mul {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u v = ∑ k : Fin d, u k * v k := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

private lemma norm_sub_sq_le_sq {d : ℕ} {K : ℝ} {u v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ K) :
    ‖u - v‖ ^ 2 ≤ 2 * (1 + K ^ 2) * (1 + ‖u‖ ^ 2) := by
  have h1 : ‖u - v‖ ^ 2 ≤ (‖u‖ + K) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
  nlinarith [sq_nonneg (‖u‖ - K), sq_nonneg K, sq_nonneg ‖u‖]

private lemma norm_sub_sq_le_pow_four {d : ℕ} {K : ℝ} {u v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ ≤ K) :
    ‖u - v‖ ^ 2 ≤ 4 * (1 + K ^ 2) * (1 + ‖u‖ ^ 4) := by
  have h1 := norm_sub_sq_le_sq (u := u) hv
  have h4 : 1 + ‖u‖ ^ 2 ≤ 2 * (1 + ‖u‖ ^ 4) := by nlinarith [sq_nonneg (‖u‖ ^ 2 - 1)]
  exact h1.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring))

/-! ### Variance Evolution Identities and Repaired Differential/Integral Inequality -/

section VarianceEvolution

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {B : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ}
  {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {lam sig α β : ℝ} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

private lemma abs_varDrift_le (a b : EuclideanSpace ℝ (Fin d)) :
    |-2 * lam * inner ℝ a b + sig ^ 2 * ‖b‖ ^ 2| ≤
      (2 * |lam| + sig ^ 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 : |-2 * lam * inner ℝ a b| = 2 * |lam| * |inner ℝ a b| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : |sig ^ 2 * ‖b‖ ^ 2| = sig ^ 2 * ‖b‖ ^ 2 :=
    abs_of_nonneg (mul_nonneg (sq_nonneg sig) (sq_nonneg ‖b‖))
  have htri : |-2 * lam * inner ℝ a b + sig ^ 2 * ‖b‖ ^ 2| ≤
      2 * |lam| * (‖a‖ ^ 2 + ‖b‖ ^ 2) + sig ^ 2 * ‖b‖ ^ 2 :=
    (abs_add_le _ _).trans (by
      rw [h1, h2]; gcongr
      exact (abs_real_inner_le_norm a b).trans (by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]))
  nlinarith [sq_nonneg sig, sq_nonneg ‖a‖]

private lemma integral_norm_sub_sq_sub_eq
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Z M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (zStar : EuclideanSpace ℝ (Fin d))
    (hZ_pred : ∀ k, IsStronglyPredictable ℱ (fun t ω ↦ Z t ω k))
    (hZ_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω k))
    (hM_pred : ∀ k, IsStronglyPredictable ℱ (fun t ω ↦ M t ω k))
    (hM_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω k))
    (hZ4 : ∀ T, ∃ C, 0 ≤ C ∧ ∀ s ≤ T,
      Integrable (fun ω ↦ ‖Z s ω‖ ^ 4) P ∧ ∫ ω, ‖Z s ω‖ ^ 4 ∂P ≤ C)
    (hM_bdd : ∀ T, ∃ K, 0 ≤ K ∧ ∀ s ≤ T, ∀ ω, ‖M s ω‖ ≤ K)
    (hσ_bi_all : ∀ k, BrownianIntegrable ℱ P (fun s ω ↦ sig * (Z s ω k - M s ω k)))
    (hsde : ∀ k T, ∀ᵐ ω ∂P, ∀ t ≤ T,
      Z t ω k = Z 0 ω k +
        (hW.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω' ↦ sig * (Z s ω' k - M s ω' k)) t ω +
        ∫ s in Set.Iic t, (-lam * (Z s ω k - M s ω k)) ∂nnvolume)
    {u v : ℝ≥0} (huv : u ≤ v) :
    (∫ ω, ‖Z v ω - zStar‖ ^ 2 ∂P) - (∫ ω, ‖Z u ω - zStar‖ ^ 2 ∂P) =
      ∫ s in Set.Ioc u v,
        (∫ ω, (-2 * lam * inner ℝ (Z s ω - zStar) (Z s ω - M s ω) +
          sig ^ 2 * ‖Z s ω - M s ω‖ ^ 2) ∂P) ∂nnvolume := by
  have := hW.isProbabilityMeasure
  let U (k : Fin d) (t : ℝ≥0) (ω : Ω) : ℝ := Z t ω k - zStar k
  let b (k : Fin d) (t : ℝ≥0) (ω : Ω) : ℝ := -lam * (Z t ω k - M t ω k)
  let σ (k : Fin d) (t : ℝ≥0) (ω : Ω) : ℝ := sig * (Z t ω k - M t ω k)
  obtain ⟨Cv, hCv_nn, hCv⟩ := hZ4 v; obtain ⟨Kv, hKv_nn, hKv⟩ := hM_bdd v
  have hU_pred (k : Fin d) : IsStronglyPredictable ℱ (U k) :=
    (hZ_pred k).sub stronglyMeasurable_const
  have hU_cont (k : Fin d) : ∀ᵐ ω ∂P, Continuous (fun t ↦ U k t ω) :=
    (hZ_cont k).mono fun _ h ↦ h.sub continuous_const
  have hb_int (k : Fin d) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b k s ω) (Set.Iic v) nnvolume := by
    filter_upwards [hZ_cont k, hM_cont k] with _ hZω hMω
    exact integrableOn_Iic_of_continuous (continuous_const.mul (hZω.sub hMω)) v
  have hU_sde (k : Fin d) : ∀ᵐ ω ∂P, ∀ t ≤ v,
      U k t ω = U k 0 ω + (hW.coord_isFilteredPreBrownianReal k).localItoIntegral (σ k) t ω +
        ∫ s in Set.Iic t, b k s ω ∂nnvolume :=
    (hsde k v).mono fun _ hω t ht ↦ by dsimp only [U, b, σ]; linarith [hω t ht]
  have h2Uσ_bi (k : Fin d) :
      BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ v then 2 * U k s ω * σ k s ω else 0) := by
    have hp0 : IsStronglyPredictable ℱ (fun s ω ↦ 2 * U k s ω * σ k s ω) :=
      ((hU_pred k).const_mul 2).mul (hσ_bi_all k).isStronglyPredictable
    have hpred : IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ v then 2 * U k s ω * σ k s ω else 0) :=
      hp0.measurable.isStronglyPredictable_ite_zero (P := (· ≤ v)) measurableSet_Iic
    refine ⟨hpred, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    let A : ℝ := 32 * sig ^ 2 * (1 + ‖zStar‖ ^ 2) * (1 + Kv ^ 2)
    refine memLp_prod_of_uniform_L2 hpred T (C := A * (1 + Cv)) fun s _ ↦ ?_
    by_cases hsv : s ≤ v
    · simp only [hsv, ↓reduceIte]
      have hmeas := ((hp0.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable (μ := P)
      have h1Z : Integrable (fun ω ↦ 1 + ‖Z s ω‖ ^ 4) P :=
        (integrable_const (1 : ℝ)).add (hCv s hsv).1
      have hpw (ω : Ω) : (2 * U k s ω * σ k s ω) ^ 2 ≤ A * (1 + ‖Z s ω‖ ^ 4) := by
        have h1 : (U k s ω) ^ 2 ≤ 2 * (1 + ‖zStar‖ ^ 2) * (1 + ‖Z s ω‖ ^ 2) := by
          have hc : |U k s ω| ≤ ‖Z s ω - zStar‖ := by
            simpa only [U, Real.norm_eq_abs, PiLp.sub_apply] using
              PiLp.norm_apply_le (Z s ω - zStar) k
          have hsq : (U k s ω) ^ 2 ≤ ‖Z s ω - zStar‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
          exact hsq.trans (norm_sub_sq_le_sq le_rfl)
        have h2 : (Z s ω k - M s ω k) ^ 2 ≤ 2 * (1 + Kv ^ 2) * (1 + ‖Z s ω‖ ^ 2) := by
          have hc : |Z s ω k - M s ω k| ≤ ‖Z s ω - M s ω‖ := by
            simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (Z s ω - M s ω) k
          have hsq : (Z s ω k - M s ω k) ^ 2 ≤ ‖Z s ω - M s ω‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
          exact hsq.trans (norm_sub_sq_le_sq (hKv s hsv ω))
        have hprod := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        have hsq2 : (1 + ‖Z s ω‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖Z s ω‖ ^ 4) := by
          nlinarith [sq_nonneg (1 - ‖Z s ω‖ ^ 2)]
        rw [show (2 * U k s ω * σ k s ω) ^ 2 =
            4 * sig ^ 2 * ((U k s ω) ^ 2 * (Z s ω k - M s ω k) ^ 2) by dsimp only [σ]; ring]
        exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans
          ((by ring_nf; exact le_rfl : _ ≤ 16 * sig ^ 2 * (1 + ‖zStar‖ ^ 2) * (1 + Kv ^ 2) *
            (1 + ‖Z s ω‖ ^ 2) ^ 2).trans
          ((mul_le_mul_of_nonneg_left hsq2 (by positivity)).trans_eq (by dsimp only [A]; ring)))
      have hsq : Integrable (fun ω ↦ (2 * U k s ω * σ k s ω) ^ 2) P :=
        (h1Z.const_mul A).mono' (hmeas.pow 2) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw ω)
      refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr hsq,
        (integral_mono hsq (h1Z.const_mul A) hpw).trans ?_⟩
      rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) (hCv s hsv).1,
        integral_const, probReal_univ, one_smul]
      exact mul_le_mul_of_nonneg_left (by linarith [(hCv s hsv).2]) (by positivity)
    · simp only [hsv, ↓reduceIte]
      exact ⟨memLp_const 0, by simp only [zero_pow two_ne_zero, integral_zero]; positivity⟩
  have hsum_eq (s : ℝ≥0) (ω : Ω) :
      ∑ k : Fin d, (2 * U k s ω * b k s ω + (σ k s ω) ^ 2) =
        -2 * lam * inner ℝ (Z s ω - zStar) (Z s ω - M s ω) + sig ^ 2 * ‖Z s ω - M s ω‖ ^ 2 := by
    rw [Finset.sum_add_distrib, inner_eq_sum_mul, norm_sq_eq_sum_sq, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [U, b, σ]; simp only [PiLp.sub_apply]; ring
  have h0_int : Integrable (fun ω ↦ ∑ k : Fin d, (U k 0 ω) ^ 2) P := by
    have hZ0_m : AEStronglyMeasurable (fun ω ↦ ∑ k : Fin d, (U k 0 ω) ^ 2) P :=
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        (((hU_pred k).stronglyAdapted 0).mono (ℱ.le 0)).pow 2).aestronglyMeasurable
    have h1Z0 : Integrable (fun ω ↦ 1 + ‖Z 0 ω‖ ^ 4) P :=
      (integrable_const (1 : ℝ)).add (hCv 0 zero_le).1
    refine (h1Z0.const_mul (4 * (1 + ‖zStar‖ ^ 2))).mono' hZ0_m (.of_forall fun ω ↦ ?_)
    have heq : ∑ k : Fin d, (U k 0 ω) ^ 2 = ‖Z 0 ω - zStar‖ ^ 2 := by
      rw [norm_sq_eq_sum_sq]; exact Finset.sum_congr rfl fun k _ ↦ by simp [U]
    rw [heq, Real.norm_of_nonneg (sq_nonneg _)]; exact norm_sub_sq_le_pow_four le_rfl
  have hd_prod : Integrable (Function.uncurry fun s ω ↦
      ∑ k : Fin d, (2 * U k s ω * b k s ω + (σ k s ω) ^ 2)) ((timeMeasure v).prod P) := by
    have hd_pred : IsStronglyPredictable ℱ (fun s ω ↦
        ∑ k : Fin d, (2 * U k s ω * b k s ω + (σ k s ω) ^ 2)) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      change StronglyMeasurable (fun p : ℝ≥0 × Ω ↦
        ∑ k : Fin d, (2 * U k p.1 p.2 * b k p.1 p.2 + (σ k p.1 p.2) ^ 2))
      exact Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        ((StronglyMeasurable.const_mul (hU_pred k) 2).mul
          (((hZ_pred k).sub (hM_pred k)).const_mul (-lam))).add
          ((hσ_bi_all k).isStronglyPredictable.pow 2)
    let A : ℝ := (2 * |lam| + sig ^ 2) * (4 * (1 + ‖zStar‖ ^ 2) + 4 * (1 + Kv ^ 2))
    refine integrable_prod_of_fourthMoment_dom (Φ := fun s ω ↦ ‖Z s ω‖) v (A := A) (M := Cv)
      (by positivity) hd_pred (fun s hs ↦ (hCv s hs).1) (fun s hs ↦ (hCv s hs).2) fun s hs ω ↦ ?_
    rw [hsum_eq s ω]
    have h1 := norm_sub_sq_le_pow_four (u := Z s ω) (v := zStar) le_rfl
    have h2 := norm_sub_sq_le_pow_four (u := Z s ω) (v := M s ω) (hKv s hs ω)
    exact (abs_varDrift_le (lam := lam) (sig := sig) _ _).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans_eq
        (by dsimp only [A]; ring))
  have hres := (hW.integral_sum_sq_sub_eq hcW hU_pred hU_cont
    (fun k ↦ (hσ_bi_all k).locallyBrownianIntegrable) hb_int hU_sde h2Uσ_bi h0_int hd_prod
    huv le_rfl).2
  have hnorm_eq (t : ℝ≥0) : (fun ω ↦ ∑ k : Fin d, (U k t ω) ^ 2) = fun ω ↦ ‖Z t ω - zStar‖ ^ 2 := by
    ext ω; rw [norm_sq_eq_sum_sq]; exact Finset.sum_congr rfl fun k _ ↦ by simp [U]
  rw [hnorm_eq v, hnorm_eq u] at hres
  exact hres.trans (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
    integral_congr_ae (.of_forall fun ω ↦ hsum_eq s ω))

private lemma integral_varDrift_le
    {Z M : Ω → EuclideanSpace ℝ (Fin d)} (zStar : EuclideanSpace ℝ (Fin d))
    (hlam : 0 ≤ lam) (hZ2 : MemLp (fun ω ↦ ‖Z ω - zStar‖) 2 P)
    (hM2 : MemLp (fun ω ↦ ‖zStar - M ω‖) 2 P)
    (hmeas : AEStronglyMeasurable
      (fun ω ↦ -2 * lam * inner ℝ (Z ω - zStar) (Z ω - M ω) + sig ^ 2 * ‖Z ω - M ω‖ ^ 2) P) :
    ∫ ω, (-2 * lam * inner ℝ (Z ω - zStar) (Z ω - M ω) + sig ^ 2 * ‖Z ω - M ω‖ ^ 2) ∂P ≤
      -(2 * lam - sig ^ 2) * (∫ ω, ‖Z ω - zStar‖ ^ 2 ∂P) +
      2 * (lam + sig ^ 2) * Real.sqrt (∫ ω, ‖Z ω - zStar‖ ^ 2 ∂P) *
        Real.sqrt (∫ ω, ‖zStar - M ω‖ ^ 2 ∂P) +
      sig ^ 2 * ∫ ω, ‖zStar - M ω‖ ^ 2 ∂P := by
  have hpw (ω : Ω) :
      -2 * lam * inner ℝ (Z ω - zStar) (Z ω - M ω) + sig ^ 2 * ‖Z ω - M ω‖ ^ 2 ≤
        -(2 * lam - sig ^ 2) * ‖Z ω - zStar‖ ^ 2 +
        2 * (lam + sig ^ 2) * (‖Z ω - zStar‖ * ‖zStar - M ω‖) +
        sig ^ 2 * ‖zStar - M ω‖ ^ 2 := by
    rw [show Z ω - M ω = (Z ω - zStar) + (zStar - M ω) by abel,
      inner_add_right, real_inner_self_eq_norm_sq, norm_add_sq_real]
    have hcoef : |lam - sig ^ 2| ≤ lam + sig ^ 2 :=
      abs_le.mpr ⟨by linarith [sq_nonneg sig], by linarith [sq_nonneg sig]⟩
    have hcross : -2 * (lam - sig ^ 2) * inner ℝ (Z ω - zStar) (zStar - M ω) ≤
        2 * (lam + sig ^ 2) * (‖Z ω - zStar‖ * ‖zStar - M ω‖) :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul (by linarith) (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
    linarith
  have hZsq := hZ2.integrable_sq; have hMsq := hM2.integrable_sq; have hZM := hZ2.integrable_mul hM2
  have h1 : Integrable (fun ω ↦ -(2 * lam - sig ^ 2) * ‖Z ω - zStar‖ ^ 2) P := hZsq.const_mul _
  have h2 : Integrable (fun ω ↦ 2 * (lam + sig ^ 2) * (‖Z ω - zStar‖ * ‖zStar - M ω‖)) P :=
    hZM.const_mul _
  have h12 : Integrable (fun ω ↦ -(2 * lam - sig ^ 2) * ‖Z ω - zStar‖ ^ 2 +
      2 * (lam + sig ^ 2) * (‖Z ω - zStar‖ * ‖zStar - M ω‖)) P := h1.add h2
  have hrhs_int : Integrable (fun ω ↦ (-(2 * lam - sig ^ 2) * ‖Z ω - zStar‖ ^ 2 +
      2 * (lam + sig ^ 2) * (‖Z ω - zStar‖ * ‖zStar - M ω‖)) + sig ^ 2 * ‖zStar - M ω‖ ^ 2) P :=
    h12.add (hMsq.const_mul _)
  have hlhs_int : Integrable
      (fun ω ↦ -2 * lam * inner ℝ (Z ω - zStar) (Z ω - M ω) + sig ^ 2 * ‖Z ω - M ω‖ ^ 2) P := by
    have hdom : Integrable (fun ω ↦
        (2 * |lam| + sig ^ 2) * (3 * ‖Z ω - zStar‖ ^ 2 + 2 * ‖zStar - M ω‖ ^ 2)) P :=
      ((hZsq.const_mul 3).add (hMsq.const_mul 2)).const_mul _
    refine hdom.mono' hmeas (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_varDrift_le (lam := lam) (sig := sig) _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hsq : ‖Z ω - M ω‖ ^ 2 ≤ (‖Z ω - zStar‖ + ‖zStar - M ω‖) ^ 2 := by
      rw [show Z ω - M ω = (Z ω - zStar) + (zStar - M ω) by abel]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    nlinarith [sq_nonneg (‖Z ω - zStar‖ - ‖zStar - M ω‖)]
  have hmono := integral_mono hlhs_int hrhs_int hpw
  rw [integral_add h12 (hMsq.const_mul _), integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  nlinarith [integral_mul_le_sqrt_mul_sqrt hZ2 hM2,
    show (0 : ℝ) ≤ 2 * (lam + sig ^ 2) by positivity]

/-- Exact variance increment identity for the outer process `X`. -/
theorem IsMeanFieldCBO.varianceX_sub_eq
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (xStar : EuclideanSpace ℝ (Fin d)) {u v : ℝ≥0} (huv : u ≤ v) :
    varianceX P xStar X v - varianceX P xStar X u =
      ∫ s in Set.Ioc u v,
        (∫ ω, (-2 * lam * inner ℝ (X s ω - xStar) (X s ω - mfOuterConsensus P E α β X Y s) +
          sig ^ 2 * ‖X s ω - mfOuterConsensus P E α β X Y s‖ ^ 2) ∂P) ∂nnvolume := by
  have hcM := hMF.continuous_mfOuterConsensus hE_cont hLow hHigh hα hβ
  exact integral_norm_sub_sq_sub_eq (isFilteredIndepPreBrownian_comp hMF.isIndepBrownian
    Sum.inl_injective) (fun k ↦ hMF.ae_continuous_B (Sum.inl k)) xStar
    hMF.isStronglyPredictable_X hMF.ae_continuous_X
    (fun k ↦ hMF.isStronglyPredictable_mfOuter hE_cont hLow hHigh hα hβ k)
    (fun k ↦ .of_forall fun _ ↦ (EuclideanSpace.proj k).continuous.comp hcM)
    hMF.exists_fourthMoment_X (fun T ↦ by
      obtain ⟨K, hK_nn, hK⟩ := hMF.exists_bound_mfOuter hE_cont hLow hHigh hα hβ T
      exact ⟨K, hK_nn, fun s hs _ ↦ hK s hs⟩)
    (fun k ↦ hMF.brownianIntegrable_diffX hE_cont hLow hHigh hα hβ k) hMF.sde_X huv

/-- Exact variance increment identity for the inner process `Y`. -/
theorem IsMeanFieldCBO.varianceY_sub_eq
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hβ : 0 ≤ β)
    (yStar : EuclideanSpace ℝ (Fin d)) {u v : ℝ≥0} (huv : u ≤ v) :
    varianceY P yStar Y v - varianceY P yStar Y u =
      ∫ s in Set.Ioc u v,
        (∫ ω, (-2 * lam * inner ℝ (Y s ω - yStar) (Y s ω - mfInnerConsensus P E β Y s (X s ω)) +
          sig ^ 2 * ‖Y s ω - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2) ∂P) ∂nnvolume := by
  have hcI := hMF.continuous_mfInnerConsensus hE_cont hLow hHigh hβ
  exact integral_norm_sub_sq_sub_eq (isFilteredIndepPreBrownian_comp hMF.isIndepBrownian
    Sum.inr_injective) (fun k ↦ hMF.ae_continuous_B (Sum.inr k)) yStar
    hMF.isStronglyPredictable_Y hMF.ae_continuous_Y
    (fun k ↦ hMF.isStronglyPredictable_mfInner hE_cont hLow hHigh hβ k)
    (fun k ↦ hMF.ae_continuous_vec_X.mono fun _ hω ↦
      ((EuclideanSpace.proj k).continuous.comp hcI).comp (continuous_id.prodMk hω))
    hMF.exists_fourthMoment_Y (fun T ↦ by
      obtain ⟨K, hK_nn, hK⟩ := hMF.exists_bound_mfInner hE_cont hLow hHigh hβ T
      exact ⟨K, hK_nn, fun s hs ω ↦ hK s hs (X s ω)⟩)
    (fun k ↦ hMF.brownianIntegrable_diffY hE_cont hLow hHigh hβ k) hMF.sde_Y huv

private lemma continuous_varDrift [IsProbabilityMeasure P]
    {Z M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (zStar : EuclideanSpace ℝ (Fin d))
    (hZ_m : ∀ t, Measurable (Z t)) (hM_m : ∀ t, Measurable (M t))
    (hZ_c : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω)) (hM_c : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hZ4 : ∀ T, ∃ C, 0 ≤ C ∧ ∀ s ≤ T,
      Integrable (fun ω ↦ ‖Z s ω‖ ^ 4) P ∧ ∫ ω, ‖Z s ω‖ ^ 4 ∂P ≤ C)
    (hM_bdd : ∀ T, ∃ K, 0 ≤ K ∧ ∀ s ≤ T, ∀ ω, ‖M s ω‖ ≤ K) :
    Continuous (fun s ↦ ∫ ω, (-2 * lam * inner ℝ (Z s ω - zStar) (Z s ω - M s ω) +
      sig ^ 2 * ‖Z s ω - M s ω‖ ^ 2) ∂P) := by
  have hcF : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      -2 * lam * inner ℝ (p.1 - zStar) (p.1 - p.2) + sig ^ 2 * ‖p.1 - p.2‖ ^ 2) :=
    (continuous_const.mul (Continuous.inner (continuous_fst.sub continuous_const)
      (continuous_fst.sub continuous_snd))).add
      (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2))
  rw [continuous_iff_continuousAt]; intro t₀
  obtain ⟨C, hC_nn, hC⟩ := hZ4 (t₀ + 1); obtain ⟨K, hK_nn, hK⟩ := hM_bdd (t₀ + 1)
  let A : ℝ := (2 * |lam| + sig ^ 2) * (2 * (1 + ‖zStar‖ ^ 2) + 2 * (1 + K ^ 2))
  have hU : Set.Iio (t₀ + 1) ∈ 𝓝 t₀ := isOpen_Iio.mem_nhds (lt_add_one t₀)
  refine continuousAt_integral_of_fourthMoment (Φ := fun s ω ↦ ‖Z s ω‖) (C := A) (M := C)
    hU (by positivity) hC_nn
    (fun s _ ↦ (hcF.stronglyMeasurable.comp_measurable
      ((hZ_m s).prodMk (hM_m s))).aestronglyMeasurable)
    (by filter_upwards [hZ_c, hM_c] with _ hZω hMω; exact (hcF.comp (hZω.prodMk hMω)).continuousAt)
    (fun s hs ↦ (hC s hs.le).1) (fun s hs ↦ (hC s hs.le).2) fun s hs ω ↦ by
      rw [Real.norm_eq_abs]
      have h1 := norm_sub_sq_le_sq (u := Z s ω) (v := zStar) le_rfl
      have h2 := norm_sub_sq_le_sq (u := Z s ω) (v := M s ω) (hK s hs.le ω)
      exact (abs_varDrift_le (lam := lam) (sig := sig) _ _).trans
        ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans_eq
          (by dsimp only [A]; ring))

private lemma IsMeanFieldCBO.continuous_varDriftX (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun s ↦ ∫ ω, (-2 * lam * inner ℝ (X s ω - xStar)
      (X s ω - mfOuterConsensus P E α β X Y s) +
      sig ^ 2 * ‖X s ω - mfOuterConsensus P E α β X Y s‖ ^ 2) ∂P) := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  exact continuous_varDrift xStar hMF.measurable_X (fun _ ↦ measurable_const)
    hMF.ae_continuous_vec_X
    (.of_forall fun _ ↦ hMF.continuous_mfOuterConsensus hE_cont hLow hHigh hα hβ)
    hMF.exists_fourthMoment_X fun T ↦ by
      obtain ⟨K, hK_nn, hK⟩ := hMF.exists_bound_mfOuter hE_cont hLow hHigh hα hβ T
      exact ⟨K, hK_nn, fun s hs _ ↦ hK s hs⟩

private lemma IsMeanFieldCBO.continuous_varDriftY (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hβ : 0 ≤ β)
    (yStar : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun s ↦ ∫ ω, (-2 * lam * inner ℝ (Y s ω - yStar)
      (Y s ω - mfInnerConsensus P E β Y s (X s ω)) +
      sig ^ 2 * ‖Y s ω - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2) ∂P) := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  have hcI := hMF.continuous_mfInnerConsensus hE_cont hLow hHigh hβ
  exact continuous_varDrift yStar hMF.measurable_Y
    (fun s ↦
      (hcI.comp (continuous_const.prodMk continuous_id)).measurable.comp (hMF.measurable_X s))
    hMF.ae_continuous_vec_Y
    (hMF.ae_continuous_vec_X.mono fun _ hω ↦ hcI.comp (continuous_id.prodMk hω))
    hMF.exists_fourthMoment_Y fun T ↦ by
      obtain ⟨K, hK_nn, hK⟩ := hMF.exists_bound_mfInner hE_cont hLow hHigh hβ T
      exact ⟨K, hK_nn, fun s hs ω ↦ hK s hs (X s ω)⟩

private lemma memLp_norm_sub_of_pow_four [IsProbabilityMeasure P]
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (zStar : EuclideanSpace ℝ (Fin d))
    (hZ_m : Measurable Z) (hZ4 : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) P) :
    MemLp (fun ω ↦ ‖Z ω - zStar‖) 2 P := by
  have hm : AEStronglyMeasurable (fun ω ↦ ‖Z ω - zStar‖) P :=
    (hZ_m.sub measurable_const).norm.aestronglyMeasurable
  have h1Z : Integrable (fun ω ↦ 1 + ‖Z ω‖ ^ 4) P := (integrable_const (1 : ℝ)).add hZ4
  exact (memLp_two_iff_integrable_sq hm).mpr
    ((h1Z.const_mul (4 * (1 + ‖zStar‖ ^ 2))).mono' (hm.pow 2) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_sub_sq_le_pow_four le_rfl))

private lemma IsMeanFieldCBO.varDriftX_le (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    (hlam : 0 ≤ lam) (xStar : EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) :
    ∫ ω, (-2 * lam * inner ℝ (X s ω - xStar) (X s ω - mfOuterConsensus P E α β X Y s) +
        sig ^ 2 * ‖X s ω - mfOuterConsensus P E α β X Y s‖ ^ 2) ∂P ≤
      -(2 * lam - sig ^ 2) * varianceX P xStar X s +
      2 * (lam + sig ^ 2) * Real.sqrt (varianceX P xStar X s) *
        ‖xStar - mfOuterConsensus P E α β X Y s‖ +
      sig ^ 2 * ‖xStar - mfOuterConsensus P E α β X Y s‖ ^ 2 := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  have hc : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
      -2 * lam * inner ℝ (z - xStar) (z - mfOuterConsensus P E α β X Y s) +
        sig ^ 2 * ‖z - mfOuterConsensus P E α β X Y s‖ ^ 2) :=
    (continuous_const.mul (Continuous.inner (continuous_id.sub continuous_const)
      (continuous_id.sub continuous_const))).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  simpa only [integral_const, probReal_univ, one_smul, Real.sqrt_sq (norm_nonneg _),
    varianceX_apply] using integral_varDrift_le (P := P) (Z := X s)
      (M := fun _ ↦ mfOuterConsensus P E α β X Y s) xStar hlam
      (memLp_norm_sub_of_pow_four xStar (hMF.measurable_X s) (hMF.integrable_norm_pow_four_X s))
      (memLp_const _)
      (hc.stronglyMeasurable.comp_measurable (hMF.measurable_X s)).aestronglyMeasurable

private lemma IsMeanFieldCBO.varDriftY_le (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hβ : 0 ≤ β)
    (hlam : 0 ≤ lam) (yStar : EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) :
    ∫ ω, (-2 * lam * inner ℝ (Y s ω - yStar) (Y s ω - mfInnerConsensus P E β Y s (X s ω)) +
        sig ^ 2 * ‖Y s ω - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2) ∂P ≤
      -(2 * lam - sig ^ 2) * varianceY P yStar Y s +
      2 * (lam + sig ^ 2) * Real.sqrt (varianceY P yStar Y s) *
        Real.sqrt (∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P) +
      sig ^ 2 * ∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  have hcI : Continuous (fun x ↦ mfInnerConsensus P E β Y s x) :=
    (hMF.continuous_mfInnerConsensus hE_cont hLow hHigh hβ).comp
      (continuous_const.prodMk continuous_id)
  have hM_m : Measurable (fun ω ↦ mfInnerConsensus P E β Y s (X s ω)) :=
    hcI.measurable.comp (hMF.measurable_X s)
  obtain ⟨K, _, hK⟩ := hMF.exists_bound_mfInner hE_cont hLow hHigh hβ s
  have hM2 : MemLp (fun ω ↦ ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖) 2 P :=
    MemLp.of_bound ((measurable_const.sub hM_m).norm).aestronglyMeasurable (‖yStar‖ + K)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by linarith [hK s le_rfl (X s ω)]))
  have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      -2 * lam * inner ℝ (p.1 - yStar) (p.1 - p.2) + sig ^ 2 * ‖p.1 - p.2‖ ^ 2) :=
    (continuous_const.mul (Continuous.inner (continuous_fst.sub continuous_const)
      (continuous_fst.sub continuous_snd))).add
      (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2))
  exact integral_varDrift_le (P := P) (Z := Y s) (M := fun ω ↦ mfInnerConsensus P E β Y s (X s ω))
    yStar hlam (memLp_norm_sub_of_pow_four yStar (hMF.measurable_Y s)
      (hMF.integrable_norm_pow_four_Y s)) hM2
    (hc.stronglyMeasurable.comp_measurable ((hMF.measurable_Y s).prodMk hM_m)).aestronglyMeasurable

/-- Continuity of the mean-square inner consensus error
`s ↦ ∫ ‖y* - Y_β(ρ_s^Y, X_s)‖² ∂P`. -/
theorem IsMeanFieldCBO.continuous_innerConsensus_err_sq
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hβ : 0 ≤ β)
    (yStar : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun s ↦ ∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P) := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  have hcI := hMF.continuous_mfInnerConsensus hE_cont hLow hHigh hβ
  rw [continuous_iff_continuousAt]; intro t₀
  obtain ⟨K, _, hK⟩ := hMF.exists_bound_mfInner hE_cont hLow hHigh hβ (t₀ + 1)
  obtain ⟨M, hM_nn, hM⟩ := hMF.exists_fourthMoment_X (t₀ + 1)
  have hU : Set.Iio (t₀ + 1) ∈ 𝓝 t₀ := isOpen_Iio.mem_nhds (lt_add_one t₀)
  exact continuousAt_integral_of_fourthMoment (Φ := fun s ω ↦ ‖X s ω‖)
    (C := (‖yStar‖ + K) ^ 2) (M := M) hU (sq_nonneg _) hM_nn
    (fun s _ ↦ ((continuous_const.sub (hcI.comp (continuous_const.prodMk continuous_id))).norm.pow 2
      |>.stronglyMeasurable.comp_measurable (hMF.measurable_X s)).aestronglyMeasurable)
    (hMF.ae_continuous_vec_X.mono fun _ hω ↦
      ((continuous_const.sub (hcI.comp (continuous_id.prodMk hω))).norm.pow 2).continuousAt)
    (fun s hs ↦ (hM s hs.le).1) (fun s hs ↦ (hM s hs.le).2) fun s hs ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (by linarith [hK s hs.le (X s ω)])) 2).trans
        (le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [sq_nonneg ‖X s ω‖]))

private lemma integrableOn_Ioc_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (u v : ℝ≥0) :
    IntegrableOn f (Set.Ioc u v) nnvolume :=
  (integrableOn_Iic_of_continuous hf v).mono_set fun _ hs ↦ hs.2

/-- Integral-form variance evolution inequality for the outer process `X`. -/
theorem IsMeanFieldCBO.varianceX_sub_le
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hlam : 0 ≤ lam) (xStar : EuclideanSpace ℝ (Fin d)) {u v : ℝ≥0} (huv : u ≤ v) :
    varianceX P xStar X v - varianceX P xStar X u ≤
      ∫ s in Set.Ioc u v,
        (-(2 * lam - sig ^ 2) * varianceX P xStar X s +
         2 * (lam + sig ^ 2) * Real.sqrt (varianceX P xStar X s) *
           ‖xStar - mfOuterConsensus P E α β X Y s‖ +
         sig ^ 2 * ‖xStar - mfOuterConsensus P E α β X Y s‖ ^ 2) ∂nnvolume := by
  have hcM := hMF.continuous_mfOuterConsensus hE_cont hLow hHigh hα hβ
  have hcR : Continuous (fun s ↦ -(2 * lam - sig ^ 2) * varianceX P xStar X s +
      2 * (lam + sig ^ 2) * Real.sqrt (varianceX P xStar X s) *
        ‖xStar - mfOuterConsensus P E α β X Y s‖ +
      sig ^ 2 * ‖xStar - mfOuterConsensus P E α β X Y s‖ ^ 2) :=
    ((continuous_const.mul (hMF.continuous_varianceX xStar)).add
      ((continuous_const.mul (Real.continuous_sqrt.comp (hMF.continuous_varianceX xStar))).mul
        (continuous_const.sub hcM).norm)).add
      (continuous_const.mul ((continuous_const.sub hcM).norm.pow 2))
  rw [hMF.varianceX_sub_eq hE_cont hLow hHigh hα hβ xStar huv]
  exact setIntegral_mono_on
    (integrableOn_Ioc_of_continuous (hMF.continuous_varDriftX hE_cont hLow hHigh hα hβ xStar) u v)
    (integrableOn_Ioc_of_continuous hcR u v) measurableSet_Ioc fun s _ ↦
      hMF.varDriftX_le hlam xStar s

/-- Repaired integral-form variance evolution inequality for the inner process `Y`, using the
`L²` consensus error `√(E[‖y* - Y_β(ρ_s^Y, X_s)‖²])`. -/
theorem IsMeanFieldCBO.varianceY_sub_le
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hβ : 0 ≤ β)
    (hlam : 0 ≤ lam) (yStar : EuclideanSpace ℝ (Fin d)) {u v : ℝ≥0} (huv : u ≤ v) :
    varianceY P yStar Y v - varianceY P yStar Y u ≤
      ∫ s in Set.Ioc u v,
        (-(2 * lam - sig ^ 2) * varianceY P yStar Y s +
         2 * (lam + sig ^ 2) * Real.sqrt (varianceY P yStar Y s) *
           Real.sqrt (∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P) +
         sig ^ 2 * ∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P) ∂nnvolume := by
  have hcErr := hMF.continuous_innerConsensus_err_sq hE_cont hLow hHigh hβ yStar
  have hcR : Continuous (fun s ↦ -(2 * lam - sig ^ 2) * varianceY P yStar Y s +
      2 * (lam + sig ^ 2) * Real.sqrt (varianceY P yStar Y s) *
        Real.sqrt (∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P) +
      sig ^ 2 * ∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P) :=
    ((continuous_const.mul (hMF.continuous_varianceY yStar)).add
      ((continuous_const.mul (Real.continuous_sqrt.comp (hMF.continuous_varianceY yStar))).mul
        (Real.continuous_sqrt.comp hcErr))).add (continuous_const.mul hcErr)
  rw [hMF.varianceY_sub_eq hE_cont hLow hHigh hβ yStar huv]
  exact setIntegral_mono_on
    (integrableOn_Ioc_of_continuous (hMF.continuous_varDriftY hE_cont hLow hHigh hβ yStar) u v)
    (integrableOn_Ioc_of_continuous hcR u v) measurableSet_Ioc fun s _ ↦
      hMF.varDriftY_le hE_cont hLow hHigh hβ hlam yStar s

private lemma varBound_add_le {lam sig vX vY dX dY : ℝ} (hlam : 0 ≤ lam)
    (hvX : 0 ≤ vX) (hvY : 0 ≤ vY) (hdX : 0 ≤ dX) (hdY : 0 ≤ dY) :
    (-(2 * lam - sig ^ 2) * vX + 2 * (lam + sig ^ 2) * Real.sqrt vX * dX + sig ^ 2 * dX ^ 2) +
    (-(2 * lam - sig ^ 2) * vY + 2 * (lam + sig ^ 2) * Real.sqrt vY * dY + sig ^ 2 * dY ^ 2) ≤
      -(2 * lam - sig ^ 2) * (vX + vY) +
      2 * (lam + sig ^ 2) * Real.sqrt (vX + vY) * (dX + dY) +
      sig ^ 2 * (dX ^ 2 + dY ^ 2) := by
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : vX ≤ vX + vY))
      (show (0 : ℝ) ≤ 2 * (lam + sig ^ 2) by positivity)) hdX
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : vY ≤ vX + vY))
      (show (0 : ℝ) ≤ 2 * (lam + sig ^ 2) by positivity)) hdY
  linarith

/-- Repaired integral-form cumulative variance evolution inequality combining `X` and `Y`. -/
theorem IsMeanFieldCBO.variance_sub_le
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hlam : 0 ≤ lam) (xStar yStar : EuclideanSpace ℝ (Fin d)) {u v : ℝ≥0} (huv : u ≤ v) :
    variance P xStar yStar X Y v - variance P xStar yStar X Y u ≤
      ∫ s in Set.Ioc u v,
        (-(2 * lam - sig ^ 2) * variance P xStar yStar X Y s +
         2 * (lam + sig ^ 2) * Real.sqrt (variance P xStar yStar X Y s) *
           (‖xStar - mfOuterConsensus P E α β X Y s‖ +
            Real.sqrt (∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P)) +
         sig ^ 2 * (‖xStar - mfOuterConsensus P E α β X Y s‖ ^ 2 +
           ∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P)) ∂nnvolume := by
  have hcM := hMF.continuous_mfOuterConsensus hE_cont hLow hHigh hα hβ
  have hcErr := hMF.continuous_innerConsensus_err_sq hE_cont hLow hHigh hβ yStar
  have hcRX : Continuous (fun s ↦ -(2 * lam - sig ^ 2) * varianceX P xStar X s +
      2 * (lam + sig ^ 2) * Real.sqrt (varianceX P xStar X s) *
        ‖xStar - mfOuterConsensus P E α β X Y s‖ +
      sig ^ 2 * ‖xStar - mfOuterConsensus P E α β X Y s‖ ^ 2) :=
    ((continuous_const.mul (hMF.continuous_varianceX xStar)).add
      ((continuous_const.mul (Real.continuous_sqrt.comp (hMF.continuous_varianceX xStar))).mul
        (continuous_const.sub hcM).norm)).add
      (continuous_const.mul ((continuous_const.sub hcM).norm.pow 2))
  have hcRY : Continuous (fun s ↦ -(2 * lam - sig ^ 2) * varianceY P yStar Y s +
      2 * (lam + sig ^ 2) * Real.sqrt (varianceY P yStar Y s) *
        Real.sqrt (∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P) +
      sig ^ 2 * ∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P) :=
    ((continuous_const.mul (hMF.continuous_varianceY yStar)).add
      ((continuous_const.mul (Real.continuous_sqrt.comp (hMF.continuous_varianceY yStar))).mul
        (Real.continuous_sqrt.comp hcErr))).add (continuous_const.mul hcErr)
  have hcR : Continuous (fun s ↦ -(2 * lam - sig ^ 2) * variance P xStar yStar X Y s +
      2 * (lam + sig ^ 2) * Real.sqrt (variance P xStar yStar X Y s) *
        (‖xStar - mfOuterConsensus P E α β X Y s‖ +
         Real.sqrt (∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P)) +
      sig ^ 2 * (‖xStar - mfOuterConsensus P E α β X Y s‖ ^ 2 +
        ∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P)) :=
    ((continuous_const.mul (hMF.continuous_variance xStar yStar)).add
      ((continuous_const.mul (Real.continuous_sqrt.comp (hMF.continuous_variance xStar yStar))).mul
        ((continuous_const.sub hcM).norm.add (Real.continuous_sqrt.comp hcErr)))).add
      (continuous_const.mul (((continuous_const.sub hcM).norm.pow 2).add hcErr))
  have hle : variance P xStar yStar X Y v - variance P xStar yStar X Y u ≤
      ∫ s in Set.Ioc u v, ((-(2 * lam - sig ^ 2) * varianceX P xStar X s +
        2 * (lam + sig ^ 2) * Real.sqrt (varianceX P xStar X s) *
          ‖xStar - mfOuterConsensus P E α β X Y s‖ +
        sig ^ 2 * ‖xStar - mfOuterConsensus P E α β X Y s‖ ^ 2) +
       (-(2 * lam - sig ^ 2) * varianceY P yStar Y s +
        2 * (lam + sig ^ 2) * Real.sqrt (varianceY P yStar Y s) *
          Real.sqrt (∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P) +
        sig ^ 2 * ∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P)) ∂nnvolume := by
    rw [integral_add (integrableOn_Ioc_of_continuous hcRX u v)
      (integrableOn_Ioc_of_continuous hcRY u v), variance_apply, variance_apply]
    linarith [hMF.varianceX_sub_le hE_cont hLow hHigh hα hβ hlam xStar huv,
      hMF.varianceY_sub_le hE_cont hLow hHigh hβ hlam yStar huv]
  refine hle.trans (setIntegral_mono_on (integrableOn_Ioc_of_continuous (hcRX.add hcRY) u v)
    (integrableOn_Ioc_of_continuous hcR u v) measurableSet_Ioc fun s _ ↦ ?_)
  have hsq : Real.sqrt (∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P) ^ 2 =
      ∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hvb := varBound_add_le (lam := lam) (sig := sig) hlam (varianceX_nonneg P xStar X s)
    (varianceY_nonneg P yStar Y s) (norm_nonneg (xStar - mfOuterConsensus P E α β X Y s))
    (Real.sqrt_nonneg (∫ ω, ‖yStar - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2 ∂P))
  rw [hsq] at hvb
  simpa only [variance_apply] using hvb

/-- Exact within-derivative of `r ↦ variance P xStar yStar X Y r.toNNReal` on `[0, ∞)` at any
`t ≥ 0`. -/
theorem IsMeanFieldCBO.hasDerivWithinAt_variance
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (xStar yStar : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r : ℝ ↦ variance P xStar yStar X Y r.toNNReal)
      ((∫ ω, (-2 * lam * inner ℝ (X t.toNNReal ω - xStar)
            (X t.toNNReal ω - mfOuterConsensus P E α β X Y t.toNNReal) +
          sig ^ 2 * ‖X t.toNNReal ω - mfOuterConsensus P E α β X Y t.toNNReal‖ ^ 2) ∂P) +
       (∫ ω, (-2 * lam * inner ℝ (Y t.toNNReal ω - yStar)
            (Y t.toNNReal ω - mfInnerConsensus P E β Y t.toNNReal (X t.toNNReal ω)) +
          sig ^ 2 * ‖Y t.toNNReal ω - mfInnerConsensus P E β Y t.toNNReal (X t.toNNReal ω)‖ ^ 2)
            ∂P))
      (Set.Ici 0) t := by
  let fX (s : ℝ≥0) : ℝ := ∫ ω, (-2 * lam * inner ℝ (X s ω - xStar)
    (X s ω - mfOuterConsensus P E α β X Y s) +
    sig ^ 2 * ‖X s ω - mfOuterConsensus P E α β X Y s‖ ^ 2) ∂P
  let fY (s : ℝ≥0) : ℝ := ∫ ω, (-2 * lam * inner ℝ (Y s ω - yStar)
    (Y s ω - mfInnerConsensus P E β Y s (X s ω)) +
    sig ^ 2 * ‖Y s ω - mfInnerConsensus P E β Y s (X s ω)‖ ^ 2) ∂P
  have hcFX := hMF.continuous_varDriftX hE_cont hLow hHigh hα hβ xStar
  have hcFY := hMF.continuous_varDriftY hE_cont hLow hHigh hβ yStar
  have hcF : Continuous (fun r : ℝ ↦ fX r.toNNReal + fY r.toNNReal) :=
    (hcFX.add hcFY).comp continuous_real_toNNReal
  have hd : HasDerivAt (fun r : ℝ ↦ variance P xStar yStar X Y 0 +
      ∫ s in (0 : ℝ)..r, (fX s.toNNReal + fY s.toNNReal)) (fX t.toNNReal + fY t.toNNReal) t :=
    (intervalIntegral.integral_hasDerivAt_right (hcF.intervalIntegrable 0 t)
      (hcF.stronglyMeasurableAtFilter _ _) hcF.continuousAt).const_add _
  have heq : Set.EqOn (fun r : ℝ ↦ variance P xStar yStar X Y r.toNNReal)
      (fun r : ℝ ↦ variance P xStar yStar X Y 0 +
        ∫ s in (0 : ℝ)..r, (fX s.toNNReal + fY s.toNNReal)) (Set.Ici 0) := fun r (hr : 0 ≤ r) ↦ by
    dsimp only
    have hint : ∫ s in (0 : ℝ)..r, (fX s.toNNReal + fY s.toNNReal) =
        (∫ s in Set.Ioc 0 r.toNNReal, fX s ∂nnvolume) +
          ∫ s in Set.Ioc 0 r.toNNReal, fY s ∂nnvolume := by
      rw [← integral_add (integrableOn_Ioc_of_continuous hcFX 0 r.toNNReal)
        (integrableOn_Ioc_of_continuous hcFY 0 r.toNNReal),
        integral_Ioc_eq_intervalIntegral zero_le, NNReal.coe_zero, Real.coe_toNNReal r hr]
    rw [hint, ← hMF.varianceX_sub_eq hE_cont hLow hHigh hα hβ xStar (u := 0) zero_le,
      ← hMF.varianceY_sub_eq hE_cont hLow hHigh hβ yStar (u := 0) zero_le,
      variance_apply, variance_apply]; ring
  exact hd.hasDerivWithinAt.congr heq (heq ht)

/-- Exact derivative of `r ↦ variance P xStar yStar X Y r.toNNReal` at every `t > 0`. -/
theorem IsMeanFieldCBO.hasDerivAt_variance
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (xStar yStar : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦ variance P xStar yStar X Y r.toNNReal)
      ((∫ ω, (-2 * lam * inner ℝ (X t.toNNReal ω - xStar)
            (X t.toNNReal ω - mfOuterConsensus P E α β X Y t.toNNReal) +
          sig ^ 2 * ‖X t.toNNReal ω - mfOuterConsensus P E α β X Y t.toNNReal‖ ^ 2) ∂P) +
       (∫ ω, (-2 * lam * inner ℝ (Y t.toNNReal ω - yStar)
            (Y t.toNNReal ω - mfInnerConsensus P E β Y t.toNNReal (X t.toNNReal ω)) +
          sig ^ 2 * ‖Y t.toNNReal ω - mfInnerConsensus P E β Y t.toNNReal (X t.toNNReal ω)‖ ^ 2)
            ∂P)) t :=
  (hMF.hasDerivWithinAt_variance hE_cont hLow hHigh hα hβ xStar yStar ht.le).hasDerivAt
    (Ici_mem_nhds ht)

/-- Repaired pointwise differential inequality for the cumulative variance at every `t > 0`. -/
theorem IsMeanFieldCBO.deriv_variance_le
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hlam : 0 ≤ lam) (xStar yStar : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    deriv (fun r : ℝ ↦ variance P xStar yStar X Y r.toNNReal) t ≤
      -(2 * lam - sig ^ 2) * variance P xStar yStar X Y t.toNNReal +
      2 * (lam + sig ^ 2) * Real.sqrt (variance P xStar yStar X Y t.toNNReal) *
        (‖xStar - mfOuterConsensus P E α β X Y t.toNNReal‖ +
         Real.sqrt (∫ ω, ‖yStar - mfInnerConsensus P E β Y t.toNNReal (X t.toNNReal ω)‖ ^ 2 ∂P)) +
      sig ^ 2 * (‖xStar - mfOuterConsensus P E α β X Y t.toNNReal‖ ^ 2 +
        ∫ ω, ‖yStar - mfInnerConsensus P E β Y t.toNNReal (X t.toNNReal ω)‖ ^ 2 ∂P) := by
  rw [(hMF.hasDerivAt_variance hE_cont hLow hHigh hα hβ xStar yStar ht).deriv]
  have hadd := add_le_add (hMF.varDriftX_le hlam xStar t.toNNReal)
    (hMF.varDriftY_le hE_cont hLow hHigh hβ hlam yStar t.toNNReal)
  refine hadd.trans ?_
  have hsq : Real.sqrt
      (∫ ω, ‖yStar - mfInnerConsensus P E β Y t.toNNReal (X t.toNNReal ω)‖ ^ 2 ∂P) ^ 2 =
      ∫ ω, ‖yStar - mfInnerConsensus P E β Y t.toNNReal (X t.toNNReal ω)‖ ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hvb := varBound_add_le (lam := lam) (sig := sig) hlam
    (varianceX_nonneg P xStar X t.toNNReal) (varianceY_nonneg P yStar Y t.toNNReal)
    (norm_nonneg (xStar - mfOuterConsensus P E α β X Y t.toNNReal))
    (Real.sqrt_nonneg
      (∫ ω, ‖yStar - mfInnerConsensus P E β Y t.toNNReal (X t.toNNReal ω)‖ ^ 2 ∂P))
  rw [hsq] at hvb
  simpa only [variance_apply] using hvb

end VarianceEvolution

/-! ### Fourth-Moment Exponential Grönwall Bound -/

section FourthMomentBound

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {B : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ}
  {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {lam sig α β : ℝ} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

private lemma exists_joint_localizing [IsProbabilityMeasure P] {σ : Fin d → ℝ≥0 → Ω → ℝ}
    (hσ : ∀ k, LocallyBrownianIntegrable ℱ P (σ k)) :
    ∃ ν : ℕ → Ω → WithTop ℝ≥0, (∀ R, IsStoppingTime ℱ (ν R)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun R ↦ ν R ω) atTop (𝓝 ⊤)) ∧
      ∀ R k, BrownianIntegrable ℱ P
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then σ k s ω else 0) := by
  classical
  choose τ hτ_loc _ _ hτ_bi using fun k ↦ (hσ k).exists_isLocalizingSequence_brownianIntegrable
  let ν (R : ℕ) (ω : Ω) : WithTop ℝ≥0 := Finset.univ.inf fun k ↦ τ k R ω
  have hlt_iff {R : ℕ} {ω : Ω} {a : WithTop ℝ≥0} : a < ν R ω ↔ a < ⊤ ∧ ∀ k, a < τ k R ω := by
    by_cases ha : a = ⊤
    · subst ha; simp [not_top_lt]
    · simp only [ha, lt_top_iff_ne_top, ne_eq, not_false_eq_true, true_and]
      refine ⟨fun h k ↦ h.trans_le (Finset.inf_le (Finset.mem_univ k)), fun h ↦ ?_⟩
      by_cases hne : (Finset.univ : Finset (Fin d)).Nonempty
      · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ (fun k ↦ τ k R ω) hne
        have hinf : ν R ω = τ k₀ R ω :=
          le_antisymm (Finset.inf_le (Finset.mem_univ k₀))
            (Finset.le_inf fun k _ ↦ hk₀ k (Finset.mem_univ k))
        exact hinf.symm ▸ h k₀
      · dsimp only [ν]; rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.inf_empty]
        exact lt_top_iff_ne_top.mpr ha
  have hν_stop (R : ℕ) : IsStoppingTime ℱ (ν R) := fun t ↦ by
    have heq : {ω | ν R ω ≤ (t : WithTop ℝ≥0)} = ⋃ k, {ω | τ k R ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun h ↦ by_contra fun hno ↦ ?_,
        fun ⟨k, hk⟩ ↦ (Finset.inf_le (Finset.mem_univ k)).trans hk⟩
      push Not at hno; exact (hlt_iff.mpr ⟨WithTop.coe_lt_top t, hno⟩).not_ge h
    rw [heq]; exact MeasurableSet.iUnion fun k ↦ (hτ_loc k).isStoppingTime R t
  refine ⟨ν, hν_stop, ?_, fun R k ↦ ?_⟩
  · filter_upwards [ae_all_iff.mpr fun k ↦ (hτ_loc k).tendsto_top] with ω hω
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun _ h ↦ absurd h not_top_lt⟩
    filter_upwards [Filter.eventually_all.mpr fun k ↦ (tendsto_order.mp (hω k)).1 a ha] with R hR
    exact hlt_iff.mpr ⟨ha, hR⟩
  · rw [show (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then σ k s ω else 0) =
        fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then
          (if (s : WithTop ℝ≥0) ≤ τ k R ω then σ k s ω else 0) else 0 by
      ext s ω; by_cases h : (s : WithTop ℝ≥0) ≤ ν R ω
      · rw [ite_eq_left h, ite_eq_left h,
          ite_eq_left (h.trans (Finset.inf_le (f := fun j ↦ τ j R ω) (Finset.mem_univ k)))]
      · rw [ite_eq_right h, ite_eq_right h]]
    exact (hτ_bi k R).ite_le (hν_stop R)

private lemma quartic_drift_le (hlam : 0 ≤ lam) (x m : EuclideanSpace ℝ (Fin d)) :
    2 * ‖x‖ ^ 2 * (-2 * lam * inner ℝ x (x - m) + sig ^ 2 * ‖x - m‖ ^ 2) +
        4 * sig ^ 2 * ∑ k : Fin d, (x k) ^ 2 * (x k - m k) ^ 2 ≤
      18 * sig ^ 2 * ‖x‖ ^ 4 + (lam + 6 * sig ^ 2) * ‖m‖ ^ 4 := by
  have hsum : ∑ k : Fin d, (x k) ^ 2 * (x k - m k) ^ 2 ≤ ‖x‖ ^ 2 * ‖x - m‖ ^ 2 := by
    have hle : ∑ k : Fin d, (x k) ^ 2 * (x k - m k) ^ 2 ≤ ∑ k : Fin d, ‖x‖ ^ 2 * (x k - m k) ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (by
        rw [norm_sq_eq_sum_sq]
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))
        (sq_nonneg _)
    refine hle.trans_eq ?_
    rw [← Finset.mul_sum]; congr 1
    rw [norm_sq_eq_sum_sq]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [PiLp.sub_apply]
  have hinner : -4 * lam * ‖x‖ ^ 2 * inner ℝ x (x - m) ≤ lam * ‖m‖ ^ 4 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have hcs : inner ℝ x m ≤ ‖x‖ * ‖m‖ := real_inner_le_norm x m
    have hy : 4 * ‖x‖ ^ 3 * ‖m‖ ≤ 3 * ‖x‖ ^ 4 + ‖m‖ ^ 4 := by
      nlinarith [sq_nonneg (‖x‖ - ‖m‖), sq_nonneg (‖x‖ + ‖m‖), sq_nonneg ‖x‖]
    have h2 : -4 * ‖x‖ ^ 2 * (‖x‖ ^ 2 - inner ℝ x m) ≤ ‖m‖ ^ 4 := by
      nlinarith [sq_nonneg ‖x‖, pow_nonneg (norm_nonneg x) 4]
    calc -4 * lam * ‖x‖ ^ 2 * (‖x‖ ^ 2 - inner ℝ x m)
        = lam * (-4 * ‖x‖ ^ 2 * (‖x‖ ^ 2 - inner ℝ x m)) := by ring
      _ ≤ lam * ‖m‖ ^ 4 := mul_le_mul_of_nonneg_left h2 hlam
  have hdiff : 6 * sig ^ 2 * ‖x‖ ^ 2 * ‖x - m‖ ^ 2 ≤
      18 * sig ^ 2 * ‖x‖ ^ 4 + 6 * sig ^ 2 * ‖m‖ ^ 4 := by
    have hsq : ‖x - m‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖m‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x m) 2
      nlinarith [sq_nonneg (‖x‖ - ‖m‖)]
    have h3 : 6 * ‖x‖ ^ 2 * ‖x - m‖ ^ 2 ≤ 18 * ‖x‖ ^ 4 + 6 * ‖m‖ ^ 4 := by
      nlinarith [sq_nonneg (‖x‖ ^ 2 - ‖m‖ ^ 2), sq_nonneg ‖x‖]
    exact (by ring_nf; exact le_rfl : 6 * sig ^ 2 * ‖x‖ ^ 2 * ‖x - m‖ ^ 2 ≤
      sig ^ 2 * (6 * ‖x‖ ^ 2 * ‖x - m‖ ^ 2)).trans
      ((mul_le_mul_of_nonneg_left h3 (sq_nonneg sig)).trans_eq (by ring))
  linarith [mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 4 * sig ^ 2 by positivity)]

private lemma pow_four_integral_norm_le [IsProbabilityMeasure P]
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : Measurable Z)
    (hZ4 : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) P) :
    (∫ ω, ‖Z ω‖ ∂P) ^ 4 ≤ ∫ ω, ‖Z ω‖ ^ 4 ∂P := by
  have h1 : MemLp (fun ω ↦ ‖Z ω‖) 2 P := by
    simpa only [sub_zero] using memLp_norm_sub_of_pow_four (0 : EuclideanSpace ℝ (Fin d)) hZ hZ4
  have h2 : MemLp (fun ω ↦ ‖Z ω‖ ^ 2) 2 P :=
    (memLp_two_iff_integrable_sq (hZ.norm.pow_const 2).aestronglyMeasurable).mpr
      (hZ4.congr (.of_forall fun _ ↦ by ring))
  have hc1 := integral_mul_le_sqrt_mul_sqrt h1 (memLp_const (1 : ℝ))
  have hc2 := integral_mul_le_sqrt_mul_sqrt h2 (memLp_const (1 : ℝ))
  simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one] at hc1 hc2
  have hs1 : (∫ ω, ‖Z ω‖ ∂P) ^ 2 ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂P :=
    (pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hc1 2).trans_eq
      (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _))
  have hs2 : (∫ ω, ‖Z ω‖ ^ 2 ∂P) ^ 2 ≤ ∫ ω, ‖Z ω‖ ^ 4 ∂P := by
    have h := (pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _) hc2 2).trans_eq
      (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _))
    simpa only [show ∀ ω, (‖Z ω‖ ^ 2) ^ 2 = ‖Z ω‖ ^ 4 from fun _ ↦ by ring] using h
  calc (∫ ω, ‖Z ω‖ ∂P) ^ 4 = ((∫ ω, ‖Z ω‖ ∂P) ^ 2) ^ 2 := by ring
    _ ≤ (∫ ω, ‖Z ω‖ ^ 2 ∂P) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hs1 2
    _ ≤ ∫ ω, ‖Z ω‖ ^ 4 ∂P := hs2

private lemma stoppedProcess_setIntegral_Iic {f : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    {s : ℝ≥0} {ω : Ω} :
    stoppedProcess (fun u ω' ↦ ∫ r in Set.Iic u, f r ω' ∂nnvolume) τ s ω =
      ∫ r in Set.Ioc 0 s, (if (r : WithTop ℝ≥0) ≤ τ ω then f r ω else 0) ∂nnvolume := by
  by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω
  · rw [stoppedProcess_eq_of_le hs, nnvolume_restrict_Iic_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      rw [ite_eq_left ((WithTop.coe_le_coe.mpr hr.2).trans hs)]
  · have hlt : τ ω < (s : WithTop ℝ≥0) := lt_of_not_ge hs
    cases hτ : τ ω with
    | top => exact (hs (hτ ▸ le_top)).elim
    | coe u =>
      have hus : u < s := WithTop.coe_lt_coe.mp (hτ ▸ hlt)
      rw [stoppedProcess_eq_of_ge hlt.le, show (τ ω).untopA = u by rw [hτ]; rfl,
        nnvolume_restrict_Iic_eq_Ioc]
      have hind : (fun r : ℝ≥0 ↦ if (r : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) then f r ω else 0) =
          (Set.Iic u).indicator (fun r ↦ f r ω) := by
        ext r; rw [Set.indicator_apply]
        by_cases hr : r ≤ u
        · rw [ite_eq_left (WithTop.coe_le_coe.mpr hr), ite_eq_left (Set.mem_Iic.mpr hr)]
        · rw [ite_eq_right (mt WithTop.coe_le_coe.mp hr), ite_eq_right (mt Set.mem_Iic.mp hr)]
      rw [hind, setIntegral_indicator measurableSet_Iic,
        show Set.Ioc 0 s ∩ Set.Iic u = Set.Ioc 0 u by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun ⟨⟨h0, _⟩, hu⟩ ↦ ⟨h0, hu⟩, fun ⟨h0, hu⟩ ↦ ⟨⟨h0, hu.trans hus.le⟩, hu⟩⟩]

/-- Exponential fourth-moment Grönwall bound for the outer mean-field CBO process `X` via
`ito_sq_multiLocal`, localizing stopping times, Fatou's lemma, and Picard-iteration Grönwall. -/
theorem IsMeanFieldCBO.fourthMomentX_le_exp
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (t : ℝ≥0) :
    ∫ ω, ‖X t ω‖ ^ 4 ∂P ≤
      (∫ ω, ‖X 0 ω‖ ^ 4 ∂P) *
        Real.exp ((18 * sig ^ 2 + (lam + 6 * sig ^ 2) * Real.exp (4 * α * (cHigh - cLow))) *
          (t : ℝ)) := by
  classical
  have := hMF.isIndepBrownian.isProbabilityMeasure
  let hBX := isFilteredIndepPreBrownian_comp hMF.isIndepBrownian Sum.inl_injective
  have hcBX : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun s ↦ B (Sum.inl k) s ω) :=
    fun k ↦ hMF.ae_continuous_B (Sum.inl k)
  let m : ℝ≥0 → EuclideanSpace ℝ (Fin d) := mfOuterConsensus P E α β X Y
  let b (k : Fin d) (r : ℝ≥0) (ω : Ω) : ℝ := -lam * (X r ω k - m r k)
  let σ (k : Fin d) (r : ℝ≥0) (ω : Ω) : ℝ := sig * (X r ω k - m r k)
  let S (r : ℝ≥0) (ω : Ω) : ℝ := ∑ k : Fin d, (X r ω k) ^ 2
  let bS (r : ℝ≥0) (ω : Ω) : ℝ := ∑ k : Fin d, (2 * X r ω k * b k r ω + (σ k r ω) ^ 2)
  let σS (k : Fin d) (r : ℝ≥0) (ω : Ω) : ℝ := 2 * X r ω k * σ k r ω
  let H (k : Fin d) (r : ℝ≥0) (ω : Ω) : ℝ := 2 * S r ω * σS k r ω
  let D (r : ℝ≥0) (ω : Ω) : ℝ := 2 * S r ω * bS r ω + ∑ k : Fin d, (σS k r ω) ^ 2
  have hS_norm (r : ℝ≥0) (ω : Ω) : S r ω = ‖X r ω‖ ^ 2 := (norm_sq_eq_sum_sq (X r ω)).symm
  have hS2_norm (r : ℝ≥0) (ω : Ω) : S r ω ^ 2 = ‖X r ω‖ ^ 4 := by rw [hS_norm]; ring
  have hσ_loc (k : Fin d) : LocallyBrownianIntegrable ℱ P (σ k) :=
    (hMF.brownianIntegrable_diffX hE_cont hLow hHigh hα hβ k).locallyBrownianIntegrable
  have hb_int (k : Fin d) := hMF.ae_integrableOn_driftX hE_cont hLow hHigh hα hβ k t
  have hS_pred : IsStronglyPredictable ℱ S := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    change StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ ∑ k : Fin d, (X p.1 p.2 k) ^ 2)
    exact Finset.stronglyMeasurable_fun_sum Finset.univ
      fun k _ ↦ (hMF.isStronglyPredictable_X k).pow 2
  have hS_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ S r ω) :=
    hMF.ae_continuous_vec_X.mono fun _ hω ↦ (hω.norm.pow 2).congr fun r ↦ (hS_norm r _).symm
  have hσS_loc (k : Fin d) : LocallyBrownianIntegrable ℱ P (σS k) := by
    rw [show σS k = fun r ω ↦ 2 * (X r ω k * σ k r ω) by ext; dsimp only [σS]; ring]
    exact ((hσ_loc k).mul_continuous_predictable (hMF.isStronglyPredictable_X k)
      (hMF.ae_continuous_X k)).const_mul 2
  have hH_loc (k : Fin d) : LocallyBrownianIntegrable ℱ P (H k) := by
    rw [show H k = fun r ω ↦ 2 * (S r ω * σS k r ω) by ext; dsimp only [H]; ring]
    exact ((hσS_loc k).mul_continuous_predictable hS_pred hS_cont).const_mul 2
  have hsq_coord (k : Fin d) : ∀ᵐ ω ∂P, ∀ s ≤ t, (X s ω k) ^ 2 - (X 0 ω k) ^ 2 =
      (hBX.coord_isFilteredPreBrownianReal k).localItoIntegral (σS k) s ω +
        ∫ r in Set.Iic s, (2 * X r ω k * b k r ω + (σ k r ω) ^ 2) ∂nnvolume := by
    have h1 := (hBX.coord_isFilteredPreBrownianReal k).ito_formula_contDiff_predictable
      (hcBX k) (f := fun x : ℝ ↦ x ^ 2) (contDiff_id.pow 2) (hMF.isStronglyPredictable_X k)
      (hMF.ae_continuous_X k) (hσ_loc k) (hb_int k) (hMF.sde_X k t)
    have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by ext x; simp [mul_comm]
    have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ ↦ (2 : ℝ) := by rw [hd1]; ext x; simp
    exact h1.mono fun _ hω s hs ↦ by
      have ht' := hω s hs; rw [hd2, hd1] at ht'
      simpa only [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul] using ht'
  have hbS_int : ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ bS r ω) (Set.Iic t) nnvolume := by
    have hcM := hMF.continuous_mfOuterConsensus hE_cont hLow hHigh hα hβ
    filter_upwards [ae_all_iff.mpr hMF.ae_continuous_X] with ω hω
    refine integrableOn_Iic_of_continuous (continuous_finsetSum Finset.univ fun k _ ↦ ?_) t
    have hmk : Continuous (fun r ↦ m r k) := (EuclideanSpace.proj k).continuous.comp hcM
    exact ((continuous_const.mul (hω k)).mul (continuous_const.mul ((hω k).sub hmk))).add
      ((continuous_const.mul ((hω k).sub hmk)).pow 2)
  have hS_eq : ∀ᵐ ω ∂P, ∀ s ≤ t,
      S s ω = S 0 ω + multiLocalItoIntegral hBX σS s ω + ∫ r in Set.Iic s, bS r ω ∂nnvolume := by
    have hcM := hMF.continuous_mfOuterConsensus hE_cont hLow hHigh hα hβ
    filter_upwards [ae_all_iff.mpr hsq_coord, ae_all_iff.mpr hMF.ae_continuous_X] with
      ω hsqω hω s hs
    have hint_k (k : Fin d) : IntegrableOn (fun r ↦ 2 * X r ω k * b k r ω + (σ k r ω) ^ 2)
        (Set.Iic s) nnvolume := by
      have hmk : Continuous (fun r ↦ m r k) := (EuclideanSpace.proj k).continuous.comp hcM
      exact integrableOn_Iic_of_continuous
        (((continuous_const.mul (hω k)).mul (continuous_const.mul ((hω k).sub hmk))).add
          ((continuous_const.mul ((hω k).sub hmk)).pow 2)) s
    rw [show ∫ r in Set.Iic s, bS r ω ∂nnvolume =
        ∑ k : Fin d, ∫ r in Set.Iic s, (2 * X r ω k * b k r ω + (σ k r ω) ^ 2) ∂nnvolume from
      integral_finsetSum Finset.univ fun k _ ↦ hint_k k, multiLocalItoIntegral_apply]
    have hsum : S s ω - S 0 ω = ∑ k : Fin d,
        ((hBX.coord_isFilteredPreBrownianReal k).localItoIntegral (σS k) s ω +
          ∫ r in Set.Iic s, (2 * X r ω k * b k r ω + (σ k r ω) ^ 2) ∂nnvolume) := by
      dsimp only [S]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hsqω k s hs
    rw [Finset.sum_add_distrib] at hsum; linarith
  have hS2_eq := hBX.ito_sq_multiLocal hcBX hS_pred hS_cont hσS_loc hbS_int hS_eq
  let Cexp : ℝ := Real.exp (4 * α * (cHigh - cLow))
  let Kexp : ℝ := 18 * sig ^ 2 + (lam + 6 * sig ^ 2) * Cexp
  have hKexp_nn : 0 ≤ Kexp := by positivity
  let U (r : ℝ≥0) (ω : Ω) : ℝ :=
    18 * sig ^ 2 * ‖X r ω‖ ^ 4 + (lam + 6 * sig ^ 2) * Cexp * ∫ ω', ‖X r ω'‖ ^ 4 ∂P
  have hD_le_U (r : ℝ≥0) (ω : Ω) : D r ω ≤ U r ω := by
    have hD_rew : D r ω = 2 * ‖X r ω‖ ^ 2 * (-2 * lam * inner ℝ (X r ω) (X r ω - m r) +
        sig ^ 2 * ‖X r ω - m r‖ ^ 2) +
        4 * sig ^ 2 * ∑ k : Fin d, (X r ω k) ^ 2 * (X r ω k - m r k) ^ 2 := by
      dsimp only [D, bS, σS, b, σ]
      rw [hS_norm r ω, Finset.sum_add_distrib, inner_eq_sum_mul,
        norm_sq_eq_sum_sq (X r ω - m r), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · congr 1; congr 1 <;>
          refine Finset.sum_congr rfl fun k _ ↦ by simp only [PiLp.sub_apply]; ring
      · exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hm4 : ‖m r‖ ^ 4 ≤ Cexp * ∫ ω', ‖X r ω'‖ ^ 4 ∂P := by
      have hm1 := hMF.norm_mfOuterConsensus_le hE_cont hLow hHigh hα hβ r
      have hp4 := pow_le_pow_left₀ (norm_nonneg _) hm1 4
      rw [mul_pow, ← Real.exp_nat_mul] at hp4
      have hexp : ((4 : ℕ) : ℝ) * (α * (cHigh - cLow)) = 4 * α * (cHigh - cLow) := by
        push_cast; ring
      rw [hexp] at hp4
      exact hp4.trans (mul_le_mul_of_nonneg_left
        (pow_four_integral_norm_le (hMF.measurable_X r) (hMF.integrable_norm_pow_four_X r))
        (Real.exp_pos _).le)
    rw [hD_rew]
    have hmul : (lam + 6 * sig ^ 2) * ‖m r‖ ^ 4 ≤
        (lam + 6 * sig ^ 2) * Cexp * ∫ ω', ‖X r ω'‖ ^ 4 ∂P :=
      (mul_le_mul_of_nonneg_left hm4 (by positivity)).trans_eq (by ring)
    exact (quartic_drift_le hlam (X r ω) (m r)).trans (add_le_add le_rfl hmul)
  have hU_nn (r : ℝ≥0) (ω : Ω) : 0 ≤ U r ω := by
    have h1 : 0 ≤ ∫ ω', ‖X r ω'‖ ^ 4 ∂P := integral_nonneg fun _ ↦ by positivity
    dsimp only [U]; positivity
  obtain ⟨Mt, hMt_nn, hMt⟩ := hMF.exists_fourthMoment_X t
  obtain ⟨Km, _, hKm⟩ := hMF.exists_bound_mfOuter hE_cont hLow hHigh hα hβ t
  have hD_pred : IsStronglyPredictable ℱ D := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hbS_p : IsStronglyPredictable ℱ bS :=
      Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        ((StronglyMeasurable.const_mul (hMF.isStronglyPredictable_X k) 2).mul
          (((hMF.isStronglyPredictable_X k).sub
            (hMF.isStronglyPredictable_mfOuter hE_cont hLow hHigh hα hβ k)).const_mul (-lam))).add
          ((hMF.brownianIntegrable_diffX hE_cont hLow hHigh hα hβ k).isStronglyPredictable.pow 2)
    have hsq_p : IsStronglyPredictable ℱ (fun r ω ↦ ∑ k : Fin d, (σS k r ω) ^ 2) :=
      Finset.stronglyMeasurable_fun_sum Finset.univ
        fun k _ ↦ (hσS_loc k).isStronglyPredictable.pow 2
    exact ((hS_pred.const_mul 2).mul hbS_p).add hsq_p
  have hD_prod : Integrable (Function.uncurry D) ((timeMeasure t).prod P) := by
    let A : ℝ := (4 * |lam| + 6 * sig ^ 2) * (1 + 2 * (1 + Km ^ 2)) * 2
    refine integrable_prod_of_fourthMoment_dom (Φ := fun r ω ↦ ‖X r ω‖) t (A := A) (M := Mt)
      (by positivity) hD_pred (fun r hr ↦ (hMt r hr).1) (fun r hr ↦ (hMt r hr).2) fun r hr ω ↦ ?_
    have hD_rew : D r ω = 2 * ‖X r ω‖ ^ 2 * (-2 * lam * inner ℝ (X r ω) (X r ω - m r) +
        sig ^ 2 * ‖X r ω - m r‖ ^ 2) +
        4 * sig ^ 2 * ∑ k : Fin d, (X r ω k) ^ 2 * (X r ω k - m r k) ^ 2 := by
      dsimp only [D, bS, σS, b, σ]
      rw [hS_norm r ω, Finset.sum_add_distrib, inner_eq_sum_mul,
        norm_sq_eq_sum_sq (X r ω - m r), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · congr 1; congr 1 <;>
          refine Finset.sum_congr rfl fun k _ ↦ by simp only [PiLp.sub_apply]; ring
      · exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum : ∑ k : Fin d, (X r ω k) ^ 2 * (X r ω k - m r k) ^ 2 ≤
        ‖X r ω‖ ^ 2 * ‖X r ω - m r‖ ^ 2 := by
      have hle : ∑ k : Fin d, (X r ω k) ^ 2 * (X r ω k - m r k) ^ 2 ≤
          ∑ k : Fin d, ‖X r ω‖ ^ 2 * (X r ω k - m r k) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (by
          rw [norm_sq_eq_sum_sq]
          exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))
          (sq_nonneg _)
      refine hle.trans_eq ?_
      rw [← Finset.mul_sum]; congr 1
      rw [norm_sq_eq_sum_sq]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [PiLp.sub_apply]
    have hdm : ‖X r ω - m r‖ ^ 2 ≤ 2 * (1 + Km ^ 2) * (1 + ‖X r ω‖ ^ 2) :=
      norm_sub_sq_le_sq (hKm r hr)
    have hcs := abs_real_inner_le_norm (X r ω) (X r ω - m r)
    have hprod : ‖X r ω‖ * ‖X r ω - m r‖ ≤ ‖X r ω‖ ^ 2 + ‖X r ω - m r‖ ^ 2 := by
      nlinarith [sq_nonneg (‖X r ω‖ - ‖X r ω - m r‖)]
    have h1 : |2 * ‖X r ω‖ ^ 2 * (-2 * lam * inner ℝ (X r ω) (X r ω - m r) +
        sig ^ 2 * ‖X r ω - m r‖ ^ 2)| ≤
        2 * ‖X r ω‖ ^ 2 * ((2 * |lam| + sig ^ 2) * (‖X r ω‖ ^ 2 + ‖X r ω - m r‖ ^ 2)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ‖X r ω‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (abs_varDrift_le (lam := lam) (sig := sig) _ _) (by positivity)
    have h2 : |4 * sig ^ 2 * ∑ k : Fin d, (X r ω k) ^ 2 * (X r ω k - m r k) ^ 2| ≤
        4 * sig ^ 2 * (‖X r ω‖ ^ 2 * ‖X r ω - m r‖ ^ 2) := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    have h3 : ‖X r ω‖ ^ 2 * (‖X r ω‖ ^ 2 + ‖X r ω - m r‖ ^ 2) ≤
        (1 + 2 * (1 + Km ^ 2)) * (2 * (1 + ‖X r ω‖ ^ 4)) := by
      have hsq2 : ‖X r ω‖ ^ 2 * (1 + ‖X r ω‖ ^ 2) ≤ 2 * (1 + ‖X r ω‖ ^ 4) := by
        nlinarith [sq_nonneg (‖X r ω‖ ^ 2 - 1)]
      have hle : ‖X r ω‖ ^ 2 + ‖X r ω - m r‖ ^ 2 ≤ (1 + 2 * (1 + Km ^ 2)) * (1 + ‖X r ω‖ ^ 2) := by
        nlinarith [sq_nonneg Km, sq_nonneg ‖X r ω‖]
      calc ‖X r ω‖ ^ 2 * (‖X r ω‖ ^ 2 + ‖X r ω - m r‖ ^ 2)
          ≤ ‖X r ω‖ ^ 2 * ((1 + 2 * (1 + Km ^ 2)) * (1 + ‖X r ω‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hle (sq_nonneg _)
        _ = (1 + 2 * (1 + Km ^ 2)) * (‖X r ω‖ ^ 2 * (1 + ‖X r ω‖ ^ 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq2 (by positivity)
    rw [hD_rew]
    have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
    have h4 : 2 * ‖X r ω‖ ^ 2 * ((2 * |lam| + sig ^ 2) * (‖X r ω‖ ^ 2 + ‖X r ω - m r‖ ^ 2)) +
        4 * sig ^ 2 * (‖X r ω‖ ^ 2 * ‖X r ω - m r‖ ^ 2) ≤
        (4 * |lam| + 6 * sig ^ 2) * (‖X r ω‖ ^ 2 * (‖X r ω‖ ^ 2 + ‖X r ω - m r‖ ^ 2)) := by
      have hsig_le : 4 * sig ^ 2 * (‖X r ω‖ ^ 2 * ‖X r ω - m r‖ ^ 2) ≤
          4 * sig ^ 2 * (‖X r ω‖ ^ 2 * (‖X r ω‖ ^ 2 + ‖X r ω - m r‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _))
          (by positivity)
      linarith
    exact (htri.trans h4).trans
      ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by dsimp only [A]; ring))
  have hU_prod : Integrable (Function.uncurry U) ((timeMeasure t).prod P) := by
    have hφ_m : StronglyMeasurable (fun r : ℝ≥0 ↦ ∫ ω', ‖X r ω'‖ ^ 4 ∂P) :=
      ((hMF.isStronglyPredictable_vec_X.mono ℱ.predictable_le_prod).norm.pow 4).integral_prod_right'
    have hU_pred : IsStronglyPredictable ℱ U :=
      (((hMF.isStronglyPredictable_vec_X.norm.pow 4).const_mul (18 * sig ^ 2)).add
        ((hφ_m.comp_measurable ℱ.measurable_fst_predictable).const_mul
          ((lam + 6 * sig ^ 2) * Cexp)))
    refine integrable_prod_of_fourthMoment_dom (Φ := fun r ω ↦ ‖X r ω‖) t
      (A := 18 * sig ^ 2 + (lam + 6 * sig ^ 2) * Cexp * Mt) (M := Mt) (by positivity) hU_pred
      (fun r hr ↦ (hMt r hr).1) (fun r hr ↦ (hMt r hr).2) fun r hr ω ↦ by
        rw [abs_of_nonneg (hU_nn r ω)]; dsimp only [U]
        have h1 := (hMt r hr).2
        have hCexp : 0 ≤ (lam + 6 * sig ^ 2) * Cexp := by positivity
        have hmul : (lam + 6 * sig ^ 2) * Cexp * ∫ ω', ‖X r ω'‖ ^ 4 ∂P ≤
            (lam + 6 * sig ^ 2) * Cexp * Mt := mul_le_mul_of_nonneg_left h1 hCexp
        nlinarith [sq_nonneg sig, pow_nonneg (norm_nonneg (X r ω)) 4, mul_nonneg hCexp hMt_nn]
  obtain ⟨ν, hν_stop, hν_top, hν_bi⟩ := exists_joint_localizing hH_loc
  have hgr : ∀ s ≤ t, ∫ ω, ‖X s ω‖ ^ 4 ∂P ≤
      (∫ ω, ‖X 0 ω‖ ^ 4 ∂P) + Kexp * ∫ r in Set.Ioc 0 s, (∫ ω, ‖X r ω‖ ^ 4 ∂P) ∂nnvolume := by
    intro s hs
    let RHS : ℝ :=
      (∫ ω, ‖X 0 ω‖ ^ 4 ∂P) + Kexp * ∫ r in Set.Ioc 0 s, (∫ ω, ‖X r ω‖ ^ 4 ∂P) ∂nnvolume
    have hRHS_nn : 0 ≤ RHS := add_nonneg (integral_nonneg fun _ ↦ by positivity)
      (mul_nonneg hKexp_nn (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
        integral_nonneg fun _ ↦ by positivity))
    have hprod_le {f : ℝ≥0 → Ω → ℝ}
        (hf : Integrable (Function.uncurry f) ((timeMeasure t).prod P)) :
        Integrable (Function.uncurry f) ((timeMeasure s).prod P) :=
      hf.mono_measure (Measure.prod_mono (by
        rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hs) le_rfl) le_rfl)
    have hR_bound (R : ℕ) :
        AEMeasurable
          (fun ω ↦ ENNReal.ofReal (stoppedProcess (fun u ω' ↦ ‖X u ω'‖ ^ 4) (ν R) s ω)) P ∧
        ∫⁻ ω, ENNReal.ofReal (stoppedProcess (fun u ω' ↦ ‖X u ω'‖ ^ 4) (ν R) s ω) ∂P ≤
          ENNReal.ofReal RHS := by
      let HR (k : Fin d) (r : ℝ≥0) (ω : Ω) : ℝ :=
        if (r : WithTop ℝ≥0) ≤ ν R ω then H k r ω else 0
      let DR (r : ℝ≥0) (ω : Ω) : ℝ := if (r : WithTop ℝ≥0) ≤ ν R ω then D r ω else 0
      have hDR_prod : Integrable (Function.uncurry DR) ((timeMeasure s).prod P) :=
        (hprod_le hD_prod).mono
          ((IsStronglyPredictable.ite_le hD_pred (hν_stop R)).mono
            ℱ.predictable_le_prod).aestronglyMeasurable
          (.of_forall fun p ↦ by dsimp only [Function.uncurry, DR]; split_ifs <;> simp)
      have hAR_int : Integrable (fun ω ↦ ∫ r in Set.Ioc 0 s, DR r ω ∂nnvolume) P := by
        simpa only [timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair] using
          hDR_prod.integral_prod_right
      have hMR_int : Integrable (indepMultiIto hBX HR s) P :=
        (hBX.memLp_indepMultiIto hcBX (hν_bi R) s).integrable one_le_two
      have hae : stoppedProcess (fun u ω' ↦ ‖X u ω'‖ ^ 4) (ν R) s =ᵐ[P] fun ω ↦
          ‖X 0 ω‖ ^ 4 + indepMultiIto hBX HR s ω + ∫ r in Set.Ioc 0 s, DR r ω ∂nnvolume := by
        filter_upwards [hS2_eq,
          hBX.stoppedProcess_multiLocalItoIntegral_indist hcBX hH_loc (hν_stop R),
          hBX.multiLocalItoIntegral_eq_indepMultiIto_indist hcBX (hν_bi R)] with ω hS2ω hst hloc
        have hstep (u : ℝ≥0) (hu : u ≤ t) : ‖X u ω‖ ^ 4 = ‖X 0 ω‖ ^ 4 +
            multiLocalItoIntegral hBX H u ω + ∫ r in Set.Iic u, D r ω ∂nnvolume := by
          have := hS2ω u hu; rw [hS2_norm u ω, hS2_norm 0 ω] at this; linarith
        have hval : stoppedProcess (fun u ω' ↦ ‖X u ω'‖ ^ 4) (ν R) s ω =
            ‖X 0 ω‖ ^ 4 + stoppedProcess (multiLocalItoIntegral hBX H) (ν R) s ω +
              stoppedProcess (fun u ω' ↦ ∫ r in Set.Iic u, D r ω' ∂nnvolume) (ν R) s ω := by
          by_cases hle : (s : WithTop ℝ≥0) ≤ ν R ω
          · simp only [stoppedProcess_eq_of_le hle]; exact hstep s hs
          · have hlt := lt_of_not_ge hle
            cases hν : ν R ω with
            | top => exact (hle (hν ▸ le_top)).elim
            | coe u =>
              have hut : u ≤ t := (WithTop.coe_lt_coe.mp (hν ▸ hlt)).le.trans hs
              simp only [stoppedProcess_eq_of_ge hlt.le,
                show (ν R ω).untopA = u by rw [hν]; rfl]
              exact hstep u hut
        rw [hval, hst s, hloc s, stoppedProcess_setIntegral_Iic]
      have h0M_int : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 4 + indepMultiIto hBX HR s ω) P :=
        (hMF.integrable_norm_pow_four_X 0).add hMR_int
      have hZ_int : Integrable (stoppedProcess (fun u ω' ↦ ‖X u ω'‖ ^ 4) (ν R) s) P :=
        (h0M_int.add hAR_int).congr hae.symm
      refine ⟨hZ_int.aemeasurable.ennreal_ofReal, ?_⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hZ_int (.of_forall fun ω ↦ by
        dsimp only [stoppedProcess]; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_congr_ae hae, integral_add h0M_int hAR_int,
        integral_add (hMF.integrable_norm_pow_four_X 0) hMR_int,
        hBX.integral_indepMultiIto_eq_zero hcBX (hν_bi R) s, add_zero]
      have hfub_DR : ∫ ω, (∫ r in Set.Ioc 0 s, DR r ω ∂nnvolume) ∂P =
          ∫ p, Function.uncurry DR p ∂((timeMeasure s).prod P) := by
        simpa only [timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair] using
          (integral_prod_symm (Function.uncurry DR) hDR_prod).symm
      have hfub_U : ∫ p, Function.uncurry U p ∂((timeMeasure s).prod P) =
          Kexp * ∫ r in Set.Ioc 0 s, (∫ ω, ‖X r ω‖ ^ 4 ∂P) ∂nnvolume := by
        have hUs := hprod_le hU_prod
        rw [integral_prod (Function.uncurry U) hUs, timeMeasure_eq_nnvolume_restrict,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
        dsimp only [Function.uncurry, U, Kexp]
        rw [integral_add ((hMF.integrable_norm_pow_four_X r).const_mul _) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul]; ring
      have hDR_le_U : ∫ p, Function.uncurry DR p ∂((timeMeasure s).prod P) ≤
          ∫ p, Function.uncurry U p ∂((timeMeasure s).prod P) :=
        integral_mono hDR_prod (hprod_le hU_prod) fun p ↦ by
          dsimp only [Function.uncurry, DR]; split_ifs
          · exact hD_le_U p.1 p.2
          · exact hU_nn p.1 p.2
      linarith
    have hlim_ae : ∀ᵐ ω ∂P, ENNReal.ofReal (‖X s ω‖ ^ 4) =
        liminf (fun R ↦ ENNReal.ofReal (stoppedProcess (fun u ω' ↦ ‖X u ω'‖ ^ 4) (ν R) s ω))
          atTop := by
      filter_upwards [hν_top] with ω hω
      refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
      filter_upwards [(tendsto_order.mp hω).1 (s : WithTop ℝ≥0) (WithTop.coe_lt_top s)] with R hR
      rw [stoppedProcess_eq_of_le hR.le]
    have hfatou : ENNReal.ofReal (∫ ω, ‖X s ω‖ ^ 4 ∂P) ≤ ENNReal.ofReal RHS := by
      rw [ofReal_integral_eq_lintegral_ofReal (hMF.integrable_norm_pow_four_X s)
        (.of_forall fun _ ↦ by positivity), lintegral_congr_ae hlim_ae]
      exact (lintegral_liminf_le' fun R ↦ (hR_bound R).1).trans
        (liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun R ↦ (hR_bound R).2)))
    exact (ENNReal.ofReal_le_ofReal_iff hRHS_nn).mp hfatou
  have hφ_m : AEStronglyMeasurable (fun s : ℝ≥0 ↦ ∫ ω, ‖X s ω‖ ^ 4 ∂P)
      (nnvolume.restrict (Set.Ioc 0 t)) :=
    ((hMF.isStronglyPredictable_vec_X.mono ℱ.predictable_le_prod).norm.pow 4
      ).integral_prod_right'.aestronglyMeasurable
  exact le_mul_exp_of_le_add_mul_setIntegral_Ioc hφ_m
    (fun _ _ ↦ integral_nonneg fun _ ↦ by positivity) (fun s hs ↦ (hMt s hs).2) hKexp_nn
    hgr t le_rfl

/-- Explicit `β`- and `t`-independent perturbation constant `C₁^α` for the dynamic outer
quantitative Laplace principle, obtained by substituting the horizon-`T` fourth-moment Grönwall
bound into `outerPerturbConst`. -/
noncomputable def outerPerturbConstDyn (α cLow cHigh L cBar2 M40 T lam sig : ℝ) : ℝ :=
  outerPerturbConst α cLow cHigh L cBar2
    (M40 * Real.exp ((18 * sig ^ 2 + (lam + 6 * sig ^ 2) * Real.exp (4 * α * (cHigh - cLow))) * T))

lemma outerPerturbConstDyn_def (α cLow cHigh L cBar2 M40 T lam sig : ℝ) :
    outerPerturbConstDyn α cLow cHigh L cBar2 M40 T lam sig =
      outerPerturbConst α cLow cHigh L cBar2
        (M40 * Real.exp
          ((18 * sig ^ 2 + (lam + 6 * sig ^ 2) * Real.exp (4 * α * (cHigh - cLow))) * T)) := rfl

/-- Positivity of `outerPerturbConstDyn` under positive `α, L` and nonnegative `cBar2, M40`
with `cLow ≤ cHigh`. -/
theorem outerPerturbConstDyn_pos {α cLow cHigh L cBar2 M40 T lam sig : ℝ}
    (hα : 0 < α) (hc : cLow ≤ cHigh) (hL : 0 < L) (hcBar2 : 0 ≤ cBar2) (hM40 : 0 ≤ M40) :
    0 < outerPerturbConstDyn α cLow cHigh L cBar2 M40 T lam sig :=
  outerPerturbConst_pos hα hc hL hcBar2 (mul_nonneg hM40 (Real.exp_pos _).le)

/-- Dynamic quantitative Laplace principle for the outer mean-field consensus point: for every
`t ≤ T`, the error `‖x* - X_{α, β}(ρ_t^X, ρ_t^Y)‖` satisfies the quantitative Laplace bound with
the `β`- and `t`-independent constant `outerPerturbConstDyn`. -/
theorem IsMeanFieldCBO.norm_xStar_sub_outerConsensus_le
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {xStar yStar : EuclideanSpace ℝ (Fin d)}
    {yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {cLow cHigh L cBar1 cBar2 EInf eta nu R0 EInfStar etaStar : ℝ}
    (hL : IsMinMaxLandscape E xStar yStar yBar cLow cHigh L cBar1 cBar2 EInf eta nu R0
      EInfStar etaStar)
    {T : ℝ≥0} {qStar : ℝ} (hlam : 0 ≤ lam)
    (hqStar : 0 < qStar) (hqStar_le : qStar ≤ EInfStar / 2)
    (hα : 0 < α) (hβ : 0 ≤ β) {t : ℝ≥0} (ht : t ≤ T)
    (hρX_pos : 0 <
      ((P.map (X t)) (linfClosedBall xStar (outerRadius E yBar xStar R0 qStar))).toReal) :
    ‖xStar - mfOuterConsensus P E α β X Y t‖ ≤
      (2 * qStar) ^ nu / etaStar +
        Real.exp (-α * qStar) /
          ((P.map (X t)) (linfClosedBall xStar (outerRadius E yBar xStar R0 qStar))).toReal *
          ∫ ω, ‖X t ω - xStar‖ ∂P +
        outerPerturbConstDyn α cLow cHigh L cBar2 (∫ ω, ‖X 0 ω‖ ^ 4 ∂P) (T : ℝ) lam sig *
          Real.sqrt (∫ ω, ‖yBar (X t ω) - mfInnerConsensus P E β Y t (X t ω)‖ ^ 2 ∂P) := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  have hPX : IsProbabilityMeasure (P.map (X t)) :=
    (Measure.isProbabilityMeasure_map_iff (hMF.measurable_X t).aemeasurable).mpr inferInstance
  have hPY : IsProbabilityMeasure (P.map (Y t)) :=
    (Measure.isProbabilityMeasure_map_iff (hMF.measurable_Y t).aemeasurable).mpr inferInstance
  have hX4_mem : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) 2 (P.map (X t)) := by
    obtain ⟨_, hM⟩ := hMF.fourthMoment_bound t
    exact (memLp_map_measure_iff (continuous_norm.pow 2).aestronglyMeasurable
      (hMF.measurable_X t).aemeasurable).mpr (hM t le_rfl).1
  have hY_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) (P.map (Y t)) :=
    (integrable_map_measure continuous_norm.aestronglyMeasurable
      (hMF.measurable_Y t).aemeasurable).mpr (hMF.integrable_norm_Y t)
  let Kexp : ℝ :=
    18 * sig ^ 2 + (lam + 6 * sig ^ 2) * Real.exp (4 * α * (cHigh - cLow))
  have hKexp_nn : 0 ≤ Kexp := by positivity
  have hM4_t : ∫ x, ‖x‖ ^ 4 ∂(P.map (X t)) ≤
      (∫ ω, ‖X 0 ω‖ ^ 4 ∂P) * Real.exp (Kexp * (T : ℝ)) := by
    have hmap : ∫ x, ‖x‖ ^ 4 ∂(P.map (X t)) = ∫ ω, ‖X t ω‖ ^ 4 ∂P :=
      integral_map (hMF.measurable_X t).aemeasurable
        (show Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 4) from
          continuous_norm.pow 4).aestronglyMeasurable
    rw [hmap]
    exact (hMF.fourthMomentX_le_exp hL.continuous_E hL.cLow_le hL.le_cHigh hα.le hβ hlam t).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hKexp_nn))
        (integral_nonneg fun _ ↦ by positivity))
  have hstatic := Papers.arxiv_2407_17373.norm_xStar_sub_outerConsensus_le hL hX4_mem hY_int
    hM4_t hqStar hqStar_le hα hβ hρX_pos
  have hint_x : ∫ x, ‖x - xStar‖ ∂(P.map (X t)) = ∫ ω, ‖X t ω - xStar‖ ∂P :=
    integral_map (hMF.measurable_X t).aemeasurable
      (continuous_id.sub continuous_const).norm.aestronglyMeasurable
  have hc_err : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖yBar x - innerConsensus E β (P.map (Y t)) x‖ ^ 2) := by
    have hc_yBar : Continuous yBar :=
      (LipschitzWith.of_dist_le_mul (K := ⟨cBar1, hL.cBar1_pos.le⟩) fun x₁ x₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        change ‖yBar x₁ - yBar x₂‖ ≤ cBar1 * ‖x₁ - x₂‖
        exact hL.lip_yBar x₁ x₂).continuous
    have hc_ic : Continuous (fun x ↦ innerConsensus E β (P.map (Y t)) x) :=
      (hMF.continuous_mfInnerConsensus hL.continuous_E hL.cLow_le hL.le_cHigh hβ).comp
        (continuous_const.prodMk continuous_id)
    exact (hc_yBar.sub hc_ic).norm.pow 2
  have hint_err : ∫ x, ‖yBar x - innerConsensus E β (P.map (Y t)) x‖ ^ 2 ∂(P.map (X t)) =
      ∫ ω, ‖yBar (X t ω) - mfInnerConsensus P E β Y t (X t ω)‖ ^ 2 ∂P :=
    integral_map (hMF.measurable_X t).aemeasurable hc_err.aestronglyMeasurable
  rw [mfOuterConsensus_apply, outerPerturbConstDyn_def]
  rw [hint_x, hint_err] at hstatic
  exact hstatic

end FourthMomentBound

end Papers.arxiv_2407_17373

end
