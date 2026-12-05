module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Kazemi, Tolga M. Duman, "Capacity
   Bounds for the Poisson-Repeat Channel", arXiv:2410.02342 (v1),
   https://arxiv.org/abs/2410.02342. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2410_02342.PerBitBounds

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Countable Base-2 Shannon Entropy, Poisson Entropy Bound, and Conditional Output Entropy

Formalizes the countable base-$2$ Shannon entropy infrastructure, the Cover–Thomas Theorem 8.6.5 /
Adell–Lekuona–Yu (2010) Poisson Shannon entropy upper bound (Section V, lines 521–526), and the
single-block conditional output entropy series decomposition (Section V, Eq. `\eqref{cond_ent}`,
lines 479–488) of Mohammad Kazemi and Tolga M. Duman, *Capacity Bounds for the Poisson-Repeat
Channel* (`arXiv:2410.02342v1`):

- **Base-$2$ countable Shannon entropy and Poisson Shannon entropy $H(V_i) = H(Z_{L\lambda})$
  (Section V, lines 467–526)**:
  - `countablePMFEntropyBase2` and `poissonEntropyBase2` ($H(Z_\lambda)$ in bits).
  - Moment series and summability (`hasSum_poissonPMF_mul_natCast`,
    `hasSum_poissonPMF_mul_sq_sub`, `summable_negMulLog_poissonPMF`).
  - **Cover–Thomas Theorem 8.6.5 / Adell–Lekuona–Yu (2010) Poisson entropy upper bound
    (Section V, line 523, `poissonEntropyBase2_le_half_logb`)**:
    $$H(Z_\lambda) \le
      \frac{1}{2} \log_2 \!\left(2\pi e \left(\lambda + \frac{1}{12}\right)\right).$$
- **Section V, Eq. `\eqref{cond_ent}` (single-block conditional output entropy given output length,
  lines 479–488)**:
  - `prcSingleBlockCondEntropyAtLength` ($H(Y_i \mid V_i = v)$ on binary words of length $v$).
  - `prcSingleBlockCondEntropyGivenLength`
    ($H(Y_i \mid V_i) = \sum_{v=0}^\infty P(V_i = v) H(Y_i \mid V_i = v)$).
  - `summable_prcSingleBlockCondEntropyAtLength` and `summable_negMulLog_prcOutputPMF`.
  - `prcSingleBlockCondEntropyGivenLength_eq_sub` ($H(Y_i) = H(V_i) + H(Y_i \mid V_i)$).
- **Section V, Eq. `\eqref{LB1}` (side-information mutual-information decomposition and countable
  Shannon entropy subadditivity, lines 442–501)**:
  - `rvMutualInfo_sideInfo_decomposition`, `rvMutualInfo_ge_joint_sub_condEntropy`,
    `rvMutualInfo_ge_joint_add_entropy_sub_condEntropy_sub_entropy`,
    `rvMutualInfo_ge_joint_sub_entropy`.
  - `summable_negMulLog_map_fst`, `countablePMFEntropyBase2_map_fst_le`,
    `countablePMFEntropyBase2_le_add_map_fst_map_snd`.
  - `countableChannelMutualInfo_fst_ge_add_entropy_fst_sub_entropy_joint`,
    `countableChannelMutualInfo_fst_ge_sub_entropy_snd`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Nat Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2410_02342

/-! ### Countable base-$2$ Shannon entropy and Poisson entropy upper bound -/

section PoissonEntropy

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma summable_toReal_pmf {α : Type*} (μ : PMF α) :
    Summable fun a : α ↦ (μ a).toReal :=
  ENNReal.summable_toReal (f := fun a : α ↦ μ a) (by simp [μ.tsum_coe])

private lemma hasSum_one_toReal_pmf {α : Type*} (μ : PMF α) :
    HasSum (fun a : α ↦ (μ a).toReal) 1 := by
  have hsum := summable_toReal_pmf μ
  have htot : (∑' a : α, (μ a).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun a ↦ μ.apply_ne_top a), μ.tsum_coe, ENNReal.toReal_one]
  exact htot ▸ hsum.hasSum

private lemma toReal_pmf_le_one {α : Type*} (μ : PMF α) (a : α) :
    (μ a).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one a)

/-- Base-$2$ Shannon entropy $H_2(\mu) = \frac{1}{\ln 2} \sum_{a \in \alpha} -p(a) \ln p(a)$ of a
discrete probability mass function `μ : PMF α` on an arbitrary (possibly infinite) type `α`. -/
def countablePMFEntropyBase2 {α : Type*} (μ : PMF α) : ℝ :=
  (∑' a : α, Real.negMulLog (μ a).toReal) / Real.log 2

/-- Definitional unfolding of `countablePMFEntropyBase2`. -/
lemma countablePMFEntropyBase2_def {α : Type*} (μ : PMF α) :
    countablePMFEntropyBase2 μ =
      (∑' a : α, Real.negMulLog (μ a).toReal) / Real.log 2 := rfl

/-- On a finite alphabet `[Fintype α]`, `countablePMFEntropyBase2 μ` coincides with
`InformationTheory.pmfEntropyBase 2 μ`. -/
@[simp, grind =]
theorem countablePMFEntropyBase2_eq_pmfEntropyBase {α : Type*} [Fintype α] (μ : PMF α) :
    countablePMFEntropyBase2 μ = pmfEntropyBase 2 μ := by
  rw [countablePMFEntropyBase2_def, tsum_fintype, pmfEntropyBase_def, Nat.cast_ofNat]

/-- Non-negativity of `countablePMFEntropyBase2 μ`. -/
theorem countablePMFEntropyBase2_nonneg {α : Type*} (μ : PMF α) :
    0 ≤ countablePMFEntropyBase2 μ :=
  div_nonneg
    (tsum_nonneg fun a ↦ Real.negMulLog_nonneg ENNReal.toReal_nonneg (toReal_pmf_le_one μ a))
    log_two_pos.le

/-- If `f : α → β` is injective and `μ : PMF α` has summable Shannon entropy series, then
`μ.map f : PMF β` also has summable Shannon entropy series. -/
theorem summable_negMulLog_map_of_injective {α β : Type*} (μ : PMF α) {f : α → β}
    (hf : Function.Injective f)
    (hμ : Summable fun a : α ↦ Real.negMulLog (μ a).toReal) :
    Summable fun b : β ↦ Real.negMulLog ((μ.map f) b).toReal := by
  classical
  have hmap_apply : ∀ a : α, ((μ.map f) (f a)).toReal = (μ a).toReal := fun a ↦ by
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro a' ha'; simp [hf.ne ha'.symm]
  have hzero : ∀ b ∉ Set.range f, Real.negMulLog ((μ.map f) b).toReal = 0 := fun b hb ↦ by
    have h0 : (μ.map f) b = 0 := by
      rw [PMF.map_apply]
      have hterm : ∀ a : α, (if b = f a then μ a else 0) = 0 := fun a ↦ by
        have hne : b ≠ f a := fun h ↦ hb ⟨a, h.symm⟩
        simp [hne]
      simp_rw [hterm, tsum_zero]
    simp [h0]
  have hcomp : ((fun b : β ↦ Real.negMulLog ((μ.map f) b).toReal) ∘ f) =
      fun a : α ↦ Real.negMulLog (μ a).toReal :=
    funext fun a ↦ by change Real.negMulLog ((μ.map f) (f a)).toReal = _; rw [hmap_apply a]
  rw [← hf.summable_iff hzero, hcomp]
  exact hμ

/-- Invariance of `countablePMFEntropyBase2` under an injective pushforward `f : α → β`. -/
theorem countablePMFEntropyBase2_map_of_injective {α β : Type*} (μ : PMF α) {f : α → β}
    (hf : Function.Injective f) :
    countablePMFEntropyBase2 (μ.map f) = countablePMFEntropyBase2 μ := by
  classical
  have hmap_apply : ∀ a : α, ((μ.map f) (f a)).toReal = (μ a).toReal := fun a ↦ by
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro a' ha'; simp [hf.ne ha'.symm]
  have hs : Function.support (fun b : β ↦ Real.negMulLog ((μ.map f) b).toReal) ⊆ Set.range f := by
    intro b hb
    by_contra hnot
    apply hb
    have h0 : (μ.map f) b = 0 := by
      rw [PMF.map_apply]
      have hterm : ∀ a : α, (if b = f a then μ a else 0) = 0 := fun a ↦ by
        have hne : b ≠ f a := fun h ↦ hnot ⟨a, h.symm⟩
        simp [hne]
      simp_rw [hterm, tsum_zero]
    simp [h0]
  rw [countablePMFEntropyBase2_def, countablePMFEntropyBase2_def, ← hf.tsum_eq hs]
  simp_rw [hmap_apply]

/-- The base-$2$ Shannon entropy $H(Z_\lambda) = H_2(\mathrm{Pois}(\lambda))$ of a Poisson random
variable with rate parameter `lam : ℝ≥0` (Section V, lines 473, 521–525). -/
def poissonEntropyBase2 (lam : ℝ≥0) : ℝ :=
  countablePMFEntropyBase2 (poissonPMF lam)

/-- Definitional unfolding of `poissonEntropyBase2`. -/
lemma poissonEntropyBase2_def (lam : ℝ≥0) :
    poissonEntropyBase2 lam = countablePMFEntropyBase2 (poissonPMF lam) := rfl

/-- Non-negativity of the Poisson Shannon entropy $H(Z_\lambda) \ge 0$. -/
theorem poissonEntropyBase2_nonneg (lam : ℝ≥0) : 0 ≤ poissonEntropyBase2 lam :=
  countablePMFEntropyBase2_nonneg (poissonPMF lam)

/-- At rate $\lambda = 0$, the Poisson distribution is a point mass at $0$ and its Shannon entropy
vanishes: `poissonEntropyBase2 0 = 0`. -/
@[simp, grind =]
theorem poissonEntropyBase2_zero : poissonEntropyBase2 0 = 0 := by
  rw [poissonEntropyBase2_def, countablePMFEntropyBase2_def]
  have h0 : ∀ k : ℕ, Real.negMulLog (poissonPMF 0 k).toReal = 0 := fun k ↦ by
    rw [toReal_poissonPMF_apply]
    rcases k with _ | k <;> simp
  simp_rw [h0, tsum_zero, zero_div]

private lemma hasSum_of_integrable_poissonMeasure (lam : ℝ≥0) {f : ℕ → ℝ}
    (hf : Integrable f (poissonMeasure lam)) :
    HasSum (fun k : ℕ ↦ (poissonPMF lam k).toReal * f k)
      (∫ k : ℕ, f k ∂poissonMeasure lam) := by
  have hf' : Integrable f
      (Measure.sum fun k : ℕ ↦ (poissonMeasure lam) {k} • Measure.dirac k) := by
    rwa [Measure.sum_smul_dirac]
  have h := hasSum_integral_measure hf'
  rw [Measure.sum_smul_dirac] at h
  have hfun : (fun i : ℕ ↦ ∫ x, f x ∂((poissonMeasure lam) {i} • Measure.dirac i)) =
      fun k : ℕ ↦ (poissonPMF lam k).toReal * f k := by
    funext k
    rw [integral_smul_measure, integral_dirac, ← toMeasure_poissonPMF,
      (poissonPMF lam).toMeasure_apply_singleton k (measurableSet_singleton k), smul_eq_mul]
  rwa [hfun] at h

/-- The mean series $\sum_{k=0}^\infty P(Z_\lambda = k)\, k$ converges to $\lambda$. -/
theorem hasSum_poissonPMF_mul_natCast (lam : ℝ≥0) :
    HasSum (fun k : ℕ ↦ (poissonPMF lam k).toReal * (k : ℝ)) (lam : ℝ) := by
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure lam) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure lam zero_le_one
  have h := hasSum_of_integrable_poissonMeasure lam hint
  rwa [TauCeti.Probability.integral_natCast_poissonMeasure] at h

/-- The centered second-moment (variance) series
$\sum_{k=0}^\infty P(Z_\lambda = k)\, (k - \lambda)^2$ converges to $\lambda$. -/
theorem hasSum_poissonPMF_mul_sq_sub (lam : ℝ≥0) :
    HasSum (fun k : ℕ ↦ (poissonPMF lam k).toReal * ((k : ℝ) - (lam : ℝ)) ^ 2) (lam : ℝ) := by
  have hint_sq : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (poissonMeasure lam) := by
    simpa using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure lam (by norm_num : (0 : ℝ) ≤ 2)
  have hint_k : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure lam) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure lam zero_le_one
  have hint : Integrable (fun k : ℕ ↦ ((k : ℝ) - (lam : ℝ)) ^ 2) (poissonMeasure lam) := by
    have hEq : (fun k : ℕ ↦ ((k : ℝ) - (lam : ℝ)) ^ 2) =
        fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * (lam : ℝ) * (k : ℝ) + (lam : ℝ) ^ 2 := by
      funext k; ring
    rw [hEq]
    exact (hint_sq.sub (hint_k.const_mul (2 * (lam : ℝ)))).add (integrable_const _)
  have h := hasSum_of_integrable_poissonMeasure lam hint
  have hvar := TauCeti.Probability.variance_natCast_poissonMeasure lam
  rw [ProbabilityTheory.variance_eq_integral (by fun_prop),
    TauCeti.Probability.integral_natCast_poissonMeasure] at hvar
  rwa [hvar] at h

private lemma gaussian_unit_bin_lower_bound (lam : ℝ≥0) (k : ℕ) :
    let v : ℝ≥0 := lam + (1 / 12 : ℝ≥0)
    (√(2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(((k : ℝ) - (lam : ℝ)) ^ 2 + 1 / 12) / (2 * (v : ℝ))) ≤
      ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), gaussianPDFReal (lam : ℝ) v x := by
  intro v
  have hv_pos : 0 < (v : ℝ) := by dsimp [v]; positivity
  set c := (√(2 * Real.pi * (v : ℝ)))⁻¹ *
    Real.exp (-(((k : ℝ) - (lam : ℝ)) ^ 2 + 1 / 12) / (2 * (v : ℝ)))
  set g : ℝ → ℝ := fun x ↦
    1 + (1 / 12 - 2 * ((k : ℝ) - (lam : ℝ)) * (x - (k : ℝ)) -
      (x - (k : ℝ)) ^ 2) / (2 * (v : ℝ))
  set G : ℝ → ℝ := fun x ↦
    (x - (k : ℝ)) +
      ((x - (k : ℝ)) / 12 - ((k : ℝ) - (lam : ℝ)) * (x - (k : ℝ)) ^ 2 -
        (x - (k : ℝ)) ^ 3 / 3) / (2 * (v : ℝ))
  have hderiv : ∀ x : ℝ, HasDerivAt G (g x) x := fun x ↦ by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - (k : ℝ)) 1 x :=
      (hasDerivAt_id x).sub_const (k : ℝ)
    have h1 : HasDerivAt (fun y : ℝ ↦ (y - (k : ℝ)) / 12) (1 / 12) x := by
      simpa using hsub.div_const 12
    have h2 : HasDerivAt (fun y : ℝ ↦ ((k : ℝ) - (lam : ℝ)) * (y - (k : ℝ)) ^ 2)
        (2 * ((k : ℝ) - (lam : ℝ)) * (x - (k : ℝ))) x := by
      convert (hsub.pow 2).const_mul ((k : ℝ) - (lam : ℝ)) using 1; ring
    have h3 : HasDerivAt (fun y : ℝ ↦ (y - (k : ℝ)) ^ 3 / 3) ((x - (k : ℝ)) ^ 2) x := by
      convert (hsub.pow 3).div_const 3 using 1; ring
    exact hsub.add (((h1.sub h2).sub h3).div_const (2 * (v : ℝ)))
  have hint_g : (∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), g x) = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp [G]; field_simp [hv_pos.ne']; ring
  have hle : ∀ x : ℝ, c * g x ≤ gaussianPDFReal (lam : ℝ) v x := fun x ↦ by
    rw [gaussianPDFReal_def]; dsimp [c, g]; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hexp : -(x - (lam : ℝ)) ^ 2 / (2 * (v : ℝ)) =
        -(((k : ℝ) - (lam : ℝ)) ^ 2 + 1 / 12) / (2 * (v : ℝ)) +
          (1 / 12 - 2 * ((k : ℝ) - (lam : ℝ)) * (x - (k : ℝ)) - (x - (k : ℝ)) ^ 2) /
            (2 * (v : ℝ)) := by ring
    rw [hexp, Real.exp_add]
    have hexp_le := Real.add_one_le_exp
      ((1 / 12 - 2 * ((k : ℝ) - (lam : ℝ)) * (x - (k : ℝ)) - (x - (k : ℝ)) ^ 2) / (2 * (v : ℝ)))
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (a := (k : ℝ) - 1 / 2) (b := (k : ℝ) + 1 / 2) (by linarith)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (integrable_gaussianPDFReal (lam : ℝ) v).intervalIntegrable (fun x _ ↦ hle x)
  rwa [intervalIntegral.integral_const_mul, hint_g, mul_one] at hmono

private lemma sum_gaussian_unit_bins_le_one (lam : ℝ≥0) (n : ℕ) :
    let v : ℝ≥0 := lam + (1 / 12 : ℝ≥0)
    (∑ k ∈ Finset.range n,
      ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), gaussianPDFReal (lam : ℝ) v x) ≤ 1 := by
  intro v
  have hv_ne : v ≠ 0 := by
    intro h
    have h1 : (v : ℝ) = 0 := by exact_mod_cast h
    have h2 : 0 < (v : ℝ) := by dsimp [v]; positivity
    linarith
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) - 1 / 2
  have ha : ∀ k : ℕ, a (k + 1) = (k : ℝ) + 1 / 2 := fun k ↦ by dsimp [a]; push_cast; ring
  have hsum : (∑ k ∈ Finset.range n,
      ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), gaussianPDFReal (lam : ℝ) v x) =
      ∫ x in a 0..a n, gaussianPDFReal (lam : ℝ) v x := by
    have h1 : (∑ k ∈ Finset.range n,
        ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), gaussianPDFReal (lam : ℝ) v x) =
        ∑ k ∈ Finset.range n, ∫ x in a k..a (k + 1), gaussianPDFReal (lam : ℝ) v x :=
      Finset.sum_congr rfl fun k _ ↦ by rw [ha k]
    rw [h1]
    exact intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      (integrable_gaussianPDFReal (lam : ℝ) v).intervalIntegrable
  rw [hsum, intervalIntegral.integral_of_le (by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n])]
  exact (MeasureTheory.setIntegral_le_integral (integrable_gaussianPDFReal (lam : ℝ) v)
    (Filter.Eventually.of_forall fun x ↦ gaussianPDFReal_nonneg (lam : ℝ) v x)).trans_eq
    (ProbabilityTheory.integral_gaussianPDFReal_eq_one (lam : ℝ) hv_ne)

private lemma summable_gaussian_unit_bins (lam : ℝ≥0) :
    let v : ℝ≥0 := lam + (1 / 12 : ℝ≥0)
    Summable fun k : ℕ ↦
      ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), gaussianPDFReal (lam : ℝ) v x := by
  intro v
  refine summable_of_sum_range_le (c := 1) (fun k ↦ ?_) (sum_gaussian_unit_bins_le_one lam)
  exact intervalIntegral.integral_nonneg (by linarith)
    (fun x _ ↦ gaussianPDFReal_nonneg (lam : ℝ) v x)

private lemma negMulLog_poissonPMF_le_gaussian_bound (lam : ℝ≥0) (k : ℕ) :
    let v : ℝ≥0 := lam + (1 / 12 : ℝ≥0)
    Real.negMulLog (poissonPMF lam k).toReal ≤
      (poissonPMF lam k).toReal *
          (Real.log (2 * Real.pi * (v : ℝ)) / 2 +
            (((k : ℝ) - (lam : ℝ)) ^ 2 + 1 / 12) / (2 * (v : ℝ))) +
        (∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), gaussianPDFReal (lam : ℝ) v x) -
        (poissonPMF lam k).toReal := by
  intro v
  set pk := (poissonPMF lam k).toReal
  set qk := ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), gaussianPDFReal (lam : ℝ) v x
  have hv_pos : 0 < (v : ℝ) := by dsimp [v]; positivity
  have h2piv_pos : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  have hqk_lower : (√(2 * Real.pi * (v : ℝ)))⁻¹ *
      Real.exp (-(((k : ℝ) - (lam : ℝ)) ^ 2 + 1 / 12) / (2 * (v : ℝ))) ≤ qk :=
    gaussian_unit_bin_lower_bound lam k
  have hlow_pos : 0 < (√(2 * Real.pi * (v : ℝ)))⁻¹ *
      Real.exp (-(((k : ℝ) - (lam : ℝ)) ^ 2 + 1 / 12) / (2 * (v : ℝ))) := by positivity
  have hqk_pos : 0 < qk := lt_of_lt_of_le hlow_pos hqk_lower
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := poissonPMF lam k)) with hpk0 | hpk_pos
  · simp only [pk, ← hpk0, Real.negMulLog_zero, zero_mul, zero_add, sub_zero]
    exact hqk_pos.le
  have hlog_qk : -(Real.log (2 * Real.pi * (v : ℝ)) / 2 +
      (((k : ℝ) - (lam : ℝ)) ^ 2 + 1 / 12) / (2 * (v : ℝ))) ≤ Real.log qk := by
    have h1 := Real.log_le_log hlow_pos hqk_lower
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
      Real.log_sqrt h2piv_pos.le, Real.log_exp, neg_div] at h1
    linarith
  have hkl := Real.log_le_sub_one_of_pos (div_pos hqk_pos hpk_pos)
  rw [Real.log_div hqk_pos.ne' hpk_pos.ne'] at hkl
  have hmul1 := mul_le_mul_of_nonneg_left hkl hpk_pos.le
  have hmul2 := mul_le_mul_of_nonneg_left hlog_qk hpk_pos.le
  have hid : pk * (qk / pk - 1) = qk - pk := by dsimp [pk]; field_simp [hpk_pos.ne']
  rw [Real.negMulLog_def]
  linarith

/-- The Shannon entropy series $\sum_{k=0}^\infty -P(Z_\lambda = k) \ln P(Z_\lambda = k)$ of the
Poisson distribution is summable for every $\lambda \in \mathbb{R}_{\ge 0}$. -/
theorem summable_negMulLog_poissonPMF (lam : ℝ≥0) :
    Summable fun k : ℕ ↦ Real.negMulLog (poissonPMF lam k).toReal := by
  let v : ℝ≥0 := lam + (1 / 12 : ℝ≥0)
  have hp : Summable fun k : ℕ ↦ (poissonPMF lam k).toReal :=
    summable_toReal_pmf (poissonPMF lam)
  have hvar : Summable fun k : ℕ ↦ (poissonPMF lam k).toReal * ((k : ℝ) - (lam : ℝ)) ^ 2 :=
    (hasSum_poissonPMF_mul_sq_sub lam).summable
  have hq : Summable fun k : ℕ ↦
      ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), gaussianPDFReal (lam : ℝ) v x :=
    summable_gaussian_unit_bins lam
  have hquad : Summable fun k : ℕ ↦
      (poissonPMF lam k).toReal *
        (Real.log (2 * Real.pi * (v : ℝ)) / 2 +
          (((k : ℝ) - (lam : ℝ)) ^ 2 + 1 / 12) / (2 * (v : ℝ))) := by
    have hEq : (fun k : ℕ ↦ (poissonPMF lam k).toReal *
        (Real.log (2 * Real.pi * (v : ℝ)) / 2 +
          (((k : ℝ) - (lam : ℝ)) ^ 2 + 1 / 12) / (2 * (v : ℝ)))) =
        fun k : ℕ ↦ (poissonPMF lam k).toReal *
            (Real.log (2 * Real.pi * (v : ℝ)) / 2 + (1 / 12) / (2 * (v : ℝ))) +
          ((poissonPMF lam k).toReal * ((k : ℝ) - (lam : ℝ)) ^ 2) / (2 * (v : ℝ)) := by
      funext k; ring
    rw [hEq]
    exact (hp.mul_right _).add (hvar.div_const _)
  refine Summable.of_nonneg_of_le
    (fun k ↦ Real.negMulLog_nonneg ENNReal.toReal_nonneg (toReal_pmf_le_one (poissonPMF lam) k))
    (negMulLog_poissonPMF_le_gaussian_bound lam)
    ((hquad.add hq).sub hp)

/-- **Cover–Thomas Theorem 8.6.5 / Adell–Lekuona–Yu (2010) Poisson Shannon entropy upper bound
(Section V, line 523)**: for every rate parameter $\lambda \in \mathbb{R}_{\ge 0}$,
$$H(Z_\lambda) \le
  \frac{1}{2} \log_2 \!\left(2\pi e \left(\lambda + \frac{1}{12}\right)\right).$$ -/
theorem poissonEntropyBase2_le_half_logb (lam : ℝ≥0) :
    poissonEntropyBase2 lam ≤
      Real.logb 2 (2 * Real.pi * Real.exp 1 * ((lam : ℝ) + 1 / 12)) / 2 := by
  let v : ℝ≥0 := lam + (1 / 12 : ℝ≥0)
  have hv_eq : (v : ℝ) = (lam : ℝ) + 1 / 12 := rfl
  have hv_pos : 0 < (v : ℝ) := by rw [hv_eq]; positivity
  have h2piv_pos : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  have hp := hasSum_one_toReal_pmf (poissonPMF lam)
  have hvar := hasSum_poissonPMF_mul_sq_sub lam
  have hq_sum := summable_gaussian_unit_bins lam
  have hq_le : (∑' k : ℕ,
      ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), gaussianPDFReal (lam : ℝ) v x) ≤ 1 :=
    hq_sum.tsum_le_of_sum_range_le (sum_gaussian_unit_bins_le_one lam)
  have hquad_hasSum : HasSum (fun k : ℕ ↦
      (poissonPMF lam k).toReal *
        (Real.log (2 * Real.pi * (v : ℝ)) / 2 +
          (((k : ℝ) - (lam : ℝ)) ^ 2 + 1 / 12) / (2 * (v : ℝ))))
      (Real.log (2 * Real.pi * (v : ℝ)) / 2 + 1 / 2) := by
    have hEq : (fun k : ℕ ↦ (poissonPMF lam k).toReal *
        (Real.log (2 * Real.pi * (v : ℝ)) / 2 +
          (((k : ℝ) - (lam : ℝ)) ^ 2 + 1 / 12) / (2 * (v : ℝ)))) =
        fun k : ℕ ↦ (poissonPMF lam k).toReal *
            (Real.log (2 * Real.pi * (v : ℝ)) / 2 + (1 / 12) / (2 * (v : ℝ))) +
          ((poissonPMF lam k).toReal * ((k : ℝ) - (lam : ℝ)) ^ 2) / (2 * (v : ℝ)) := by
      funext k; ring
    rw [hEq]
    have h1 :=
      (hp.mul_right (Real.log (2 * Real.pi * (v : ℝ)) / 2 + (1 / 12) / (2 * (v : ℝ)))).add
        (hvar.div_const (2 * (v : ℝ)))
    have hval : 1 * (Real.log (2 * Real.pi * (v : ℝ)) / 2 + (1 / 12) / (2 * (v : ℝ))) +
        (lam : ℝ) / (2 * (v : ℝ)) =
        Real.log (2 * Real.pi * (v : ℝ)) / 2 + 1 / 2 := by
      rw [hv_eq]
      have hne : (lam : ℝ) + 1 / 12 ≠ 0 := by positivity
      field_simp [hne]; ring
    rwa [hval] at h1
  have hrhs_hasSum := (hquad_hasSum.add hq_sum.hasSum).sub hp
  have htsum_le : (∑' k : ℕ, Real.negMulLog (poissonPMF lam k).toReal) ≤
      Real.log (2 * Real.pi * (v : ℝ)) / 2 + 1 / 2 := by
    have h1 := (summable_negMulLog_poissonPMF lam).tsum_le_tsum
      (negMulLog_poissonPMF_le_gaussian_bound lam) hrhs_hasSum.summable
    rw [hrhs_hasSum.tsum_eq] at h1
    linarith
  have hlog_ident : Real.log (2 * Real.pi * (v : ℝ)) / 2 + 1 / 2 =
      Real.log (2 * Real.pi * Real.exp 1 * ((lam : ℝ) + 1 / 12)) / 2 := by
    have hmul : 2 * Real.pi * Real.exp 1 * ((lam : ℝ) + 1 / 12) =
        (2 * Real.pi * (v : ℝ)) * Real.exp 1 := by rw [hv_eq]; ring
    rw [hmul, Real.log_mul h2piv_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  rw [poissonEntropyBase2_def, countablePMFEntropyBase2_def, Real.logb, div_right_comm,
    ← hlog_ident]
  exact div_le_div_of_nonneg_right htsum_le log_two_pos.le

end PoissonEntropy

/-! ### Section V, Eq. `\eqref{cond_ent}`: Single-block conditional output entropy given length -/

section SingleBlockCondEntropy

private lemma log_two_pos_cond : 0 < Real.log 2 := Real.log_pos (by norm_num)

private def listBoolSigmaVectorEquiv : (Σ v : ℕ, List.Vector Bool v) ≃ List Bool where
  toFun s := s.2.toList
  invFun y := ⟨y.length, ⟨y, rfl⟩⟩
  left_inv := fun ⟨_, ⟨_, hy⟩⟩ ↦ by subst hy; rfl
  right_inv _ := rfl

@[simp]
private lemma listBoolSigmaVectorEquiv_apply (s : Σ v : ℕ, List.Vector Bool v) :
    listBoolSigmaVectorEquiv s = s.2.toList := rfl

private def vectorEquivFn (v : ℕ) : List.Vector Bool v ≃ (Fin v → Bool) where
  toFun w i := w.1.get (i.cast w.2.symm)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv := fun ⟨l, hl⟩ ↦ by subst hl; exact Subtype.ext (List.ofFn_get l)
  right_inv f := funext fun i ↦ by simp

private lemma card_vector_bool (v : ℕ) : Fintype.card (List.Vector Bool v) = 2 ^ v := by
  rw [Fintype.card_congr (vectorEquivFn v), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

private lemma sum_vector_toReal_pmf_eq_map_length (q : PMF (List Bool)) (v : ℕ) :
    (∑ w : List.Vector Bool v, (q w.toList).toReal) = (q.map List.length v).toReal := by
  have h1 : (∑ w : List.Vector Bool v, q w.toList) = q.map List.length v := by
    let s : Set (List Bool) := {a : List Bool | a.length = v}
    let e : List.Vector Bool v ≃ s :=
      ⟨fun w ↦ ⟨w.toList, w.toList_length⟩, fun a ↦ ⟨a.1, a.2⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [← tsum_fintype (L := SummationFilter.unconditional _), ← e.symm.tsum_eq]
    change (∑' a : s, q a.1) = q.map List.length v
    rw [tsum_subtype (s := s) q, PMF.map_apply]
    exact tsum_congr fun a ↦ by
      by_cases h : a.length = v <;>
        [simp [s, Set.indicator, h]; simp [s, Set.indicator, h, Ne.symm h]]
  rw [← ENNReal.toReal_sum fun w _ ↦ q.apply_ne_top w.toList, h1]

private lemma sum_vector_toReal_prcOutputPMF (lam : ℝ≥0) (L : ℕ)
    (p : PMF (Fin L → Bool)) (v : ℕ) :
    (∑ w : List.Vector Bool v,
      (channelOutputPMF p (prcBlockChannel lam L) w.toList).toReal) =
      (poissonPMF ((L : ℝ≥0) * lam) v).toReal := by
  rw [sum_vector_toReal_pmf_eq_map_length, map_length_channelOutputPMF_prcBlockChannel]

/-- The single-block conditional output Shannon entropy $H(Y_i \mid V_i = v)$ at a fixed output
length $v \in \mathbb{N}$ (Section V, Eq. `\eqref{cond_ent}`, line 485; Eq. `\eqref{LB2}`,
line 496), defined over the $2^v$ binary words `w : List.Vector Bool v` of length $v$. -/
def prcSingleBlockCondEntropyAtLength (lam : ℝ≥0) (L : ℕ)
    (p : PMF (Fin L → Bool)) (v : ℕ) : ℝ :=
  (∑ w : List.Vector Bool v,
    Real.negMulLog
      ((channelOutputPMF p (prcBlockChannel lam L) w.toList).toReal /
        (poissonPMF ((L : ℝ≥0) * lam) v).toReal)) / Real.log 2

/-- Definitional unfolding of `prcSingleBlockCondEntropyAtLength`. -/
lemma prcSingleBlockCondEntropyAtLength_def (lam : ℝ≥0) (L : ℕ)
    (p : PMF (Fin L → Bool)) (v : ℕ) :
    prcSingleBlockCondEntropyAtLength lam L p v =
      (∑ w : List.Vector Bool v,
        Real.negMulLog
          ((channelOutputPMF p (prcBlockChannel lam L) w.toList).toReal /
            (poissonPMF ((L : ℝ≥0) * lam) v).toReal)) / Real.log 2 := rfl

/-- Non-negativity of $H(Y_i \mid V_i = v) \ge 0$. -/
theorem prcSingleBlockCondEntropyAtLength_nonneg (lam : ℝ≥0) (L : ℕ)
    (p : PMF (Fin L → Bool)) (v : ℕ) :
    0 ≤ prcSingleBlockCondEntropyAtLength lam L p v := by
  rw [prcSingleBlockCondEntropyAtLength_def]
  refine div_nonneg (Finset.sum_nonneg fun w _ ↦ ?_) log_two_pos_cond.le
  refine Real.negMulLog_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
  by_cases hq : (poissonPMF ((L : ℝ≥0) * lam) v).toReal = 0
  · rw [hq, div_zero]; exact zero_le_one
  have hq_pos : 0 < (poissonPMF ((L : ℝ≥0) * lam) v).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq)
  rw [div_le_one hq_pos, ← sum_vector_toReal_prcOutputPMF lam L p v]
  exact Finset.single_le_sum
    (f := fun w' : List.Vector Bool v ↦
      (channelOutputPMF p (prcBlockChannel lam L) w'.toList).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ w)

/-- Pointwise upper bound on $H(Y_i \mid V_i = v)$:
`prcSingleBlockCondEntropyAtLength lam L p v ≤ (v : ℝ) + (Real.log 2)⁻¹`. -/
theorem prcSingleBlockCondEntropyAtLength_le (lam : ℝ≥0) (L : ℕ)
    (p : PMF (Fin L → Bool)) (v : ℕ) :
    prcSingleBlockCondEntropyAtLength lam L p v ≤ (v : ℝ) + (Real.log 2)⁻¹ := by
  set Q := channelOutputPMF p (prcBlockChannel lam L)
  set qv := (poissonPMF ((L : ℝ≥0) * lam) v).toReal
  have hsum_r : (∑ w : List.Vector Bool v, (Q w.toList).toReal / qv) ≤ 1 := by
    rw [← Finset.sum_div, sum_vector_toReal_prcOutputPMF lam L p v]
    by_cases hq : qv = 0
    · simp [hq]
    · rw [div_self hq]
  have hterm : ∀ w : List.Vector Bool v,
      Real.negMulLog ((Q w.toList).toReal / qv) ≤
        ((Q w.toList).toReal / qv) * ((v : ℝ) * Real.log 2) + ((2 : ℝ) ^ v)⁻¹ := fun w ↦ by
    set rw := (Q w.toList).toReal / qv
    have hrw_nn : 0 ≤ rw := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hrw_nn with hr0 | hr_pos
    · simp only [← hr0, Real.negMulLog_zero, zero_mul, zero_add]
      positivity
    have h2v_pos : (0 : ℝ) < ((2 : ℝ) ^ v)⁻¹ := by positivity
    have hkl := Real.log_le_sub_one_of_pos (div_pos h2v_pos hr_pos)
    rw [Real.log_div h2v_pos.ne' hr_pos.ne', Real.log_inv, Real.log_pow] at hkl
    have hmul := mul_le_mul_of_nonneg_left hkl hr_pos.le
    have hid : rw * (((2 : ℝ) ^ v)⁻¹ / rw - 1) = ((2 : ℝ) ^ v)⁻¹ - rw := by
      field_simp [hr_pos.ne']
    rw [Real.negMulLog_def]
    linarith
  have hsum_le := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hterm w
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    card_vector_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_inv_cancel₀ (by positivity)] at hsum_le
  have h1 : (∑ w : List.Vector Bool v, Real.negMulLog ((Q w.toList).toReal / qv)) ≤
      (v : ℝ) * Real.log 2 + 1 := by
    have hmul : (∑ w : List.Vector Bool v, (Q w.toList).toReal / qv) * ((v : ℝ) * Real.log 2) ≤
        1 * ((v : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_right hsum_r (mul_nonneg (Nat.cast_nonneg v) log_two_pos_cond.le)
    linarith
  rw [prcSingleBlockCondEntropyAtLength_def]
  calc (∑ w : List.Vector Bool v, Real.negMulLog ((Q w.toList).toReal / qv)) / Real.log 2
      ≤ ((v : ℝ) * Real.log 2 + 1) / Real.log 2 :=
        div_le_div_of_nonneg_right h1 log_two_pos_cond.le
    _ = (v : ℝ) + (Real.log 2)⁻¹ := by
        rw [add_div, mul_div_cancel_right₀ _ log_two_pos_cond.ne', one_div]

/-- For each output length $v \in \mathbb{N}$, the length-$v$ fiber sum of
$\mathrm{negMulLog}\,(Q(y))$ decomposes into
$\mathrm{negMulLog}\,P(V_i = v) + P(V_i = v) H(Y_i \mid V_i = v) \ln 2$. -/
theorem sum_vector_negMulLog_prcOutputPMF (lam : ℝ≥0) (L : ℕ)
    (p : PMF (Fin L → Bool)) (v : ℕ) :
    (∑ w : List.Vector Bool v,
      Real.negMulLog (channelOutputPMF p (prcBlockChannel lam L) w.toList).toReal) =
      Real.negMulLog (poissonPMF ((L : ℝ≥0) * lam) v).toReal +
        (poissonPMF ((L : ℝ≥0) * lam) v).toReal *
          prcSingleBlockCondEntropyAtLength lam L p v * Real.log 2 := by
  set Q := channelOutputPMF p (prcBlockChannel lam L)
  set qv := (poissonPMF ((L : ℝ≥0) * lam) v).toReal
  by_cases hq : qv = 0
  · have hw0 : ∀ w : List.Vector Bool v, (Q w.toList).toReal = 0 := fun w ↦ by
      have hle : (Q w.toList).toReal ≤ qv := by
        dsimp [Q, qv]
        rw [← sum_vector_toReal_prcOutputPMF lam L p v]
        exact Finset.single_le_sum (f := fun w' : List.Vector Bool v ↦ (Q w'.toList).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ w)
      exact le_antisymm (hle.trans_eq hq) ENNReal.toReal_nonneg
    simp [hq, hw0]
  have hpoint : ∀ w : List.Vector Bool v,
      Real.negMulLog (Q w.toList).toReal =
        ((Q w.toList).toReal / qv) * Real.negMulLog qv +
          qv * Real.negMulLog ((Q w.toList).toReal / qv) := fun w ↦ by
    have hmul : (Q w.toList).toReal = qv * ((Q w.toList).toReal / qv) := by
      rw [mul_div_cancel₀ _ hq]
    conv_lhs => rw [hmul]
    rw [Real.negMulLog_mul]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    sum_vector_toReal_prcOutputPMF lam L p v, show (poissonPMF ((L : ℝ≥0) * lam) v).toReal / qv = 1
      from div_self hq, one_mul, ← Finset.mul_sum, prcSingleBlockCondEntropyAtLength_def]
  dsimp [Q, qv]
  rw [mul_assoc, div_mul_cancel₀ _ log_two_pos_cond.ne']

/-- The series $\sum_{v=0}^\infty P(V_i = v) H(Y_i \mid V_i = v)$ in Section V, Eq.
`\eqref{cond_ent}` (line 485) and Eq. `\eqref{LB2}` (line 496) is summable for every single-block
input distribution `p : PMF (Fin L → Bool)`. -/
theorem summable_prcSingleBlockCondEntropyAtLength (lam : ℝ≥0) (L : ℕ)
    (p : PMF (Fin L → Bool)) :
    Summable fun v : ℕ ↦
      (poissonPMF ((L : ℝ≥0) * lam) v).toReal * prcSingleBlockCondEntropyAtLength lam L p v := by
  set μ := poissonPMF ((L : ℝ≥0) * lam)
  have hmean := (hasSum_poissonPMF_mul_natCast ((L : ℝ≥0) * lam)).summable
  have hprob := summable_toReal_pmf μ
  have hdom : Summable fun v : ℕ ↦ (μ v).toReal * (v : ℝ) + (μ v).toReal * (Real.log 2)⁻¹ :=
    hmean.add (hprob.mul_right (Real.log 2)⁻¹)
  refine Summable.of_nonneg_of_le
    (fun v ↦ mul_nonneg ENNReal.toReal_nonneg (prcSingleBlockCondEntropyAtLength_nonneg lam L p v))
    (fun v ↦ ?_) hdom
  calc (μ v).toReal * prcSingleBlockCondEntropyAtLength lam L p v
      ≤ (μ v).toReal * ((v : ℝ) + (Real.log 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (prcSingleBlockCondEntropyAtLength_le lam L p v)
          ENNReal.toReal_nonneg
    _ = (μ v).toReal * (v : ℝ) + (μ v).toReal * (Real.log 2)⁻¹ := by ring

/-- For any single-block input distribution `p : PMF (Fin L → Bool)`, the output Shannon entropy
series $\sum_{y \in \{0,1\}^*} -P(Y_i = y) \ln P(Y_i = y)$ of
`channelOutputPMF p (prcBlockChannel lam L)` is summable. -/
theorem summable_negMulLog_prcOutputPMF (lam : ℝ≥0) (L : ℕ)
    (p : PMF (Fin L → Bool)) :
    Summable fun y : List Bool ↦
      Real.negMulLog (channelOutputPMF p (prcBlockChannel lam L) y).toReal := by
  rw [← listBoolSigmaVectorEquiv.summable_iff]
  simp only [Function.comp_def, listBoolSigmaVectorEquiv_apply]
  refine (summable_sigma_of_nonneg (f := fun s : Σ v : ℕ, List.Vector Bool v ↦
    Real.negMulLog (channelOutputPMF p (prcBlockChannel lam L) s.2.toList).toReal)
    (fun s ↦ Real.negMulLog_nonneg ENNReal.toReal_nonneg
      (toReal_pmf_le_one (channelOutputPMF p (prcBlockChannel lam L)) s.2.toList))).mpr ?_
  refine ⟨fun v ↦ Summable.of_finite, ?_⟩
  simp_rw [tsum_fintype, sum_vector_negMulLog_prcOutputPMF]
  exact (summable_negMulLog_poissonPMF ((L : ℝ≥0) * lam)).add
    ((summable_prcSingleBlockCondEntropyAtLength lam L p).mul_right (Real.log 2))

/-- The single-block conditional output entropy given the block output length
$$H(Y_i \mid V_i) = \sum_{v=0}^\infty P(V_i = v) H(Y_i \mid V_i = v)$$
(Section V, Eq. `\eqref{cond_ent}`, line 485; Eq. `\eqref{LB2}`, line 496). -/
def prcSingleBlockCondEntropyGivenLength (lam : ℝ≥0) (L : ℕ) (p : PMF (Fin L → Bool)) : ℝ :=
  ∑' v : ℕ, (poissonPMF ((L : ℝ≥0) * lam) v).toReal *
    prcSingleBlockCondEntropyAtLength lam L p v

/-- Definitional unfolding of `prcSingleBlockCondEntropyGivenLength` (Eq. `\eqref{cond_ent}`,
line 485). -/
lemma prcSingleBlockCondEntropyGivenLength_def (lam : ℝ≥0) (L : ℕ)
    (p : PMF (Fin L → Bool)) :
    prcSingleBlockCondEntropyGivenLength lam L p =
      ∑' v : ℕ, (poissonPMF ((L : ℝ≥0) * lam) v).toReal *
        prcSingleBlockCondEntropyAtLength lam L p v := rfl

/-- Non-negativity of $H(Y_i \mid V_i) \ge 0$. -/
theorem prcSingleBlockCondEntropyGivenLength_nonneg (lam : ℝ≥0) (L : ℕ)
    (p : PMF (Fin L → Bool)) :
    0 ≤ prcSingleBlockCondEntropyGivenLength lam L p :=
  tsum_nonneg fun v ↦
    mul_nonneg ENNReal.toReal_nonneg (prcSingleBlockCondEntropyAtLength_nonneg lam L p v)

/-- **Section V, Eq. `\eqref{cond_ent}` (chain-rule decomposition of $H(Y_i)$ and
$H(Y_i \mid V_i) = \sum_{v=0}^\infty P(V_i = v) H(Y_i \mid V_i = v)$, lines 484–486)**:
since the block output length $V_i = |Y_i| \sim \mathrm{Pois}(L\lambda)$ is a deterministic function
of $Y_i$, the single-block output entropy decomposes as
$$H(Y_i) = H(V_i) + \sum_{v=0}^\infty P(V_i = v) H(Y_i \mid V_i = v).$$ -/
theorem prcSingleBlockCondEntropyGivenLength_eq_sub (lam : ℝ≥0) (L : ℕ)
    (p : PMF (Fin L → Bool)) :
    countablePMFEntropyBase2 (channelOutputPMF p (prcBlockChannel lam L)) =
      poissonEntropyBase2 ((L : ℝ≥0) * lam) +
        prcSingleBlockCondEntropyGivenLength lam L p := by
  have hsum_sigma : Summable (fun s : Σ v : ℕ, List.Vector Bool v ↦
      Real.negMulLog (channelOutputPMF p (prcBlockChannel lam L) s.2.toList).toReal) := by
    simpa only [Function.comp_def, listBoolSigmaVectorEquiv_apply] using
      listBoolSigmaVectorEquiv.summable_iff.mpr (summable_negMulLog_prcOutputPMF lam L p)
  rw [countablePMFEntropyBase2_def, ← listBoolSigmaVectorEquiv.tsum_eq]
  simp only [listBoolSigmaVectorEquiv_apply]
  rw [hsum_sigma.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  simp_rw [tsum_fintype, sum_vector_negMulLog_prcOutputPMF]
  rw [(summable_negMulLog_poissonPMF ((L : ℝ≥0) * lam)).tsum_add
      ((summable_prcSingleBlockCondEntropyAtLength lam L p).mul_right (Real.log 2)),
    tsum_mul_right, add_div, mul_div_cancel_right₀ _ log_two_pos_cond.ne',
    ← countablePMFEntropyBase2_def, ← poissonEntropyBase2_def,
    ← prcSingleBlockCondEntropyGivenLength_def]

end SingleBlockCondEntropy

/-! ### Section V: Side-information mutual-information decomposition
(Eqs. `\eqref{LB1}`, `\eqref{Hv}`) -/

section SideInfoDecomposition

private lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma summable_toReal_pmf' {α : Type*} (μ : PMF α) :
    Summable fun a : α ↦ (μ a).toReal :=
  ENNReal.summable_toReal (f := fun a : α ↦ μ a) (by simp [μ.tsum_coe])

private lemma hasSum_one_toReal_pmf' {α : Type*} (μ : PMF α) :
    HasSum (fun a : α ↦ (μ a).toReal) 1 := by
  have hsum := summable_toReal_pmf' μ
  have htot : (∑' a : α, (μ a).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun a ↦ μ.apply_ne_top a), μ.tsum_coe, ENNReal.toReal_one]
  exact htot ▸ hsum.hasSum

private lemma toReal_pmf_le_one' {α : Type*} (μ : PMF α) (a : α) :
    (μ a).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one a)

/-- **Section V, Eq. `\eqref{LB1}` (chain-rule decomposition on finite alphabets, line 442)**:
for any probability space $(\Omega, P)$ and finite-valued random variables $X : \Omega \to \alpha$,
$Y : \Omega \to \beta$, and $V : \Omega \to \gamma$,
$$I(X; Y) = I(X; (V, Y)) - I(X; V \mid Y).$$ -/
theorem rvMutualInfo_sideInfo_decomposition {Ω α β γ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {V : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hV : AEMeasurable V P) :
    (mutualInfoRV X Y P).toReal =
      (mutualInfoRV X (fun ω ↦ (V ω, Y ω)) P).toReal - condMutualInfoRVReal X V Y P := by
  linarith [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hY,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX (hV.prodMk hY),
    condMutualInfoRVReal_eq_cond_sub hX hV hY]

/-- **Section V, Eq. `\eqref{LB1}` (second line, line 443)**:
$$I(X; Y) \ge I(X; (V, Y)) - H(V \mid Y).$$ -/
theorem rvMutualInfo_ge_joint_sub_condEntropy {Ω α β γ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [Finite α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {V : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hV : AEMeasurable V P) :
    (mutualInfoRV X (fun ω ↦ (V ω, Y ω)) P).toReal - condEntropyRVReal V Y P ≤
      (mutualInfoRV X Y P).toReal := by
  cases nonempty_fintype α
  rw [rvMutualInfo_sideInfo_decomposition P hX hY hV, condMutualInfoRVReal_comm hX hV hY,
    condMutualInfoRVReal_eq_cond_sub hV hX hY]
  linarith [condEntropyRVReal_nonneg V (fun ω ↦ (X ω, Y ω)) P]

/-- **Section V, Eq. `\eqref{LB1}` (third line, lines 444–446)**:
$$I(X; Y) \ge I(X; (V, Y)) + H(Y) - H(Y \mid V) - H(V).$$ -/
theorem rvMutualInfo_ge_joint_add_entropy_sub_condEntropy_sub_entropy
    {Ω α β γ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [Finite α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {V : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hV : AEMeasurable V P) :
    (mutualInfoRV X (fun ω ↦ (V ω, Y ω)) P).toReal + shannonEntropyRVReal Y P -
        condEntropyRVReal Y V P - shannonEntropyRVReal V P ≤
      (mutualInfoRV X Y P).toReal := by
  linarith [rvMutualInfo_ge_joint_sub_condEntropy P hX hY hV,
    shannonEntropyRVReal_prod_eq_right hV hY, shannonEntropyRVReal_prod_eq_left hV hY]

/-- **Section V, line 501 (`H(Y) - H(Y \mid V) = I(Y; V) \ge 0`)**:
$$I(X; Y) \ge I(X; (V, Y)) - H(V).$$ -/
theorem rvMutualInfo_ge_joint_sub_entropy {Ω α β γ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [Finite α] [Finite β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {V : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hV : AEMeasurable V P) :
    (mutualInfoRV X (fun ω ↦ (V ω, Y ω)) P).toReal - shannonEntropyRVReal V P ≤
      (mutualInfoRV X Y P).toReal := by
  cases nonempty_fintype β
  linarith [rvMutualInfo_ge_joint_sub_condEntropy P hX hY hV,
    condEntropyRVReal_le_shannonEntropyRVReal hV hY]

private lemma hasSum_map_fst_toReal {Y V : Type*} (Q : PMF (Y × V)) (y : Y) :
    HasSum (fun v : V ↦ (Q (y, v)).toReal) ((Q.map Prod.fst) y).toReal := by
  classical
  have h1 : (Q.map Prod.fst) y = ∑' v : V, Q (y, v) := by
    rw [PMF.map_apply, tsum_prod', tsum_eq_single y]
    · simp
    · intro y' hy'; have hne : y ≠ y' := hy'.symm; simp [hne]
  have hsum : Summable fun v : V ↦ (Q (y, v)).toReal :=
    (summable_toReal_pmf' Q).comp_injective (Prod.mk_right_injective y)
  have htot : (∑' v : V, (Q (y, v)).toReal) = ((Q.map Prod.fst) y).toReal := by
    rw [h1, ENNReal.tsum_toReal_eq fun v ↦ Q.apply_ne_top (y, v)]
  exact htot ▸ hsum.hasSum

private lemma hasSum_map_snd_toReal {Y V : Type*} (Q : PMF (Y × V)) (v : V) :
    HasSum (fun y : Y ↦ (Q (y, v)).toReal) ((Q.map Prod.snd) v).toReal := by
  classical
  have h1 : (Q.map Prod.snd) v = ∑' y : Y, Q (y, v) := by
    rw [PMF.map_apply, tsum_prod', tsum_comm, tsum_eq_single v]
    · simp
    · intro v' hv'; have hne : v ≠ v' := hv'.symm; simp [hne]
  have hsum : Summable fun y : Y ↦ (Q (y, v)).toReal :=
    (summable_toReal_pmf' Q).comp_injective (Prod.mk_left_injective v)
  have htot : (∑' y : Y, (Q (y, v)).toReal) = ((Q.map Prod.snd) v).toReal := by
    rw [h1, ENNReal.tsum_toReal_eq fun y ↦ Q.apply_ne_top (y, v)]
  exact htot ▸ hsum.hasSum

private lemma toReal_le_map_fst {Y V : Type*} (Q : PMF (Y × V)) (y : Y) (v : V) :
    (Q (y, v)).toReal ≤ ((Q.map Prod.fst) y).toReal :=
  (hasSum_map_fst_toReal Q y).summable.le_tsum v (fun _ _ ↦ ENNReal.toReal_nonneg) |>.trans_eq
    (hasSum_map_fst_toReal Q y).tsum_eq

private lemma toReal_le_map_snd {Y V : Type*} (Q : PMF (Y × V)) (y : Y) (v : V) :
    (Q (y, v)).toReal ≤ ((Q.map Prod.snd) v).toReal :=
  (hasSum_map_snd_toReal Q v).summable.le_tsum y (fun _ _ ↦ ENNReal.toReal_nonneg) |>.trans_eq
    (hasSum_map_snd_toReal Q v).tsum_eq

/-- If a joint discrete distribution `Q : PMF (Y × V)` has summable Shannon entropy series, then
its first marginal `Q.map Prod.fst : PMF Y` also has summable Shannon entropy series. -/
theorem summable_negMulLog_map_fst {Y V : Type*} (Q : PMF (Y × V))
    (hQ_ent : Summable fun z : Y × V ↦ Real.negMulLog (Q z).toReal) :
    Summable fun y : Y ↦ Real.negMulLog ((Q.map Prod.fst) y).toReal := by
  have hQ_prod := (summable_prod_of_nonneg (fun z : Y × V ↦
    Real.negMulLog_nonneg ENNReal.toReal_nonneg (toReal_pmf_le_one' Q z))).mp hQ_ent
  refine Summable.of_nonneg_of_le
    (fun y ↦ Real.negMulLog_nonneg ENNReal.toReal_nonneg (toReal_pmf_le_one' (Q.map Prod.fst) y))
    (fun y ↦ ?_) hQ_prod.2
  have hhasSum : HasSum (fun v : V ↦ -(Q (y, v)).toReal * Real.log ((Q.map Prod.fst) y).toReal)
      (Real.negMulLog ((Q.map Prod.fst) y).toReal) := by
    rw [Real.negMulLog_def]
    exact ((hasSum_map_fst_toReal Q y).neg).mul_right (Real.log ((Q.map Prod.fst) y).toReal)
  rw [← hhasSum.tsum_eq]
  refine hhasSum.summable.tsum_le_tsum (fun v ↦ ?_) (hQ_prod.1 y)
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Q (y, v))) with h0 | hpos
  · simp [← h0]
  have hQY_pos : 0 < ((Q.map Prod.fst) y).toReal := lt_of_lt_of_le hpos (toReal_le_map_fst Q y v)
  have hlog : Real.log (Q (y, v)).toReal ≤ Real.log ((Q.map Prod.fst) y).toReal :=
    Real.log_le_log hpos (toReal_le_map_fst Q y v)
  rw [Real.negMulLog_def]
  nlinarith

/-- For any joint discrete distribution `Q : PMF (Y × V)` with summable Shannon entropy series,
marginalizing out `V` cannot increase Shannon entropy: $H_2(Q_Y) \le H_2(Q)$. -/
theorem countablePMFEntropyBase2_map_fst_le {Y V : Type*} (Q : PMF (Y × V))
    (hQ_ent : Summable fun z : Y × V ↦ Real.negMulLog (Q z).toReal) :
    countablePMFEntropyBase2 (Q.map Prod.fst) ≤ countablePMFEntropyBase2 Q := by
  have hQ_prod := (summable_prod_of_nonneg (fun z : Y × V ↦
    Real.negMulLog_nonneg ENNReal.toReal_nonneg (toReal_pmf_le_one' Q z))).mp hQ_ent
  rw [countablePMFEntropyBase2_def, countablePMFEntropyBase2_def,
    hQ_ent.tsum_prod' hQ_prod.1]
  refine div_le_div_of_nonneg_right
    ((summable_negMulLog_map_fst Q hQ_ent).tsum_le_tsum (fun y ↦ ?_) hQ_prod.2) log_two_pos'.le
  have hhasSum : HasSum (fun v : V ↦ -(Q (y, v)).toReal * Real.log ((Q.map Prod.fst) y).toReal)
      (Real.negMulLog ((Q.map Prod.fst) y).toReal) := by
    rw [Real.negMulLog_def]
    exact ((hasSum_map_fst_toReal Q y).neg).mul_right (Real.log ((Q.map Prod.fst) y).toReal)
  rw [← hhasSum.tsum_eq]
  refine hhasSum.summable.tsum_le_tsum (fun v ↦ ?_) (hQ_prod.1 y)
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Q (y, v))) with h0 | hpos
  · simp [← h0]
  have hlog : Real.log (Q (y, v)).toReal ≤ Real.log ((Q.map Prod.fst) y).toReal :=
    Real.log_le_log hpos (toReal_le_map_fst Q y v)
  rw [Real.negMulLog_def]
  nlinarith

/-- **Subadditivity of countable Shannon entropy $H_2(Q) \le H_2(Q_Y) + H_2(Q_V)$ (Section V,
line 501, $H(Y) - H(Y \mid V) = I(Y; V) \ge 0$)**: for any joint distribution `Q : PMF (Y × V)`
whose joint entropy series and second-marginal entropy series are summable,
$$H_2(Q) \le H_2(Q.\mathrm{map}\,\mathrm{Prod.fst}) + H_2(Q.\mathrm{map}\,\mathrm{Prod.snd}).$$ -/
theorem countablePMFEntropyBase2_le_add_map_fst_map_snd {Y V : Type*} (Q : PMF (Y × V))
    (hQ_ent : Summable fun z : Y × V ↦ Real.negMulLog (Q z).toReal)
    (hV_ent : Summable fun v : V ↦ Real.negMulLog ((Q.map Prod.snd) v).toReal) :
    countablePMFEntropyBase2 Q ≤
      countablePMFEntropyBase2 (Q.map Prod.fst) + countablePMFEntropyBase2 (Q.map Prod.snd) := by
  set Q_Y := Q.map Prod.fst
  set Q_V := Q.map Prod.snd
  set h : V × Y → ℝ := fun ⟨v, y⟩ ↦ -(Q (y, v)).toReal * Real.log (Q_V v).toReal
  have hh_nn : ∀ z : V × Y, 0 ≤ h z := fun ⟨v, y⟩ ↦ by
    dsimp [h]
    have hlog_nonpos : Real.log (Q_V v).toReal ≤ 0 :=
      Real.log_nonpos ENNReal.toReal_nonneg (toReal_pmf_le_one' Q_V v)
    nlinarith [ENNReal.toReal_nonneg (a := Q (y, v))]
  have hh_hasSum_y : ∀ v : V, HasSum (fun y : Y ↦ h (v, y)) (Real.negMulLog (Q_V v).toReal) :=
    fun v ↦ by
      dsimp [h]; rw [Real.negMulLog_def]
      exact ((hasSum_map_snd_toReal Q v).neg).mul_right (Real.log (Q_V v).toReal)
  have hh_summable_VY : Summable h := by
    rw [summable_prod_of_nonneg hh_nn]
    refine ⟨fun v ↦ (hh_hasSum_y v).summable, ?_⟩
    simp_rw [fun v ↦ (hh_hasSum_y v).tsum_eq]
    exact hV_ent
  have hh_summable_YV : Summable (fun z : Y × V ↦ h (z.2, z.1)) :=
    (Equiv.prodComm Y V).summable_iff.mpr hh_summable_VY
  have hh_prod := (summable_prod_of_nonneg (f := fun z : Y × V ↦ h (z.2, z.1))
    (fun ⟨y, v⟩ ↦ hh_nn (v, y))).mp hh_summable_YV
  have hh_tsum_eq : (∑' y : Y, ∑' v : V, h (v, y)) = ∑' v : V, Real.negMulLog (Q_V v).toReal := by
    rw [← hh_summable_YV.tsum_prod' hh_prod.1]
    change (∑' z : Y × V, h (Equiv.prodComm Y V z)) = _
    rw [(Equiv.prodComm Y V).tsum_eq h,
      hh_summable_VY.tsum_prod' (fun v ↦ (hh_hasSum_y v).summable)]
    simp_rw [fun v ↦ (hh_hasSum_y v).tsum_eq]
  have hQ_prod := (summable_prod_of_nonneg (fun z : Y × V ↦
    Real.negMulLog_nonneg ENNReal.toReal_nonneg (toReal_pmf_le_one' Q z))).mp hQ_ent
  have hinner_le : ∀ y : Y,
      (∑' v : V, Real.negMulLog (Q (y, v)).toReal) ≤
        Real.negMulLog (Q_Y y).toReal + ∑' v : V, h (v, y) := fun y ↦ by
    have hfY : HasSum (fun v : V ↦ -(Q (y, v)).toReal * Real.log (Q_Y y).toReal)
        (Real.negMulLog (Q_Y y).toReal) := by
      rw [Real.negMulLog_def]
      exact ((hasSum_map_fst_toReal Q y).neg).mul_right (Real.log (Q_Y y).toReal)
    have hdiff : HasSum (fun v : V ↦ (Q_Y y).toReal * (Q_V v).toReal - (Q (y, v)).toReal) 0 := by
      have h1 := ((hasSum_one_toReal_pmf' Q_V).mul_left (Q_Y y).toReal).sub
        (hasSum_map_fst_toReal Q y)
      rwa [mul_one, sub_self] at h1
    have hrhs : HasSum (fun v : V ↦
        -(Q (y, v)).toReal * Real.log (Q_Y y).toReal +
          ((Q_Y y).toReal * (Q_V v).toReal - (Q (y, v)).toReal) + h (v, y))
        (Real.negMulLog (Q_Y y).toReal + ∑' v : V, h (v, y)) := by
      have h1 := (hfY.add hdiff).add (hh_prod.1 y).hasSum
      rwa [add_zero] at h1
    refine ((hQ_prod.1 y).tsum_le_tsum (fun v ↦ ?_) hrhs.summable).trans_eq hrhs.tsum_eq
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Q (y, v))) with h0 | hQ_pos
    · dsimp [h]
      simp only [← h0, Real.negMulLog_zero, neg_zero, zero_mul, zero_add, sub_zero, add_zero]
      exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hQY_pos : 0 < (Q_Y y).toReal := lt_of_lt_of_le hQ_pos (toReal_le_map_fst Q y v)
    have hQV_pos : 0 < (Q_V v).toReal := lt_of_lt_of_le hQ_pos (toReal_le_map_snd Q y v)
    have h1 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (mul_pos hQY_pos hQV_pos) hQ_pos)) hQ_pos.le
    have hid : (Q (y, v)).toReal *
        (((Q_Y y).toReal * (Q_V v).toReal) / (Q (y, v)).toReal - 1) =
        (Q_Y y).toReal * (Q_V v).toReal - (Q (y, v)).toReal := by
      field_simp [hQ_pos.ne']
    have hlog : Real.log (((Q_Y y).toReal * (Q_V v).toReal) / (Q (y, v)).toReal) =
        Real.log (Q_Y y).toReal + Real.log (Q_V v).toReal - Real.log (Q (y, v)).toReal := by
      rw [Real.log_div (mul_pos hQY_pos hQV_pos).ne' hQ_pos.ne',
        Real.log_mul hQY_pos.ne' hQV_pos.ne']
    rw [hlog] at h1
    dsimp [h]
    rw [Real.negMulLog_def]
    linarith
  rw [countablePMFEntropyBase2_def, countablePMFEntropyBase2_def, countablePMFEntropyBase2_def,
    ← add_div, hQ_ent.tsum_prod' hQ_prod.1, ← hh_tsum_eq,
    ← (summable_negMulLog_map_fst Q hQ_ent).tsum_add hh_prod.2]
  exact div_le_div_of_nonneg_right
    (hQ_prod.2.tsum_le_tsum hinner_le ((summable_negMulLog_map_fst Q hQ_ent).add hh_prod.2))
    log_two_pos'.le

/-- **Countable-output channel side-information bound with output entropy (Section V, Eqs.
`\eqref{LB1}` and `\eqref{LB2}`, lines 444–446 and 491–498)**: for any finite input alphabet `X`,
countable output alphabets `Y` and `V`, input distribution `p : PMF X`, and joint channel
`W : DiscreteChannel X (Y × V)` whose joint output distribution `Q := channelOutputPMF p W` has
summable Shannon entropy series,
$$I(p, W) + H_2(Q.\mathrm{map}\,\mathrm{Prod.fst}) - H_2(Q) \le
  I(p, \mathrm{fun}\,x \mapsto (W\,x).\mathrm{map}\,\mathrm{Prod.fst}).$$ -/
theorem countableChannelMutualInfo_fst_ge_add_entropy_fst_sub_entropy_joint {X Y V : Type*}
    [Fintype X] (p : PMF X) (W : DiscreteChannel X (Y × V))
    (hQ_ent : Summable fun z : Y × V ↦ Real.negMulLog (channelOutputPMF p W z).toReal) :
    countableChannelMutualInfo p W +
        countablePMFEntropyBase2 ((channelOutputPMF p W).map Prod.fst) -
        countablePMFEntropyBase2 (channelOutputPMF p W) ≤
      countableChannelMutualInfo p (fun x ↦ (W x).map Prod.fst) := by
  classical
  set W_Y : DiscreteChannel X Y := fun x ↦ (W x).map Prod.fst
  set Q := channelOutputPMF p W
  set Q_Y := channelOutputPMF p W_Y
  have hQY_eq : Q_Y = Q.map Prod.fst := by
    dsimp [Q_Y, Q, W_Y]
    rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind]
  have hw_le : ∀ (x : X) (y : Y) (v : V), (W x (y, v)).toReal ≤ (W_Y x y).toReal :=
    fun x y v ↦ by
      have h1 : W x (y, v) ≤ W_Y x y := by
        dsimp [W_Y]; rw [PMF.map_apply]
        refine le_trans ?_ (le_tsum _ (y, v)); simp
      exact ENNReal.toReal_mono ((W_Y x).apply_ne_top y) h1
  have hhasSum_wY : ∀ (x : X) (y : Y),
      HasSum (fun v : V ↦ (W x (y, v)).toReal) (W_Y x y).toReal := fun x y ↦ by
    have h1 : (W_Y x y) = ∑' v : V, W x (y, v) := by
      dsimp [W_Y]; rw [PMF.map_apply, tsum_prod', tsum_eq_single y]
      · simp
      · intro y' hy'; have hne : y ≠ y' := hy'.symm; simp [hne]
    have hsum : Summable fun v : V ↦ (W x (y, v)).toReal :=
      (summable_toReal_pmf' (W x)).comp_injective (Prod.mk_right_injective y)
    have htot : (∑' v : V, (W x (y, v)).toReal) = (W_Y x y).toReal := by
      rw [h1, ENNReal.tsum_toReal_eq fun v ↦ (W x).apply_ne_top (y, v)]
    exact htot ▸ hsum.hasSum
  have hQ_prod := (summable_prod_of_nonneg (fun z : Y × V ↦
    Real.negMulLog_nonneg ENNReal.toReal_nonneg (toReal_pmf_le_one' Q z))).mp hQ_ent
  set g : Y → V → ℝ := fun y v ↦
    ∑ x : X, (p x).toReal * (W x (y, v)).toReal *
      Real.logb 2 ((W_Y x y).toReal / (Q_Y y).toReal)
  set fY : Y → V → ℝ := fun y v ↦ -(Q (y, v)).toReal * Real.log (Q_Y y).toReal
  have hfY_hasSum : ∀ y : Y, HasSum (fun v : V ↦ fY y v) (Real.negMulLog (Q_Y y).toReal) :=
    fun y ↦ by
      dsimp [fY]; rw [Real.negMulLog_def, hQY_eq]
      exact ((hasSum_map_fst_toReal Q y).neg).mul_right (Real.log ((Q.map Prod.fst) y).toReal)
  have hpoint : ∀ (y : Y) (v : V),
      outputInfoTerm p W (y, v) + fY y v / Real.log 2 ≤
        g y v + Real.negMulLog (Q (y, v)).toReal / Real.log 2 := fun y v ↦ by
    by_cases hQ0 : (Q (y, v)).toReal = 0
    · have h0_out : outputInfoTerm p W (y, v) = 0 := by
        rw [outputInfoTerm_eq_sum_logb]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hle : (p x).toReal * (W x (y, v)).toReal ≤ (Q (y, v)).toReal := by
          dsimp [Q]; rw [toReal_channelOutputPMF_apply]
          exact Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' (y, v)).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x)
        have hpxw : (p x).toReal * (W x (y, v)).toReal = 0 :=
          le_antisymm (hle.trans_eq hQ0) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        rw [hpxw, zero_mul]
      have h0_g : g y v = 0 := by
        dsimp [g]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hle : (p x).toReal * (W x (y, v)).toReal ≤ (Q (y, v)).toReal := by
          dsimp [Q]; rw [toReal_channelOutputPMF_apply]
          exact Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' (y, v)).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x)
        have hpxw : (p x).toReal * (W x (y, v)).toReal = 0 :=
          le_antisymm (hle.trans_eq hQ0) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        rw [hpxw, zero_mul]
      dsimp [fY]
      simp [h0_out, h0_g, hQ0]
    have hQ_pos : 0 < (Q (y, v)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hQ0)
    have hQY_pos : 0 < (Q_Y y).toReal := by
      rw [hQY_eq]; exact lt_of_lt_of_le hQ_pos (toReal_le_map_fst Q y v)
    have hterm_le : ∀ x : X,
        (p x).toReal * (W x (y, v)).toReal * Real.log ((W x (y, v)).toReal / (Q (y, v)).toReal) ≤
        (p x).toReal * (W x (y, v)).toReal * Real.log ((W_Y x y).toReal / (Q_Y y).toReal) +
          (p x).toReal * (W x (y, v)).toReal *
            Real.log ((Q_Y y).toReal / (Q (y, v)).toReal) := fun x ↦ by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hpx0 | hpx_pos
      · simp [← hpx0]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W x (y, v))) with hw0 | hw_pos
      · simp [← hw0]
      have hwY_pos : 0 < (W_Y x y).toReal := lt_of_lt_of_le hw_pos (hw_le x y v)
      have hlog1 : Real.log ((W x (y, v)).toReal / (Q (y, v)).toReal) ≤
          Real.log ((W_Y x y).toReal / (Q (y, v)).toReal) :=
        Real.log_le_log (div_pos hw_pos hQ_pos)
          (div_le_div_of_nonneg_right (hw_le x y v) hQ_pos.le)
      have hlog2 : Real.log ((W_Y x y).toReal / (Q (y, v)).toReal) =
          Real.log ((W_Y x y).toReal / (Q_Y y).toReal) +
            Real.log ((Q_Y y).toReal / (Q (y, v)).toReal) := by
        rw [← Real.log_mul (div_pos hwY_pos hQY_pos).ne' (div_pos hQY_pos hQ_pos).ne']
        congr 1; field_simp [hQY_pos.ne', hQ_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left (hlog1.trans_eq hlog2) (mul_pos hpx_pos hw_pos).le
      linarith
    have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hterm_le x
    rw [Finset.sum_add_distrib, ← Finset.sum_mul,
      ← toReal_channelOutputPMF_apply p W (y, v),
      Real.log_div hQY_pos.ne' hQ_pos.ne'] at hsum_le
    rw [outputInfoTerm_eq_sum_logb]
    dsimp [g, fY]
    have hdiv1 : (∑ x : X, (p x).toReal * (W x (y, v)).toReal *
        Real.logb 2 ((W x (y, v)).toReal / (Q (y, v)).toReal)) =
        (∑ x : X, (p x).toReal * (W x (y, v)).toReal *
          Real.log ((W x (y, v)).toReal / (Q (y, v)).toReal)) / Real.log 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.logb, mul_div_assoc]
    have hdiv2 : (∑ x : X, (p x).toReal * (W x (y, v)).toReal *
        Real.logb 2 ((W_Y x y).toReal / (Q_Y y).toReal)) =
        (∑ x : X, (p x).toReal * (W x (y, v)).toReal *
          Real.log ((W_Y x y).toReal / (Q_Y y).toReal)) / Real.log 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.logb, mul_div_assoc]
    rw [hdiv1, hdiv2, Real.negMulLog_def, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) log_two_pos'.le
  have hinner_le : ∀ y : Y,
      (∑' v : V, outputInfoTerm p W (y, v)) + Real.negMulLog (Q_Y y).toReal / Real.log 2 ≤
        outputInfoTerm p W_Y y +
          (∑' v : V, Real.negMulLog (Q (y, v)).toReal) / Real.log 2 := fun y ↦ by
    have hg_y : HasSum (fun v : V ↦ g y v) (outputInfoTerm p W_Y y) := by
      dsimp [g]; rw [outputInfoTerm_eq_sum_logb]
      exact hasSum_sum fun x _ ↦
        ((hhasSum_wY x y).mul_left (p x).toReal).mul_right
          (Real.logb 2 ((W_Y x y).toReal / (Q_Y y).toReal))
    have hlhs_y : HasSum (fun v : V ↦ outputInfoTerm p W (y, v) + fY y v / Real.log 2)
        ((∑' v : V, outputInfoTerm p W (y, v)) + Real.negMulLog (Q_Y y).toReal / Real.log 2) :=
      ((summable_outputInfoTerm p W).comp_injective
        (Prod.mk_right_injective y)).hasSum.add ((hfY_hasSum y).div_const (Real.log 2))
    have hrhs_y : HasSum (fun v : V ↦ g y v + Real.negMulLog (Q (y, v)).toReal / Real.log 2)
        (outputInfoTerm p W_Y y +
          (∑' v : V, Real.negMulLog (Q (y, v)).toReal) / Real.log 2) :=
      hg_y.add ((hQ_prod.1 y).hasSum.div_const (Real.log 2))
    rw [← hlhs_y.tsum_eq, ← hrhs_y.tsum_eq]
    exact hlhs_y.summable.tsum_le_tsum (hpoint y) hrhs_y.summable
  have hQY_ent : Summable fun y : Y ↦ Real.negMulLog (Q_Y y).toReal := by
    rw [hQY_eq]; exact summable_negMulLog_map_fst Q hQ_ent
  have hout_Y : Summable fun y : Y ↦ ∑' v : V, outputInfoTerm p W (y, v) :=
    ((summable_prod_of_nonneg (fun z ↦ outputInfoTerm_nonneg p W z)).mp
      (summable_outputInfoTerm p W)).2
  rw [sub_le_iff_le_add, ← hQY_eq, countableChannelMutualInfo_def, countableChannelMutualInfo_def,
    countablePMFEntropyBase2_def, countablePMFEntropyBase2_def,
    (summable_outputInfoTerm p W).tsum_prod'
      (fun y ↦ (summable_outputInfoTerm p W).comp_injective (Prod.mk_right_injective y)),
    hQ_ent.tsum_prod' hQ_prod.1, ← tsum_div_const, ← tsum_div_const,
    ← hout_Y.tsum_add (hQY_ent.div_const (Real.log 2)),
    ← (summable_outputInfoTerm p W_Y).tsum_add (hQ_prod.2.div_const (Real.log 2))]
  exact (hout_Y.add (hQY_ent.div_const (Real.log 2))).tsum_le_tsum hinner_le
    ((summable_outputInfoTerm p W_Y).add (hQ_prod.2.div_const (Real.log 2)))

/-- **Countable-output channel side-information bound (Section V, Eqs. `\eqref{LB1}`,
`\eqref{LB3}`)**: for any finite input alphabet `X`, countable output alphabets `Y` and `V`,
input distribution `p : PMF X`, and joint channel `W : DiscreteChannel X (Y × V)` whose side
information marginal `μ_V := (channelOutputPMF p W).map Prod.snd` has summable Shannon entropy
series, dropping the side information `V` reduces the mutual information by at most $H_2(\mu_V)$.
-/
theorem countableChannelMutualInfo_fst_ge_sub_entropy_snd {X Y V : Type*} [Fintype X]
    (p : PMF X) (W : DiscreteChannel X (Y × V))
    (hV_ent : Summable fun v : V ↦
      Real.negMulLog (((channelOutputPMF p W).map Prod.snd) v).toReal) :
    countableChannelMutualInfo p W -
        countablePMFEntropyBase2 ((channelOutputPMF p W).map Prod.snd) ≤
      countableChannelMutualInfo p (fun x ↦ (W x).map Prod.fst) := by
  classical
  set W_Y : DiscreteChannel X Y := fun x ↦ (W x).map Prod.fst
  set Q := channelOutputPMF p W
  set Q_Y := channelOutputPMF p W_Y
  set Q_V := Q.map Prod.snd
  have hQY_eq : Q_Y = Q.map Prod.fst := by
    dsimp [Q_Y, Q, W_Y]
    rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind]
  have hw_le : ∀ (x : X) (y : Y) (v : V), (W x (y, v)).toReal ≤ (W_Y x y).toReal :=
    fun x y v ↦ by
      have h1 : W x (y, v) ≤ W_Y x y := by
        dsimp [W_Y]; rw [PMF.map_apply]
        refine le_trans ?_ (le_tsum _ (y, v)); simp
      exact ENNReal.toReal_mono ((W_Y x).apply_ne_top y) h1
  have hhasSum_wY : ∀ (x : X) (y : Y),
      HasSum (fun v : V ↦ (W x (y, v)).toReal) (W_Y x y).toReal := fun x y ↦ by
    have h1 : (W_Y x y) = ∑' v : V, W x (y, v) := by
      dsimp [W_Y]; rw [PMF.map_apply, tsum_prod', tsum_eq_single y]
      · simp
      · intro y' hy'; have hne : y ≠ y' := hy'.symm; simp [hne]
    have hsum : Summable fun v : V ↦ (W x (y, v)).toReal :=
      (summable_toReal_pmf' (W x)).comp_injective (Prod.mk_right_injective y)
    have htot : (∑' v : V, (W x (y, v)).toReal) = (W_Y x y).toReal := by
      rw [h1, ENNReal.tsum_toReal_eq fun v ↦ (W x).apply_ne_top (y, v)]
    exact htot ▸ hsum.hasSum
  have hhasSum_QY : ∀ y : Y, HasSum (fun v : V ↦ (Q (y, v)).toReal) (Q_Y y).toReal := fun y ↦ by
    rw [hQY_eq]; exact hasSum_map_fst_toReal Q y
  have hQ_le_QY : ∀ (y : Y) (v : V), (Q (y, v)).toReal ≤ (Q_Y y).toReal := fun y v ↦ by
    rw [hQY_eq]; exact toReal_le_map_fst Q y v
  set g : Y → V → ℝ := fun y v ↦
    ∑ x : X, (p x).toReal * (W x (y, v)).toReal *
      Real.logb 2 ((W_Y x y).toReal / (Q_Y y).toReal)
  set h : V × Y → ℝ := fun ⟨v, y⟩ ↦
    (-(Q (y, v)).toReal * Real.log (Q_V v).toReal) / Real.log 2
  have hh_nn : ∀ z : V × Y, 0 ≤ h z := fun ⟨v, y⟩ ↦ by
    dsimp [h]
    refine div_nonneg ?_ log_two_pos'.le
    have hlog_nonpos : Real.log (Q_V v).toReal ≤ 0 :=
      Real.log_nonpos ENNReal.toReal_nonneg (toReal_pmf_le_one' Q_V v)
    nlinarith [ENNReal.toReal_nonneg (a := Q (y, v))]
  have hh_hasSum_y : ∀ v : V,
      HasSum (fun y : Y ↦ h (v, y)) (Real.negMulLog (Q_V v).toReal / Real.log 2) := fun v ↦ by
    dsimp [h]; rw [Real.negMulLog_def]
    exact (((hasSum_map_snd_toReal Q v).neg).mul_right (Real.log (Q_V v).toReal)).div_const
      (Real.log 2)
  have hh_summable_VY : Summable h := by
    rw [summable_prod_of_nonneg hh_nn]
    refine ⟨fun v ↦ (hh_hasSum_y v).summable, ?_⟩
    simp_rw [fun v ↦ (hh_hasSum_y v).tsum_eq]
    exact hV_ent.div_const _
  have hh_summable_YV : Summable (fun z : Y × V ↦ h (z.2, z.1)) :=
    (Equiv.prodComm Y V).summable_iff.mpr hh_summable_VY
  have hh_summable_v : ∀ y : Y, Summable fun v : V ↦ h (v, y) :=
    ((summable_prod_of_nonneg (f := fun z : Y × V ↦ h (z.2, z.1))
      (fun ⟨y, v⟩ ↦ hh_nn (v, y))).mp hh_summable_YV).1
  have hh_summable_outer : Summable fun y : Y ↦ ∑' v : V, h (v, y) :=
    ((summable_prod_of_nonneg (f := fun z : Y × V ↦ h (z.2, z.1))
      (fun ⟨y, v⟩ ↦ hh_nn (v, y))).mp hh_summable_YV).2
  have hh_tsum_eq : (∑' y : Y, ∑' v : V, h (v, y)) = countablePMFEntropyBase2 Q_V := by
    rw [← hh_summable_YV.tsum_prod' hh_summable_v]
    change (∑' z : Y × V, h (Equiv.prodComm Y V z)) = _
    rw [(Equiv.prodComm Y V).tsum_eq h,
      hh_summable_VY.tsum_prod' (fun v ↦ (hh_hasSum_y v).summable)]
    simp_rw [fun v ↦ (hh_hasSum_y v).tsum_eq, tsum_div_const, countablePMFEntropyBase2_def]
  have hpoint : ∀ (y : Y) (v : V),
      outputInfoTerm p W (y, v) ≤
        g y v + ((Q_Y y).toReal * (Q_V v).toReal - (Q (y, v)).toReal) / Real.log 2 +
          h (v, y) := fun y v ↦ by
    by_cases hQ0 : (Q (y, v)).toReal = 0
    · have h0_out : outputInfoTerm p W (y, v) = 0 := by
        rw [outputInfoTerm_eq_sum_logb]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hle : (p x).toReal * (W x (y, v)).toReal ≤ (Q (y, v)).toReal := by
          dsimp [Q]; rw [toReal_channelOutputPMF_apply]
          exact Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' (y, v)).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x)
        have hpxw : (p x).toReal * (W x (y, v)).toReal = 0 :=
          le_antisymm (hle.trans_eq hQ0) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        rw [hpxw, zero_mul]
      have h0_g : g y v = 0 := by
        dsimp [g]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hle : (p x).toReal * (W x (y, v)).toReal ≤ (Q (y, v)).toReal := by
          dsimp [Q]; rw [toReal_channelOutputPMF_apply]
          exact Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' (y, v)).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x)
        have hpxw : (p x).toReal * (W x (y, v)).toReal = 0 :=
          le_antisymm (hle.trans_eq hQ0) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        rw [hpxw, zero_mul]
      rw [h0_out, h0_g, zero_add, hQ0, sub_zero]
      exact add_nonneg
        (div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) log_two_pos'.le)
        (hh_nn (v, y))
    have hQ_pos : 0 < (Q (y, v)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hQ0)
    have hQY_pos : 0 < (Q_Y y).toReal := lt_of_lt_of_le hQ_pos (hQ_le_QY y v)
    have hQV_pos : 0 < (Q_V v).toReal := lt_of_lt_of_le hQ_pos (toReal_le_map_snd Q y v)
    have hterm_le : ∀ x : X,
        (p x).toReal * (W x (y, v)).toReal * Real.log ((W x (y, v)).toReal / (Q (y, v)).toReal) ≤
        (p x).toReal * (W x (y, v)).toReal * Real.log ((W_Y x y).toReal / (Q_Y y).toReal) +
          (p x).toReal * (W x (y, v)).toReal *
            Real.log ((Q_Y y).toReal / (Q (y, v)).toReal) := fun x ↦ by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hpx0 | hpx_pos
      · simp [← hpx0]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W x (y, v))) with hw0 | hw_pos
      · simp [← hw0]
      have hwY_pos : 0 < (W_Y x y).toReal := lt_of_lt_of_le hw_pos (hw_le x y v)
      have hlog1 : Real.log ((W x (y, v)).toReal / (Q (y, v)).toReal) ≤
          Real.log ((W_Y x y).toReal / (Q (y, v)).toReal) :=
        Real.log_le_log (div_pos hw_pos hQ_pos)
          (div_le_div_of_nonneg_right (hw_le x y v) hQ_pos.le)
      have hlog2 : Real.log ((W_Y x y).toReal / (Q (y, v)).toReal) =
          Real.log ((W_Y x y).toReal / (Q_Y y).toReal) +
            Real.log ((Q_Y y).toReal / (Q (y, v)).toReal) := by
        rw [← Real.log_mul (div_pos hwY_pos hQY_pos).ne' (div_pos hQY_pos hQ_pos).ne']
        congr 1; field_simp [hQY_pos.ne', hQ_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left (hlog1.trans_eq hlog2) (mul_pos hpx_pos hw_pos).le
      linarith
    have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hterm_le x
    rw [Finset.sum_add_distrib, ← Finset.sum_mul,
      ← toReal_channelOutputPMF_apply p W (y, v)] at hsum_le
    have hkl : (Q (y, v)).toReal * Real.log ((Q_Y y).toReal / (Q (y, v)).toReal) ≤
        (Q_Y y).toReal * (Q_V v).toReal - (Q (y, v)).toReal -
          (Q (y, v)).toReal * Real.log (Q_V v).toReal := by
      have hlog_split : Real.log ((Q_Y y).toReal / (Q (y, v)).toReal) =
          Real.log (((Q_Y y).toReal * (Q_V v).toReal) / (Q (y, v)).toReal) -
            Real.log (Q_V v).toReal := by
        rw [← Real.log_div (div_pos (mul_pos hQY_pos hQV_pos) hQ_pos).ne' hQV_pos.ne']
        congr 1; field_simp [hQV_pos.ne', hQ_pos.ne']
      have h1 := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (mul_pos hQY_pos hQV_pos) hQ_pos)) hQ_pos.le
      have hid : (Q (y, v)).toReal *
          (((Q_Y y).toReal * (Q_V v).toReal) / (Q (y, v)).toReal - 1) =
          (Q_Y y).toReal * (Q_V v).toReal - (Q (y, v)).toReal := by
        field_simp [hQ_pos.ne']
      rw [hlog_split]
      linarith
    rw [outputInfoTerm_eq_sum_logb]
    dsimp [g, h]
    have hdiv1 : (∑ x : X, (p x).toReal * (W x (y, v)).toReal *
        Real.logb 2 ((W x (y, v)).toReal / (Q (y, v)).toReal)) =
        (∑ x : X, (p x).toReal * (W x (y, v)).toReal *
          Real.log ((W x (y, v)).toReal / (Q (y, v)).toReal)) / Real.log 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.logb, mul_div_assoc]
    have hdiv2 : (∑ x : X, (p x).toReal * (W x (y, v)).toReal *
        Real.logb 2 ((W_Y x y).toReal / (Q_Y y).toReal)) =
        (∑ x : X, (p x).toReal * (W x (y, v)).toReal *
          Real.log ((W_Y x y).toReal / (Q_Y y).toReal)) / Real.log 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.logb, mul_div_assoc]
    rw [hdiv1, hdiv2, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) log_two_pos'.le
  have hinner_le : ∀ y : Y,
      (∑' v : V, outputInfoTerm p W (y, v)) ≤
        outputInfoTerm p W_Y y + ∑' v : V, h (v, y) := fun y ↦ by
    have hg_y : HasSum (fun v : V ↦ g y v) (outputInfoTerm p W_Y y) := by
      dsimp [g]; rw [outputInfoTerm_eq_sum_logb]
      exact hasSum_sum fun x _ ↦
        ((hhasSum_wY x y).mul_left (p x).toReal).mul_right
          (Real.logb 2 ((W_Y x y).toReal / (Q_Y y).toReal))
    have hdiff_y : HasSum (fun v : V ↦
        ((Q_Y y).toReal * (Q_V v).toReal - (Q (y, v)).toReal) / Real.log 2) 0 := by
      simpa using (((hasSum_one_toReal_pmf' Q_V).mul_left (Q_Y y).toReal).sub
        (hhasSum_QY y)).div_const (Real.log 2)
    have hrhs_y : HasSum (fun v : V ↦
        g y v + ((Q_Y y).toReal * (Q_V v).toReal - (Q (y, v)).toReal) / Real.log 2 + h (v, y))
        (outputInfoTerm p W_Y y + ∑' v : V, h (v, y)) := by
      simpa using (hg_y.add hdiff_y).add (hh_summable_v y).hasSum
    have hlhs_y : Summable fun v : V ↦ outputInfoTerm p W (y, v) :=
      (summable_outputInfoTerm p W).comp_injective (Prod.mk_right_injective y)
    exact (hlhs_y.tsum_le_tsum (hpoint y) hrhs_y.summable).trans_eq hrhs_y.tsum_eq
  rw [sub_le_iff_le_add, countableChannelMutualInfo_def, countableChannelMutualInfo_def,
    (summable_outputInfoTerm p W).tsum_prod'
      (fun y ↦ (summable_outputInfoTerm p W).comp_injective (Prod.mk_right_injective y)),
    ← hh_tsum_eq,
    ← (summable_outputInfoTerm p W_Y).tsum_add hh_summable_outer]
  exact ((summable_prod_of_nonneg (fun z ↦ outputInfoTerm_nonneg p W z)).mp
    (summable_outputInfoTerm p W)).2.tsum_le_tsum
    hinner_le ((summable_outputInfoTerm p W_Y).add hh_summable_outer)

end SideInfoDecomposition

end Papers.arxiv_2410_02342
