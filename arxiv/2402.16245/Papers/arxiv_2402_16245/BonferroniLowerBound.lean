module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianfan Wang, Yiwen Wang, Yixin Wang, Jifan
   Liang, Xiao Ma, "Random Staircase Generator Matrix Codes: Performance Analysis and
   Construction", arXiv:2402.16245 (v1), https://arxiv.org/abs/2402.16245. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2402_16245.Basic
public import Papers.arxiv_2402_16245.BIOSChannel

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order Bonferroni Lower Bound and BPSK-AWGN Craig / Simon–Alouini Formulas

Formalization of the second-order Bonferroni ML frame error probability lower bound and the
BPSK-AWGN Gaussian tail integral representations (Section 3.D, Eqs. (33)–(38)), proved under
standard Lean axioms:

- **Second-order Bonferroni lower bound**: `mlErrProb_ge_bonferroni` for any discrete channel,
  binary generator matrix, and finite subset of nonzero messages (Eqs. (33)–(35)).
- **Craig's single-integral Gaussian Q-function formula**: `craigGaussianQ` and
  `craigSingleIntegral` with `gaussianQ_eq_craigGaussianQ` and
  `gaussianQ_eq_craigSingleIntegral` (Eq. (36)).
- **BPSK pairwise correlation and Simon–Alouini 2D Gaussian Q-function**: `bpskPairwiseCorr`
  with `bpskPairwiseCorr_nonneg` and `abs_bpskPairwiseCorr_le_one` (Eq. (38)), and
  `simonAlouiniPsi` (with the corrected $\sqrt{1 - \rho^2}$ numerator prefactor) with
  `simonAlouiniPsi_nonneg`, `simonAlouiniPsi_comm`, and `simonAlouiniPsi_zero` (Eq. (37)).

## Main declarations

- `Papers.arxiv_2402_16245.mlErrProb_ge_bonferroni`.
- `Papers.arxiv_2402_16245.craigGaussianQ`,
  `Papers.arxiv_2402_16245.gaussianQ_eq_craigGaussianQ`,
  `Papers.arxiv_2402_16245.craigSingleIntegral`,
  `Papers.arxiv_2402_16245.gaussianQ_eq_craigSingleIntegral`,
  `Papers.arxiv_2402_16245.bpskPairwiseCorr`,
  `Papers.arxiv_2402_16245.bpskPairwiseCorr_nonneg`,
  `Papers.arxiv_2402_16245.abs_bpskPairwiseCorr_le_one`,
  `Papers.arxiv_2402_16245.simonAlouiniPsi`,
  `Papers.arxiv_2402_16245.simonAlouiniPsi_nonneg`,
  `Papers.arxiv_2402_16245.simonAlouiniPsi_comm`,
  `Papers.arxiv_2402_16245.simonAlouiniPsi_zero`.

## Source correspondence

Corresponds to `Random_Staircase_Generator_Matrix_Code_Ensembles.tex`
(`arXiv:2402.16245v1`), Section `\label{sec3}` Subsection D (Equations (33)–(38)).

## Formalization Notes

In Eq. (37) (`\label{Eq:Psi}`, line 834), the paper writes $\sqrt{1 - \rho_{ij}}$ instead of
$\sqrt{1 - \rho_{ij}^2}$ in the numerator of the Simon–Alouini integrand. `simonAlouiniPsi`
uses the standard $\sqrt{1 - \rho^2}$ factor so that `simonAlouiniPsi` matches the bivariate
Gaussian orthant probability; see `README.md#formalization-notes` and
`Papers/arxiv_2402_16245/ErrataChecks.lean`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Finset Filter InformationTheory Matrix MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2402_16245

/-! ### Section 3.D: Second-Order Bonferroni Lower Bound -/

section BonferroniLowerBound

/-- **Second-order Bonferroni lower bound** (Eqs. (33)–(35)): for any discrete channel `W`,
binary generator matrix `G`, and finite subset `J` of nonzero messages (`0 ∉ J`), the all-zero
ML frame error probability is bounded below by the truncated inclusion–exclusion sum over
singletons and unordered pairs in `J`. -/
theorem mlErrProb_ge_bonferroni {Y : Type*} [Fintype Y] {n k : ℕ}
    (W : DiscreteChannel (ZMod 2) Y) (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (J : Finset (Fin k → ZMod 2)) (h0 : (0 : Fin k → ZMod 2) ∉ J) :
    mlErrProb (dmcExtend n W) (fun u ↦ msgEquivFin k u ᵥ* G) ((msgEquivFin k).symm 0) ≥
      (∑ u ∈ J, ∑ y ∈ @Finset.filter (Fin n → Y)
          (fun y ↦ dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G) y) (Classical.decPred _) univ,
        (dmcExtend n W 0 y).toReal) -
      (∑ t ∈ J.powersetCard 2, ∑ y ∈ @Finset.filter (Fin n → Y)
          (fun y ↦ ∀ u ∈ t, dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G) y)
          (Classical.decPred _) univ,
        (dmcExtend n W 0 y).toReal) := by
  classical
  let E (u : Fin k → ZMod 2) : Finset (Fin n → Y) :=
    univ.filter fun y ↦ dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G) y
  have hsum1 :
      (∑ u ∈ J, ∑ y ∈ E u, (dmcExtend n W 0 y).toReal) =
        ∑ y : Fin n → Y, ((J.filter fun u ↦ y ∈ E u).card : ℝ) * (dmcExtend n W 0 y).toReal := by
    have hrew1 : ∀ u ∈ J, ∑ y ∈ E u, (dmcExtend n W 0 y).toReal =
        ∑ y : Fin n → Y, if y ∈ E u then (dmcExtend n W 0 y).toReal else 0 := by
      intro u _
      rw [← sum_filter]
      congr 1
      ext y
      simp only [E, mem_filter, mem_univ, true_and]
    rw [sum_congr rfl hrew1, Finset.sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [card_filter, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> simp
  have hsum2 :
      (∑ t ∈ J.powersetCard 2, ∑ y ∈ @Finset.filter (Fin n → Y)
          (fun y ↦ ∀ u ∈ t, dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G) y)
          (Classical.decPred _) univ,
        (dmcExtend n W 0 y).toReal) =
      ∑ y : Fin n → Y,
        (((J.filter fun u ↦ y ∈ E u).card.choose 2 : ℕ) : ℝ) * (dmcExtend n W 0 y).toReal := by
    have hrew2 : ∀ t ∈ J.powersetCard 2,
        (∑ y ∈ @Finset.filter (Fin n → Y)
          (fun y ↦ ∀ u ∈ t, dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G) y)
          (Classical.decPred _) univ,
          (dmcExtend n W 0 y).toReal) =
        ∑ y : Fin n → Y,
          if ∀ u ∈ t, dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G) y
          then (dmcExtend n W 0 y).toReal else 0 := by
      intro t _
      rw [← sum_filter]
      congr 1
      ext y
      simp only [mem_filter]
    rw [sum_congr rfl hrew2, Finset.sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    have hfilt_eq : (J.powersetCard 2).filter
        (fun t ↦ ∀ u ∈ t, dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G) y) =
        (J.filter fun u ↦ y ∈ E u).powersetCard 2 := by
      ext t
      simp only [mem_filter, mem_powersetCard, E, mem_univ]
      constructor
      · rintro ⟨⟨htJ, hcard⟩, hall⟩
        exact ⟨fun u hu ↦ mem_filter.mpr ⟨htJ hu, trivial, hall u hu⟩, hcard⟩
      · rintro ⟨htF, hcard⟩
        refine ⟨⟨fun u hu ↦ (mem_filter.mp (htF hu)).1, hcard⟩, fun u hu ↦ ?_⟩
        exact (mem_filter.mp (htF hu)).2.2
    rw [← Finset.card_powersetCard, ← hfilt_eq, card_filter, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp_all
  rw [ge_iff_le]
  have hsum1' :
      (∑ u ∈ J, ∑ y ∈ @Finset.filter (Fin n → Y)
          (fun y ↦ dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G) y) (Classical.decPred _) univ,
        (dmcExtend n W 0 y).toReal) =
      ∑ u ∈ J, ∑ y ∈ E u, (dmcExtend n W 0 y).toReal := by
    refine sum_congr rfl fun u _ ↦ ?_
    dsimp only [E]
    congr 2
  rw [hsum1', hsum1, hsum2, ← sum_sub_distrib, mlErrProb_def]
  refine sum_le_sum fun y _ ↦ ?_
  let m := (J.filter fun u ↦ y ∈ E u).card
  rw [← sub_mul]
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · dsimp only [m] at hm0
    rw [hm0]
    simp only [Nat.cast_zero, Nat.choose_zero_succ, sub_self, zero_mul]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  · obtain ⟨u, hu⟩ := Finset.card_pos.mp hm_pos
    rcases mem_filter.mp hu with ⟨huJ, huE⟩
    have hu_ne : u ≠ 0 := fun h ↦ h0 (h ▸ huJ)
    have hmemE : dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G) y := (mem_filter.mp huE).2
    have hex : ∃ k' : Fin (2 ^ k), k' ≠ (msgEquivFin k).symm 0 ∧
        dmcExtend n W (msgEquivFin k ((msgEquivFin k).symm 0) ᵥ* G) y ≤
          dmcExtend n W (msgEquivFin k k' ᵥ* G) y := by
      refine ⟨(msgEquivFin k).symm u, fun h ↦ hu_ne ?_, ?_⟩
      · have h1 := congr_arg (msgEquivFin k) h
        simpa using h1
      · simpa using hmemE
    rw [ite_eq_left hex]
    have hm1 : 1 ≤ m := hm_pos
    have hnat : m - m.choose 2 ≤ 1 := by
      rw [Nat.choose_two_right]
      rcases eq_or_lt_of_le hm1 with hm_eq1 | hm2
      · rw [← hm_eq1]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm2) with hm_eq2 | hm3
        · rw [← hm_eq2]
        · have hm_ge3 : 3 ≤ m := hm3
          have hsub_id : m * (m - 1) + m = m * m := by
            cases m with
            | zero => omega
            | succ m' => simp [Nat.mul_succ]
          have hmul : 2 * m ≤ m * (m - 1) := by nlinarith
          omega
    have hreal : (m : ℝ) - (m.choose 2 : ℝ) ≤ 1 := by
      have hle : m ≤ m.choose 2 + 1 := by omega
      have hle' : (m : ℝ) ≤ (m.choose 2 : ℝ) + 1 := by exact_mod_cast hle
      linarith
    have hmul := mul_le_mul_of_nonneg_right hreal (ENNReal.toReal_nonneg (a := dmcExtend n W 0 y))
    simpa [m] using hmul

end BonferroniLowerBound

/-! ### Section 3.D: BPSK-AWGN Craig's Formula and Simon–Alouini 2D Q-Function -/

section BPSKAWGNFormulas

/-- Craig's single-integral representation of the standard Gaussian tail function
$Q(x) = \frac{1}{\pi}\int_0^{\pi/2} \exp(-x^2 / (2\sin^2\theta))\,d\theta$. -/
noncomputable def craigGaussianQ (x : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))

/-- Definitional unfolding of `craigGaussianQ`. -/
lemma craigGaussianQ_def (x : ℝ) :
    craigGaussianQ x =
      (1 / Real.pi) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := rfl

/-- Craig's single-integral formula for BPSK pairwise error probability at Hamming weight `w`
and noise standard deviation `σ` (Eq. (36)):
$\frac{1}{\pi}\int_0^{\pi/2} \exp(-w / (\sigma^2\sin^2\theta))\,d\theta$. -/
noncomputable def craigSingleIntegral (w : ℕ) (σ : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(w : ℝ) / (σ ^ 2 * Real.sin θ ^ 2))

/-- Definitional unfolding of `craigSingleIntegral`. -/
lemma craigSingleIntegral_def (w : ℕ) (σ : ℝ) :
    craigSingleIntegral w σ =
      (1 / Real.pi) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(w : ℝ) / (σ ^ 2 * Real.sin θ ^ 2)) := rfl

private lemma z_mul_exp_neg_le_one (z : ℝ) : z * Real.exp (-z) ≤ 1 := by
  have h1 : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have hexp_pos : 0 < Real.exp z := Real.exp_pos z
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hexp_pos]
  exact h1

private lemma sin_pos_on_Ioc_half_pi {β θ : ℝ} (hβ : β ≤ Real.pi / 2)
    (hθ : θ ∈ Set.Ioc 0 β) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])

private lemma intervalIntegrable_craigExp {b β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ Real.pi / 2) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.exp (-b ^ 2 / (2 * Real.sin θ ^ 2))) volume 0 β := by
  have hcont : ContinuousOn (fun θ : ℝ ↦ Real.exp (-b ^ 2 / (2 * Real.sin θ ^ 2)))
      (Set.Ioo 0 β) := by
    refine ContinuousOn.rexp (ContinuousOn.div continuousOn_const ?_ ?_)
    · fun_prop
    · intro θ hθ
      have hs := sin_pos_on_Ioc_half_pi hβ ⟨hθ.1, hθ.2.le⟩
      positivity
  have hmeas : AEStronglyMeasurable (fun θ : ℝ ↦ Real.exp (-b ^ 2 / (2 * Real.sin θ ^ 2)))
      (volume.restrict (Set.uIoc 0 β)) := by
    rw [Set.uIoc_of_le hβ0.le, ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas ?_
  rw [Set.uIoc_of_le hβ0.le]
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ ?_
  dsimp only
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  have hs := sin_pos_on_Ioc_half_pi hβ hθ
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg b)) (by positivity)

private lemma integral_sin_sq_exp {a β : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / 2) :
    ∫ θ in (0 : ℝ)..β, (a / Real.sin θ ^ 2) * Real.exp (-a ^ 2 / (2 * Real.sin θ ^ 2)) =
      Real.exp (-a ^ 2 / 2) * Real.sqrt (2 * Real.pi) *
        gaussianQ (a * Real.cos β / Real.sin β) := by
  let C : ℝ := Real.exp (-a ^ 2 / 2) * Real.sqrt (2 * Real.pi)
  let H : ℝ → ℝ := fun θ ↦ C * gaussianQ (a * Real.cos θ / Real.sin θ)
  let f : ℝ → ℝ := fun θ ↦ (a / Real.sin θ ^ 2) * Real.exp (-a ^ 2 / (2 * Real.sin θ ^ 2))
  have hderiv : ∀ θ ∈ Set.Ioo 0 β, HasDerivAt H (f θ) θ := by
    intro θ hθ
    have hs : 0 < Real.sin θ := sin_pos_on_Ioc_half_pi hβ ⟨hθ.1, hθ.2.le⟩
    have hu : HasDerivAt (fun x ↦ a * Real.cos x / Real.sin x) (-a / Real.sin θ ^ 2) θ := by
      have h1 := ((Real.hasDerivAt_cos θ).const_mul a).div (Real.hasDerivAt_sin θ) hs.ne'
      refine h1.congr_deriv ?_
      rw [div_eq_div_iff (pow_ne_zero 2 hs.ne') (pow_ne_zero 2 hs.ne')]
      linear_combination -a * Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq θ
    have hQ : HasDerivAt gaussianQ
        (-(Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(a * Real.cos θ / Real.sin θ) ^ 2 / 2))
        (a * Real.cos θ / Real.sin θ) := by
      simpa [ProbabilityTheory.gaussianPDFReal_def] using
        ProbabilityTheory.hasDerivAt_gaussianQ (a * Real.cos θ / Real.sin θ)
    refine ((hQ.comp θ hu).const_mul C).congr_deriv ?_
    dsimp only [C, f]
    have hpi : 0 < 2 * Real.pi := by positivity
    have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have hexp : Real.exp (-a ^ 2 / 2) *
        Real.exp (-(a * Real.cos θ / Real.sin θ) ^ 2 / 2) =
        Real.exp (-a ^ 2 / (2 * Real.sin θ ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [div_pow]
      field_simp [hs.ne']
      have h1 : a ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = a ^ 2 * 1 := congrArg (a ^ 2 * ·) hsc
      linarith
    calc
      C * (-(Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(a * Real.cos θ / Real.sin θ) ^ 2 / 2) *
          (-a / Real.sin θ ^ 2))
        = (a / Real.sin θ ^ 2) * (Real.exp (-a ^ 2 / 2) *
            Real.exp (-(a * Real.cos θ / Real.sin θ) ^ 2 / 2)) := by
          dsimp only [C]
          field_simp [hsq, hs.ne']
      _ = (a / Real.sin θ ^ 2) * Real.exp (-a ^ 2 / (2 * Real.sin θ ^ 2)) := by rw [hexp]
  have hint : IntervalIntegrable f volume 0 β := by
    have hcont : ContinuousOn f (Set.Ioo 0 β) := by
      refine ContinuousOn.mul (ContinuousOn.div continuousOn_const ?_ ?_)
        (ContinuousOn.rexp (ContinuousOn.div continuousOn_const ?_ ?_))
      · fun_prop
      · intro θ hθ
        exact pow_ne_zero 2 (sin_pos_on_Ioc_half_pi hβ ⟨hθ.1, hθ.2.le⟩).ne'
      · fun_prop
      · intro θ hθ
        have hs := sin_pos_on_Ioc_half_pi hβ ⟨hθ.1, hθ.2.le⟩
        positivity
    have hmeas : AEStronglyMeasurable f (volume.restrict (Set.uIoc 0 β)) := by
      rw [Set.uIoc_of_le hβ0.le, ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    refine (intervalIntegrable_const (c := (2 / a : ℝ))).mono_fun' hmeas ?_
    rw [Set.uIoc_of_le hβ0.le]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ ?_
    have hs := sin_pos_on_Ioc_half_pi hβ hθ
    dsimp only
    rw [Real.norm_of_nonneg (by positivity)]
    let z : ℝ := a ^ 2 / (2 * Real.sin θ ^ 2)
    have hrew : f θ = (2 / a) * (z * Real.exp (-z)) := by
      dsimp only [f, z]
      field_simp [ha.ne', hs.ne']
    rw [hrew]
    simpa using mul_le_mul_of_nonneg_left (z_mul_exp_neg_le_one z) (by positivity : 0 ≤ 2 / a)
  have hβ_tend : Tendsto H (𝓝[<] β) (𝓝 (H β)) := by
    have hsβ : 0 < Real.sin β := sin_pos_on_Ioc_half_pi hβ ⟨hβ0, le_rfl⟩
    have hcontβ : ContinuousAt H β := by
      have hu : ContinuousAt (fun x ↦ a * Real.cos x / Real.sin x) β :=
        (Real.continuous_cos.continuousAt.const_mul a).div Real.continuous_sin.continuousAt
          hsβ.ne'
      have hQc : Continuous gaussianQ :=
        continuous_iff_continuousAt.mpr fun x ↦
          (ProbabilityTheory.hasDerivAt_gaussianQ x).continuousAt
      exact ((hQc.continuousAt.comp hu).const_mul C)
    exact hcontβ.tendsto.mono_left nhdsWithin_le_nhds
  have h0_tend : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have hsin_gt : Tendsto Real.sin (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using (Real.continuous_sin.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
        exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hinv : Tendsto (fun θ ↦ (Real.sin θ)⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsin_gt
    have hnum : Tendsto (fun θ ↦ a * Real.cos θ) (𝓝[>] 0) (𝓝 a) := by
      simpa using ((Real.continuous_cos.continuousAt (x := 0)).const_mul a).tendsto.mono_left
        nhdsWithin_le_nhds
    have harg : Tendsto (fun θ ↦ a * Real.cos θ / Real.sin θ) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using hnum.pos_mul_atTop ha hinv
    have hQ0 := ProbabilityTheory.tendsto_gaussianQ_atTop.comp harg
    simpa [H] using hQ0.const_mul C
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hβ0 hderiv hint
    h0_tend hβ_tend
  simpa [H, C] using hftc

private lemma hasDerivAt_craigIntegral {c β t₀ : ℝ} (hc : 0 < c) (hβ0 : 0 < β)
    (hβ : β ≤ Real.pi / 2) (ht₀ : 0 < t₀) :
    HasDerivAt (fun t ↦ ∫ θ in (0 : ℝ)..β, Real.exp (-(t * c) ^ 2 / (2 * Real.sin θ ^ 2)))
      (-c * Real.exp (-(t₀ * c) ^ 2 / 2) * Real.sqrt (2 * Real.pi) *
        gaussianQ (t₀ * c * Real.cos β / Real.sin β)) t₀ := by
  let F : ℝ → ℝ → ℝ := fun t θ ↦ Real.exp (-(t * c) ^ 2 / (2 * Real.sin θ ^ 2))
  let F' : ℝ → ℝ → ℝ := fun t θ ↦
    -c * ((t * c / Real.sin θ ^ 2) * Real.exp (-(t * c) ^ 2 / (2 * Real.sin θ ^ 2)))
  have hs : Set.Ioi (t₀ / 2) ∈ 𝓝 t₀ := Ioi_mem_nhds (by linarith)
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (volume.restrict (Set.uIoc 0 β)) := by
    rw [Set.uIoc_of_le hβ0.le]
    filter_upwards [hs] with t _
    exact (intervalIntegrable_craigExp (b := t * c) hβ0 hβ).1.aestronglyMeasurable
  have hF_int : IntervalIntegrable (F t₀) volume 0 β :=
    intervalIntegrable_craigExp (b := t₀ * c) hβ0 hβ
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Set.uIoc 0 β)) := by
    have hcont : ContinuousOn (F' t₀) (Set.Ioo 0 β) := by
      refine ContinuousOn.mul continuousOn_const
        (ContinuousOn.mul (ContinuousOn.div continuousOn_const ?_ ?_)
          (ContinuousOn.rexp (ContinuousOn.div continuousOn_const ?_ ?_)))
      · fun_prop
      · intro θ hθ
        exact pow_ne_zero 2 (sin_pos_on_Ioc_half_pi hβ ⟨hθ.1, hθ.2.le⟩).ne'
      · fun_prop
      · intro θ hθ
        have hs' := sin_pos_on_Ioc_half_pi hβ ⟨hθ.1, hθ.2.le⟩
        positivity
    rw [Set.uIoc_of_le hβ0.le, ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have h_bound : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 β → ∀ t ∈ Set.Ioi (t₀ / 2),
      ‖F' t θ‖ ≤ 4 / t₀ := by
    rw [Set.uIoc_of_le hβ0.le]
    refine Filter.Eventually.of_forall fun θ hθ t ht ↦ ?_
    have hs' := sin_pos_on_Ioc_half_pi hβ hθ
    have ht_pos : 0 < t := by linarith [ht.out]
    dsimp only [F']
    rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hc, Real.norm_of_nonneg (by positivity)]
    let z : ℝ := (t * c) ^ 2 / (2 * Real.sin θ ^ 2)
    have hrew : c * ((t * c / Real.sin θ ^ 2) * Real.exp (-(t * c) ^ 2 / (2 * Real.sin θ ^ 2))) =
        (2 / t) * (z * Real.exp (-z)) := by
      dsimp only [z]
      field_simp [ht_pos.ne', hc.ne', hs'.ne']
    rw [hrew]
    calc
      (2 / t) * (z * Real.exp (-z)) ≤ (2 / t) * 1 :=
        mul_le_mul_of_nonneg_left (z_mul_exp_neg_le_one z) (by positivity)
      _ = 2 / t := mul_one _
      _ ≤ 4 / t₀ := by
        rw [div_le_div_iff₀ ht_pos ht₀]
        linarith [ht.out]
  have h_diff : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 β → ∀ t ∈ Set.Ioi (t₀ / 2),
      HasDerivAt (fun x ↦ F x θ) (F' t θ) t := by
    rw [Set.uIoc_of_le hβ0.le]
    refine Filter.Eventually.of_forall fun θ hθ t _ ↦ ?_
    have hs' := sin_pos_on_Ioc_half_pi hβ hθ
    have hinner : HasDerivAt (fun x ↦ -(x * c) ^ 2 / (2 * Real.sin θ ^ 2))
        (-t * c ^ 2 / Real.sin θ ^ 2) t := by
      have h1 : HasDerivAt (fun x ↦ x * c) (1 * c) t := (hasDerivAt_id t).mul_const c
      refine ((h1.pow 2).neg).div_const (2 * Real.sin θ ^ 2) |>.congr_deriv ?_
      field_simp [hs'.ne']
      ring
    dsimp only [F, F']
    refine ((Real.hasDerivAt_exp _).comp t hinner).congr_deriv ?_
    field_simp [hs'.ne']
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have hint_val : ∫ θ in (0 : ℝ)..β, F' t₀ θ =
      -c * Real.exp (-(t₀ * c) ^ 2 / 2) * Real.sqrt (2 * Real.pi) *
        gaussianQ (t₀ * c * Real.cos β / Real.sin β) := by
    dsimp only [F']
    rw [intervalIntegral.integral_const_mul,
      integral_sin_sq_exp (mul_pos ht₀ hc) hβ0 hβ]
    ring
  rwa [hint_val] at hmain

private lemma eq_zero_of_hasDerivAt_zero_of_tendsto_atTop {g : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, 0 < t → HasDerivAt g 0 t)
    (htend : Tendsto g atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) : g t = 0 := by
  have hconst : ∀ s : ℝ, t ≤ s → g s = g t := by
    intro s hts
    rcases eq_or_lt_of_le hts with rfl | hlt
    · rfl
    · have hcont : ContinuousOn g (Set.Icc t s) := fun x hx ↦
        (hderiv x (lt_of_lt_of_le ht hx.1)).continuousAt.continuousWithinAt
      obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt hcont
        fun x hx ↦ hderiv x (lt_trans ht hx.1)
      have hne : s - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right hne)
  exact tendsto_const_nhds_iff.mp (htend.congr' (Filter.eventually_atTop.mpr ⟨t, hconst⟩))

private lemma tendsto_craigIntegral_atTop {c β : ℝ} (hc : 0 < c) (hβ0 : 0 < β)
    (hβ : β ≤ Real.pi / 2) :
    Tendsto (fun t ↦ ∫ θ in (0 : ℝ)..β, Real.exp (-(t * c) ^ 2 / (2 * Real.sin θ ^ 2)))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (g := fun _ ↦ (0 : ℝ))
    (h := fun t ↦ β * Real.exp (-(t * c) ^ 2 / 2)) ?_ ?_ ?_
  · have hlin : Tendsto (fun t : ℝ ↦ t * c) atTop atTop :=
      Filter.Tendsto.atTop_mul_const hc tendsto_id
    have hsq : Tendsto (fun t : ℝ ↦ (t * c) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
    have hdiv : Tendsto (fun t : ℝ ↦ -(t * c) ^ 2 / 2) atTop atBot := by
      simpa [neg_div] using Filter.Tendsto.atBot_div_const zero_lt_two
        (Filter.tendsto_neg_atTop_atBot.comp hsq)
    simpa using (Real.tendsto_exp_atBot.comp hdiv).const_mul β
  · intro t
    exact intervalIntegral.integral_nonneg hβ0.le fun _ _ ↦ Real.exp_nonneg _
  · intro t
    dsimp only
    have hconst_int : ∫ _ in (0 : ℝ)..β, Real.exp (-(t * c) ^ 2 / 2) =
        β * Real.exp (-(t * c) ^ 2 / 2) := by simp [smul_eq_mul, mul_comm]
    rw [← hconst_int, intervalIntegral.integral_of_le hβ0.le,
      intervalIntegral.integral_of_le hβ0.le]
    have hmono := MeasureTheory.integral_mono_ae
      (intervalIntegrable_craigExp (b := t * c) hβ0 hβ).1
      (intervalIntegrable_const (c := Real.exp (-(t * c) ^ 2 / 2))).1 ?_
    · exact hmono
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
      rw [Real.exp_le_exp]
      have hs := sin_pos_on_Ioc_half_pi hβ hθ
      have hs1 : Real.sin θ ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
      have hpos_num : 0 ≤ (t * c) ^ 2 := sq_nonneg _
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hpos_num (by positivity) (by nlinarith)

/-- **Craig's identity for the Gaussian Q-function**: for every `x > 0`,
`gaussianQ x = craigGaussianQ x`. -/
theorem gaussianQ_eq_craigGaussianQ {x : ℝ} (hx : 0 < x) :
    gaussianQ x = craigGaussianQ x := by
  let g : ℝ → ℝ := fun t ↦ craigGaussianQ t - gaussianQ t
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt g 0 t := by
    intro t ht
    have hI :=
      (hasDerivAt_craigIntegral zero_lt_one (div_pos Real.pi_pos two_pos) le_rfl ht).const_mul
        (1 / Real.pi)
    have hQ := ProbabilityTheory.hasDerivAt_gaussianQ t
    have hg_eq : g = (fun y ↦ 1 / Real.pi *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(y * 1) ^ 2 / (2 * Real.sin θ ^ 2))) -
        gaussianQ := funext fun y ↦ by simp [g, craigGaussianQ]
    rw [hg_eq]
    refine (hI.sub hQ).congr_deriv ?_
    simp only [ProbabilityTheory.gaussianPDFReal_def, Real.cos_pi_div_two,
      Real.sin_pi_div_two, mul_one, mul_zero, zero_div, ProbabilityTheory.gaussianQ_zero,
      NNReal.coe_one, sub_zero]
    have hpi : 0 < 2 * Real.pi := by positivity
    have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have hsq2 : Real.sqrt (Real.pi * 2) ^ 2 = Real.pi * 2 := by
      rw [mul_comm]; exact Real.sq_sqrt hpi.le
    field_simp [hsq, Real.pi_ne_zero]
    rw [hsq2]
    ring
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 := ((tendsto_craigIntegral_atTop zero_lt_one (div_pos Real.pi_pos two_pos)
      le_rfl).const_mul (1 / Real.pi))
    simpa [g, craigGaussianQ] using h1.sub ProbabilityTheory.tendsto_gaussianQ_atTop
  have hg0 := eq_zero_of_hasDerivAt_zero_of_tendsto_atTop hderiv htend hx
  exact (sub_eq_zero.mp hg0).symm

/-- **Craig's BPSK-AWGN pairwise error probability formula** (Eq. (36)): for every positive
Hamming weight `w > 0` and noise standard deviation `σ > 0`,
`gaussianQ (Real.sqrt (2 * w) / σ) = craigSingleIntegral w σ`. -/
theorem gaussianQ_eq_craigSingleIntegral {w : ℕ} (hw : 0 < w) {σ : ℝ} (hσ : 0 < σ) :
    gaussianQ (Real.sqrt (2 * (w : ℝ)) / σ) = craigSingleIntegral w σ := by
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hx : 0 < Real.sqrt (2 * (w : ℝ)) / σ := div_pos (Real.sqrt_pos.mpr (by positivity)) hσ
  rw [gaussianQ_eq_craigGaussianQ hx, craigGaussianQ_def, craigSingleIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 1
  have hsq : Real.sqrt (2 * (w : ℝ)) ^ 2 = 2 * (w : ℝ) := Real.sq_sqrt (by positivity)
  rw [div_pow, hsq]
  ring

/-- Pairwise correlation $\rho_{1,2}$ between two BPSK-modulated binary codewords `c₁, c₂`
(Eq. (38)): $\rho_{1,2} = \frac{w_1 + w_2 - w_{1,2}}{2\sqrt{w_1 w_2}}$. -/
noncomputable def bpskPairwiseCorr {n : ℕ} (c₁ c₂ : Fin n → ZMod 2) : ℝ :=
  ((hammingNorm c₁ : ℝ) + (hammingNorm c₂ : ℝ) - (hammingNorm (c₁ - c₂) : ℝ)) /
    (2 * Real.sqrt ((hammingNorm c₁ : ℝ) * (hammingNorm c₂ : ℝ)))

/-- Definitional unfolding of `bpskPairwiseCorr`. -/
lemma bpskPairwiseCorr_def {n : ℕ} (c₁ c₂ : Fin n → ZMod 2) :
    bpskPairwiseCorr c₁ c₂ =
      ((hammingNorm c₁ : ℝ) + (hammingNorm c₂ : ℝ) - (hammingNorm (c₁ - c₂) : ℝ)) /
        (2 * Real.sqrt ((hammingNorm c₁ : ℝ) * (hammingNorm c₂ : ℝ))) := rfl

private lemma zmod2_neg_add_eq_sub {n : ℕ} (c₁ c₂ : Fin n → ZMod 2) :
    -c₁ + c₂ = c₁ - c₂ := by
  have h2 : ∀ a b : ZMod 2, -a + b = a - b := by decide
  ext i
  exact h2 (c₁ i) (c₂ i)

/-- `bpskPairwiseCorr c₁ c₂` is always nonnegative (by the Hamming triangle inequality
$w_{1,2} \le w_1 + w_2$). -/
theorem bpskPairwiseCorr_nonneg {n : ℕ} (c₁ c₂ : Fin n → ZMod 2) :
    0 ≤ bpskPairwiseCorr c₁ c₂ := by
  rw [bpskPairwiseCorr_def]
  refine div_nonneg ?_ (by positivity)
  have htri : hammingNorm (c₁ - c₂) ≤ hammingNorm c₁ + hammingNorm c₂ := by
    have h1 := hammingDist_triangle c₁ 0 c₂
    rw [hammingDist_eq_hammingNorm, zmod2_neg_add_eq_sub, hammingDist_zero_right,
      hammingDist_eq_hammingNorm, neg_zero, zero_add] at h1
    exact h1
  have htri' : (hammingNorm (c₁ - c₂) : ℝ) ≤ (hammingNorm c₁ : ℝ) + (hammingNorm c₂ : ℝ) := by
    exact_mod_cast htri
  linarith

/-- The BPSK pairwise correlation satisfies `|bpskPairwiseCorr c₁ c₂| ≤ 1` for all codewords
`c₁, c₂ : Fin n → ZMod 2`. -/
theorem abs_bpskPairwiseCorr_le_one {n : ℕ} (c₁ c₂ : Fin n → ZMod 2) :
    |bpskPairwiseCorr c₁ c₂| ≤ 1 := by
  rw [abs_of_nonneg (bpskPairwiseCorr_nonneg c₁ c₂), bpskPairwiseCorr_def]
  let w₁ : ℝ := (hammingNorm c₁ : ℝ)
  let w₂ : ℝ := (hammingNorm c₂ : ℝ)
  let w₁₂ : ℝ := (hammingNorm (c₁ - c₂) : ℝ)
  have hw₁ : 0 ≤ w₁ := Nat.cast_nonneg _
  have hw₂ : 0 ≤ w₂ := Nat.cast_nonneg _
  by_cases hden : 2 * Real.sqrt (w₁ * w₂) = 0
  · rw [hden, div_zero]
    exact zero_le_one
  · have hden_pos : 0 < 2 * Real.sqrt (w₁ * w₂) :=
      lt_of_le_of_ne (by positivity) (Ne.symm hden)
    rw [div_le_one hden_pos]
    have hnum_nn : 0 ≤ w₁ + w₂ - w₁₂ := by
      have htri : hammingNorm (c₁ - c₂) ≤ hammingNorm c₁ + hammingNorm c₂ := by
        have h1 := hammingDist_triangle c₁ 0 c₂
        rw [hammingDist_eq_hammingNorm, zmod2_neg_add_eq_sub, hammingDist_zero_right,
          hammingDist_eq_hammingNorm, neg_zero, zero_add] at h1
        exact h1
      have htri' : w₁₂ ≤ w₁ + w₂ := by
        change (hammingNorm (c₁ - c₂) : ℝ) ≤ (hammingNorm c₁ : ℝ) + (hammingNorm c₂ : ℝ)
        exact_mod_cast htri
      linarith
    have hle1 : w₁ + w₂ - w₁₂ ≤ 2 * w₁ := by
      have htri : hammingNorm c₂ ≤ hammingNorm (c₁ - c₂) + hammingNorm c₁ := by
        have h1 := hammingDist_triangle c₂ c₁ 0
        rw [hammingDist_zero_right, hammingDist_zero_right, hammingDist_eq_hammingNorm,
          zmod2_neg_add_eq_sub] at h1
        have hsym : c₂ - c₁ = c₁ - c₂ := by
          have h2 : ∀ a b : ZMod 2, a - b = b - a := by decide
          ext i
          exact h2 (c₂ i) (c₁ i)
        rwa [hsym] at h1
      have htri' : w₂ ≤ w₁₂ + w₁ := by
        change (hammingNorm c₂ : ℝ) ≤ (hammingNorm (c₁ - c₂) : ℝ) + (hammingNorm c₁ : ℝ)
        exact_mod_cast htri
      linarith
    have hle2 : w₁ + w₂ - w₁₂ ≤ 2 * w₂ := by
      have htri : hammingNorm c₁ ≤ hammingNorm (c₁ - c₂) + hammingNorm c₂ := by
        have h1 := hammingDist_triangle c₁ c₂ 0
        rw [hammingDist_zero_right, hammingDist_zero_right, hammingDist_eq_hammingNorm,
          zmod2_neg_add_eq_sub] at h1
        exact h1
      have htri' : w₁ ≤ w₁₂ + w₂ := by
        change (hammingNorm c₁ : ℝ) ≤ (hammingNorm (c₁ - c₂) : ℝ) + (hammingNorm c₂ : ℝ)
        exact_mod_cast htri
      linarith
    have hsq_le : (w₁ + w₂ - w₁₂) ^ 2 ≤ (2 * Real.sqrt (w₁ * w₂)) ^ 2 := by
      calc
        (w₁ + w₂ - w₁₂) ^ 2 = (w₁ + w₂ - w₁₂) * (w₁ + w₂ - w₁₂) := sq _
        _ ≤ (2 * w₁) * (2 * w₂) := mul_le_mul hle1 hle2 hnum_nn (by positivity)
        _ = 4 * (w₁ * w₂) := by ring
        _ = (2 * Real.sqrt (w₁ * w₂)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hw₁ hw₂)]
            ring
    nlinarith [sq_nonneg (2 * Real.sqrt (w₁ * w₂) - (w₁ + w₂ - w₁₂))]

/-- Simon–Alouini single-integral representation $\Psi(x, y; \rho)$ of the two-dimensional
Gaussian Q-function $Q(x, y; \rho)$ for $x, y > 0$ and $|\rho| < 1$ (Eq. (37)). -/
noncomputable def simonAlouiniPsi (x y ρ : ℝ) : ℝ :=
  ((1 / (2 * Real.pi)) *
    ∫ θ in (0 : ℝ)..(Real.pi / 2 - Real.arctan (y / x)),
      (Real.sqrt (1 - ρ ^ 2) / (1 - ρ * Real.sin (2 * θ))) *
        Real.exp (-(x ^ 2 / 2) * (1 - ρ * Real.sin (2 * θ)) / ((1 - ρ ^ 2) * Real.sin θ ^ 2))) +
  ((1 / (2 * Real.pi)) *
    ∫ θ in (0 : ℝ)..(Real.arctan (y / x)),
      (Real.sqrt (1 - ρ ^ 2) / (1 - ρ * Real.sin (2 * θ))) *
        Real.exp (-(y ^ 2 / 2) * (1 - ρ * Real.sin (2 * θ)) / ((1 - ρ ^ 2) * Real.sin θ ^ 2)))

/-- Definitional unfolding of `simonAlouiniPsi`. -/
lemma simonAlouiniPsi_def (x y ρ : ℝ) :
    simonAlouiniPsi x y ρ =
      ((1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2 - Real.arctan (y / x)),
          (Real.sqrt (1 - ρ ^ 2) / (1 - ρ * Real.sin (2 * θ))) *
            Real.exp (-(x ^ 2 / 2) * (1 - ρ * Real.sin (2 * θ)) /
              ((1 - ρ ^ 2) * Real.sin θ ^ 2))) +
      ((1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(Real.arctan (y / x)),
          (Real.sqrt (1 - ρ ^ 2) / (1 - ρ * Real.sin (2 * θ))) *
            Real.exp (-(y ^ 2 / 2) * (1 - ρ * Real.sin (2 * θ)) /
              ((1 - ρ ^ 2) * Real.sin θ ^ 2))) := rfl

/-- `simonAlouiniPsi x y ρ` is nonnegative for `0 < x`, `0 < y`, and `-1 < ρ < 1`. -/
theorem simonAlouiniPsi_nonneg {x y ρ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    0 ≤ simonAlouiniPsi x y ρ := by
  rw [simonAlouiniPsi_def]
  have hβ2_pos : 0 < Real.arctan (y / x) := Real.arctan_pos.mpr (div_pos hy hx)
  have hβ2_lt : Real.arctan (y / x) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hden_pos : ∀ θ : ℝ, 0 < 1 - ρ * Real.sin (2 * θ) := by
    intro θ
    have h1 : |ρ| < 1 := abs_lt.mpr ⟨hρ1, hρ2⟩
    have h2 : |Real.sin (2 * θ)| ≤ 1 := Real.abs_sin_le_one (2 * θ)
    have h3 : ρ * Real.sin (2 * θ) ≤ |ρ| * |Real.sin (2 * θ)| :=
      (le_abs_self _).trans_eq (abs_mul ρ (Real.sin (2 * θ)))
    nlinarith [abs_nonneg ρ, abs_nonneg (Real.sin (2 * θ))]
  have hterm1 : (0 : ℝ) ≤ (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(Real.pi / 2 - Real.arctan (y / x)),
        (Real.sqrt (1 - ρ ^ 2) / (1 - ρ * Real.sin (2 * θ))) *
          Real.exp (-(x ^ 2 / 2) * (1 - ρ * Real.sin (2 * θ)) / ((1 - ρ ^ 2) * Real.sin θ ^ 2)) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun θ _ ↦
      mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (hden_pos θ).le) (Real.exp_nonneg _))
  have hterm2 : (0 : ℝ) ≤ (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(Real.arctan (y / x)),
        (Real.sqrt (1 - ρ ^ 2) / (1 - ρ * Real.sin (2 * θ))) *
          Real.exp (-(y ^ 2 / 2) * (1 - ρ * Real.sin (2 * θ)) / ((1 - ρ ^ 2) * Real.sin θ ^ 2)) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hβ2_pos.le fun θ _ ↦
      mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (hden_pos θ).le) (Real.exp_nonneg _))
  linarith [hterm1, hterm2]

/-- Symmetry of Simon–Alouini's two-dimensional Gaussian Q-function in `(x, y)` for `0 < x`
and `0 < y`: `simonAlouiniPsi x y ρ = simonAlouiniPsi y x ρ`. -/
theorem simonAlouiniPsi_comm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ρ : ℝ) :
    simonAlouiniPsi x y ρ = simonAlouiniPsi y x ρ := by
  have harc : Real.arctan (x / y) = Real.pi / 2 - Real.arctan (y / x) := by
    have hinv : (y / x)⁻¹ = x / y := inv_div y x
    rw [← hinv, Real.arctan_inv_of_pos (div_pos hy hx)]
  have harc' : Real.pi / 2 - Real.arctan (x / y) = Real.arctan (y / x) := by linarith
  rw [simonAlouiniPsi_def, simonAlouiniPsi_def, harc', harc]
  ring

/-- At zero correlation `ρ = 0`, `simonAlouiniPsi x y 0` factors into the product
`gaussianQ x * gaussianQ y` for all `0 < x` and `0 < y`. -/
theorem simonAlouiniPsi_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    simonAlouiniPsi x y 0 = gaussianQ x * gaussianQ y := by
  let β₂ : ℝ := Real.arctan (y / x)
  let β₁ : ℝ := Real.pi / 2 - β₂
  have hβ₂0 : 0 < β₂ := Real.arctan_pos.mpr (div_pos hy hx)
  have hβ₂_lt : β₂ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hβ₁0 : 0 < β₁ := by dsimp only [β₁]; linarith
  have hβ₁_le : β₁ ≤ Real.pi / 2 := by dsimp only [β₁]; linarith
  let f₁ : ℝ → ℝ := fun t ↦
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..β₁, Real.exp (-(t * x) ^ 2 / (2 * Real.sin θ ^ 2))
  let f₂ : ℝ → ℝ := fun t ↦
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..β₂, Real.exp (-(t * y) ^ 2 / (2 * Real.sin θ ^ 2))
  let f : ℝ → ℝ := f₁ + f₂
  let g : ℝ → ℝ := f - fun t ↦ gaussianQ (t * x) * gaussianQ (t * y)
  have hcot₂ : Real.cos β₂ / Real.sin β₂ = x / y := by
    dsimp only [β₂]
    rw [Real.cos_arctan, Real.sin_arctan]
    have hden : Real.sqrt (1 + (y / x) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hden, hx.ne', hy.ne']
  have hcot₁ : Real.cos β₁ / Real.sin β₁ = y / x := by
    dsimp only [β₁]
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    have hinv : (Real.cos β₂ / Real.sin β₂)⁻¹ = Real.sin β₂ / Real.cos β₂ := inv_div _ _
    rw [← hinv, hcot₂, inv_div]
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt g 0 t := by
    intro t ht
    have hI₁ : HasDerivAt f₁
        ((1 / (2 * Real.pi)) *
            (-x * Real.exp (-(t * x) ^ 2 / 2) * Real.sqrt (2 * Real.pi) *
              gaussianQ (t * x * Real.cos β₁ / Real.sin β₁))) t :=
      (hasDerivAt_craigIntegral hx hβ₁0 hβ₁_le ht).const_mul (1 / (2 * Real.pi))
    have hI₂ : HasDerivAt f₂
        ((1 / (2 * Real.pi)) *
            (-y * Real.exp (-(t * y) ^ 2 / 2) * Real.sqrt (2 * Real.pi) *
              gaussianQ (t * y * Real.cos β₂ / Real.sin β₂))) t :=
      (hasDerivAt_craigIntegral hy hβ₂0 hβ₂_lt.le ht).const_mul (1 / (2 * Real.pi))
    have hQx : HasDerivAt (fun s ↦ gaussianQ (s * x))
        (-(Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t * x) ^ 2 / 2) * x) t := by
      have h1 := (ProbabilityTheory.hasDerivAt_gaussianQ (t * x)).comp t
        ((hasDerivAt_id t).mul_const x)
      refine h1.congr_deriv ?_
      simp [ProbabilityTheory.gaussianPDFReal_def]
    have hQy : HasDerivAt (fun s ↦ gaussianQ (s * y))
        (-(Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t * y) ^ 2 / 2) * y) t := by
      have h1 := (ProbabilityTheory.hasDerivAt_gaussianQ (t * y)).comp t
        ((hasDerivAt_id t).mul_const y)
      refine h1.congr_deriv ?_
      simp [ProbabilityTheory.gaussianPDFReal_def]
    refine ((hI₁.add hI₂).sub (hQx.mul hQy)).congr_deriv ?_
    have harg₁ : t * x * Real.cos β₁ / Real.sin β₁ = t * y := by
      rw [mul_div_assoc, hcot₁]
      field_simp [hx.ne']
    have harg₂ : t * y * Real.cos β₂ / Real.sin β₂ = t * x := by
      rw [mul_div_assoc, hcot₂]
      field_simp [hy.ne']
    rw [harg₁, harg₂]
    have hpi : 0 < 2 * Real.pi := by positivity
    have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have hsq2 : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt hpi.le
    have hinv_sq : (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 * Real.pi) / (2 * Real.pi) := by
      rw [eq_div_iff hpi.ne', inv_mul_eq_iff_eq_mul₀ hsq]
      linarith [show Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi by
        rw [← sq, hsq2]]
    rw [hinv_sq]
    ring
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto f₁ atTop (𝓝 0) := by
      simpa only [f₁, mul_zero] using
        (tendsto_craigIntegral_atTop hx hβ₁0 hβ₁_le).const_mul (1 / (2 * Real.pi))
    have h2 : Tendsto f₂ atTop (𝓝 0) := by
      simpa only [f₂, mul_zero] using
        (tendsto_craigIntegral_atTop hy hβ₂0 hβ₂_lt.le).const_mul (1 / (2 * Real.pi))
    have hQx := ProbabilityTheory.tendsto_gaussianQ_atTop.comp
      (Filter.Tendsto.atTop_mul_const hx tendsto_id)
    have hQy := ProbabilityTheory.tendsto_gaussianQ_atTop.comp
      (Filter.Tendsto.atTop_mul_const hy tendsto_id)
    have hQ_tend : Tendsto (fun t ↦ gaussianQ (t * x) * gaussianQ (t * y)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, id_eq, mul_zero] using hQx.mul hQy
    have hsum : Tendsto g atTop (𝓝 (0 + 0 - 0)) := (h1.add h2).sub hQ_tend
    simpa only [add_zero, sub_zero] using hsum
  have hg1 := eq_zero_of_hasDerivAt_zero_of_tendsto_atTop hderiv htend zero_lt_one
  have hf_eq : simonAlouiniPsi x y 0 = f 1 := by
    simp only [simonAlouiniPsi_def, f, f₁, f₂, Pi.add_apply, β₁, β₂, one_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one, zero_mul, div_one]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg ((1 / (2 * Real.pi)) * ·)
        (intervalIntegral.integral_congr fun θ _ ↦ ?_)
      ring
    · refine congrArg ((1 / (2 * Real.pi)) * ·)
        (intervalIntegral.integral_congr fun θ _ ↦ ?_)
      ring
  rw [hf_eq]
  simpa [g] using sub_eq_zero.mp hg1

end BPSKAWGNFormulas

end Papers.arxiv_2402_16245
