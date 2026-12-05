module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smitha S., Sudheesh K. Kattumannil,
   Sreedevi E. P, "Weighted cumulative residual Entropy Generating Function and its properties",
   arXiv:2402.06571, https://arxiv.org/abs/2402.06571. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.06571/README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatistic
public import PaperLib.Statistics.Asymptotic.UStatisticMoment
public import Papers.arxiv_2402_06571.Characterizations

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Data.Finset.Powerset
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Rayleigh Goodness-of-Fit U-Statistic Test and Asymptotic Normality

Formalization of Section 4 (`\label{vart}`, `\label{test}`) of Smitha S., Sudheesh K.
Kattumannil, and Sreedevi E. P (`arXiv:2402.06571`), defining the symmetric U-statistic kernel
`rayleighTestKernel`, the empirical test statistic `rayleighTestStat`, the first-order score
`rayleighTestScore`, and the asymptotic variance `rayleighTestAsympVar`, establishing the
conditional minimum-squared expectation identity, exact Hájek projection formula, and asymptotic
normality in distribution (`tendstoInDistribution_rayleighTestStat`).

## Main declarations

- `rayleighTestKernel`, `rayleighTestKernel_eq_powersetCard`,
  `isSymmetricKernel_rayleighTestKernel`, `measurable_rayleighTestKernel`: symmetric kernel
  `h_1` and its subset-sum form.
- `rayleighTestStat`, `rayleighTestStat_eq_orderedUStatistic`: U-statistic estimator
  `empiricalUStat (s + 1) (rayleighTestKernel s)`.
- `rayleighTestScore`, `rayleighTestAsympVar`, `rayleighTestAsympVar_nonneg`: asymptotic score
  expression and variance `σ ^ 2`.
- `memLp_two_rayleighTestKernel`, `integral_inf'_sq_pi`, `uStatMean_rayleighTestKernel`,
  `integral_min_inf'_sq_pi`, `uStatProj1_rayleighTestKernel_eq`,
  `uStatProj1_rayleighTestKernel_ae_eq`, `variance_uStatProj1_rayleighTestKernel`: `L^2` kernel
  integrability, mean `deltaDeparture`, conditional minimum-squared formula, and Hájek
  projection variance.
- `tendstoInDistribution_rayleighTestStat`: general asymptotic normality in distribution of
  `√n * (rayleighTestStat s - deltaDeparture μ s)`.

## Source correspondence

Cited from `main.tex` (`arXiv:2402.06571`, Section 4):
- Symmetric kernel `h_1` and U-statistic `\label{test}`: `rayleighTestKernel`,
  `rayleighTestKernel_eq_powersetCard`, `isSymmetricKernel_rayleighTestKernel`, `rayleighTestStat`,
  `rayleighTestStat_eq_orderedUStatistic`.
- Theorem 7 (`\label{vart}`): `rayleighTestScore`, `rayleighTestAsympVar`,
  `uStatProj1_rayleighTestKernel_ae_eq`, `variance_uStatProj1_rayleighTestKernel`,
  `tendstoInDistribution_rayleighTestStat`.

## Formalization notes

In `main.tex` (`arXiv:2402.06571`, Section 4):
- The display for `\widehat{\Delta}` writes `C_{m,n}` and `h` as misprints for `\binom{n}{s+1}`
  and `h_1`.
- In the proof of Theorem 7, the conditional expectation display omits the overall `1 / 2` factor,
  omits the subtracted mean `\Delta(F)`, writes `X_1, \ldots, X_s` instead of
  `X_1, \ldots, X_{s+1}`, and prints `+ sk / (2(s + 1))` with a `+` sign instead of `-`; the
  `(1 / 2)^2 = 1 / 4` variance factor in Theorem 7 itself is unaffected.
- In Theorem 7 and Corollary 1, the `s = 1` formula has `s - 1 = 0` so the final integral term
  vanishes cleanly without evaluating `Fbar^{-1}`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_06571

/-! ### Symmetric kernel and U-statistic -/

section KernelAndUStat

/-- Symmetric U-statistic kernel of order `s + 1` for the Rayleigh goodness-of-fit test. -/
noncomputable def rayleighTestKernel (s : ℕ) [NeZero s] (x : Fin (s + 1) → ℝ) : ℝ :=
  ((s + 1 : ℝ) / 2) * (Finset.univ.inf' Finset.univ_nonempty x) ^ 2 -
    ((s : ℝ) / (2 * (s + 1 : ℝ))) *
      ∑ k : Fin (s + 1),
        (Finset.univ.inf' Finset.univ_nonempty (fun j : Fin s ↦ x (k.succAbove j))) ^ 2

/-- Definitional expansion of `rayleighTestKernel`. -/
theorem rayleighTestKernel_def (s : ℕ) [NeZero s] (x : Fin (s + 1) → ℝ) :
    rayleighTestKernel s x =
      ((s + 1 : ℝ) / 2) * (Finset.univ.inf' Finset.univ_nonempty x) ^ 2 -
        ((s : ℝ) / (2 * (s + 1 : ℝ))) *
          ∑ k : Fin (s + 1),
            (Finset.univ.inf' Finset.univ_nonempty (fun j : Fin s ↦ x (k.succAbove j))) ^ 2 := by
  rfl

private lemma card_image_succAbove {s : ℕ} (k : Fin (s + 1)) :
    (Finset.univ.image k.succAbove).card = s := by
  rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, Finset.card_univ,
    Fintype.card_fin]

private lemma image_succAbove_eq_erase {s : ℕ} (k : Fin (s + 1)) :
    Finset.univ.image k.succAbove = Finset.univ.erase k := by
  ext j
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
  rw [Fin.exists_succAbove_eq_iff, and_true]

/-- Subset-sum representation of `rayleighTestKernel` over all `s`-element subsets of
`Fin (s + 1)`. -/
theorem rayleighTestKernel_eq_powersetCard (s : ℕ) [NeZero s] (x : Fin (s + 1) → ℝ) :
    rayleighTestKernel s x =
      ((s + 1 : ℝ) / 2) * (Finset.univ.inf' Finset.univ_nonempty x) ^ 2 -
        ((s : ℝ) / (2 * (s + 1 : ℝ))) *
          ∑ A ∈ (Finset.univ : Finset (Fin (s + 1))).powersetCard s,
            (if hA : A.Nonempty then (A.inf' hA x) ^ 2 else 0) := by
  rw [rayleighTestKernel_def]
  congr 2
  refine Finset.sum_nbij (fun k : Fin (s + 1) ↦ Finset.univ.image k.succAbove)
    (fun k _ ↦ ?_) (fun k₁ _ k₂ _ hk ↦ ?_) (fun A hA ↦ ?_) (fun k _ ↦ ?_)
  · exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, card_image_succAbove k⟩)
  · dsimp only at hk
    have h1 := image_succAbove_eq_erase k₁
    have h2 := image_succAbove_eq_erase k₂
    rw [hk, h2] at h1
    by_contra hne
    have hmem : k₁ ∈ Finset.univ.erase k₂ := by simp [hne]
    rw [h1] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  · rw [Finset.mem_coe, Finset.mem_powersetCard] at hA
    have hcompl : (Finset.univ \ A).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hA.2]
      omega
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcompl
    refine ⟨k, Finset.mem_univ k, ?_⟩
    dsimp only
    rw [image_succAbove_eq_erase]
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    have hj : j ∈ Finset.univ \ A ↔ j = k := by rw [hk, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
    tauto
  · have hne : (Finset.univ.image k.succAbove).Nonempty :=
      Finset.image_nonempty.mpr Finset.univ_nonempty
    split_ifs
    rw [Finset.inf'_image]; rfl

/-- `rayleighTestKernel s` is permutation-invariant on `Fin (s + 1) → ℝ`. -/
theorem isSymmetricKernel_rayleighTestKernel (s : ℕ) [NeZero s] :
    IsSymmetricKernel (rayleighTestKernel s) := by
  intro e x
  rw [rayleighTestKernel_eq_powersetCard, rayleighTestKernel_eq_powersetCard]
  have hfirst :
      Finset.univ.inf' Finset.univ_nonempty (x ∘ e) =
        Finset.univ.inf' Finset.univ_nonempty x := by
    have himg : Finset.univ.image e = (Finset.univ : Finset (Fin (s + 1))) :=
      Finset.image_univ_of_surjective e.surjective
    have heq : (Finset.univ.image e).inf' (Finset.univ_nonempty.image e) x =
        Finset.univ.inf' Finset.univ_nonempty (x ∘ e) := by
      rw [Finset.inf'_image]
    rw [← heq]
    congr 1
  have hsum :
      ∑ A ∈ (Finset.univ : Finset (Fin (s + 1))).powersetCard s,
          (if hA : A.Nonempty then (A.inf' hA (x ∘ e)) ^ 2 else 0) =
        ∑ A ∈ (Finset.univ : Finset (Fin (s + 1))).powersetCard s,
          (if hA : A.Nonempty then (A.inf' hA x) ^ 2 else 0) := by
    refine Finset.sum_nbij' (fun A ↦ A.image e) (fun B ↦ B.image e.symm)
      (fun A hA ↦ ?_) (fun B hB ↦ ?_) (fun A _ ↦ ?_) (fun B _ ↦ ?_) (fun A _ ↦ ?_)
    · rw [Finset.mem_powersetCard] at hA ⊢
      exact ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ e.injective, hA.2]⟩
    · rw [Finset.mem_powersetCard] at hB ⊢
      exact ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ e.symm.injective, hB.2]⟩
    · ext i; simp
    · ext i; simp
    · split_ifs with hA1 hA2 hA3
      · rw [Finset.inf'_image]
      · exact absurd (hA1.image e) hA2
      · exact absurd (by simpa using hA3) hA1
      · rfl
  rw [hfirst, hsum]

private lemma continuous_finset_inf' {ι : Type*} (S : Finset ι) (hS : S.Nonempty) :
    Continuous fun x : ι → ℝ ↦ S.inf' hS x := by
  classical
  induction S using Finset.induction with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a T ha ih =>
      by_cases hT : T.Nonempty
      · have hcon :
            (fun x : ι → ℝ ↦ (insert a T).inf' (Finset.insert_nonempty a T) x) =
              fun x : ι → ℝ ↦ min (x a) (T.inf' hT x) := by
          ext x
          refine le_antisymm ?_ ?_
          · exact le_min (Finset.inf'_le _ (Finset.mem_insert_self a T))
              (Finset.le_inf' hT _ fun b hb ↦ Finset.inf'_le _ (Finset.mem_insert_of_mem hb))
          · refine Finset.le_inf' (Finset.insert_nonempty a T) _ fun b hb ↦ ?_
            rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (Finset.inf'_le _ hb')
        rw [hcon]
        exact (continuous_apply a).min (ih hT)
      · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
        subst hTe
        simpa using continuous_apply a

/-- Continuity of `rayleighTestKernel s`. -/
theorem continuous_rayleighTestKernel (s : ℕ) [NeZero s] :
    Continuous (rayleighTestKernel s) := by
  have hfun : rayleighTestKernel s = fun x : Fin (s + 1) → ℝ ↦
      ((s + 1 : ℝ) / 2) * (Finset.univ.inf' Finset.univ_nonempty x) ^ 2 -
        ((s : ℝ) / (2 * (s + 1 : ℝ))) *
          ∑ k : Fin (s + 1),
            (Finset.univ.inf' Finset.univ_nonempty (fun j : Fin s ↦ x (k.succAbove j))) ^ 2 :=
    funext (rayleighTestKernel_def s)
  rw [hfun]
  have h1 : Continuous fun x : Fin (s + 1) → ℝ ↦
      ((s + 1 : ℝ) / 2) * (Finset.univ.inf' Finset.univ_nonempty x) ^ 2 :=
    continuous_const.mul ((continuous_finset_inf' Finset.univ Finset.univ_nonempty).pow 2)
  have h2 : Continuous fun x : Fin (s + 1) → ℝ ↦
      ((s : ℝ) / (2 * (s + 1 : ℝ))) *
        ∑ k : Fin (s + 1),
          (Finset.univ.inf' Finset.univ_nonempty (fun j : Fin s ↦ x (k.succAbove j))) ^ 2 := by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦ ?_)
    have hk : Continuous fun x : Fin (s + 1) → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty (fun j : Fin s ↦ x (k.succAbove j)) :=
      (continuous_finset_inf' Finset.univ Finset.univ_nonempty).comp
        (continuous_pi fun j ↦ continuous_apply (k.succAbove j))
    exact hk.pow 2
  exact h1.sub h2

/-- Measurability of `rayleighTestKernel s`. -/
@[fun_prop]
theorem measurable_rayleighTestKernel (s : ℕ) [NeZero s] :
    Measurable (rayleighTestKernel s) :=
  (continuous_rayleighTestKernel s).measurable

/-- Empirical U-statistic for testing Rayleighity based on `rayleighTestKernel s`. -/
noncomputable def rayleighTestStat (s : ℕ) [NeZero s] {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  empiricalUStat (s + 1) (rayleighTestKernel s) x

/-- Definitional expansion of `rayleighTestStat`. -/
theorem rayleighTestStat_def (s : ℕ) [NeZero s] {n : ℕ} (x : Fin n → ℝ) :
    rayleighTestStat s x = empiricalUStat (s + 1) (rayleighTestKernel s) x := by rfl

/-- Equivalence between `rayleighTestStat` and Hoeffding's `orderedUStatistic`. -/
theorem rayleighTestStat_eq_orderedUStatistic (s : ℕ) [NeZero s] {n : ℕ} (x : Fin n → ℝ) :
    rayleighTestStat s x = orderedUStatistic (rayleighTestKernel s) x :=
  empiricalUStat_eq_orderedUStatistic (isSymmetricKernel_rayleighTestKernel s) x

end KernelAndUStat

/-! ### Score expression and asymptotic variance -/

section ScoreAndVariance

/-- First-order asymptotic score functional for the Rayleigh goodness-of-fit U-statistic. -/
noncomputable def rayleighTestScore (μ : Measure ℝ) (s : ℕ) (x : ℝ) : ℝ :=
  (s + 1 : ℝ) * x ^ 2 * (survivalFun μ x) ^ s +
    (s : ℝ) * (s + 1 : ℝ) * (∫ y in Set.Ioc 0 x, y ^ 2 * (survivalFun μ y) ^ (s - 1) ∂μ) -
    ((s : ℝ) ^ 2 / (s + 1 : ℝ)) * x ^ 2 * (survivalFun μ x) ^ (s - 1) -
    (((s - 1 : ℕ) : ℝ) * (s : ℝ) ^ 2 / (s + 1 : ℝ)) *
      (∫ y in Set.Ioc 0 x, y ^ 2 * (survivalFun μ y) ^ (s - 2) ∂μ)

/-- Definitional expansion of `rayleighTestScore`. -/
theorem rayleighTestScore_def (μ : Measure ℝ) (s : ℕ) (x : ℝ) :
    rayleighTestScore μ s x =
      (s + 1 : ℝ) * x ^ 2 * (survivalFun μ x) ^ s +
        (s : ℝ) * (s + 1 : ℝ) * (∫ y in Set.Ioc 0 x, y ^ 2 * (survivalFun μ y) ^ (s - 1) ∂μ) -
        ((s : ℝ) ^ 2 / (s + 1 : ℝ)) * x ^ 2 * (survivalFun μ x) ^ (s - 1) -
        (((s - 1 : ℕ) : ℝ) * (s : ℝ) ^ 2 / (s + 1 : ℝ)) *
          (∫ y in Set.Ioc 0 x, y ^ 2 * (survivalFun μ y) ^ (s - 2) ∂μ) := by rfl

/-- Asymptotic variance factor `(1 / 4) * Var[rayleighTestScore μ s; μ]`. -/
noncomputable def rayleighTestAsympVar (μ : Measure ℝ) (s : ℕ) : ℝ :=
  (1 / 4 : ℝ) * Var[rayleighTestScore μ s; μ]

/-- Definitional expansion of `rayleighTestAsympVar`. -/
theorem rayleighTestAsympVar_def (μ : Measure ℝ) (s : ℕ) :
    rayleighTestAsympVar μ s = (1 / 4 : ℝ) * Var[rayleighTestScore μ s; μ] := by rfl

/-- Nonnegativity of `rayleighTestAsympVar μ s`. -/
theorem rayleighTestAsympVar_nonneg (μ : Measure ℝ) (s : ℕ) :
    0 ≤ rayleighTestAsympVar μ s :=
  mul_nonneg (by norm_num) (variance_nonneg _ _)

private lemma integrable_sq_mul_survivalFun_pow {μ : Measure ℝ}
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (k : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ 2 * (survivalFun μ y) ^ k) μ := by
  refine h2.mono' (((measurable_id.pow_const 2).mul
      ((measurable_survivalFun μ).pow_const k)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have hS : 0 ≤ (survivalFun μ y) ^ k := pow_nonneg (survivalFun_nonneg μ y) k
  have hS1 : (survivalFun μ y) ^ k ≤ 1 :=
    pow_le_one₀ (survivalFun_nonneg μ y) (survivalFun_le_one μ y)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg y) hS)]
  exact mul_le_of_le_one_right (sq_nonneg y) hS1

private lemma monotone_setIntegral_sq_mul_survivalFun_pow {μ : Measure ℝ}
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (k : ℕ) :
    Monotone fun x : ℝ ↦ ∫ y in Set.Ioc 0 x, y ^ 2 * (survivalFun μ y) ^ k ∂μ := by
  intro x₁ x₂ hx
  refine setIntegral_mono_set (integrable_sq_mul_survivalFun_pow h2 k).integrableOn ?_ ?_
  · exact Filter.Eventually.of_forall fun y ↦
      mul_nonneg (sq_nonneg y) (pow_nonneg (survivalFun_nonneg μ y) k)
  · exact Filter.Eventually.of_forall fun y hy ↦ ⟨hy.1, hy.2.trans hx⟩

/-- Measurability of `rayleighTestScore μ s` for any probability or general measure with finite
second moment. -/
@[fun_prop]
theorem measurable_rayleighTestScore {μ : Measure ℝ}
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (s : ℕ) :
    Measurable (rayleighTestScore μ s) := by
  have hfun : rayleighTestScore μ s = fun x : ℝ ↦
      (s + 1 : ℝ) * x ^ 2 * (survivalFun μ x) ^ s +
        (s : ℝ) * (s + 1 : ℝ) *
          (∫ y in Set.Ioc 0 x, y ^ 2 * (survivalFun μ y) ^ (s - 1) ∂μ) -
        ((s : ℝ) ^ 2 / (s + 1 : ℝ)) * x ^ 2 * (survivalFun μ x) ^ (s - 1) -
        (((s - 1 : ℕ) : ℝ) * (s : ℝ) ^ 2 / (s + 1 : ℝ)) *
          (∫ y in Set.Ioc 0 x, y ^ 2 * (survivalFun μ y) ^ (s - 2) ∂μ) :=
    funext (rayleighTestScore_def μ s)
  rw [hfun]
  have hm1 : Measurable fun x : ℝ ↦
      (s + 1 : ℝ) * x ^ 2 * (survivalFun μ x) ^ s :=
    (measurable_const.mul (measurable_id.pow_const 2)).mul ((measurable_survivalFun μ).pow_const s)
  have hm2 : Measurable fun x : ℝ ↦
      (s : ℝ) * (s + 1 : ℝ) *
        (∫ y in Set.Ioc 0 x, y ^ 2 * (survivalFun μ y) ^ (s - 1) ∂μ) :=
    measurable_const.mul (monotone_setIntegral_sq_mul_survivalFun_pow h2 (s - 1)).measurable
  have hm3 : Measurable fun x : ℝ ↦
      ((s : ℝ) ^ 2 / (s + 1 : ℝ)) * x ^ 2 * (survivalFun μ x) ^ (s - 1) :=
    (measurable_const.mul (measurable_id.pow_const 2)).mul
      ((measurable_survivalFun μ).pow_const (s - 1))
  have hm4 : Measurable fun x : ℝ ↦
      (((s - 1 : ℕ) : ℝ) * (s : ℝ) ^ 2 / (s + 1 : ℝ)) *
        (∫ y in Set.Ioc 0 x, y ^ 2 * (survivalFun μ y) ^ (s - 2) ∂μ) :=
    measurable_const.mul (monotone_setIntegral_sq_mul_survivalFun_pow h2 (s - 2)).measurable
  exact ((hm1.add hm2).sub hm3).sub hm4

end ScoreAndVariance

/-! ### Moments, conditional expectations, and Hájek projection -/

section MomentsAndHajekProjection

private lemma memLp_two_sq_of_memLp_four {μ : Measure ℝ} (h4 : MemLp id 4 μ) :
    MemLp (fun x : ℝ ↦ x ^ 2) 2 μ := by
  have hint4 : Integrable (fun x : ℝ ↦ ‖x‖ ^ (4 : ℝ)) μ :=
    memLp_one_iff_integrable.mp (h4.norm_rpow (by norm_num) (by norm_num))
  refine (memLp_two_iff_integrable_sq (measurable_id.pow_const 2).aestronglyMeasurable).mpr ?_
  refine hint4.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [id_eq, Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs]

private lemma integrable_sq_of_memLp_four {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : MemLp id 4 μ) :
    Integrable (fun x : ℝ ↦ x ^ 2) μ :=
  (memLp_two_sq_of_memLp_four h4).integrable one_le_two

private lemma inf'_sq_le_sum_sq {m : ℕ} [NeZero m] (z : Fin m → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty z) ^ 2 ≤ ∑ i : Fin m, (z i) ^ 2 := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty z
  rw [hi₀]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (z i)) (Finset.mem_univ i₀)

private lemma memLp_two_inf'_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : MemLp id 4 μ) (m : ℕ) [NeZero m] :
    MemLp (fun z : Fin m → ℝ ↦ (Finset.univ.inf' Finset.univ_nonempty z) ^ 2) 2
      (Measure.pi fun _ : Fin m ↦ μ) := by
  have hsq : MemLp (fun x : ℝ ↦ x ^ 2) 2 μ := memLp_two_sq_of_memLp_four h4
  have hsum : MemLp (fun z : Fin m → ℝ ↦ ∑ i : Fin m, (z i) ^ 2) 2
      (Measure.pi fun _ : Fin m ↦ μ) :=
    memLp_finsetSum Finset.univ fun i _ ↦ hsq.comp_measurePreserving (measurePreserving_eval _ i)
  have hmeas : AEStronglyMeasurable
      (fun z : Fin m → ℝ ↦ (Finset.univ.inf' Finset.univ_nonempty z) ^ 2)
      (Measure.pi fun _ : Fin m ↦ μ) :=
    ((continuous_finset_inf' Finset.univ Finset.univ_nonempty).pow 2).measurable
      |>.aestronglyMeasurable
  refine hsum.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact inf'_sq_le_sum_sq z

/-- Square-integrability of `rayleighTestKernel s` under the `(s + 1)`-fold product measure when
`id ∈ L^4(μ)`. -/
theorem memLp_two_rayleighTestKernel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : MemLp id 4 μ) (s : ℕ) [NeZero s] :
    MemLp (rayleighTestKernel s) 2 (Measure.pi fun _ : Fin (s + 1) ↦ μ) := by
  have hfun : rayleighTestKernel s = fun x : Fin (s + 1) → ℝ ↦
      ((s + 1 : ℝ) / 2) * (Finset.univ.inf' Finset.univ_nonempty x) ^ 2 -
        ((s : ℝ) / (2 * (s + 1 : ℝ))) *
          ∑ k : Fin (s + 1),
            (Finset.univ.inf' Finset.univ_nonempty (fun j : Fin s ↦ x (k.succAbove j))) ^ 2 :=
    funext (rayleighTestKernel_def s)
  rw [hfun]
  have htop : MemLp (fun x : Fin (s + 1) → ℝ ↦
      ((s + 1 : ℝ) / 2) * (Finset.univ.inf' Finset.univ_nonempty x) ^ 2) 2
      (Measure.pi fun _ : Fin (s + 1) ↦ μ) :=
    (memLp_two_inf'_sq h4 (s + 1)).const_mul _
  have hsum : MemLp (fun x : Fin (s + 1) → ℝ ↦
      ∑ k : Fin (s + 1),
        (Finset.univ.inf' Finset.univ_nonempty (fun j : Fin s ↦ x (k.succAbove j))) ^ 2) 2
      (Measure.pi fun _ : Fin (s + 1) ↦ μ) := by
    refine memLp_finsetSum Finset.univ fun k _ ↦ ?_
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (s + 1) ↦ μ)
      (Fin.succAboveEmb k)
    exact (memLp_two_inf'_sq h4 s).comp_measurePreserving hmp
  exact htop.sub (hsum.const_mul _)

private lemma integrable_inf'_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (m : ℕ) [NeZero m] :
    Integrable (fun z : Fin m → ℝ ↦ (Finset.univ.inf' Finset.univ_nonempty z) ^ 2)
      (Measure.pi fun _ : Fin m ↦ μ) := by
  have hsum : Integrable (fun z : Fin m → ℝ ↦ ∑ i : Fin m, (z i) ^ 2)
      (Measure.pi fun _ : Fin m ↦ μ) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (measurePreserving_eval (fun _ : Fin m ↦ μ) i).integrable_comp_of_integrable h2
  have hmeas : AEStronglyMeasurable
      (fun z : Fin m → ℝ ↦ (Finset.univ.inf' Finset.univ_nonempty z) ^ 2)
      (Measure.pi fun _ : Fin m ↦ μ) :=
    ((continuous_finset_inf' Finset.univ Finset.univ_nonempty).pow 2).measurable
      |>.aestronglyMeasurable
  refine hsum.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact inf'_sq_le_sum_sq z

private lemma ae_nonneg_pi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (m : ℕ) :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin m ↦ μ), ∀ i : Fin m, 0 ≤ z i := by
  rw [ae_all_iff]
  intro i
  have hcoord : ∀ᵐ x : ℝ ∂μ, 0 ≤ x := by
    rw [ae_iff]
    convert h0 using 2
    ext x
    simp
  exact (measurePreserving_eval (fun _ : Fin m ↦ μ) i).quasiMeasurePreserving.ae hcoord

/-- Second moment of the minimum of `m` i.i.d. nonnegative samples:
`∫ z : Fin m → ℝ, (min z)^2 ∂π = 2 * wcregf μ m`. -/
theorem integral_inf'_sq_pi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (m : ℕ) [NeZero m] :
    ∫ z : Fin m → ℝ, (Finset.univ.inf' Finset.univ_nonempty z) ^ 2
        ∂(Measure.pi fun _ : Fin m ↦ μ) =
      2 * wcregf μ (m : ℝ) := by
  let π : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ μ
  let Z : (Fin m → ℝ) → ℝ := fun z ↦ Finset.univ.inf' Finset.univ_nonempty z
  have hZ_meas : Measurable Z :=
    (continuous_finset_inf' Finset.univ Finset.univ_nonempty).measurable
  have hZ_nn : (0 : (Fin m → ℝ) → ℝ) ≤ᵐ[π] Z := by
    filter_upwards [ae_nonneg_pi h0 m] with z hz
    exact Finset.le_inf' Finset.univ_nonempty z fun i _ ↦ hz i
  have hZ_int : Integrable (fun z ↦ (Z z) ^ 2) π := integrable_inf'_sq h2 m
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul π hZ_nn hZ_meas.aemeasurable two_pos
  have hlhs : ∫⁻ z, ENNReal.ofReal ((Z z) ^ (2 : ℝ)) ∂π =
      ENNReal.ofReal (∫ z, (Z z) ^ 2 ∂π) := by
    simp_rw [Real.rpow_two]
    exact (ofReal_integral_eq_lintegral_ofReal hZ_int
      (Filter.Eventually.of_forall fun z ↦ sq_nonneg (Z z))).symm
  have hmeas_lt : ∀ t : ℝ, π {z : Fin m → ℝ | t < Z z} =
      ENNReal.ofReal ((survivalFun μ t) ^ (m : ℝ)) := fun t ↦ by
    have hset : {z : Fin m → ℝ | t < Z z} = Set.pi Set.univ fun _ : Fin m ↦ Set.Ioi t := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Ioi, forall_true_left, Z,
        Finset.lt_inf'_iff, Finset.mem_univ]
    rw [hset, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Ioi t)), ← measureReal_def,
      ← survivalFun_eq_measureReal_Ioi μ t, ← ENNReal.ofReal_pow (survivalFun_nonneg μ t),
      Real.rpow_natCast]
  have hrhs_congr :
      ∫⁻ t in Set.Ioi (0 : ℝ), π {z : Fin m → ℝ | t < Z z} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * (survivalFun μ t) ^ (m : ℝ)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [hmeas_lt t, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (survivalFun_nonneg μ t) m), mul_comm]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hint_w : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ (m : ℝ)) (Set.Ioi 0) :=
    integrableOn_mul_survivalFun_rpow_Ioi_of_exponent_le le_rfl one_pos hm1
      (by simpa only [Real.rpow_one] using integrableOn_mul_survivalFun_Ioi_zero h2)
  have hrhs_int :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * (survivalFun μ t) ^ (m : ℝ)) =
        ENNReal.ofReal (∫ t in Set.Ioi 0, t * (survivalFun μ t) ^ (m : ℝ)) := by
    refine (ofReal_integral_eq_lintegral_ofReal hint_w ?_).symm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_nonneg ht.le (Real.rpow_nonneg (survivalFun_nonneg μ t) m)
  rw [hlhs, hrhs_congr, hrhs_int, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hlayer
  have hnonneg_r : 0 ≤ 2 * ∫ t in Set.Ioi 0, t * (survivalFun μ t) ^ (m : ℝ) :=
    mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg ht.le (Real.rpow_nonneg (survivalFun_nonneg μ t) m))
  have heq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun z ↦ sq_nonneg (Z z))
    hnonneg_r).mp hlayer
  simpa only [wcregf_def, Z] using heq

private lemma integral_pi_succAbove {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : ℕ}
    (k : Fin (s + 1)) (g : (Fin s → ℝ) → ℝ)
    (hg : AEStronglyMeasurable g (Measure.pi fun _ : Fin s ↦ μ)) :
    ∫ x : Fin (s + 1) → ℝ, g (fun j : Fin s ↦ x (k.succAbove j))
        ∂(Measure.pi fun _ : Fin (s + 1) ↦ μ) =
      ∫ z : Fin s → ℝ, g z ∂(Measure.pi fun _ : Fin s ↦ μ) := by
  have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (s + 1) ↦ μ)
    (Fin.succAboveEmb k)
  have heq := integral_map hmp.measurable.aemeasurable (f := g) (by rwa [hmp.map_eq])
  rw [hmp.map_eq] at heq
  exact heq.symm

/-- The expectation of `rayleighTestKernel s` under `μ ^ (s + 1)` equals `deltaDeparture μ s`. -/
theorem uStatMean_rayleighTestKernel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (s : ℕ) [NeZero s] :
    uStatMean μ (rayleighTestKernel s) = deltaDeparture μ (s : ℝ) := by
  let π : Measure (Fin (s + 1) → ℝ) := Measure.pi fun _ : Fin (s + 1) ↦ μ
  have hint_top : Integrable (fun x : Fin (s + 1) → ℝ ↦
      ((s + 1 : ℝ) / 2) * (Finset.univ.inf' Finset.univ_nonempty x) ^ 2) π :=
    (integrable_inf'_sq h2 (s + 1)).const_mul _
  have hint_sub_term : ∀ k : Fin (s + 1), Integrable (fun x : Fin (s + 1) → ℝ ↦
      (Finset.univ.inf' Finset.univ_nonempty (fun j : Fin s ↦ x (k.succAbove j))) ^ 2) π :=
    fun k ↦ (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (s + 1) ↦ μ)
      (Fin.succAboveEmb k)).integrable_comp_of_integrable (integrable_inf'_sq h2 s)
  have hint_sub : Integrable (fun x : Fin (s + 1) → ℝ ↦
      ((s : ℝ) / (2 * (s + 1 : ℝ))) *
        ∑ k : Fin (s + 1),
          (Finset.univ.inf' Finset.univ_nonempty (fun j : Fin s ↦ x (k.succAbove j))) ^ 2) π :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hint_sub_term k).const_mul _
  rw [uStatMean_def]
  simp_rw [rayleighTestKernel_def]
  rw [integral_sub hint_top hint_sub, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun k _ ↦ hint_sub_term k]
  have htop_val : ∫ x : Fin (s + 1) → ℝ,
      (Finset.univ.inf' Finset.univ_nonempty x) ^ 2 ∂π =
      2 * wcregf μ ((s + 1 : ℕ) : ℝ) := integral_inf'_sq_pi h0 h2 (s + 1)
  have hsub_val : ∀ k : Fin (s + 1), ∫ x : Fin (s + 1) → ℝ,
      (Finset.univ.inf' Finset.univ_nonempty (fun j : Fin s ↦ x (k.succAbove j))) ^ 2 ∂π =
      2 * wcregf μ (s : ℝ) := fun k ↦ by
    have hg : AEStronglyMeasurable
        (fun z : Fin s → ℝ ↦ (Finset.univ.inf' Finset.univ_nonempty z) ^ 2)
        (Measure.pi fun _ : Fin s ↦ μ) :=
      ((continuous_finset_inf' Finset.univ Finset.univ_nonempty).pow
        2).measurable.aestronglyMeasurable
    rw [show (∫ x : Fin (s + 1) → ℝ,
        (Finset.univ.inf' Finset.univ_nonempty (fun j : Fin s ↦ x (k.succAbove j))) ^ 2 ∂π) =
        ∫ z : Fin s → ℝ, (Finset.univ.inf' Finset.univ_nonempty z) ^ 2
          ∂(Measure.pi fun _ : Fin s ↦ μ) from integral_pi_succAbove k _ hg]
    exact integral_inf'_sq_pi h0 h2 s
  simp_rw [hsub_val]
  rw [htop_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, deltaDeparture_def]
  have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hs1]

private lemma ae_ne_of_nullSingletonClass {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    ∀ᵐ z : Fin m → ℝ ∂(Measure.pi fun _ : Fin m ↦ μ), z i ≠ z j := by
  let π : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ μ
  have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin m ↦ μ) hij
  have hnull : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    simp [Set.preimage_ofPred_eq, measure_singleton]
  have hpre : {z : Fin m → ℝ | z i = z j} = (fun z : Fin m → ℝ ↦ (z i, z j)) ⁻¹'
      {p : ℝ × ℝ | p.1 = p.2} := rfl
  have hpi0 : π {z : Fin m → ℝ | z i = z j} = 0 := by
    rw [hpre, hmp.measure_preimage
      (measurableSet_eq_fun measurable_fst measurable_snd).nullMeasurableSet, hnull]
  rw [ae_iff]
  simpa only [ne_eq, not_not] using hpi0

private lemma ae_Ioi_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h0 : μ (Set.Iio 0) = 0) {m : ℕ} (i : Fin m) :
    ∀ᵐ z : Fin m → ℝ ∂(Measure.pi fun _ : Fin m ↦ μ), 0 < z i := by
  have hIic : μ (Set.Iic 0) = 0 := by
    rw [← Set.Iio_union_right]
    exact measure_union_null h0 (measure_singleton 0)
  have hcoord : ∀ᵐ x : ℝ ∂μ, 0 < x := by
    rw [ae_iff]
    convert hIic using 2
    ext x
    simp
  exact (measurePreserving_eval (fun _ : Fin m ↦ μ) i).quasiMeasurePreserving.ae hcoord

private lemma integrable_min_inf'_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (m : ℕ) [NeZero m] (x : ℝ) :
    Integrable (fun z : Fin m → ℝ ↦ (min x (Finset.univ.inf' Finset.univ_nonempty z)) ^ 2)
      (Measure.pi fun _ : Fin m ↦ μ) := by
  let Z : (Fin m → ℝ) → ℝ := fun z ↦ Finset.univ.inf' Finset.univ_nonempty z
  have hmeas : AEStronglyMeasurable (fun z : Fin m → ℝ ↦ (min x (Z z)) ^ 2)
      (Measure.pi fun _ : Fin m ↦ μ) :=
    ((continuous_const.min (continuous_finset_inf' Finset.univ Finset.univ_nonempty)).pow
      2).measurable.aestronglyMeasurable
  have hdom : Integrable (fun z : Fin m → ℝ ↦ x ^ 2 + (Z z) ^ 2)
      (Measure.pi fun _ : Fin m ↦ μ) :=
    (integrable_const _).add (integrable_inf'_sq h2 m)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_total x (Z z) with hle | hle
  · rw [min_eq_left hle]
    linarith [sq_nonneg (Z z)]
  · rw [min_eq_right hle]
    linarith [sq_nonneg x]

/-- Conditional expectation of `(min x (min_{1 ≤ i ≤ m} Z_i)) ^ 2` for `x : ℝ` and `m ≥ 1`. -/
theorem integral_min_inf'_sq_pi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0)
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (m : ℕ) [NeZero m] (x : ℝ) :
    ∫ z : Fin m → ℝ, (min x (Finset.univ.inf' Finset.univ_nonempty z)) ^ 2
        ∂(Measure.pi fun _ : Fin m ↦ μ) =
      x ^ 2 * (survivalFun μ x) ^ m +
        (m : ℝ) * ∫ y in Set.Ioc 0 x, y ^ 2 * (survivalFun μ y) ^ (m - 1) ∂μ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rw [Nat.succ_sub_one]
  let π : Measure (Fin (k + 1) → ℝ) := Measure.pi fun _ : Fin (k + 1) ↦ μ
  let πk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ μ
  let Z : (Fin (k + 1) → ℝ) → ℝ := fun z ↦ Finset.univ.inf' Finset.univ_nonempty z
  let A : Set (Fin (k + 1) → ℝ) := {z | x < Z z}
  have hZ_meas : Measurable Z :=
    (continuous_finset_inf' Finset.univ Finset.univ_nonempty).measurable
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hZ_meas
  have hsplit := integral_add_compl hA_meas (integrable_min_inf'_sq h2 (k + 1) x)
  have hA_eq : ∫ z in A, (min x (Z z)) ^ 2 ∂π = x ^ 2 * (survivalFun μ x) ^ (k + 1) := by
    have hcongr : ∫ z in A, (min x (Z z)) ^ 2 ∂π = ∫ _ in A, x ^ 2 ∂π :=
      setIntegral_congr_fun hA_meas fun z (hz : x < Z z) ↦ by rw [min_eq_left hz.le]
    have hA_pi : A = Set.pi Set.univ fun _ : Fin (k + 1) ↦ Set.Ioi x := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Ioi, forall_true_left, A, Z,
        Finset.lt_inf'_iff, Finset.mem_univ]
    have hpi_real : π.real A = (survivalFun μ x) ^ (k + 1) := by
      rw [measureReal_def, hA_pi, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ENNReal.toReal_pow, ← measureReal_def,
        ← survivalFun_eq_measureReal_Ioi μ x]
    rw [hcongr, setIntegral_const, smul_eq_mul, hpi_real, mul_comm]
  let E : Fin (k + 1) → Set (Fin (k + 1) → ℝ) :=
    fun i ↦ {z | z i ∈ Set.Ioc 0 x ∧ ∀ j : Fin (k + 1), j ≠ i → z i < z j}
  have hE_meas : ∀ i : Fin (k + 1), MeasurableSet (E i) := fun i ↦ by
    dsimp only [E]
    rw [Set.ofPred_and, Set.ofPred_forall]
    refine ((measurableSet_Ioc (a := (0 : ℝ)) (b := x)).preimage
        (measurable_pi_apply (X := fun _ : Fin (k + 1) ↦ ℝ) i)).inter
      (MeasurableSet.iInter fun j : Fin (k + 1) ↦ ?_)
    by_cases hj : j = i
    · subst hj; simp
    · simpa [hj] using measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hE_disj : Pairwise (Disjoint on E) := fun i₁ i₂ hne ↦
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
      lt_asymm (hz₁.2 i₂ hne.symm) (hz₂.2 i₁ hne)
  have hU_meas : MeasurableSet (⋃ i : Fin (k + 1), E i) := MeasurableSet.iUnion hE_meas
  have hAc_ae : Aᶜ =ᵐ[π] ⋃ i : Fin (k + 1), E i := by
    have hae_pos : ∀ᵐ z ∂π, ∀ i : Fin (k + 1), 0 < z i := by
      rw [ae_all_iff]
      exact fun i ↦ ae_Ioi_zero h0 i
    have hae_ne : ∀ᵐ z ∂π, ∀ i j : Fin (k + 1), i ≠ j → z i ≠ z j := by
      rw [ae_all_iff]
      intro i
      rw [ae_all_iff]
      intro j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd hij h
      · exact Filter.Eventually.mono (ae_ne_of_nullSingletonClass hij) fun z h _ ↦ h
    filter_upwards [hae_pos, hae_ne] with z hpos hne
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_iUnion, A]
    constructor
    · intro hZle
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty z
      refine ⟨i, ⟨hpos i, ?_⟩, fun j hj ↦ ?_⟩
      · change Z z = z i at hi
        linarith
      · have hle : z i ≤ z j := by
          change Z z = z i at hi
          rw [← hi]
          exact Finset.inf'_le z (Finset.mem_univ j)
        exact lt_of_le_of_ne hle (hne i j hj.symm)
    · rintro ⟨i, hi⟩
      exact (Finset.inf'_le z (Finset.mem_univ i)).trans hi.1.2
  have hAc_eq : ∫ z in Aᶜ, (min x (Z z)) ^ 2 ∂π =
      ∑ i : Fin (k + 1), ∫ z in E i, (z i) ^ 2 ∂π := by
    have hcongr1 : ∫ z in Aᶜ, (min x (Z z)) ^ 2 ∂π = ∫ z in Aᶜ, (Z z) ^ 2 ∂π :=
      setIntegral_congr_fun hA_meas.compl fun z (hz : ¬ x < Z z) ↦ by
        rw [min_eq_right (not_lt.mp hz)]
    have hcongr2 : ∫ z in Aᶜ, (Z z) ^ 2 ∂π = ∫ z in ⋃ i : Fin (k + 1), E i, (Z z) ^ 2 ∂π :=
      setIntegral_congr_set hAc_ae
    have hU_eq := integral_iUnion hE_meas hE_disj
      ((integrable_inf'_sq h2 (k + 1)).integrableOn (s := ⋃ i, E i))
    have hEi_eq : ∀ i : Fin (k + 1), ∫ z in E i, (Z z) ^ 2 ∂π = ∫ z in E i, (z i) ^ 2 ∂π :=
      fun i ↦ setIntegral_congr_fun (hE_meas i) fun z hz ↦ by
        have hZeq : Z z = z i := le_antisymm (Finset.inf'_le z (Finset.mem_univ i))
          (Finset.le_inf' Finset.univ_nonempty z fun j _ ↦ by
            by_cases hj : j = i
            · subst hj; rfl
            · exact (hz.2 j hj).le)
        rw [hZeq]
    rw [hcongr1, hcongr2, hU_eq, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ hEi_eq i
  let S : Set (ℝ × (Fin k → ℝ)) := {p | p.1 ∈ Set.Ioc 0 x ∧ ∀ r : Fin k, p.1 < p.2 r}
  have hS_meas : MeasurableSet S := by
    dsimp only [S]
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact ((measurableSet_Ioc (a := (0 : ℝ)) (b := x)).preimage measurable_fst).inter
      (MeasurableSet.iInter fun r : Fin k ↦
        measurableSet_lt measurable_fst
          ((measurable_pi_apply (X := fun _ : Fin k ↦ ℝ) r).comp measurable_snd))
  have hEi_eval : ∀ i : Fin (k + 1),
      ∫ z in E i, (z i) ^ 2 ∂π =
        ∫ y in Set.Ioc 0 x, y ^ 2 * (survivalFun μ y) ^ k ∂μ := fun i ↦ by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) i
    have hpre : E i = e ⁻¹' S := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, e, S, E,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Equiv.coe_fn_symm_mk]
      constructor
      · intro hz
        refine ⟨hz.1, fun r ↦ hz.2 (i.succAbove r) (Fin.succAbove_ne i r)⟩
      · intro hz
        refine ⟨hz.1, fun j hj ↦ ?_⟩
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
        exact hz.2 r
    dsimp only [π, πk]
    rw [hpre]
    have hconv : ∫ z in e ⁻¹' S, (z i) ^ 2 ∂(Measure.pi fun _ : Fin (k + 1) ↦ μ) =
        ∫ z in e ⁻¹' S, (e z).1 ^ 2 ∂(Measure.pi fun _ : Fin (k + 1) ↦ μ) := rfl
    rw [hconv, hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin k → ℝ) ↦ p.1 ^ 2) S]
    have hprod_int : Integrable (S.indicator fun p : ℝ × (Fin k → ℝ) ↦ p.1 ^ 2) (μ.prod πk) := by
      have hfst : Integrable (fun p : ℝ × (Fin k → ℝ) ↦ p.1 ^ 2) (μ.prod πk) :=
        measurePreserving_fst.integrable_comp_of_integrable h2
      exact hfst.indicator hS_meas
    rw [← integral_indicator hS_meas, integral_prod _ hprod_int]
    have hinner : ∀ y : ℝ,
        (∫ w : Fin k → ℝ, S.indicator (fun p : ℝ × (Fin k → ℝ) ↦ p.1 ^ 2) (y, w) ∂πk) =
          (Set.Ioc 0 x).indicator (fun y ↦ y ^ 2 * (survivalFun μ y) ^ k) y := fun y ↦ by
      by_cases hy : y ∈ Set.Ioc 0 x
      · rw [Set.indicator_of_mem hy]
        let Ty : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Ioi y
        have hTy_meas : MeasurableSet Ty :=
          MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
        have hind_eq : (fun w : Fin k → ℝ ↦
            S.indicator (fun p : ℝ × (Fin k → ℝ) ↦ p.1 ^ 2) (y, w)) =
            Ty.indicator (fun _ ↦ y ^ 2) := by
          ext w
          by_cases hw : w ∈ Ty
          · have hmem : (y, w) ∈ S := ⟨hy, fun r ↦ hw r (Set.mem_univ r)⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hw]
          · have hnmem : (y, w) ∉ S := fun hmem ↦ hw fun r _ ↦ hmem.2 r
            rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hw]
        have hpi_real : πk.real Ty = (survivalFun μ y) ^ k := by
          rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ENNReal.toReal_pow, ← measureReal_def,
            ← survivalFun_eq_measureReal_Ioi μ y]
        rw [hind_eq, integral_indicator hTy_meas, setIntegral_const, smul_eq_mul, hpi_real,
          mul_comm]
      · rw [Set.indicator_of_notMem hy]
        have hzero : (fun w : Fin k → ℝ ↦
            S.indicator (fun p : ℝ × (Fin k → ℝ) ↦ p.1 ^ 2) (y, w)) = 0 := by
          ext w
          have hnmem : (y, w) ∉ S := fun hmem ↦ hy hmem.1
          simp [Set.indicator_of_notMem hnmem]
        rw [hzero]
        simp
    simp_rw [hinner]
    exact integral_indicator measurableSet_Ioc
  simp_rw [hEi_eval] at hAc_eq
  rw [← hsplit, hA_eq, hAc_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma integrable_finCons_succAbove_inf'_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (s : ℕ) [NeZero s] (x : ℝ)
    (k : Fin (s + 1)) :
    Integrable (fun y : Fin s → ℝ ↦
      (Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin s ↦ (Fin.cons x y : Fin (s + 1) → ℝ) (k.succAbove j))) ^ 2)
      (Measure.pi fun _ : Fin s ↦ μ) := by
  by_cases hk0 : k = 0
  · subst hk0
    have heq : (fun y : Fin s → ℝ ↦
        (Finset.univ.inf' Finset.univ_nonempty
          (fun j : Fin s ↦
            (Fin.cons x y : Fin (s + 1) → ℝ) ((0 : Fin (s + 1)).succAbove j))) ^ 2) =
        fun y : Fin s → ℝ ↦ (Finset.univ.inf' Finset.univ_nonempty y) ^ 2 := by
      ext y; simp
    rw [heq]
    exact integrable_inf'_sq h2 s
  · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr hk0
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
    rcases eq_or_ne m 0 with rfl | hm0
    · have hs1 : s = 1 := hm; subst hs1
      have hl0 : l = 0 := Subsingleton.elim l 0; subst hl0
      have heq : (fun y : Fin 1 → ℝ ↦
          (Finset.univ.inf' Finset.univ_nonempty
            (fun j : Fin 1 ↦
              (Fin.cons x y : Fin 2 → ℝ) ((0 : Fin 1).succ.succAbove j))) ^ 2) =
          fun _ : Fin 1 → ℝ ↦ x ^ 2 := by
        ext y
        have hinf : Finset.univ.inf' Finset.univ_nonempty
            (fun j : Fin 1 ↦
              (Fin.cons x y : Fin 2 → ℝ) ((0 : Fin 1).succ.succAbove j)) = x :=
          le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 1))).trans_eq rfl)
            (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ by
              have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0; rfl)
        rw [hinf]
      rw [heq]
      exact integrable_const _
    · let _ : NeZero m := ⟨hm0⟩
      subst hm
      have heq : (fun y : Fin (m + 1) → ℝ ↦
          (Finset.univ.inf' Finset.univ_nonempty
            (fun j : Fin (m + 1) ↦
              (Fin.cons x y : Fin (m + 2) → ℝ) (l.succ.succAbove j))) ^ 2) =
          fun y : Fin (m + 1) → ℝ ↦
            (min x (Finset.univ.inf' Finset.univ_nonempty
              (fun i : Fin m ↦ y (l.succAbove i)))) ^ 2 := by
        ext y
        congr 2
        refine le_antisymm ?_ ?_
        · refine le_min ?_ ?_
          · simpa only [Fin.succ_succAbove_zero, Fin.cons_zero] using
              Finset.inf'_le (fun j : Fin (m + 1) ↦
                (Fin.cons x y : Fin (m + 2) → ℝ) (l.succ.succAbove j)) (Finset.mem_univ 0)
          · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
            simpa only [Fin.succ_succAbove_succ, Fin.cons_succ] using
              Finset.inf'_le (fun j : Fin (m + 1) ↦
                (Fin.cons x y : Fin (m + 2) → ℝ) (l.succ.succAbove j))
                (Finset.mem_univ i.succ)
        · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · simpa only [Fin.succ_succAbove_zero, Fin.cons_zero] using min_le_left _ _
          · simpa only [Fin.succ_succAbove_succ, Fin.cons_succ] using
              (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
      rw [heq]
      exact (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (m + 1) ↦ μ)
        (Fin.succAboveEmb l)).integrable_comp_of_integrable (integrable_min_inf'_sq h2 m x)

/-- Pointwise evaluation of `uStatProj1 μ (rayleighTestKernel s)` at every `x : ℝ`. -/
theorem uStatProj1_rayleighTestKernel_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0)
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (s : ℕ) [NeZero s] (x : ℝ) :
    uStatProj1 μ (rayleighTestKernel s) x =
      (1 / 2 : ℝ) * rayleighTestScore μ s x -
        ((s : ℝ) * (∫ z : Fin s → ℝ, (Finset.univ.inf' Finset.univ_nonempty z) ^ 2
            ∂(Measure.pi fun _ : Fin s ↦ μ)) / (2 * (s + 1 : ℝ)) +
          deltaDeparture μ (s : ℝ)) := by
  let πs : Measure (Fin s → ℝ) := Measure.pi fun _ : Fin s ↦ μ
  rw [uStatProj1_eq_integral_finCons, uStatMean_rayleighTestKernel h0 h2 s]
  have hint_top : Integrable (fun y : Fin s → ℝ ↦
      ((s + 1 : ℝ) / 2) * (Finset.univ.inf' Finset.univ_nonempty (Fin.cons x y)) ^ 2) πs := by
    have heq : (fun y : Fin s → ℝ ↦
        ((s + 1 : ℝ) / 2) * (Finset.univ.inf' Finset.univ_nonempty (Fin.cons x y)) ^ 2) =
        fun y : Fin s → ℝ ↦
          ((s + 1 : ℝ) / 2) * (min x (Finset.univ.inf' Finset.univ_nonempty y)) ^ 2 := by
      ext y
      congr 2
      refine le_antisymm ?_ ?_
      · refine le_min (Finset.inf'_le _ (Finset.mem_univ 0)) ?_
        refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
        simpa only [Fin.cons_succ] using Finset.inf'_le (Fin.cons x y) (Finset.mem_univ j.succ)
      · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
        refine Fin.cases (min_le_left _ _) (fun j ↦ ?_) i
        exact (min_le_right _ _).trans (Finset.inf'_le y (Finset.mem_univ j))
    rw [heq]
    exact (integrable_min_inf'_sq h2 s x).const_mul _
  have hint_k : ∀ k : Fin (s + 1), Integrable (fun y : Fin s → ℝ ↦
      (Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin s ↦ (Fin.cons x y : Fin (s + 1) → ℝ) (k.succAbove j))) ^ 2) πs :=
    fun k ↦ integrable_finCons_succAbove_inf'_sq h2 s x k
  have hint_sub : Integrable (fun y : Fin s → ℝ ↦
      ((s : ℝ) / (2 * (s + 1 : ℝ))) *
        ∑ k : Fin (s + 1),
          (Finset.univ.inf' Finset.univ_nonempty
            (fun j : Fin s ↦ (Fin.cons x y : Fin (s + 1) → ℝ) (k.succAbove j))) ^ 2) πs :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hint_k k).const_mul _
  simp_rw [rayleighTestKernel_def]
  rw [integral_sub hint_top hint_sub, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun k _ ↦ hint_k k, Fin.sum_univ_succ]
  have hfirst_eq :
      ∫ y : Fin s → ℝ, (Finset.univ.inf' Finset.univ_nonempty (Fin.cons x y)) ^ 2 ∂πs =
        x ^ 2 * (survivalFun μ x) ^ s +
          (s : ℝ) * ∫ y in Set.Ioc 0 x, y ^ 2 * (survivalFun μ y) ^ (s - 1) ∂μ := by
    have heq : (fun y : Fin s → ℝ ↦
        (Finset.univ.inf' Finset.univ_nonempty (Fin.cons x y)) ^ 2) =
        fun y : Fin s → ℝ ↦ (min x (Finset.univ.inf' Finset.univ_nonempty y)) ^ 2 := by
      ext y
      congr 2
      refine le_antisymm ?_ ?_
      · refine le_min (Finset.inf'_le _ (Finset.mem_univ 0)) ?_
        refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
        simpa only [Fin.cons_succ] using Finset.inf'_le (Fin.cons x y) (Finset.mem_univ j.succ)
      · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
        refine Fin.cases (min_le_left _ _) (fun j ↦ ?_) i
        exact (min_le_right _ _).trans (Finset.inf'_le y (Finset.mem_univ j))
    rw [heq]
    exact integral_min_inf'_sq_pi h0 h2 s x
  have hk0_eq :
      ∫ y : Fin s → ℝ,
          (Finset.univ.inf' Finset.univ_nonempty
            (fun j : Fin s ↦
              (Fin.cons x y : Fin (s + 1) → ℝ) ((0 : Fin (s + 1)).succAbove j))) ^ 2 ∂πs =
        ∫ z : Fin s → ℝ, (Finset.univ.inf' Finset.univ_nonempty z) ^ 2 ∂πs := by
    simp_rw [Fin.succAbove_zero, Fin.cons_succ]
  have hksucc_eq :
      ∑ l : Fin s, ∫ y : Fin s → ℝ,
          (Finset.univ.inf' Finset.univ_nonempty
            (fun j : Fin s ↦
              (Fin.cons x y : Fin (s + 1) → ℝ) (l.succ.succAbove j))) ^ 2 ∂πs =
        (s : ℝ) * (x ^ 2 * (survivalFun μ x) ^ (s - 1) +
          ((s - 1 : ℕ) : ℝ) * ∫ y in Set.Ioc 0 x, y ^ 2 * (survivalFun μ y) ^ (s - 2) ∂μ) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
    rcases eq_or_ne m 0 with rfl | hm0
    · have hs1 : s = 1 := hm
      subst hs1
      have hterm : ∀ l : Fin 1, ∫ y : Fin 1 → ℝ,
          (Finset.univ.inf' Finset.univ_nonempty
            (fun j : Fin 1 ↦ (Fin.cons x y : Fin 2 → ℝ) (l.succ.succAbove j))) ^ 2 ∂πs =
          x ^ 2 := by
        intro l
        have hl0 : l = 0 := Subsingleton.elim l 0; subst hl0
        have heq : (fun y : Fin 1 → ℝ ↦
            (Finset.univ.inf' Finset.univ_nonempty
              (fun j : Fin 1 ↦
                (Fin.cons x y : Fin 2 → ℝ) ((0 : Fin 1).succ.succAbove j))) ^ 2) =
            fun _ : Fin 1 → ℝ ↦ x ^ 2 := by
          ext y
          have hinf : Finset.univ.inf' Finset.univ_nonempty
              (fun j : Fin 1 ↦
                (Fin.cons x y : Fin 2 → ℝ) ((0 : Fin 1).succ.succAbove j)) = x :=
            le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 1))).trans_eq rfl)
              (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ by
                have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0; rfl)
          rw [hinf]
        rw [heq, integral_const, probReal_univ, one_smul]
      simp_rw [hterm]
      simp
    · let _ : NeZero m := ⟨hm0⟩
      subst hm
      have hterm : ∀ l : Fin (m + 1), ∫ y : Fin (m + 1) → ℝ,
          (Finset.univ.inf' Finset.univ_nonempty
            (fun j : Fin (m + 1) ↦
              (Fin.cons x y : Fin (m + 2) → ℝ) (l.succ.succAbove j))) ^ 2 ∂πs =
          x ^ 2 * (survivalFun μ x) ^ m +
            (m : ℝ) * ∫ y in Set.Ioc 0 x, y ^ 2 * (survivalFun μ y) ^ (m - 1) ∂μ := fun l ↦ by
        have heq : (fun y : Fin (m + 1) → ℝ ↦
            (Finset.univ.inf' Finset.univ_nonempty
              (fun j : Fin (m + 1) ↦
                (Fin.cons x y : Fin (m + 2) → ℝ) (l.succ.succAbove j))) ^ 2) =
            fun y : Fin (m + 1) → ℝ ↦
              (min x (Finset.univ.inf' Finset.univ_nonempty
                (fun i : Fin m ↦ y (l.succAbove i)))) ^ 2 := by
          ext y
          congr 2
          refine le_antisymm ?_ ?_
          · refine le_min ?_ ?_
            · simpa only [Fin.succ_succAbove_zero, Fin.cons_zero] using
                Finset.inf'_le (fun j : Fin (m + 1) ↦
                  (Fin.cons x y : Fin (m + 2) → ℝ) (l.succ.succAbove j)) (Finset.mem_univ 0)
            · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
              simpa only [Fin.succ_succAbove_succ, Fin.cons_succ] using
                Finset.inf'_le (fun j : Fin (m + 1) ↦
                  (Fin.cons x y : Fin (m + 2) → ℝ) (l.succ.succAbove j))
                  (Finset.mem_univ i.succ)
          · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
            refine Fin.cases ?_ (fun i ↦ ?_) j
            · simpa only [Fin.succ_succAbove_zero, Fin.cons_zero] using min_le_left _ _
            · simpa only [Fin.succ_succAbove_succ, Fin.cons_succ] using
                (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
        rw [heq]
        have hg : AEStronglyMeasurable
            (fun z : Fin m → ℝ ↦ (min x (Finset.univ.inf' Finset.univ_nonempty z)) ^ 2)
            (Measure.pi fun _ : Fin m ↦ μ) :=
          ((continuous_const.min
            (continuous_finset_inf' Finset.univ Finset.univ_nonempty)).pow
            2).measurable.aestronglyMeasurable
        rw [integral_pi_succAbove l _ hg]
        exact integral_min_inf'_sq_pi h0 h2 m x
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.succ_eq_add_one, Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega]
  rw [hfirst_eq, hk0_eq, hksucc_eq, rayleighTestScore_def]
  dsimp only [πs]
  have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hs1]
  ring

/-- Almost-everywhere evaluation of `uStatProj1 μ (rayleighTestKernel s)` in terms of
`rayleighTestScore μ s`. -/
theorem uStatProj1_rayleighTestKernel_ae_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0)
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (s : ℕ) [NeZero s] :
    ∀ᵐ x ∂μ, uStatProj1 μ (rayleighTestKernel s) x =
      (1 / 2 : ℝ) * rayleighTestScore μ s x -
        ((s : ℝ) * (∫ z : Fin s → ℝ, (Finset.univ.inf' Finset.univ_nonempty z) ^ 2
            ∂(Measure.pi fun _ : Fin s ↦ μ)) / (2 * (s + 1 : ℝ)) +
          deltaDeparture μ (s : ℝ)) :=
  Filter.Eventually.of_forall (uStatProj1_rayleighTestKernel_eq h0 h2 s)

/-- Exact identification of the Hájek first-order projection variance with
`rayleighTestAsympVar μ s`. -/
theorem variance_uStatProj1_rayleighTestKernel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0)
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (s : ℕ) [NeZero s] :
    Var[uStatProj1 μ (rayleighTestKernel s); μ] = rayleighTestAsympVar μ s := by
  let c : ℝ :=
    (s : ℝ) * (∫ z : Fin s → ℝ, (Finset.univ.inf' Finset.univ_nonempty z) ^ 2
        ∂(Measure.pi fun _ : Fin s ↦ μ)) / (2 * (s + 1 : ℝ)) +
      deltaDeparture μ (s : ℝ)
  have hae := uStatProj1_rayleighTestKernel_ae_eq h0 h2 s
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (1 / 2 : ℝ) * rayleighTestScore μ s x) μ :=
    ((measurable_rayleighTestScore h2 s).const_mul (1 / 2 : ℝ)).aestronglyMeasurable
  rw [variance_congr hae]
  have hsub :
      (fun x : ℝ ↦ (1 / 2 : ℝ) * rayleighTestScore μ s x - c) =
        fun x : ℝ ↦ (1 / 2 : ℝ) * rayleighTestScore μ s x + (-c) := by
    ext x; ring
  rw [hsub, variance_add_const hmeas (-c), variance_const_mul, rayleighTestAsympVar_def]
  norm_num

end MomentsAndHajekProjection

/-! ### Asymptotic normality and null variance -/

section AsymptoticNormalityAndNullVariance

/-- Asymptotic normality of `√n (rayleighTestStat s x - deltaDeparture μ s)` under any atomless
probability law on `[0, ∞)` with finite fourth moment. -/
theorem tendstoInDistribution_rayleighTestStat {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) (h4 : MemLp id 4 μ)
    (s : ℕ) [NeZero s] :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦
        √(n : ℝ) * (rayleighTestStat s x - deltaDeparture μ (s : ℝ)))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0 (NNReal.mk (((s + 1 : ℝ) ^ 2) * rayleighTestAsympVar μ s)
        (mul_nonneg (sq_nonneg _) (rayleighTestAsympVar_nonneg μ s)))) := by
  have h2 := integrable_sq_of_memLp_four h4
  have hclt := tendstoInDistribution_orderedUStatistic μ
    (isSymmetricKernel_rayleighTestKernel s) (memLp_two_rayleighTestKernel h4 s)
  have hstat : (fun (n : ℕ) (x : Fin n → ℝ) ↦
        √(n : ℝ) * (orderedUStatistic (rayleighTestKernel s) x -
          uStatMean μ (rayleighTestKernel s))) =
      fun (n : ℕ) (x : Fin n → ℝ) ↦
        √(n : ℝ) * (rayleighTestStat s x - deltaDeparture μ (s : ℝ)) := by
    ext n x
    rw [rayleighTestStat_eq_orderedUStatistic, uStatMean_rayleighTestKernel h0 h2 s]
  have hvar :
      NNReal.mk (((s + 1 : ℝ) ^ 2) * Var[uStatProj1 μ (rayleighTestKernel s); μ])
          (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) =
        NNReal.mk (((s + 1 : ℝ) ^ 2) * rayleighTestAsympVar μ s)
          (mul_nonneg (sq_nonneg _) (rayleighTestAsympVar_nonneg μ s)) :=
    NNReal.coe_injective <| by
      simp [variance_uStatProj1_rayleighTestKernel h0 h2 s]
  simpa only [hstat, hvar] using hclt

end AsymptoticNormalityAndNullVariance

end Papers.arxiv_2402_06571
