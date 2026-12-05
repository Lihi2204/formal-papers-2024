module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12102.SDEDefs

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal

/-!
# Picard Iterates, Factorial $L^2$ Contraction, and Uniform Convergence

This module constructs the multidimensional SDE Picard iteration `sdePicardIter` for
$dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,dW_t$ and proves its core regularity and convergence
estimates on every compact horizon $[0, T]$:

1. **Iteration regularity (`sdePicardIter_reg`)**: every iterate $X^{(k)}$ is strongly
   predictable, almost surely sample-path continuous, and uniformly $L^2$-bounded on $[0, T]$.
2. **Factorial $L^2$ contraction (`sdePicardIter_diff_L2_le`)**:
   $\sum_{i=1}^N \mathbb{E}\bigl[(X^{(k+1)}_i(t) - X^{(k)}_i(t))^2\bigr]
   \le A_T \frac{(K_T t)^k}{k!}$.
3. **Maximal $L^2$ and a.s. uniform convergence (`ae_tendstoUniformlyOn_sdePicardIter`)**:
   combining Doob's continuous-time $L^2$ maximal inequality with Cauchy–Schwarz and
   Borel–Cantelli yields almost sure uniform convergence of $X^{(k)}(\cdot, \omega)$ on $[0, T]$.

## Main declarations

- `sdePicardIter`, `sdePicardIter_zero`, `sdePicardIter_succ`, `sdePicardIter_reg`
- `picardA`, `picardA_def`, `picardK`, `picardK_def`, `picardA_nonneg`, `picardK_nonneg`
- `sdePicardIter_diff_L2_le`
- `sdePicardSupBound`, `sdePicardSupBound_def`, `sdePicardSupBound_nonneg`
- `ae_tendstoUniformlyOn_sdePicardIter`

## Source correspondence

Corresponds to `Chapter2/ch2-preliminaries.tex`
(`arXiv:2409.12102v1`, §2.4, Theorem 2.5, `\label{thm: SDE Solution Existence and Uniqueness}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_12102

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

section PicardBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P}

/-- $k$-th Picard iterate for the $N$-dimensional Itô SDE
$dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,dW_t$ with initial vector `X₀`. -/
def sdePicardIter (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P)
    (b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ)
    (X₀ : Ω → Fin N → ℝ) : ℕ → ℝ≥0 → Ω → Fin N → ℝ
  | 0, _, ω, i => X₀ ω i
  | k + 1, t, ω, i =>
      X₀ ω i +
        (∫ s in Set.Ioc 0 t, b s (sdePicardIter ℱ W P hW b σ X₀ k s ω) i ∂nnvolume) +
        ∑ m : Fin M, (hW m).itoIntegral
          (fun s ω' ↦ σ s (sdePicardIter ℱ W P hW b σ X₀ k s ω') i m) t ω

/-- Definitional unfolding of `sdePicardIter` at step `0`. -/
@[simp]
theorem sdePicardIter_zero (b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ)
    (X₀ : Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin N) :
    sdePicardIter ℱ W P hW b σ X₀ 0 t ω i = X₀ ω i := by rfl

/-- Definitional unfolding of `sdePicardIter` at step `k + 1`. -/
theorem sdePicardIter_succ (b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ)
    (X₀ : Ω → Fin N → ℝ) (k : ℕ) (t : ℝ≥0) (ω : Ω) (i : Fin N) :
    sdePicardIter ℱ W P hW b σ X₀ (k + 1) t ω i =
      X₀ ω i +
        (∫ s in Set.Ioc 0 t, b s (sdePicardIter ℱ W P hW b σ X₀ k s ω) i ∂nnvolume) +
        ∑ m : Fin M, (hW m).itoIntegral
          (fun s ω' ↦ σ s (sdePicardIter ℱ W P hW b σ X₀ k s ω') i m) t ω := by rfl

/-- Constant $A_T = 4 C^2 (T + M) T (1 + \sum_i \mathbb{E}[X_{0,i}^2])$ governing step-1 Picard
error on `[0, T]`. -/
def picardA (P : Measure Ω) (X₀ : Ω → Fin N → ℝ) (C : ℝ) (M : ℕ) (T : ℝ≥0) : ℝ :=
  4 * C ^ 2 * ((T : ℝ) + (M : ℝ)) * (T : ℝ) * (1 + ∑ i : Fin N, ∫ ω, (X₀ ω i) ^ 2 ∂P)

/-- Definitional unfolding of `picardA`. -/
theorem picardA_def (P : Measure Ω) (X₀ : Ω → Fin N → ℝ) (C : ℝ) (M : ℕ) (T : ℝ≥0) :
    picardA P X₀ C M T =
      4 * C ^ 2 * ((T : ℝ) + (M : ℝ)) * (T : ℝ) * (1 + ∑ i : Fin N, ∫ ω, (X₀ ω i) ^ 2 ∂P) := by
  rfl

/-- Contraction rate constant $K_T = 2 (T + M) D^2$ for Picard iteration on `[0, T]`. -/
def picardK (D : ℝ) (M : ℕ) (T : ℝ≥0) : ℝ :=
  2 * ((T : ℝ) + (M : ℝ)) * D ^ 2

/-- Definitional unfolding of `picardK`. -/
theorem picardK_def (D : ℝ) (M : ℕ) (T : ℝ≥0) :
    picardK D M T = 2 * ((T : ℝ) + (M : ℝ)) * D ^ 2 := by rfl

/-- Nonnegativity of `picardA`. -/
theorem picardA_nonneg (P : Measure Ω) (X₀ : Ω → Fin N → ℝ) (C : ℝ) (M : ℕ) (T : ℝ≥0) :
    0 ≤ picardA P X₀ C M T := by
  rw [picardA_def]
  have h0 : 0 ≤ ∑ i : Fin N, ∫ ω, (X₀ ω i) ^ 2 ∂P :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  positivity

/-- Nonnegativity of `picardK`. -/
theorem picardK_nonneg (D : ℝ) (M : ℕ) (T : ℝ≥0) : 0 ≤ picardK D M T := by
  rw [picardK_def]; positivity

/-- Running supremum domination bound for the `(k + 1)`-st Picard increment on `[0, T]`. -/
def sdePicardSupBound (b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ) (X₀ : Ω → Fin N → ℝ)
    (T : ℝ≥0) (k : ℕ) (i : Fin N) (ω : Ω) : ℝ :=
  (∫ s in Set.Ioc 0 T,
      |b s (sdePicardIter ℱ W P hW b σ X₀ (k + 1) s ω) i -
        b s (sdePicardIter ℱ W P hW b σ X₀ k s ω) i| ∂nnvolume) +
    ∑ m : Fin M, sSup ((fun u ↦
      |(hW m).itoIntegral (fun s ω' ↦
        σ s (sdePicardIter ℱ W P hW b σ X₀ (k + 1) s ω') i m -
        σ s (sdePicardIter ℱ W P hW b σ X₀ k s ω') i m) u ω|) '' Set.Icc 0 T)

/-- Definitional unfolding of `sdePicardSupBound`. -/
theorem sdePicardSupBound_def (b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ) (X₀ : Ω → Fin N → ℝ)
    (T : ℝ≥0) (k : ℕ) (i : Fin N) (ω : Ω) :
    sdePicardSupBound (hW := hW) b σ X₀ T k i ω =
      (∫ s in Set.Ioc 0 T,
          |b s (sdePicardIter ℱ W P hW b σ X₀ (k + 1) s ω) i -
            b s (sdePicardIter ℱ W P hW b σ X₀ k s ω) i| ∂nnvolume) +
        ∑ m : Fin M, sSup ((fun u ↦
          |(hW m).itoIntegral (fun s ω' ↦
            σ s (sdePicardIter ℱ W P hW b σ X₀ (k + 1) s ω') i m -
            σ s (sdePicardIter ℱ W P hW b σ X₀ k s ω') i m) u ω|) '' Set.Icc 0 T) := by
  rfl

/-- Nonnegativity of `sdePicardSupBound`. -/
theorem sdePicardSupBound_nonneg (b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ))
    (σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ) (X₀ : Ω → Fin N → ℝ)
    (T : ℝ≥0) (k : ℕ) (i : Fin N) (ω : Ω) :
    0 ≤ sdePicardSupBound (hW := hW) b σ X₀ T k i ω := by
  rw [sdePicardSupBound_def]
  exact add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _)

section Convergence

variable [IsProbabilityMeasure P]
  {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
  {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ}
  {X₀ : Ω → Fin N → ℝ} {C D : ℝ}

/-- Every Picard iterate is strongly predictable, a.s. sample-path continuous, and uniformly
`L²`-bounded on every compact horizon `[0, T]`. -/
theorem sdePicardIter_reg (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hb_meas : Measurable (Function.uncurry b)) (hσ_meas : Measurable (Function.uncurry σ))
    (hgrowth : HasSDELinearGrowth b σ C)
    (hX₀ : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P)
    (k : ℕ) :
    (∀ i : Fin N, IsStronglyPredictable ℱ (fun t ω ↦ sdePicardIter ℱ W P hW b σ X₀ k t ω i)) ∧
    (∀ i : Fin N, ∀ᵐ ω ∂P, Continuous (fun t ↦ sdePicardIter ℱ W P hW b σ X₀ k t ω i)) ∧
    (∀ T : ℝ≥0, ∃ B : ℝ, ∀ t ≤ T, ∀ i : Fin N,
      MemLp (fun ω ↦ sdePicardIter ℱ W P hW b σ X₀ k t ω i) 2 P ∧
        ∫ ω, (sdePicardIter ℱ W P hW b σ X₀ k t ω i) ^ 2 ∂P ≤ B) := by
  induction k with
  | zero =>
    refine ⟨fun i ↦ StronglyAdapted.isStronglyPredictable_of_continuous
        (fun t ↦ (hX₀ i).1.mono (ℱ.mono zero_le)) (fun _ ↦ continuous_const),
      fun _ ↦ .of_forall fun _ ↦ continuous_const, fun _ ↦ ?_⟩
    refine ⟨∑ j : Fin N, ∫ ω, (X₀ ω j) ^ 2 ∂P, fun _ _ i ↦ ⟨(hX₀ i).2, ?_⟩⟩
    exact Finset.single_le_sum (f := fun j ↦ ∫ ω, (X₀ ω j) ^ 2 ∂P)
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
  | succ k ih =>
    obtain ⟨hpred_k, _, hL2_k⟩ := ih
    obtain ⟨hbi_b, hbi_σ⟩ :=
      brownianIntegrable_drift_diff_of_L2 hb_meas hσ_meas hgrowth hpred_k hL2_k
    have hpred_succ (i : Fin N) :
        IsStronglyPredictable ℱ (fun t ω ↦ sdePicardIter ℱ W P hW b σ X₀ (k + 1) t ω i) := by
      have h0 : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) ω ↦ X₀ ω i) :=
        StronglyAdapted.isStronglyPredictable_of_continuous
          (fun t ↦ (hX₀ i).1.mono (ℱ.mono zero_le)) (fun _ ↦ continuous_const)
      have h1 : IsStronglyPredictable ℱ (fun t ω ↦
          ∫ s in Set.Ioc 0 t, b s (sdePicardIter ℱ W P hW b σ X₀ k s ω) i ∂nnvolume) :=
        isStronglyPredictable_integral_Ioc (hbi_b i).isStronglyPredictable
      have h2 : IsStronglyPredictable ℱ (fun t ω ↦ ∑ m : Fin M, (hW m).itoIntegral
          (fun s ω' ↦ σ s (sdePicardIter ℱ W P hW b σ X₀ k s ω') i m) t ω) := by
        change StronglyMeasurable[ℱ.predictable] _
        have hrew : Function.uncurry (fun t ω ↦ ∑ m : Fin M, (hW m).itoIntegral
            (fun s ω' ↦ σ s (sdePicardIter ℱ W P hW b σ X₀ k s ω') i m) t ω) =
            ∑ m : Fin M, Function.uncurry ((hW m).itoIntegral
              (fun s ω' ↦ σ s (sdePicardIter ℱ W P hW b σ X₀ k s ω') i m)) := by
          ext ⟨t, ω⟩
          dsimp only [Function.uncurry]
          rw [Finset.sum_apply]
          dsimp only [Function.uncurry]
        rw [hrew]
        exact Finset.stronglyMeasurable_sum Finset.univ fun m _ ↦
          (hW m).isStronglyPredictable_itoIntegral (hW_cont m) (hbi_σ i m)
      exact (h0.add h1).add h2
    have hcont_succ (i : Fin N) :
        ∀ᵐ ω ∂P, Continuous (fun t ↦ sdePicardIter ℱ W P hW b σ X₀ (k + 1) t ω i) := by
      filter_upwards [ae_integrableOn_and_continuous_Ioc (hbi_b i),
        ae_all_iff.mpr fun m : Fin M ↦
          (hW m).ae_continuous_itoIntegral (hW_cont m) (hbi_σ i m)] with ω h1 h2
      have hsum : Continuous (fun t ↦ ∑ m : Fin M, (hW m).itoIntegral
          (fun s ω' ↦ σ s (sdePicardIter ℱ W P hW b σ X₀ k s ω') i m) t ω) := by fun_prop
      exact (continuous_const.add h1.2).add hsum
    refine ⟨hpred_succ, hcont_succ, fun T ↦ ?_⟩
    let B : ℝ := ∑ j : Fin N, (3 * (∫ ω, (X₀ ω j) ^ 2 ∂P) +
      3 * (T : ℝ) * (∫ p, (b p.1 (sdePicardIter ℱ W P hW b σ X₀ k p.1 p.2) j) ^ 2
        ∂((timeMeasure T).prod P)) +
      3 * (M : ℝ) * ∑ m : Fin M,
        ∫ p, (σ p.1 (sdePicardIter ℱ W P hW b σ X₀ k p.1 p.2) j m) ^ 2
          ∂((timeMeasure T).prod P))
    refine ⟨B, fun t ht i ↦ ?_⟩
    obtain ⟨hA_lp, hA_le⟩ := memLp_and_integral_sq_Ioc_le (hbi_b i) t
    obtain ⟨hM_lp, hM_le⟩ := memLp_and_integral_sq_sum_ito_le hW_cont (hbi_σ i) t
    have hmem : MemLp (fun ω ↦ sdePicardIter ℱ W P hW b σ X₀ (k + 1) t ω i) 2 P :=
      ((hX₀ i).2.add hA_lp).add hM_lp
    refine ⟨hmem, ?_⟩
    have hpw (ω : Ω) : (sdePicardIter ℱ W P hW b σ X₀ (k + 1) t ω i) ^ 2 ≤
        3 * (X₀ ω i) ^ 2 +
        3 * (∫ s in Set.Ioc 0 t, b s (sdePicardIter ℱ W P hW b σ X₀ k s ω) i ∂nnvolume) ^ 2 +
        3 * (∑ m : Fin M, (hW m).itoIntegral
          (fun s ω' ↦ σ s (sdePicardIter ℱ W P hW b σ X₀ k s ω') i m) t ω) ^ 2 := by
      rw [sdePicardIter_succ]
      set x := X₀ ω i
      set y := ∫ s in Set.Ioc 0 t, b s (sdePicardIter ℱ W P hW b σ X₀ k s ω) i ∂nnvolume
      set z := ∑ m : Fin M, (hW m).itoIntegral
        (fun s ω' ↦ σ s (sdePicardIter ℱ W P hW b σ X₀ k s ω') i m) t ω
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    have hmono_tm {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
        ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) ≤
          ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
      refine integral_mono_measure (Measure.prod_mono ?_ le_rfl)
        (.of_forall fun _ ↦ sq_nonneg _) (hH.memLp_timeMeasure T).integrable_sq
      rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
      exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl
    have hi_le : ∫ ω, (sdePicardIter ℱ W P hW b σ X₀ (k + 1) t ω i) ^ 2 ∂P ≤
        3 * (∫ ω, (X₀ ω i) ^ 2 ∂P) +
        3 * (T : ℝ) * (∫ p, (b p.1 (sdePicardIter ℱ W P hW b σ X₀ k p.1 p.2) i) ^ 2
          ∂((timeMeasure T).prod P)) +
        3 * (M : ℝ) * ∑ m : Fin M,
          ∫ p, (σ p.1 (sdePicardIter ℱ W P hW b σ X₀ k p.1 p.2) i m) ^ 2
            ∂((timeMeasure T).prod P) := by
      have h1 : Integrable (fun ω ↦ 3 * (X₀ ω i) ^ 2) P := (hX₀ i).2.integrable_sq.const_mul 3
      have h2 : Integrable (fun ω ↦ 3 * (∫ s in Set.Ioc 0 t,
          b s (sdePicardIter ℱ W P hW b σ X₀ k s ω) i ∂nnvolume) ^ 2) P :=
        hA_lp.integrable_sq.const_mul 3
      have h3 : Integrable (fun ω ↦ 3 * (∑ m : Fin M, (hW m).itoIntegral
          (fun s ω' ↦ σ s (sdePicardIter ℱ W P hW b σ X₀ k s ω') i m) t ω) ^ 2) P :=
        hM_lp.integrable_sq.const_mul 3
      have h12 : Integrable (fun ω ↦ 3 * (X₀ ω i) ^ 2 +
          3 * (∫ s in Set.Ioc 0 t,
            b s (sdePicardIter ℱ W P hW b σ X₀ k s ω) i ∂nnvolume) ^ 2) P := h1.add h2
      have hstep1 : ∫ ω, (sdePicardIter ℱ W P hW b σ X₀ (k + 1) t ω i) ^ 2 ∂P ≤
          3 * (∫ ω, (X₀ ω i) ^ 2 ∂P) +
          3 * (∫ ω, (∫ s in Set.Ioc 0 t,
            b s (sdePicardIter ℱ W P hW b σ X₀ k s ω) i ∂nnvolume) ^ 2 ∂P) +
          3 * (∫ ω, (∑ m : Fin M, (hW m).itoIntegral
            (fun s ω' ↦ σ s (sdePicardIter ℱ W P hW b σ X₀ k s ω') i m) t ω) ^ 2 ∂P) := by
        calc ∫ ω, (sdePicardIter ℱ W P hW b σ X₀ (k + 1) t ω i) ^ 2 ∂P
            ≤ ∫ ω, (3 * (X₀ ω i) ^ 2 +
                3 * (∫ s in Set.Ioc 0 t,
                  b s (sdePicardIter ℱ W P hW b σ X₀ k s ω) i ∂nnvolume) ^ 2 +
                3 * (∑ m : Fin M, (hW m).itoIntegral
                  (fun s ω' ↦ σ s (sdePicardIter ℱ W P hW b σ X₀ k s ω') i m) t ω) ^ 2) ∂P :=
              integral_mono_ae hmem.integrable_sq (h12.add h3) (.of_forall hpw)
          _ = _ := by
              rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul,
                integral_const_mul, integral_const_mul]
      have hA_m : (t : ℝ) * ∫ p, (b p.1 (sdePicardIter ℱ W P hW b σ X₀ k p.1 p.2) i) ^ 2
            ∂((timeMeasure t).prod P) ≤
          (T : ℝ) * ∫ p, (b p.1 (sdePicardIter ℱ W P hW b σ X₀ k p.1 p.2) i) ^ 2
            ∂((timeMeasure T).prod P) :=
        mul_le_mul (NNReal.coe_le_coe.mpr ht) (hmono_tm (hbi_b i))
          (integral_nonneg fun _ ↦ sq_nonneg _) T.coe_nonneg
      have hM_m : ∑ m : Fin M, ∫ p, (σ p.1 (sdePicardIter ℱ W P hW b σ X₀ k p.1 p.2) i m) ^ 2
            ∂((timeMeasure t).prod P) ≤
          ∑ m : Fin M, ∫ p, (σ p.1 (sdePicardIter ℱ W P hW b σ X₀ k p.1 p.2) i m) ^ 2
            ∂((timeMeasure T).prod P) :=
        Finset.sum_le_sum fun m _ ↦ hmono_tm (hbi_σ i m)
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith
    refine hi_le.trans (Finset.single_le_sum
      (f := fun j ↦ 3 * (∫ ω, (X₀ ω j) ^ 2 ∂P) +
        3 * (T : ℝ) * (∫ p, (b p.1 (sdePicardIter ℱ W P hW b σ X₀ k p.1 p.2) j) ^ 2
          ∂((timeMeasure T).prod P)) +
        3 * (M : ℝ) * ∑ m : Fin M,
          ∫ p, (σ p.1 (sdePicardIter ℱ W P hW b σ X₀ k p.1 p.2) j m) ^ 2
            ∂((timeMeasure T).prod P))
      (fun j _ ↦ ?_) (Finset.mem_univ i))
    have h0 : 0 ≤ ∫ ω, (X₀ ω j) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : 0 ≤ ∫ p, (b p.1 (sdePicardIter ℱ W P hW b σ X₀ k p.1 p.2) j) ^ 2
        ∂((timeMeasure T).prod P) := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ m : Fin M, ∫ p, (σ p.1 (sdePicardIter ℱ W P hW b σ X₀ k p.1 p.2) j m) ^ 2
        ∂((timeMeasure T).prod P) :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    positivity

/-- Factorial `L²` contraction estimate for successive Picard differences on `[0, T]`:
$\sum_i \mathbb{E}\bigl[(X^{(k+1)}_i(t) - X^{(k)}_i(t))^2\bigr]
\le A_T \frac{(K_T\,t)^k}{k!}$. -/
theorem sdePicardIter_diff_L2_le (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hb_meas : Measurable (Function.uncurry b)) (hσ_meas : Measurable (Function.uncurry σ))
    (hgrowth : HasSDELinearGrowth b σ C) (hlip : HasSDELipschitz b σ D)
    (hX₀ : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P)
    (k : ℕ) {T t : ℝ≥0} (ht : t ≤ T) :
    ∑ i : Fin N, ∫ ω, (sdePicardIter ℱ W P hW b σ X₀ (k + 1) t ω i -
        sdePicardIter ℱ W P hW b σ X₀ k t ω i) ^ 2 ∂P ≤
      picardA P X₀ C M T * (picardK D M T * (t : ℝ)) ^ k / (k.factorial : ℝ) := by
  let X := sdePicardIter ℱ W P hW b σ X₀
  induction k generalizing t with
  | zero =>
    obtain ⟨hpred0, _, hL2_0⟩ := sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ 0
    obtain ⟨hbi_b, hbi_σ⟩ :=
      brownianIntegrable_drift_diff_of_L2 hb_meas hσ_meas hgrowth hpred0 hL2_0
    have hentry (i : Fin N) :
        ∫ ω, (X 1 t ω i - X 0 t ω i) ^ 2 ∂P ≤
          2 * (t : ℝ) * ∫ p, (b p.1 (X 0 p.1 p.2) i) ^ 2 ∂((timeMeasure t).prod P) +
          2 * (M : ℝ) * ∑ m : Fin M,
            ∫ p, (σ p.1 (X 0 p.1 p.2) i m) ^ 2 ∂((timeMeasure t).prod P) := by
      obtain ⟨hA_lp, hA_le⟩ := memLp_and_integral_sq_Ioc_le (hbi_b i) t
      obtain ⟨hM_lp, hM_le⟩ := memLp_and_integral_sq_sum_ito_le hW_cont (hbi_σ i) t
      have hdiff_eq (ω : Ω) : X 1 t ω i - X 0 t ω i =
          (∫ s in Set.Ioc 0 t, b s (X 0 s ω) i ∂nnvolume) +
            ∑ m : Fin M, (hW m).itoIntegral (fun s ω' ↦ σ s (X 0 s ω') i m) t ω := by
        dsimp only [X]; rw [sdePicardIter_succ, sdePicardIter_zero]; ring
      simp_rw [hdiff_eq]
      calc ∫ ω, ((∫ s in Set.Ioc 0 t, b s (X 0 s ω) i ∂nnvolume) +
              ∑ m : Fin M, (hW m).itoIntegral (fun s ω' ↦ σ s (X 0 s ω') i m) t ω) ^ 2 ∂P
          ≤ ∫ ω, (2 * (∫ s in Set.Ioc 0 t, b s (X 0 s ω) i ∂nnvolume) ^ 2 +
              2 * (∑ m : Fin M, (hW m).itoIntegral
                (fun s ω' ↦ σ s (X 0 s ω') i m) t ω) ^ 2) ∂P :=
            integral_mono_ae (hA_lp.add hM_lp).integrable_sq
              ((hA_lp.integrable_sq.const_mul 2).add (hM_lp.integrable_sq.const_mul 2))
              (.of_forall fun ω ↦ by
                set u := ∫ s in Set.Ioc 0 t, b s (X 0 s ω) i ∂nnvolume
                set v := ∑ m : Fin M, (hW m).itoIntegral (fun s ω' ↦ σ s (X 0 s ω') i m) t ω
                nlinarith [sq_nonneg (u - v)])
        _ = 2 * ∫ ω, (∫ s in Set.Ioc 0 t, b s (X 0 s ω) i ∂nnvolume) ^ 2 ∂P +
            2 * ∫ ω, (∑ m : Fin M, (hW m).itoIntegral
              (fun s ω' ↦ σ s (X 0 s ω') i m) t ω) ^ 2 ∂P := by
            rw [integral_add (hA_lp.integrable_sq.const_mul 2) (hM_lp.integrable_sq.const_mul 2),
              integral_const_mul, integral_const_mul]
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hA_le zero_le_two
            have := mul_le_mul_of_nonneg_left hM_le zero_le_two
            linarith
    have hb_sq (i : Fin N) : Integrable (fun p : ℝ≥0 × Ω ↦ (b p.1 (X 0 p.1 p.2) i) ^ 2)
        ((timeMeasure t).prod P) := ((hbi_b i).memLp_timeMeasure t).integrable_sq
    have hσ_sq (i : Fin N) (m : Fin M) :
        Integrable (fun p : ℝ≥0 × Ω ↦ (σ p.1 (X 0 p.1 p.2) i m) ^ 2) ((timeMeasure t).prod P) :=
      ((hbi_σ i m).memLp_timeMeasure t).integrable_sq
    have hdom_prod : Integrable (fun p : ℝ≥0 × Ω ↦ 2 * C ^ 2 * (1 + ∑ i : Fin N, (X₀ p.2 i) ^ 2))
        ((timeMeasure t).prod P) := by
      have hX0_prod (i : Fin N) : Integrable (fun p : ℝ≥0 × Ω ↦ (X₀ p.2 i) ^ 2)
          ((timeMeasure t).prod P) := ((hX₀ i).2.comp_snd (timeMeasure t)).integrable_sq
      exact ((integrable_const (1 : ℝ)).add
        (integrable_finsetSum Finset.univ fun i _ ↦ hX0_prod i)).const_mul _
    have hsum_b : ∑ i : Fin N, ∫ p, (b p.1 (X 0 p.1 p.2) i) ^ 2 ∂((timeMeasure t).prod P) =
        ∫ p, (∑ i : Fin N, (b p.1 (X 0 p.1 p.2) i) ^ 2) ∂((timeMeasure t).prod P) :=
      (integral_finsetSum Finset.univ fun i _ ↦ hb_sq i).symm
    have hsum_σ : ∑ i : Fin N, ∑ m : Fin M,
        ∫ p, (σ p.1 (X 0 p.1 p.2) i m) ^ 2 ∂((timeMeasure t).prod P) =
        ∫ p, (∑ i : Fin N, ∑ m : Fin M, (σ p.1 (X 0 p.1 p.2) i m) ^ 2)
          ∂((timeMeasure t).prod P) := by
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun m _ ↦ hσ_sq i m]
      exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum Finset.univ fun m _ ↦ hσ_sq i m).symm
    have hcomb : 2 * (t : ℝ) * (∑ i : Fin N, ∫ p, (b p.1 (X 0 p.1 p.2) i) ^ 2
            ∂((timeMeasure t).prod P)) +
          2 * (M : ℝ) * (∑ i : Fin N, ∑ m : Fin M,
            ∫ p, (σ p.1 (X 0 p.1 p.2) i m) ^ 2 ∂((timeMeasure t).prod P)) ≤
        2 * ((T : ℝ) + (M : ℝ)) *
          ∫ p, ((∑ i : Fin N, (b p.1 (X 0 p.1 p.2) i) ^ 2) +
            (∑ i : Fin N, ∑ m : Fin M, (σ p.1 (X 0 p.1 p.2) i m) ^ 2))
            ∂((timeMeasure t).prod P) := by
      rw [integral_add (integrable_finsetSum Finset.univ fun i _ ↦ hb_sq i)
        (integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun m _ ↦ hσ_sq i m), ← hsum_b, ← hsum_σ]
      have h1 : 0 ≤ ∑ i : Fin N, ∫ p, (b p.1 (X 0 p.1 p.2) i) ^ 2 ∂((timeMeasure t).prod P) :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have h2 : 0 ≤ ∑ i : Fin N, ∑ m : Fin M,
          ∫ p, (σ p.1 (X 0 p.1 p.2) i m) ^ 2 ∂((timeMeasure t).prod P) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith [T.coe_nonneg]
    have hgr_int : ∫ p, ((∑ i : Fin N, (b p.1 (X 0 p.1 p.2) i) ^ 2) +
            (∑ i : Fin N, ∑ m : Fin M, (σ p.1 (X 0 p.1 p.2) i m) ^ 2))
            ∂((timeMeasure t).prod P) ≤
          2 * C ^ 2 * (t : ℝ) * (1 + ∑ i : Fin N, ∫ ω, (X₀ ω i) ^ 2 ∂P) := by
      calc _ ≤ ∫ p, 2 * C ^ 2 * (1 + ∑ i : Fin N, (X₀ p.2 i) ^ 2) ∂((timeMeasure t).prod P) :=
            integral_mono_ae
              ((integrable_finsetSum Finset.univ fun i _ ↦ hb_sq i).add
                (integrable_finsetSum Finset.univ fun i _ ↦
                  integrable_finsetSum Finset.univ fun m _ ↦ hσ_sq i m))
              hdom_prod (.of_forall fun p ↦ hgrowth.sq_sum_le p.1 (X 0 p.1 p.2))
        _ = 2 * C ^ 2 * (t : ℝ) * (1 + ∑ i : Fin N, ∫ ω, (X₀ ω i) ^ 2 ∂P) := by
            rw [integral_prod _ hdom_prod]
            have hinner :
                ∫ ω, 2 * C ^ 2 * (1 + ∑ i : Fin N, (X₀ ω i) ^ 2) ∂P =
                  2 * C ^ 2 * (1 + ∑ i : Fin N, ∫ ω, (X₀ ω i) ^ 2 ∂P) := by
              rw [integral_const_mul, integral_add (integrable_const 1)
                  (integrable_finsetSum Finset.univ fun i _ ↦ (hX₀ i).2.integrable_sq),
                integral_const, probReal_univ, smul_eq_mul, mul_one,
                integral_finsetSum Finset.univ fun i _ ↦ (hX₀ i).2.integrable_sq]
            dsimp only
            rw [hinner, integral_const, smul_eq_mul, Measure.real, timeMeasure_univ,
              ENNReal.coe_toReal]
            ring
    calc ∑ i : Fin N, ∫ ω, (X 1 t ω i - X 0 t ω i) ^ 2 ∂P
        ≤ ∑ i : Fin N, (2 * (t : ℝ) * ∫ p, (b p.1 (X 0 p.1 p.2) i) ^ 2 ∂((timeMeasure t).prod P) +
            2 * (M : ℝ) * ∑ m : Fin M,
              ∫ p, (σ p.1 (X 0 p.1 p.2) i m) ^ 2 ∂((timeMeasure t).prod P)) :=
          Finset.sum_le_sum fun i _ ↦ hentry i
      _ = 2 * (t : ℝ) * (∑ i : Fin N, ∫ p, (b p.1 (X 0 p.1 p.2) i) ^ 2
              ∂((timeMeasure t).prod P)) +
          2 * (M : ℝ) * (∑ i : Fin N, ∑ m : Fin M,
              ∫ p, (σ p.1 (X 0 p.1 p.2) i m) ^ 2 ∂((timeMeasure t).prod P)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * ((T : ℝ) + (M : ℝ)) *
            (2 * C ^ 2 * (t : ℝ) * (1 + ∑ i : Fin N, ∫ ω, (X₀ ω i) ^ 2 ∂P)) :=
          hcomb.trans (mul_le_mul_of_nonneg_left hgr_int (by positivity))
      _ ≤ picardA P X₀ C M T * (picardK D M T * (t : ℝ)) ^ 0 / ((0 : ℕ).factorial : ℝ) := by
          simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, picardA_def]
          have h0 : 0 ≤ ∑ i : Fin N, ∫ ω, (X₀ ω i) ^ 2 ∂P :=
            Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
          have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
          have hnn : 0 ≤ 4 * C ^ 2 * ((T : ℝ) + (M : ℝ)) *
              (1 + ∑ i : Fin N, ∫ ω, (X₀ ω i) ^ 2 ∂P) := by positivity
          nlinarith
  | succ k ih =>
    obtain ⟨hpred_k, _, hL2_k⟩ := sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ k
    obtain ⟨hpred_k1, _, hL2_k1⟩ :=
      sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ (k + 1)
    obtain ⟨hbi_bk, hbi_σk⟩ :=
      brownianIntegrable_drift_diff_of_L2 hb_meas hσ_meas hgrowth hpred_k hL2_k
    obtain ⟨hbi_bk1, hbi_σk1⟩ :=
      brownianIntegrable_drift_diff_of_L2 hb_meas hσ_meas hgrowth hpred_k1 hL2_k1
    have hbi_db (i : Fin N) : BrownianIntegrable ℱ P
        (fun s ω ↦ b s (X (k + 1) s ω) i - b s (X k s ω) i) := (hbi_bk1 i).sub (hbi_bk i)
    have hbi_dσ (i : Fin N) (m : Fin M) : BrownianIntegrable ℱ P
        (fun s ω ↦ σ s (X (k + 1) s ω) i m - σ s (X k s ω) i m) := (hbi_σk1 i m).sub (hbi_σk i m)
    have hentry (i : Fin N) :
        ∫ ω, (X (k + 2) t ω i - X (k + 1) t ω i) ^ 2 ∂P ≤
          2 * (t : ℝ) * ∫ p, (b p.1 (X (k + 1) p.1 p.2) i - b p.1 (X k p.1 p.2) i) ^ 2
              ∂((timeMeasure t).prod P) +
          2 * (M : ℝ) * ∑ m : Fin M,
            ∫ p, (σ p.1 (X (k + 1) p.1 p.2) i m - σ p.1 (X k p.1 p.2) i m) ^ 2
              ∂((timeMeasure t).prod P) := by
      obtain ⟨hA_lp, hA_le⟩ := memLp_and_integral_sq_Ioc_le (hbi_db i) t
      obtain ⟨hM_lp, hM_le⟩ := memLp_and_integral_sq_sum_ito_le hW_cont (hbi_dσ i) t
      have hae : (fun ω ↦ X (k + 2) t ω i - X (k + 1) t ω i) =ᵐ[P] fun ω ↦
          (∫ s in Set.Ioc 0 t, (b s (X (k + 1) s ω) i - b s (X k s ω) i) ∂nnvolume) +
            ∑ m : Fin M, (hW m).itoIntegral
              (fun s ω' ↦ σ s (X (k + 1) s ω') i m - σ s (X k s ω') i m) t ω := by
        filter_upwards [ae_integrableOn_and_continuous_Ioc (hbi_bk1 i),
          ae_integrableOn_and_continuous_Ioc (hbi_bk i),
          ae_all_iff.mpr fun m : Fin M ↦ ((hW m).itoIntegral_sub_indist (hW_cont m)
            (hbi_σk1 i m) (hbi_σk i m)).ae_eq_eval t] with ω h1 h2 h3
        rw [show X (k + 2) t ω i = X₀ ω i +
            (∫ s in Set.Ioc 0 t, b s (X (k + 1) s ω) i ∂nnvolume) +
            ∑ m : Fin M, (hW m).itoIntegral (fun s ω' ↦ σ s (X (k + 1) s ω') i m) t ω from rfl,
          show X (k + 1) t ω i = X₀ ω i +
            (∫ s in Set.Ioc 0 t, b s (X k s ω) i ∂nnvolume) +
            ∑ m : Fin M, (hW m).itoIntegral (fun s ω' ↦ σ s (X k s ω') i m) t ω from rfl,
          integral_sub (h1.1 t) (h2.1 t)]
        have hsum : ∑ m : Fin M, (hW m).itoIntegral
              (fun s ω' ↦ σ s (X (k + 1) s ω') i m - σ s (X k s ω') i m) t ω =
            (∑ m : Fin M, (hW m).itoIntegral (fun s ω' ↦ σ s (X (k + 1) s ω') i m) t ω) -
            (∑ m : Fin M, (hW m).itoIntegral (fun s ω' ↦ σ s (X k s ω') i m) t ω) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ h3 m
        rw [hsum]; ring
      have heq_int : ∫ ω, (X (k + 2) t ω i - X (k + 1) t ω i) ^ 2 ∂P =
          ∫ ω, ((∫ s in Set.Ioc 0 t, (b s (X (k + 1) s ω) i - b s (X k s ω) i) ∂nnvolume) +
            ∑ m : Fin M, (hW m).itoIntegral
              (fun s ω' ↦ σ s (X (k + 1) s ω') i m - σ s (X k s ω') i m) t ω) ^ 2 ∂P :=
        integral_congr_ae (hae.mono fun _ hω ↦ congrArg (· ^ 2) hω)
      refine heq_int.trans_le ?_
      calc ∫ ω, ((∫ s in Set.Ioc 0 t, (b s (X (k + 1) s ω) i - b s (X k s ω) i) ∂nnvolume) +
                ∑ m : Fin M, (hW m).itoIntegral
                  (fun s ω' ↦ σ s (X (k + 1) s ω') i m - σ s (X k s ω') i m) t ω) ^ 2 ∂P
            ≤ ∫ ω, (2 * (∫ s in Set.Ioc 0 t,
                  (b s (X (k + 1) s ω) i - b s (X k s ω) i) ∂nnvolume) ^ 2 +
                2 * (∑ m : Fin M, (hW m).itoIntegral
                  (fun s ω' ↦ σ s (X (k + 1) s ω') i m - σ s (X k s ω') i m) t ω) ^ 2) ∂P :=
              integral_mono_ae (hA_lp.add hM_lp).integrable_sq
                ((hA_lp.integrable_sq.const_mul 2).add (hM_lp.integrable_sq.const_mul 2))
                (.of_forall fun ω ↦ by
                  set u := ∫ s in Set.Ioc 0 t, (b s (X (k + 1) s ω) i - b s (X k s ω) i) ∂nnvolume
                  set v := ∑ m : Fin M, (hW m).itoIntegral
                    (fun s ω' ↦ σ s (X (k + 1) s ω') i m - σ s (X k s ω') i m) t ω
                  nlinarith [sq_nonneg (u - v)])
          _ = 2 * ∫ ω, (∫ s in Set.Ioc 0 t,
                  (b s (X (k + 1) s ω) i - b s (X k s ω) i) ∂nnvolume) ^ 2 ∂P +
              2 * ∫ ω, (∑ m : Fin M, (hW m).itoIntegral
                  (fun s ω' ↦ σ s (X (k + 1) s ω') i m - σ s (X k s ω') i m) t ω) ^ 2 ∂P := by
              rw [integral_add (hA_lp.integrable_sq.const_mul 2) (hM_lp.integrable_sq.const_mul 2),
                integral_const_mul, integral_const_mul]
          _ ≤ 2 * (t : ℝ) * ∫ p, (b p.1 (X (k + 1) p.1 p.2) i - b p.1 (X k p.1 p.2) i) ^ 2
                ∂((timeMeasure t).prod P) +
              2 * (M : ℝ) * ∑ m : Fin M,
                ∫ p, (σ p.1 (X (k + 1) p.1 p.2) i m - σ p.1 (X k p.1 p.2) i m) ^ 2
                  ∂((timeMeasure t).prod P) := by
              have := mul_le_mul_of_nonneg_left hA_le zero_le_two
              have := mul_le_mul_of_nonneg_left hM_le zero_le_two
              linarith
    have hdb_sq (i : Fin N) : Integrable (fun p : ℝ≥0 × Ω ↦
        (b p.1 (X (k + 1) p.1 p.2) i - b p.1 (X k p.1 p.2) i) ^ 2) ((timeMeasure t).prod P) :=
      ((hbi_db i).memLp_timeMeasure t).integrable_sq
    have hdσ_sq (i : Fin N) (m : Fin M) : Integrable (fun p : ℝ≥0 × Ω ↦
        (σ p.1 (X (k + 1) p.1 p.2) i m - σ p.1 (X k p.1 p.2) i m) ^ 2) ((timeMeasure t).prod P) :=
      ((hbi_dσ i m).memLp_timeMeasure t).integrable_sq
    have hbi_dx (i : Fin N) : BrownianIntegrable ℱ P
        (fun s ω ↦ X (k + 1) s ω i - X k s ω i) :=
      (brownianIntegrable_of_uniform_L2 (hpred_k1 i) fun U ↦ by
        obtain ⟨B, hB⟩ := hL2_k1 U; exact ⟨B, fun s hs ↦ hB s hs i⟩).sub
      (brownianIntegrable_of_uniform_L2 (hpred_k i) fun U ↦ by
        obtain ⟨B, hB⟩ := hL2_k U; exact ⟨B, fun s hs ↦ hB s hs i⟩)
    have hdx_prod : Integrable (fun p : ℝ≥0 × Ω ↦
        ∑ i : Fin N, (X (k + 1) p.1 p.2 i - X k p.1 p.2 i) ^ 2) ((timeMeasure t).prod P) :=
      integrable_finsetSum Finset.univ fun i _ ↦ ((hbi_dx i).memLp_timeMeasure t).integrable_sq
    have hstep1 : ∑ i : Fin N, ∫ ω, (X (k + 2) t ω i - X (k + 1) t ω i) ^ 2 ∂P ≤
        picardK D M T * ∫ p, (∑ i : Fin N, (X (k + 1) p.1 p.2 i - X k p.1 p.2 i) ^ 2)
          ∂((timeMeasure t).prod P) := by
      have hsb : ∑ i : Fin N, ∫ p, (b p.1 (X (k + 1) p.1 p.2) i - b p.1 (X k p.1 p.2) i) ^ 2
            ∂((timeMeasure t).prod P) =
          ∫ p, (∑ i : Fin N, (b p.1 (X (k + 1) p.1 p.2) i - b p.1 (X k p.1 p.2) i) ^ 2)
            ∂((timeMeasure t).prod P) :=
        (integral_finsetSum Finset.univ fun i _ ↦ hdb_sq i).symm
      have hsσ : ∑ i : Fin N, ∑ m : Fin M,
            ∫ p, (σ p.1 (X (k + 1) p.1 p.2) i m - σ p.1 (X k p.1 p.2) i m) ^ 2
              ∂((timeMeasure t).prod P) =
          ∫ p, (∑ i : Fin N, ∑ m : Fin M,
              (σ p.1 (X (k + 1) p.1 p.2) i m - σ p.1 (X k p.1 p.2) i m) ^ 2)
            ∂((timeMeasure t).prod P) := by
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun m _ ↦ hdσ_sq i m]
        exact Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum Finset.univ fun m _ ↦ hdσ_sq i m).symm
      have hlip_int : ∫ p,
              ((∑ i : Fin N, (b p.1 (X (k + 1) p.1 p.2) i - b p.1 (X k p.1 p.2) i) ^ 2) +
                (∑ i : Fin N, ∑ m : Fin M,
                  (σ p.1 (X (k + 1) p.1 p.2) i m - σ p.1 (X k p.1 p.2) i m) ^ 2))
              ∂((timeMeasure t).prod P) ≤
            D ^ 2 * ∫ p, (∑ i : Fin N, (X (k + 1) p.1 p.2 i - X k p.1 p.2 i) ^ 2)
              ∂((timeMeasure t).prod P) := by
        rw [← integral_const_mul]
        exact integral_mono_ae
          ((integrable_finsetSum Finset.univ fun i _ ↦ hdb_sq i).add
            (integrable_finsetSum Finset.univ fun i _ ↦
              integrable_finsetSum Finset.univ fun m _ ↦ hdσ_sq i m))
          (hdx_prod.const_mul (D ^ 2))
          (.of_forall fun p ↦ hlip.sq_sum_le p.1 (X k p.1 p.2) (X (k + 1) p.1 p.2))
      have h1 : 0 ≤ ∑ i : Fin N, ∫ p, (b p.1 (X (k + 1) p.1 p.2) i - b p.1 (X k p.1 p.2) i) ^ 2
          ∂((timeMeasure t).prod P) :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have h2 : 0 ≤ ∑ i : Fin N, ∑ m : Fin M,
          ∫ p, (σ p.1 (X (k + 1) p.1 p.2) i m - σ p.1 (X k p.1 p.2) i m) ^ 2
            ∂((timeMeasure t).prod P) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hentry i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
      rw [integral_add (integrable_finsetSum Finset.univ fun i _ ↦ hdb_sq i)
        (integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun m _ ↦ hdσ_sq i m), ← hsb, ← hsσ] at hlip_int
      have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hmul := mul_le_mul_of_nonneg_left hlip_int
        (by positivity : (0 : ℝ) ≤ 2 * ((T : ℝ) + (M : ℝ)))
      rw [picardK_def]; nlinarith [T.coe_nonneg]
    have hdom : Integrable (fun s : ℝ≥0 ↦
        picardA P X₀ C M T * (picardK D M T * (s : ℝ)) ^ k / (k.factorial : ℝ))
        (timeMeasure t) := by
      have hcont : Continuous (fun s : ℝ≥0 ↦
          picardA P X₀ C M T * (picardK D M T * (s : ℝ)) ^ k / (k.factorial : ℝ)) := by fun_prop
      rw [timeMeasure_eq_nnvolume_restrict]
      exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hprod_le : ∫ p, (∑ i : Fin N, (X (k + 1) p.1 p.2 i - X k p.1 p.2 i) ^ 2)
          ∂((timeMeasure t).prod P) ≤
        picardA P X₀ C M T * (picardK D M T) ^ k *
          ((t : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) / (k.factorial : ℝ) := by
      rw [integral_prod _ hdx_prod]
      calc ∫ s, (∫ ω, (∑ i : Fin N, (X (k + 1) s ω i - X k s ω i) ^ 2) ∂P) ∂(timeMeasure t)
          ≤ ∫ s, (picardA P X₀ C M T * (picardK D M T * (s : ℝ)) ^ k / (k.factorial : ℝ))
              ∂(timeMeasure t) := by
            refine integral_mono_ae hdx_prod.integral_prod_left hdom ?_
            rw [timeMeasure_eq_nnvolume_restrict]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            obtain ⟨_, _, hL2_k1⟩ :=
              sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ (k + 1)
            obtain ⟨_, _, hL2_k⟩ :=
              sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ k
            obtain ⟨_, hB1⟩ := hL2_k1 T
            obtain ⟨_, hB0⟩ := hL2_k T
            have hsub_sq (i : Fin N) : Integrable (fun ω ↦
                (sdePicardIter ℱ W P hW b σ X₀ (k + 1) s ω i -
                  sdePicardIter ℱ W P hW b σ X₀ k s ω i) ^ 2) P :=
              ((hB1 s (hs.2.trans ht) i).1.sub (hB0 s (hs.2.trans ht) i).1).integrable_sq
            dsimp only [X]
            rw [integral_finsetSum Finset.univ fun i _ ↦ hsub_sq i]
            exact ih (hs.2.trans ht)
        _ = (picardA P X₀ C M T * (picardK D M T) ^ k / (k.factorial : ℝ)) *
              ∫ s in Set.Ioc 0 t, (s : ℝ) ^ k ∂nnvolume := by
            rw [← integral_const_mul]; simp only [timeMeasure_eq_nnvolume_restrict]
            refine integral_congr_ae (.of_forall fun s ↦ ?_); dsimp only; rw [mul_pow]; ring
        _ = _ := by rw [setIntegral_Ioc_coe_pow_nnvolume t k]; ring
    calc ∑ i : Fin N, ∫ ω, (X (k + 2) t ω i - X (k + 1) t ω i) ^ 2 ∂P
        ≤ picardK D M T * (picardA P X₀ C M T * (picardK D M T) ^ k *
            ((t : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) / (k.factorial : ℝ)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hprod_le (picardK_nonneg D M T))
      _ = picardA P X₀ C M T * (picardK D M T * (t : ℝ)) ^ (k + 1) /
            (((k + 1).factorial : ℕ) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
          have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
          field_simp; ring

/-- Almost sure uniform convergence of the Picard iterates on every compact horizon `[0, T]`. -/
theorem ae_tendstoUniformlyOn_sdePicardIter
    (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hb_meas : Measurable (Function.uncurry b)) (hσ_meas : Measurable (Function.uncurry σ))
    (hgrowth : HasSDELinearGrowth b σ C) (hlip : HasSDELipschitz b σ D)
    (hX₀ : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P)
    (T : ℝ≥0) (i : Fin N) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun k t ↦ sdePicardIter ℱ W P hW b σ X₀ k t ω i)
      (fun t ↦ limUnder atTop fun k ↦ sdePicardIter ℱ W P hW b σ X₀ k t ω i)
      atTop (Set.Icc 0 T) := by
  let X := sdePicardIter ℱ W P hW b σ X₀
  let Csup : ℝ := (2 * (T : ℝ) + 8 * (M : ℝ)) * D ^ 2 * picardA P X₀ C M T * (T : ℝ)
  have hCsup_nn : 0 ≤ Csup := by have := picardA_nonneg P X₀ C M T; positivity
  have hdom_k (k : ℕ) : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T,
      |X (k + 2) t ω i - X (k + 1) t ω i| ≤ sdePicardSupBound (hW := hW) b σ X₀ T k i ω := by
    obtain ⟨hpred_k, hcont_k, hL2_k⟩ :=
      sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ k
    obtain ⟨hpred_k1, hcont_k1, hL2_k1⟩ :=
      sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ (k + 1)
    obtain ⟨_, hcont_k2, _⟩ :=
      sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ (k + 2)
    obtain ⟨hbi_bk, hbi_σk⟩ :=
      brownianIntegrable_drift_diff_of_L2 hb_meas hσ_meas hgrowth hpred_k hL2_k
    obtain ⟨hbi_bk1, hbi_σk1⟩ :=
      brownianIntegrable_drift_diff_of_L2 hb_meas hσ_meas hgrowth hpred_k1 hL2_k1
    have hbi_db := (hbi_bk1 i).sub (hbi_bk i)
    have hbi_dσ (m : Fin M) := (hbi_σk1 i m).sub (hbi_σk i m)
    have hcont_rhs : ∀ᵐ ω ∂P, Continuous (fun t ↦
        (∫ s in Set.Ioc 0 t, (b s (X (k + 1) s ω) i - b s (X k s ω) i) ∂nnvolume) +
        ∑ m : Fin M, (hW m).itoIntegral
          (fun s ω' ↦ σ s (X (k + 1) s ω') i m - σ s (X k s ω') i m) t ω) := by
      filter_upwards [ae_integrableOn_and_continuous_Ioc hbi_db,
        ae_all_iff.mpr fun m : Fin M ↦ (hW m).ae_continuous_itoIntegral (hW_cont m) (hbi_dσ m)]
        with ω h1 h2
      have hs : Continuous (fun t ↦ ∑ m : Fin M, (hW m).itoIntegral
          (fun s ω' ↦ σ s (X (k + 1) s ω') i m - σ s (X k s ω') i m) t ω) := by fun_prop
      exact h1.2.add hs
    have hind : (fun t ω ↦ X (k + 2) t ω i - X (k + 1) t ω i) ≡ᵐ[P] fun t ω ↦
        (∫ s in Set.Ioc 0 t, (b s (X (k + 1) s ω) i - b s (X k s ω) i) ∂nnvolume) +
        ∑ m : Fin M, (hW m).itoIntegral
          (fun s ω' ↦ σ s (X (k + 1) s ω') i m - σ s (X k s ω') i m) t ω := by
      refine (indist_iff_forall_ae_eq
        (by filter_upwards [hcont_k2 i, hcont_k1 i] with ω h1 h2; exact h1.sub h2) hcont_rhs).mpr
        fun t ↦ ?_
      filter_upwards [ae_integrableOn_and_continuous_Ioc (hbi_bk1 i),
        ae_integrableOn_and_continuous_Ioc (hbi_bk i),
        ae_all_iff.mpr fun m : Fin M ↦ ((hW m).itoIntegral_sub_indist (hW_cont m)
          (hbi_σk1 i m) (hbi_σk i m)).ae_eq_eval t] with ω h1 h2 h3
      rw [show X (k + 2) t ω i = X₀ ω i +
          (∫ s in Set.Ioc 0 t, b s (X (k + 1) s ω) i ∂nnvolume) +
          ∑ m : Fin M, (hW m).itoIntegral (fun s ω' ↦ σ s (X (k + 1) s ω') i m) t ω from rfl,
        show X (k + 1) t ω i = X₀ ω i +
          (∫ s in Set.Ioc 0 t, b s (X k s ω) i ∂nnvolume) +
          ∑ m : Fin M, (hW m).itoIntegral (fun s ω' ↦ σ s (X k s ω') i m) t ω from rfl,
        integral_sub (h1.1 t) (h2.1 t)]
      have hs : ∑ m : Fin M, (hW m).itoIntegral
            (fun s ω' ↦ σ s (X (k + 1) s ω') i m - σ s (X k s ω') i m) t ω =
          (∑ m : Fin M, (hW m).itoIntegral (fun s ω' ↦ σ s (X (k + 1) s ω') i m) t ω) -
          (∑ m : Fin M, (hW m).itoIntegral (fun s ω' ↦ σ s (X k s ω') i m) t ω) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ h3 m
      rw [hs]; ring
    filter_upwards [hind, ae_integrableOn_and_continuous_Ioc hbi_db,
      ae_all_iff.mpr fun m : Fin M ↦ (hW m).ae_continuous_itoIntegral (hW_cont m) (hbi_dσ m)]
      with ω heq hdb hcont
    intro t ht
    rw [heq t, sdePicardSupBound_def]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have hle1 : |∫ s in Set.Ioc 0 t, (b s (X (k + 1) s ω) i - b s (X k s ω) i) ∂nnvolume| ≤
          ∫ s in Set.Ioc 0 t, |b s (X (k + 1) s ω) i - b s (X k s ω) i| ∂nnvolume := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun s ↦ b s (X (k + 1) s ω) i - b s (X k s ω) i)
      exact hle1.trans (setIntegral_mono_set (hdb.1 T).abs (.of_forall fun _ ↦ abs_nonneg _)
        (.of_forall (Set.Ioc_subset_Ioc_right ht.2)))
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      have hbdd_m : BddAbove ((fun u ↦ |(hW m).itoIntegral (fun s ω' ↦
          σ s (X (k + 1) s ω') i m - σ s (X k s ω') i m) u ω|) '' Set.Icc 0 T) :=
        (isCompact_Icc.image (hcont m).abs).bddAbove
      exact le_csSup hbdd_m ⟨t, ht, rfl⟩
  have hL2_sup (k : ℕ) : MemLp (sdePicardSupBound (hW := hW) b σ X₀ T k i) 2 P ∧
      ∫ ω, (sdePicardSupBound (hW := hW) b σ X₀ T k i ω) ^ 2 ∂P ≤
        Csup * ((picardK D M T * (T : ℝ)) ^ k / (k.factorial : ℝ)) := by
    obtain ⟨hpred_k, _, hL2_k⟩ :=
      sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ k
    obtain ⟨hpred_k1, _, hL2_k1⟩ :=
      sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ (k + 1)
    obtain ⟨hbi_bk, hbi_σk⟩ :=
      brownianIntegrable_drift_diff_of_L2 hb_meas hσ_meas hgrowth hpred_k hL2_k
    obtain ⟨hbi_bk1, hbi_σk1⟩ :=
      brownianIntegrable_drift_diff_of_L2 hb_meas hσ_meas hgrowth hpred_k1 hL2_k1
    have hbi_db := (hbi_bk1 i).sub (hbi_bk i)
    have hbi_dσ (m : Fin M) := (hbi_σk1 i m).sub (hbi_σk i m)
    obtain ⟨hD_lp, hD_le⟩ := memLp_and_integral_sq_Ioc_abs_le hbi_db T
    have hM_lp (m : Fin M) := (hW m).memLp_sSup_abs_itoIntegral (hW_cont m) (hbi_dσ m) T
    have hM_le (m : Fin M) := (hW m).integral_sq_sSup_abs_itoIntegral_le (hW_cont m) (hbi_dσ m) T
    have hsum_lp : MemLp (sdePicardSupBound (hW := hW) b σ X₀ T k i) 2 P :=
      hD_lp.add (memLp_finsetSum Finset.univ fun m _ ↦ hM_lp m)
    refine ⟨hsum_lp, ?_⟩
    have hbi_dx (j : Fin N) : BrownianIntegrable ℱ P (fun s ω ↦ X (k + 1) s ω j - X k s ω j) :=
      (brownianIntegrable_of_uniform_L2 (hpred_k1 j) fun U ↦ by
        obtain ⟨B, hB⟩ := hL2_k1 U; exact ⟨B, fun s hs ↦ hB s hs j⟩).sub
      (brownianIntegrable_of_uniform_L2 (hpred_k j) fun U ↦ by
        obtain ⟨B, hB⟩ := hL2_k U; exact ⟨B, fun s hs ↦ hB s hs j⟩)
    have hdx_prod : Integrable (fun p : ℝ≥0 × Ω ↦
        ∑ j : Fin N, (X (k + 1) p.1 p.2 j - X k p.1 p.2 j) ^ 2) ((timeMeasure T).prod P) :=
      integrable_finsetSum Finset.univ fun j _ ↦ ((hbi_dx j).memLp_timeMeasure T).integrable_sq
    have hdb_sq : Integrable (fun p : ℝ≥0 × Ω ↦
        (b p.1 (X (k + 1) p.1 p.2) i - b p.1 (X k p.1 p.2) i) ^ 2) ((timeMeasure T).prod P) :=
      (hbi_db.memLp_timeMeasure T).integrable_sq
    have hdσ_sq (m : Fin M) : Integrable (fun p : ℝ≥0 × Ω ↦
        (σ p.1 (X (k + 1) p.1 p.2) i m - σ p.1 (X k p.1 p.2) i m) ^ 2) ((timeMeasure T).prod P) :=
      ((hbi_dσ m).memLp_timeMeasure T).integrable_sq
    have hlip_i : ∫ p, (b p.1 (X (k + 1) p.1 p.2) i - b p.1 (X k p.1 p.2) i) ^ 2
            ∂((timeMeasure T).prod P) +
          ∑ m : Fin M, ∫ p, (σ p.1 (X (k + 1) p.1 p.2) i m - σ p.1 (X k p.1 p.2) i m) ^ 2
            ∂((timeMeasure T).prod P) ≤
        D ^ 2 * ∫ p, (∑ j : Fin N, (X (k + 1) p.1 p.2 j - X k p.1 p.2 j) ^ 2)
          ∂((timeMeasure T).prod P) := by
      rw [← integral_finsetSum Finset.univ fun m _ ↦ hdσ_sq m,
        ← integral_add hdb_sq (integrable_finsetSum Finset.univ fun m _ ↦ hdσ_sq m),
        ← integral_const_mul]
      refine integral_mono_ae (hdb_sq.add (integrable_finsetSum Finset.univ fun m _ ↦ hdσ_sq m))
        (hdx_prod.const_mul (D ^ 2)) (.of_forall fun p ↦ ?_)
      have h1 : (b p.1 (X (k + 1) p.1 p.2) i - b p.1 (X k p.1 p.2) i) ^ 2 ≤
          ∑ j : Fin N, (b p.1 (X (k + 1) p.1 p.2) j - b p.1 (X k p.1 p.2) j) ^ 2 :=
        Finset.single_le_sum
          (f := fun j ↦ (b p.1 (X (k + 1) p.1 p.2) j - b p.1 (X k p.1 p.2) j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have h2 : ∑ m : Fin M, (σ p.1 (X (k + 1) p.1 p.2) i m - σ p.1 (X k p.1 p.2) i m) ^ 2 ≤
          ∑ j : Fin N, ∑ m : Fin M,
            (σ p.1 (X (k + 1) p.1 p.2) j m - σ p.1 (X k p.1 p.2) j m) ^ 2 :=
        Finset.single_le_sum
          (f := fun j ↦ ∑ m : Fin M, (σ p.1 (X (k + 1) p.1 p.2) j m - σ p.1 (X k p.1 p.2) j m) ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      linarith [hlip.sq_sum_le p.1 (X k p.1 p.2) (X (k + 1) p.1 p.2)]
    have hdx_bound : ∫ p, (∑ j : Fin N, (X (k + 1) p.1 p.2 j - X k p.1 p.2 j) ^ 2)
          ∂((timeMeasure T).prod P) ≤
        picardA P X₀ C M T * (T : ℝ) * ((picardK D M T * (T : ℝ)) ^ k / (k.factorial : ℝ)) := by
      rw [integral_prod _ hdx_prod]
      have hdom : Integrable (fun s : ℝ≥0 ↦
          picardA P X₀ C M T * (picardK D M T * (s : ℝ)) ^ k / (k.factorial : ℝ))
          (timeMeasure T) := by
        have hc : Continuous (fun s : ℝ≥0 ↦
            picardA P X₀ C M T * (picardK D M T * (s : ℝ)) ^ k / (k.factorial : ℝ)) := by fun_prop
        rw [timeMeasure_eq_nnvolume_restrict]
        exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      calc ∫ s, (∫ ω, (∑ j : Fin N, (X (k + 1) s ω j - X k s ω j) ^ 2) ∂P) ∂(timeMeasure T)
          ≤ ∫ s, (picardA P X₀ C M T * (picardK D M T * (s : ℝ)) ^ k / (k.factorial : ℝ))
              ∂(timeMeasure T) := by
            refine integral_mono_ae hdx_prod.integral_prod_left hdom ?_
            rw [timeMeasure_eq_nnvolume_restrict]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            obtain ⟨_, hB1⟩ := hL2_k1 T; obtain ⟨_, hB0⟩ := hL2_k T
            have hsub_sq (j : Fin N) : Integrable (fun ω ↦
                (sdePicardIter ℱ W P hW b σ X₀ (k + 1) s ω j -
                  sdePicardIter ℱ W P hW b σ X₀ k s ω j) ^ 2) P :=
              ((hB1 s hs.2 j).1.sub (hB0 s hs.2 j).1).integrable_sq
            dsimp only [X]
            rw [integral_finsetSum Finset.univ fun j _ ↦ hsub_sq j]
            exact sdePicardIter_diff_L2_le (hW := hW) hW_cont hb_meas hσ_meas hgrowth hlip hX₀ k
              hs.2
        _ = (picardA P X₀ C M T * (picardK D M T) ^ k / (k.factorial : ℝ)) *
              ∫ s in Set.Ioc 0 T, (s : ℝ) ^ k ∂nnvolume := by
            rw [← integral_const_mul]; simp only [timeMeasure_eq_nnvolume_restrict]
            refine integral_congr_ae (.of_forall fun s ↦ ?_); dsimp only; rw [mul_pow]; ring
        _ = picardA P X₀ C M T * (T : ℝ) * ((picardK D M T * (T : ℝ)) ^ k /
              (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))) := by
            rw [setIntegral_Ioc_coe_pow_nnvolume T k, mul_pow, pow_succ]; ring
        _ ≤ picardA P X₀ C M T * (T : ℝ) * ((picardK D M T * (T : ℝ)) ^ k / (k.factorial : ℝ)) := by
            have hA := picardA_nonneg P X₀ C M T
            have hK := picardK_nonneg D M T
            have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
            have hden : (k.factorial : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
              nlinarith [show (0 : ℝ) < (k.factorial : ℝ) by positivity]
            gcongr
    let gD (ω : Ω) : ℝ := ∫ s in Set.Ioc 0 T, |b s (X (k + 1) s ω) i - b s (X k s ω) i| ∂nnvolume
    let gM (m : Fin M) (ω : Ω) : ℝ := sSup ((fun u ↦
      |(hW m).itoIntegral (fun s ω' ↦
        σ s (X (k + 1) s ω') i m - σ s (X k s ω') i m) u ω|) '' Set.Icc 0 T)
    have hpw (ω : Ω) : (sdePicardSupBound (hW := hW) b σ X₀ T k i ω) ^ 2 ≤
        2 * (gD ω) ^ 2 + 2 * (M : ℝ) * ∑ m : Fin M, (gM m ω) ^ 2 := by
      rw [sdePicardSupBound_def]
      have h1 : (gD ω + ∑ m : Fin M, gM m ω) ^ 2 ≤
          2 * (gD ω) ^ 2 + 2 * (∑ m : Fin M, gM m ω) ^ 2 := by
        nlinarith [sq_nonneg (gD ω - ∑ m : Fin M, gM m ω)]
      have h2 := sq_finset_sum_le_card_mul_sum_sq Finset.univ (fun m : Fin M ↦ gM m ω)
      simp only [Finset.card_univ, Fintype.card_fin] at h2
      dsimp only [gD, gM, X] at h1 h2 ⊢
      nlinarith
    have hsq_b_nn : 0 ≤ ∫ p, (b p.1 (X (k + 1) p.1 p.2) i - b p.1 (X k p.1 p.2) i) ^ 2
        ∂((timeMeasure T).prod P) := integral_nonneg fun _ ↦ sq_nonneg _
    have hsq_σ_nn : 0 ≤ ∑ m : Fin M, ∫ p,
        (σ p.1 (X (k + 1) p.1 p.2) i m - σ p.1 (X k p.1 p.2) i m) ^ 2
          ∂((timeMeasure T).prod P) :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hstep_sup : ∫ ω, (sdePicardSupBound (hW := hW) b σ X₀ T k i ω) ^ 2 ∂P ≤
        (2 * (T : ℝ) + 8 * (M : ℝ)) *
          (∫ p, (b p.1 (X (k + 1) p.1 p.2) i - b p.1 (X k p.1 p.2) i) ^ 2
              ∂((timeMeasure T).prod P) +
            ∑ m : Fin M, ∫ p, (σ p.1 (X (k + 1) p.1 p.2) i m - σ p.1 (X k p.1 p.2) i m) ^ 2
              ∂((timeMeasure T).prod P)) := by
      have h1 : ∫ ω, (sdePicardSupBound (hW := hW) b σ X₀ T k i ω) ^ 2 ∂P ≤
          2 * ∫ ω, (gD ω) ^ 2 ∂P + 2 * (M : ℝ) * ∑ m : Fin M, ∫ ω, (gM m ω) ^ 2 ∂P := by
        have hD_lp' : MemLp gD 2 P := hD_lp
        have hgM_sq (m : Fin M) : Integrable (fun ω ↦ (gM m ω) ^ 2) P := (hM_lp m).integrable_sq
        have hM_int : Integrable (fun ω ↦ 2 * (M : ℝ) * ∑ m : Fin M, (gM m ω) ^ 2) P :=
          (integrable_finsetSum Finset.univ fun m _ ↦ hgM_sq m).const_mul _
        calc ∫ ω, (sdePicardSupBound (hW := hW) b σ X₀ T k i ω) ^ 2 ∂P
            ≤ ∫ ω, (2 * (gD ω) ^ 2 + 2 * (M : ℝ) * ∑ m : Fin M, (gM m ω) ^ 2) ∂P :=
              integral_mono_ae hsum_lp.integrable_sq
                ((hD_lp'.integrable_sq.const_mul 2).add hM_int) (.of_forall hpw)
          _ = _ := by
              rw [integral_add (hD_lp'.integrable_sq.const_mul 2) hM_int,
                integral_const_mul, integral_const_mul,
                integral_finsetSum Finset.univ fun m _ ↦ hgM_sq m]
      have hM_sum : ∑ m : Fin M, ∫ ω, (gM m ω) ^ 2 ∂P ≤
          4 * ∑ m : Fin M, ∫ p, (σ p.1 (X (k + 1) p.1 p.2) i m - σ p.1 (X k p.1 p.2) i m) ^ 2
            ∂((timeMeasure T).prod P) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ ↦ hM_le m
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hD2 : 2 * ∫ ω, (gD ω) ^ 2 ∂P ≤ 2 * ((T : ℝ) * ∫ p,
          (b p.1 (X (k + 1) p.1 p.2) i - b p.1 (X k p.1 p.2) i) ^ 2 ∂((timeMeasure T).prod P)) :=
        mul_le_mul_of_nonneg_left hD_le zero_le_two
      have hM2 : 2 * (M : ℝ) * ∑ m : Fin M, ∫ ω, (gM m ω) ^ 2 ∂P ≤
          2 * (M : ℝ) * (4 * ∑ m : Fin M, ∫ p,
            (σ p.1 (X (k + 1) p.1 p.2) i m - σ p.1 (X k p.1 p.2) i m) ^ 2
              ∂((timeMeasure T).prod P)) :=
        mul_le_mul_of_nonneg_left hM_sum (by positivity)
      nlinarith [T.coe_nonneg]
    have hmul1 := hstep_sup.trans (mul_le_mul_of_nonneg_left hlip_i (by positivity))
    have hmul2 := hmul1.trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdx_bound (sq_nonneg D)) (by positivity))
    simpa only [Csup, mul_assoc] using hmul2
  have hsum_ae : ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ sdePicardSupBound (hW := hW) b σ X₀ T k i ω) := by
    have hL1 (k : ℕ) : ∫ ω, sdePicardSupBound (hW := hW) b σ X₀ T k i ω ∂P ≤
        Real.sqrt Csup *
          ((Real.sqrt (picardK D M T * (T : ℝ))) ^ k / Real.sqrt (k.factorial : ℝ)) := by
      have hlp := (hL2_sup k).1
      have hcs : ∫ ω, |sdePicardSupBound (hW := hW) b σ X₀ T k i ω| ∂P ≤
          Real.sqrt (∫ ω, (sdePicardSupBound (hW := hW) b σ X₀ T k i ω) ^ 2 ∂P) := by
        have h1 := eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) one_le_two (μ := P)
          (f := sdePicardSupBound (hW := hW) b σ X₀ T k i)
        have h1eq : ∫ ω, |sdePicardSupBound (hW := hW) b σ X₀ T k i ω| ∂P =
            (eLpNorm (sdePicardSupBound (hW := hW) b σ X₀ T k i) 1 P).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm hlp.aestronglyMeasurable,
            ← integral_norm_eq_lintegral_eNorm hlp.aestronglyMeasurable]
          simp only [Real.norm_eq_abs]
        rw [h1eq, ← eLpNorm_two_toReal_eq_sqrt hlp]
        exact ENNReal.toReal_mono hlp.eLpNorm_ne_top (by simpa using h1)
      rw [integral_congr_ae (.of_forall fun ω ↦
        (abs_of_nonneg (sdePicardSupBound_nonneg (hW := hW) b σ X₀ T k i ω)).symm)]
      have hK := picardK_nonneg D M T
      refine hcs.trans ((Real.sqrt_le_sqrt (hL2_sup k).2).trans_eq ?_)
      rw [Real.sqrt_mul hCsup_nn, Real.sqrt_div (by positivity), sqrt_pow_eq (by positivity)]
    have hsum_int : Summable (fun k : ℕ ↦ ∫ ω, sdePicardSupBound (hW := hW) b σ X₀ T k i ω ∂P) :=
      Summable.of_nonneg_of_le
        (fun k ↦ integral_nonneg fun ω ↦ sdePicardSupBound_nonneg (hW := hW) b σ X₀ T k i ω)
        hL1 ((summable_pow_div_sqrt_factorial (Real.sqrt_nonneg _)).mul_left _)
    have hlt_top : ∫⁻ ω, ∑' k : ℕ,
        ENNReal.ofReal (sdePicardSupBound (hW := hW) b σ X₀ T k i ω) ∂P < ∞ := by
      rw [lintegral_tsum fun k ↦
        (hL2_sup k).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
      have heq : (fun k ↦ ∫⁻ ω, ENNReal.ofReal (sdePicardSupBound (hW := hW) b σ X₀ T k i ω) ∂P) =
          fun k ↦ ENNReal.ofReal (∫ ω, sdePicardSupBound (hW := hW) b σ X₀ T k i ω ∂P) :=
        funext fun k ↦ (ofReal_integral_eq_lintegral_ofReal ((hL2_sup k).1.integrable one_le_two)
          (.of_forall fun ω ↦ sdePicardSupBound_nonneg (hW := hW) b σ X₀ T k i ω)).symm
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ integral_nonneg fun ω ↦ sdePicardSupBound_nonneg (hW := hW) b σ X₀ T k i ω)
        hsum_int]
      exact ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k ↦
      (hL2_sup k).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal) hlt_top.ne] with ω hω
    refine summable_of_sum_le (fun k ↦ sdePicardSupBound_nonneg (hW := hW) b σ X₀ T k i ω)
      (c := (∑' k : ℕ, ENNReal.ofReal (sdePicardSupBound (hW := hW) b σ X₀ T k i ω)).toReal)
      fun s ↦ ?_
    have hs_nn : 0 ≤ ∑ k ∈ s, sdePicardSupBound (hW := hW) b σ X₀ T k i ω :=
      Finset.sum_nonneg fun k _ ↦ sdePicardSupBound_nonneg (hW := hW) b σ X₀ T k i ω
    rw [← ENNReal.toReal_ofReal hs_nn,
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sdePicardSupBound_nonneg (hW := hW) b σ X₀ T k i ω]
    exact ENNReal.toReal_mono hω.ne (sum_le_tsum s)
  obtain ⟨_, hcont1, _⟩ := sdePicardIter_reg (hW := hW) hW_cont hb_meas hσ_meas hgrowth hX₀ 1
  filter_upwards [ae_all_iff.mpr hdom_k, hsum_ae, hcont1 i] with ω hle hsum hc1
  let d : ℕ → ℝ≥0 → ℝ
    | 0, _ => X₀ ω i
    | k + 1, t => X (k + 1) t ω i - X k t ω i
  let u : ℕ → ℝ
    | 0 => |X₀ ω i|
    | 1 => sSup ((fun t ↦ |X 1 t ω i - X₀ ω i|) '' Set.Icc 0 T)
    | k + 2 => sdePicardSupBound (hW := hW) b σ X₀ T k i ω
  have hsum_u : Summable u := by
    rw [← summable_nat_add_iff 2]; simpa [u] using hsum
  have hpw_u : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, ‖d n t‖ ≤ u n := by
    intro n t ht
    match n with
    | 0 => simp [d, u, Real.norm_eq_abs]
    | 1 =>
      simp only [d, u, X, sdePicardIter_zero, Real.norm_eq_abs]
      exact le_csSup (isCompact_Icc.image (hc1.sub continuous_const).abs).bddAbove ⟨t, ht, rfl⟩
    | k + 2 => simpa only [d, u, Real.norm_eq_abs] using hle k t ht
  have htu_base := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum_nat hsum_u hpw_u)
  have htele (k : ℕ) (t : ℝ≥0) : ∑ n ∈ Finset.range (k + 1), d n t = X k t ω i := by
    induction k with
    | zero => simp [d, X]
    | succ k ih => rw [Finset.sum_range_succ, ih]; dsimp only [d]; ring
  have htu' : TendstoUniformlyOn (fun k t ↦ X k t ω i) (fun t ↦ ∑' n : ℕ, d n t) atTop
      (Set.Icc 0 T) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (htu_base ε hε)] with k hk t ht
    simpa only [htele k t] using hk t ht
  exact htu'.congr_right fun t ht ↦ (htu'.tendsto_at ht).limUnder_eq.symm

end Convergence

end PicardBounds

end Papers.arxiv_2409_12102

end
end
