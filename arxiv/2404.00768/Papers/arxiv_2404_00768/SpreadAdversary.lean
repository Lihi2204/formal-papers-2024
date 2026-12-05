module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel B. Hopkins, Anqi Li,
   "Adversarially-Robust Inference on Trees via Belief Propagation", arXiv:2404.00768 (v1),
   https://arxiv.org/abs/2404.00768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00768.CFlip
public import Papers.arxiv_2404_00768.LargeEps

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Robustness Against `(c, k)`-Spread Adversaries via Hybrid Noisy-BP + BP

Formalization of Section 4 (`\label{sec:well-spread}`, `main.tex:1688-1702`, `1825-1857`, and
Figure 1 `tree.png`) of `arXiv:2404.00768v1`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* Hybrid noisy-BP + exact-BP algorithm (`main.tex:1831-1841`, Figure 1):
  `spreadBpBelief`, `spreadBpAlg`, `spreadBpBelief_mem_Icc`, `spreadBpBelief_flipConfig`.
* Base case (`\label{lem:contract-small-spread}`, `main.tex:1845-1848`):
  `lem_contract_small_spread`, `lem_contract_small_spread_nu`,
  `lem_contract_small_spread_subtree`.
* Inductive contraction (`\label{eq:non-asymp-spread}`, `main.tex:1850-1857`) and main theorem
  (`\label{thm:well-spread}`, `main.tex:1696-1700`):
  `spreadErr`, `expectedSpreadErr`, `expectedSpreadErr_succ_le_small`,
  `expectedSpreadErr_succ_le_large`, `thm_well_spread`.

## Formalization Notes
* In `\label{thm:well-spread}` (`main.tex:1696-1700`), the target accuracy `δ > 0` appears on the
  right-hand side of the displayed bound without an explicit universal quantifier in the sentence;
  `thm_well_spread` quantifies `∀ δ > 0` explicitly (with `k` depending only on `c, d, ε` and `t_0`
  depending on `δ`).
-/

public section

namespace Papers.arxiv_2404_00768

open ProbabilityTheory MeasureTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Hybrid noisy-BP + BP algorithm (`main.tex:1831-1841`, Figure 1) -/

/-- Bottom-up hybrid belief propagation bias on a depth-`(k + r)` `d`-ary tree: on the bottom
height-`k` subtrees it evaluates the expected noisy-BP bias `expectedNoisyBpBelief`, and for the
remaining `r` levels up to the root it applies exact belief propagation `bpStep`. -/
noncomputable def spreadBpBelief (d : ℕ) (ε ψ : ℝ) (k : ℕ) : (r : ℕ) → LeafVec d (k + r) → ℝ
  | 0, σ => expectedNoisyBpBelief d ε ψ k σ
  | r + 1, σ => bpStep ε (fun i ↦ spreadBpBelief d ε ψ k r (childLeafSlice σ i))

@[simp] theorem spreadBpBelief_zero (d : ℕ) (ε ψ : ℝ) (k : ℕ) (σ : LeafVec d k) :
    spreadBpBelief d ε ψ k 0 σ = expectedNoisyBpBelief d ε ψ k σ := by rfl

@[simp] theorem spreadBpBelief_succ (d : ℕ) (ε ψ : ℝ) (k r : ℕ) (σ : LeafVec d (k + (r + 1))) :
    spreadBpBelief d ε ψ k (r + 1) σ =
      bpStep ε (fun i ↦ spreadBpBelief d ε ψ k r (childLeafSlice σ i)) := by rfl

/-- When `ε, ψ ∈ [-1, 1]`, the hybrid belief `spreadBpBelief d ε ψ k r σ` lies in `[-1, 1]`. -/
theorem spreadBpBelief_mem_Icc {d : ℕ} {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1)
    (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    ∀ (r : ℕ) (σ : LeafVec d (k + r)), spreadBpBelief d ε ψ k r σ ∈ Set.Icc (-1 : ℝ) 1
  | 0, σ => expectedNoisyBpBelief_mem_Icc hε hψ σ
  | r + 1, σ => bpStep_mem_Icc fun i ↦ by
      rw [abs_mul]
      exact (mul_le_mul (abs_le.mpr hε)
        (abs_le.mpr (spreadBpBelief_mem_Icc hε hψ k r (childLeafSlice σ i)))
        (abs_nonneg _) zero_le_one).trans_eq (mul_one _)

/-- `spreadBpBelief` is odd under global leaf spin flip. -/
@[simp] theorem spreadBpBelief_flipConfig {d : ℕ} (ε ψ : ℝ) (k : ℕ) :
    ∀ (r : ℕ) (σ : LeafVec d (k + r)),
      spreadBpBelief d ε ψ k r (flipConfig σ) = -spreadBpBelief d ε ψ k r σ
  | 0, σ => expectedNoisyBpBelief_flipConfig ε ψ σ
  | r + 1, σ => by
      simp only [spreadBpBelief_succ]
      rw [show (fun i ↦ spreadBpBelief d ε ψ k r (childLeafSlice (flipConfig σ) i)) =
          -(fun i ↦ spreadBpBelief d ε ψ k r (childLeafSlice σ i)) from
        funext fun i ↦ spreadBpBelief_flipConfig ε ψ k r (childLeafSlice σ i), bpStep_neg]

/-- Hybrid noisy-BP + BP estimator outputting a `Bool` distribution from depth-`t` leaves
(`hk : k ≤ t`). -/
noncomputable def spreadBpAlg {d t : ℕ} (ε ψ : ℝ) (k : ℕ) (hk : k ≤ t) (σ_L' : LeafVec d t) :
    Measure Bool :=
  biasMeasure (spreadBpBelief d ε ψ k (t - k)
    (fun v ↦ σ_L' (v ∘ Fin.cast (Nat.add_sub_of_le hk).symm)))

theorem spreadBpAlg_def {d t : ℕ} (ε ψ : ℝ) (k : ℕ) (hk : k ≤ t) (σ_L' : LeafVec d t) :
    spreadBpAlg ε ψ k hk σ_L' =
      biasMeasure (spreadBpBelief d ε ψ k (t - k)
        (fun v ↦ σ_L' (v ∘ Fin.cast (Nat.add_sub_of_le hk).symm))) := by rfl

/-- `spreadBpAlg ε ψ k hk σ_L'` is a probability measure. -/
instance instIsProbabilityMeasureSpreadBpAlg {d t : ℕ} (ε ψ : ℝ) (k : ℕ) (hk : k ≤ t)
    (σ_L' : LeafVec d t) : IsProbabilityMeasure (spreadBpAlg ε ψ k hk σ_L') :=
  instIsProbabilityMeasureBiasMeasure _

private lemma spreadBpBelief_cast {d k r₁ r₂ : ℕ} (ε ψ : ℝ) (hr : r₁ = r₂)
    (σ : LeafVec d (k + r₂)) :
    spreadBpBelief d ε ψ k r₁ (fun v ↦ σ (v ∘ Fin.cast (congrArg (k + ·) hr).symm)) =
      spreadBpBelief d ε ψ k r₂ σ := by
  subst hr; rfl

/-- At depth `k + r`, `spreadBpAlg` evaluates directly to `biasMeasure (spreadBpBelief ...)`. -/
theorem spreadBpAlg_add_eq_biasMeasure {d : ℕ} (ε ψ : ℝ) (k r : ℕ) (σ_L' : LeafVec d (k + r)) :
    spreadBpAlg ε ψ k (Nat.le_add_right k r) σ_L' =
      biasMeasure (spreadBpBelief d ε ψ k r σ_L') := by
  rw [spreadBpAlg_def, spreadBpBelief_cast ε ψ (Nat.add_sub_cancel_left k r) σ_L']

/-! ### 2. Base case for height-`k` subtrees -/

private lemma bpFromLeaves_fin_zero_eq_zero (ε : ℝ) :
    ∀ {t : ℕ}, 1 ≤ t → ∀ z : (Fin t → Fin 0) → ℝ, bpFromLeaves ε t z = 0
  | 0, ht, _ => by omega
  | _ + 1, _, _ => by simp [bpFromLeaves_succ, bpStep_def]

private lemma abs_bpFromLeaves_fin_one_le {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (t : ℕ) (z : (Fin t → Fin 1) → ℝ), (∀ v, |z v| ≤ 1) →
      |bpFromLeaves ε t z| ≤ ε ^ t
  | 0, z, hz => by simpa [bpFromLeaves_zero] using hz Fin.elim0
  | t + 1, z, hz => by
      set y := bpFromLeaves ε t (childLeafSlice z 0)
      rw [bpFromLeaves_succ, bpStep_def, Fin.prod_univ_one, Fin.prod_univ_one,
        show (1 + ε * y) - (1 - ε * y) = 2 * (ε * y) by ring,
        show (1 + ε * y) + (1 - ε * y) = 2 by ring, mul_div_cancel_left₀ _ two_ne_zero,
        abs_mul, abs_of_nonneg hε, pow_succ']
      exact mul_le_mul_of_nonneg_left
        (abs_bpFromLeaves_fin_one_le hε t (childLeafSlice z 0) fun w ↦ hz (Fin.cons 0 w)) hε

private lemma abs_bpBelief_fin_one_le {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ) (σ : LeafVec 1 t) :
    |bpBelief ε t σ| ≤ ε ^ t := by
  rw [bpBelief_def]
  exact abs_bpFromLeaves_fin_one_le hε t (fun v ↦ isingSpin (σ v)) fun v ↦ (abs_isingSpin (σ v)).le

private lemma abs_expectedNoisyBpBelief_fin_one_le {ε ψ : ℝ} (hε : 0 ≤ ε)
    (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ) (σ : LeafVec 1 t) :
    |expectedNoisyBpBelief 1 ε ψ t σ| ≤ ε ^ t := by
  rw [expectedNoisyBpBelief_def]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono .of_finite (integrable_const _) fun y ↦ ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul]))
  rw [noisyBpBelief_def]
  exact abs_bpFromLeaves_fin_one_le hε t (fun v ↦ ψ * isingSpin (y v)) fun v ↦ by
    rw [abs_mul, abs_isingSpin, mul_one]; exact abs_le.mpr hψ

private lemma hammingDist_flipConfig_left {d t : ℕ} (σ τ : LeafVec d t) :
    hammingDist (flipConfig σ) τ = hammingDist σ (flipConfig τ) := by
  have hc := hammingDist_comp (fun _ ↦ Bool.not) (x := σ) (y := flipConfig τ)
    (fun _ ↦ Bool.involutive_not.injective)
  simpa [← flipConfig_def, flipConfig_flipConfig] using hc

private lemma cFlipAdvMax_flipConfig {d t : ℕ} (c : ℕ) (f : LeafVec d t → ℝ) (σ : LeafVec d t) :
    cFlipAdvMax c (fun τ ↦ f (flipConfig τ)) (flipConfig σ) = cFlipAdvMax c f σ := by
  refine le_antisymm ?_ ?_
  · rw [cFlipAdvMax_le_iff]; intro τ hτ
    rw [hammingDist_flipConfig_left] at hτ; exact le_cFlipAdvMax hτ
  · rw [cFlipAdvMax_le_iff]; intro τ hτ
    have h1 : hammingDist (flipConfig σ) (flipConfig τ) ≤ c := by
      simpa [hammingDist_flipConfig_left, flipConfig_flipConfig] using hτ
    simpa [flipConfig_flipConfig] using
      le_cFlipAdvMax (f := fun w ↦ f (flipConfig w)) h1

private lemma cFlipAdvMax_bpBelief_sub_expectedNoisy_flip (d k c : ℕ) (ε ψ : ℝ)
    (σ : LeafVec d k) :
    cFlipAdvMax c (fun τ' ↦ |bpBelief ε k (flipConfig σ) -
        expectedNoisyBpBelief d ε ψ k τ'|) (flipConfig σ) =
      cFlipAdvMax c (fun τ' ↦ |bpBelief ε k σ - expectedNoisyBpBelief d ε ψ k τ'|) σ := by
  rw [show (fun τ' : LeafVec d k ↦
        |bpBelief ε k (flipConfig σ) - expectedNoisyBpBelief d ε ψ k τ'|) =
      fun τ' ↦ |bpBelief ε k σ - expectedNoisyBpBelief d ε ψ k (flipConfig τ')| from
    funext fun τ' ↦ by
      rw [bpBelief_flipConfig, expectedNoisyBpBelief_flipConfig, ← neg_add', abs_neg,
        sub_neg_eq_add]]
  exact cFlipAdvMax_flipConfig c (fun τ ↦ |bpBelief ε k σ - expectedNoisyBpBelief d ε ψ k τ|) σ

/-- **Base case for height-`k` subtrees (`\label{lem:contract-small-spread}`,
`main.tex:1845-1848`):** there exists an absolute constant `C > 0` such that for every `c : ℕ`,
`ε_star ∈ (0, 1)`, `d : ℕ`, and `ε ∈ (0, 1)` with `C * log d ≤ ε ^ 2 * d`, there exist `k : ℕ`
and `ψ ∈ (0, 1 / 2)` for which the conditional expected worst-case `c`-flip error of
`expectedNoisyBpBelief` at depth `k` is at most
`min (ε / 10) ((1 - ε) * largeEpsNu ε ε_star / (10 * d))`. -/
theorem lem_contract_small_spread :
    ∃ C > 0, ∀ (c : ℕ) (ε_star : ℝ), ε_star ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ (d : ℕ) (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 →
        C * Real.log (d : ℝ) ≤ ε ^ 2 * (d : ℝ) →
        ∃ k : ℕ, ∃ ψ ∈ Set.Ioo (0 : ℝ) (1 / 2),
          ∫ σ_L, cFlipAdvMax c (fun σ_L' ↦
              |bpBelief ε k σ_L - expectedNoisyBpBelief d ε ψ k σ_L'|) σ_L
            ∂(leafBroadcastCondMeasure (Fin d) ε k true) ≤
            min (ε / 10) ((1 - ε) * largeEpsNu ε ε_star / (10 * (d : ℝ))) := by
  obtain ⟨C_cf, hC_cf_pos, hcf⟩ := exists_noisyBp_cFlip_expected_error_le
  refine ⟨2 * C_cf, by linarith, fun c ε_star hεs d ε hε hd ↦ ?_⟩
  have hnu_pos : 0 < largeEpsNu ε ε_star := largeEpsNu_pos hεs.1 hε.2
  have h1m_pos : 0 < 1 - ε := by linarith [hε.2]
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, 1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hzero (σ σ' : LeafVec 0 1) :
        |bpBelief ε 1 σ - expectedNoisyBpBelief 0 ε (1 / 4) 1 σ'| = 0 := by
      have h1 : bpBelief ε 1 σ = 0 := bpFromLeaves_fin_zero_eq_zero ε le_rfl _
      have h2 : expectedNoisyBpBelief 0 ε (1 / 4) 1 σ' = 0 := by
        rw [expectedNoisyBpBelief_def]
        simp_rw [noisyBpBelief_def, bpFromLeaves_fin_zero_eq_zero ε le_rfl]
        exact integral_zero _ _
      rw [h1, h2, sub_self, abs_zero]
    have hmax (σ : LeafVec 0 1) :
        cFlipAdvMax c (fun σ' ↦ |bpBelief ε 1 σ - expectedNoisyBpBelief 0 ε (1 / 4) 1 σ'|) σ = 0 :=
      le_antisymm (cFlipAdvMax_le_iff.mpr fun σ' _ ↦ by rw [hzero])
        (by
          rw [← hzero σ σ]
          exact le_cFlipAdvMax
            (f := fun σ' ↦ |bpBelief ε 1 σ - expectedNoisyBpBelief 0 ε (1 / 4) 1 σ'|)
            (by rw [hammingDist_self]; exact Nat.zero_le c))
    simp_rw [hmax, integral_zero]
    exact le_min (by positivity [hε.1]) (by simp)
  by_cases hd1 : d = 1
  · subst hd1
    let δ' : ℝ := min (ε / 10) ((1 - ε) * largeEpsNu ε ε_star / (10 * ((1 : ℕ) : ℝ)))
    have hδ'_pos : 0 < δ' := lt_min (by positivity [hε.1]) (by positivity)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hδ'_pos) hε.2
    refine ⟨k, 1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hpt (σ : LeafVec 1 k) :
        cFlipAdvMax c (fun σ' ↦ |bpBelief ε k σ - expectedNoisyBpBelief 1 ε (1 / 4) k σ'|) σ ≤
          δ' := by
      rw [cFlipAdvMax_le_iff]; intro σ' _
      have h1 := abs_bpBelief_fin_one_le hε.1.le k σ
      have h2 := abs_expectedNoisyBpBelief_fin_one_le (ψ := 1 / 4) hε.1.le (by norm_num) k σ'
      linarith [abs_sub (bpBelief ε k σ) (expectedNoisyBpBelief 1 ε (1 / 4) k σ')]
    exact (integral_mono .of_finite (integrable_const _) hpt).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have hd2 : 2 ≤ d := by omega
  have hd2r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hlog2 : (1 / 2 : ℝ) < Real.log (d : ℝ) :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9])
      (Real.log_le_log (by norm_num) hd2r)
  have hCd_cf : C_cf < ε ^ 2 * (d : ℝ) := by nlinarith
  obtain ⟨K, hK_pos, hK⟩ := hcf c
  let δ' : ℝ := min (ε / 10) ((1 - ε) * largeEpsNu ε ε_star / (10 * (d : ℝ)))
  have hδ'_pos : 0 < δ' := lt_min (by positivity [hε.1]) (by positivity)
  let k : ℕ := Nat.ceil (max 0 (Real.log (K * δ'⁻¹)))
  have hk : Real.log (K * δ'⁻¹) ≤ (k : ℝ) :=
    (le_max_right (0 : ℝ) _).trans (Nat.le_ceil _)
  obtain ⟨ψ, hψ, hbound⟩ := hK d ε δ' hε hCd_cf hδ'_pos k hk
  refine ⟨k, ψ, hψ, ?_⟩
  have hcond := integral_rootLeafBroadcastMeasure_of_flip_invariant d ε k
    (f := fun σ_L ↦ cFlipAdvMax c (fun σ_L' ↦
      |bpBelief ε k σ_L - expectedNoisyBpBelief d ε ψ k σ_L'|) σ_L)
    (cFlipAdvMax_bpBelief_sub_expectedNoisy_flip d k c ε ψ)
  exact hcond.symm.trans_le hbound

/-- Literal bound from `\label{lem:contract-small-spread}` (`main.tex:1845-1848`):
`≤ largeEpsNu ε ε_star / (10 * d)`. -/
theorem lem_contract_small_spread_nu :
    ∃ C > 0, ∀ (c : ℕ) (ε_star : ℝ), ε_star ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ (d : ℕ) (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 →
        C * Real.log (d : ℝ) ≤ ε ^ 2 * (d : ℝ) →
        ∃ k : ℕ, ∃ ψ ∈ Set.Ioo (0 : ℝ) (1 / 2),
          ∫ σ_L, cFlipAdvMax c (fun σ_L' ↦
              |bpBelief ε k σ_L - expectedNoisyBpBelief d ε ψ k σ_L'|) σ_L
            ∂(leafBroadcastCondMeasure (Fin d) ε k true) ≤
            largeEpsNu ε ε_star / (10 * (d : ℝ)) := by
  obtain ⟨C, hC_pos, hmain⟩ := lem_contract_small_spread
  refine ⟨C, hC_pos, fun c ε_star hεs d ε hε hd ↦ ?_⟩
  obtain ⟨k, ψ, hψ, hbound⟩ := hmain c ε_star hεs d ε hε hd
  refine ⟨k, ψ, hψ, hbound.trans ((min_le_right _ _).trans ?_)⟩
  have hnu_pos : 0 < largeEpsNu ε ε_star := largeEpsNu_pos hεs.1 hε.2
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left hnu_pos.le (by linarith [hε.1]))) (by positivity)

/-- Subtree conditional form of `lem_contract_small_spread` at any vertex `u : Fin s → Fin d`
at depth `s` in a tree of depth `s + k`, conditioned on `ω(s, u) = true`. -/
theorem lem_contract_small_spread_subtree :
    ∃ C > 0, ∀ (c s : ℕ) (ε_star : ℝ), ε_star ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ (d : ℕ) (u : Fin s → Fin d) (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 →
        C * Real.log (d : ℝ) ≤ ε ^ 2 * (d : ℝ) →
        ∃ k : ℕ, ∃ ψ ∈ Set.Ioo (0 : ℝ) (1 / 2),
          ∫ ω, cFlipAdvMax c (fun σ_L' ↦
              |bpBelief ε k (subtreeLeaves (leafConfigOfTree ω) u) -
                expectedNoisyBpBelief d ε ψ k σ_L'|) (subtreeLeaves (leafConfigOfTree ω) u)
            ∂((treeBroadcastMeasure (Fin d) ε (s + k))[|{ω | ω ⟨⟨s, by omega⟩, u⟩ = true}]) ≤
            largeEpsNu ε ε_star / (10 * (d : ℝ)) := by
  obtain ⟨C, hC_pos, hmain⟩ := lem_contract_small_spread_nu
  refine ⟨C, hC_pos, fun c s ε_star hεs d u ε hε hd ↦ ?_⟩
  obtain ⟨k, ψ, hψ, hbound⟩ := hmain c ε_star hεs d ε hε hd
  refine ⟨k, ψ, hψ, ?_⟩
  have hmap := map_subtreeLeaves_cond_treeBroadcastMeasure (Fin d) ε s k u true
  rw [← hmap, integral_map (measurable_of_finite _).aemeasurable .of_discrete] at hbound
  exact hbound

/-! ### 3. Inductive contraction and `\label{thm:well-spread}` (`main.tex:1696-1700`) -/

/-- Worst-case `(c, k)`-spread belief error of `spreadBpBelief` at height `k + r`. -/
noncomputable def spreadErr (c k : ℕ) {d : ℕ} (ε ψ : ℝ) (r : ℕ) (σ : LeafVec d (k + r)) : ℝ :=
  spreadAdvMax c k (Nat.le_add_right k r)
    (fun τ' ↦ |bpBelief ε (k + r) σ - spreadBpBelief d ε ψ k r τ'|) σ

theorem spreadErr_def (c k : ℕ) {d : ℕ} (ε ψ : ℝ) (r : ℕ) (σ : LeafVec d (k + r)) :
    spreadErr c k ε ψ r σ = spreadAdvMax c k (Nat.le_add_right k r)
      (fun τ' ↦ |bpBelief ε (k + r) σ - spreadBpBelief d ε ψ k r τ'|) σ := by rfl

/-- Conditional expected worst-case `(c, k)`-spread belief error given root spin `true`. -/
noncomputable def expectedSpreadErr (c k d : ℕ) (ε ψ : ℝ) (r : ℕ) : ℝ :=
  ∫ σ, spreadErr c k ε ψ r σ ∂(leafBroadcastCondMeasure (Fin d) ε (k + r) true)

theorem expectedSpreadErr_def (c k d : ℕ) (ε ψ : ℝ) (r : ℕ) :
    expectedSpreadErr c k d ε ψ r =
      ∫ σ, spreadErr c k ε ψ r σ ∂(leafBroadcastCondMeasure (Fin d) ε (k + r) true) := by rfl

theorem spreadErr_mem_Icc {d : ℕ} {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1)
    (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (c k r : ℕ) (σ : LeafVec d (k + r)) :
    spreadErr c k ε ψ r σ ∈ Set.Icc (0 : ℝ) 2 := by
  rw [spreadErr_def]
  refine ⟨spreadAdvMax_nonneg fun _ _ ↦ abs_nonneg _, spreadAdvMax_le fun τ' _ ↦ ?_⟩
  have h1 := bpBelief_mem_Icc hε (k + r) σ
  have h2 := spreadBpBelief_mem_Icc hε hψ k r τ'
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

theorem spreadErr_flipConfig {d : ℕ} (c k r : ℕ) (ε ψ : ℝ) (σ : LeafVec d (k + r)) :
    spreadErr c k ε ψ r (flipConfig σ) = spreadErr c k ε ψ r σ := by
  rw [spreadErr_def, spreadErr_def,
    show (fun τ' : LeafVec d (k + r) ↦
        |bpBelief ε (k + r) (flipConfig σ) - spreadBpBelief d ε ψ k r τ'|) =
      fun τ' ↦ |bpBelief ε (k + r) σ - spreadBpBelief d ε ψ k r (flipConfig τ')| from
    funext fun τ' ↦ by
      rw [bpBelief_flipConfig, spreadBpBelief_flipConfig, ← neg_add', abs_neg, sub_neg_eq_add]]
  exact spreadAdvMax_flipConfig c k (Nat.le_add_right k r)
    (fun τ ↦ |bpBelief ε (k + r) σ - spreadBpBelief d ε ψ k r τ|) σ

private lemma subtreeAt_add_zero {d k : ℕ} (σ : LeafVec d (k + 0))
    (u : Fin (k + 0 - k) → Fin d) : subtreeAt (Nat.le_add_right k 0) σ u = σ := by
  ext w; rw [subtreeAt_apply]
  refine congrArg σ (funext fun i ↦ ?_)
  rw [Function.comp_apply,
    show Fin.cast (Nat.sub_add_cancel (Nat.le_add_right k 0)).symm i =
      Fin.natAdd (k + 0 - k) i from Fin.ext (by simp),
    Fin.append_right]

private lemma spreadAdmissible_add_zero_iff (c k : ℕ) {d : ℕ} (σ τ' : LeafVec d (k + 0)) :
    SpreadAdmissible c k (Nat.le_add_right k 0) σ τ' ↔ hammingDist σ τ' ≤ c := by
  rw [spreadAdmissible_iff]
  refine ⟨fun h ↦ ?_, fun h u ↦ ?_⟩
  · have h0 := h (fun j ↦ Fin.elim0 (j.cast (Nat.sub_self k)))
    rwa [subtreeAt_add_zero, subtreeAt_add_zero] at h0
  · rwa [subtreeAt_add_zero, subtreeAt_add_zero]

/-- At `r = 0`, `spreadErr` reduces to the `c`-flip worst-case deviation of
`expectedNoisyBpBelief`. -/
theorem spreadErr_zero_eq_cFlipAdvMax {d : ℕ} (c k : ℕ) (ε ψ : ℝ) (σ : LeafVec d k) :
    spreadErr c k ε ψ 0 σ =
      cFlipAdvMax c (fun τ' ↦ |bpBelief ε k σ - expectedNoisyBpBelief d ε ψ k τ'|) σ := by
  rw [spreadErr_def]
  simp_rw [spreadBpBelief_zero, Nat.add_zero]
  refine le_antisymm ?_ ?_
  · rw [spreadAdvMax_le_iff]; intro τ' hadm
    exact le_cFlipAdvMax (f := fun τ' ↦ |bpBelief ε k σ - expectedNoisyBpBelief d ε ψ k τ'|)
      ((spreadAdmissible_add_zero_iff c k σ τ').mp hadm)
  · rw [cFlipAdvMax_le_iff]; intro τ' hdist
    exact le_spreadAdvMax (f := fun τ' ↦ |bpBelief ε k σ - expectedNoisyBpBelief d ε ψ k τ'|)
      ((spreadAdmissible_add_zero_iff c k σ τ').mpr hdist)

private lemma abs_bpBelief_sub_spreadBpBelief_succ_le {d k r : ℕ} {ε ψ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1)
    (σ τ' : LeafVec d (k + (r + 1))) :
    |bpBelief ε (k + (r + 1)) σ - spreadBpBelief d ε ψ k (r + 1) τ'| ≤
      4 * |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε (k + r) (childLeafSlice σ i))) -
        (∏ i : Fin d, bpSqrtRatio ε (spreadBpBelief d ε ψ k r (childLeafSlice τ' i)))| := by
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hε.1], hε.2.le⟩
  let X (i : Fin d) := bpBelief ε (k + r) (childLeafSlice σ i)
  let Z (i : Fin d) := spreadBpBelief d ε ψ k r (childLeafSlice τ' i)
  have hdomX (i : Fin d) : |ε * X i| < 1 := by
    rw [abs_mul, abs_of_pos hε.1]
    exact (mul_le_of_le_one_right hε.1.le
      (abs_le.mpr (bpBelief_mem_Icc hε_icc (k + r) _))).trans_lt hε.2
  have hdomZ (i : Fin d) : |ε * Z i| < 1 := by
    rw [abs_mul, abs_of_pos hε.1]
    exact (mul_le_of_le_one_right hε.1.le
      (abs_le.mpr (spreadBpBelief_mem_Icc hε_icc hψ k r _))).trans_lt hε.2
  have hprod_nn {Y : Fin d → ℝ} (hdom : ∀ i, |ε * Y i| < 1) :
      0 ≤ ∏ i : Fin d, (1 - ε * Y i) / (1 + ε * Y i) :=
    Finset.prod_nonneg fun i _ ↦ div_nonneg (by linarith [(abs_lt.mp (hdom i)).2])
      (by linarith [(abs_lt.mp (hdom i)).1])
  change |bpStep ε X - bpStep ε Z| ≤ _
  rw [bpStep_eq_two_div_one_add_prod_sub_one hdomX,
    bpStep_eq_two_div_one_add_prod_sub_one hdomZ]
  refine (abs_two_div_one_add_sub_le_sqrt (hprod_nn hdomX) (hprod_nn hdomZ)).trans_eq ?_
  rw [prod_bpSqrtRatio_eq_sqrt_prod Finset.univ ε
      (fun i _ ↦ (abs_lt.mp (hdomX i)).1) (fun i _ ↦ (abs_lt.mp (hdomX i)).2.le),
    prod_bpSqrtRatio_eq_sqrt_prod Finset.univ ε
      (fun i _ ↦ (abs_lt.mp (hdomZ i)).1) (fun i _ ↦ (abs_lt.mp (hdomZ i)).2.le)]

/-- Small-`ε` inductive contraction step for the `(c, k)`-spread hybrid BP error. -/
theorem expectedSpreadErr_succ_le_small {d c k r : ℕ} {ε ψ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 18)) (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1)
    (hd : 33 < ε ^ 2 * (d : ℝ)) (hξ : expectedSpreadErr c k d ε ψ r ≤ ε / 10) :
    expectedSpreadErr c k d ε ψ (r + 1) ≤
      8 * (d : ℝ) * Real.exp (-(1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) *
        expectedSpreadErr c k d ε ψ r := by
  have hε_oo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, by linarith [hε.2]⟩
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  let M : LeafVec d (k + r) → LeafVec d (k + r) → ℝ := fun σ _ ↦ spreadErr c k ε ψ r σ
  have hM_bdd (σ x : LeafVec d (k + r)) : M σ x ∈ Set.Icc (0 : ℝ) 2 :=
    spreadErr_mem_Icc hε_icc hψ c k r σ
  have hM_flip (σ x : LeafVec d (k + r)) : M (flipConfig σ) x = M σ x :=
    spreadErr_flipConfig c k r ε ψ σ
  have hξ_eq : ∫ q, M q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε 0 (k + r)) =
      expectedSpreadErr c k d ε ψ r :=
    integral_fst_condTrueSubtreeCoinsMeasure d ε 0 (k + r) (spreadErr c k ε ψ r)
  have hbase := bpSqrtRatio_prod_contract_small_of_child_bound (ρ := 0) hε.1.le hε.2 hd M
    hM_bdd hM_flip (hξ_eq.symm ▸ hξ)
  rw [hξ_eq] at hbase
  rw [expectedSpreadErr_def, ← integral_fst_condTrueSubtreeCoinsMeasure d ε 0 (k + (r + 1))]
  have hpt (q : LeafVec d (k + (r + 1)) × LeafVec d (k + (r + 1))) :
      spreadErr c k ε ψ (r + 1) q.1 ≤
        4 * |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε (k + r) (childLeafSlice q.1 i))) -
            (∏ i : Fin d, bpSqrtRatio ε (bpBelief ε (k + r) (childLeafSlice q.1 i) -
              M (childLeafSlice q.1 i) (childLeafSlice q.2 i)))| +
        4 * |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε (k + r) (childLeafSlice q.1 i))) -
            (∏ i : Fin d, bpSqrtRatio ε (bpBelief ε (k + r) (childLeafSlice q.1 i) +
              M (childLeafSlice q.1 i) (childLeafSlice q.2 i)))| := by
    rw [spreadErr_def, spreadAdvMax_le_iff]; intro τ' hadm
    have hstep1 := abs_bpBelief_sub_spreadBpBelief_succ_le hε_oo hψ q.1 τ'
    have hstep2 := (abs_prod_bpSqrtRatio_sub_le_extremal hε.1.le hε.2
      (x := fun i ↦ bpBelief ε (k + r) (childLeafSlice q.1 i))
      (z := fun i ↦ spreadBpBelief d ε ψ k r (childLeafSlice τ' i))
      (m := fun i ↦ M (childLeafSlice q.1 i) (childLeafSlice q.2 i))
      (fun i ↦ bpBelief_mem_Icc hε_icc (k + r) _)
      (fun i ↦ hM_bdd (childLeafSlice q.1 i) (childLeafSlice q.2 i)) fun i ↦ by
        rw [abs_sub_comm]; dsimp [M]; rw [spreadErr_def]
        exact le_spreadAdvMax (f := fun w ↦
            |bpBelief ε (k + r) (childLeafSlice q.1 i) - spreadBpBelief d ε ψ k r w|)
          ((spreadAdmissible_succ_iff c k (Nat.le_add_right k r) q.1 τ').mp hadm i)).2.2
    linarith
  have hint := integral_mono
    (.of_finite : Integrable _ (condTrueSubtreeCoinsMeasure d ε 0 (k + (r + 1)))) .of_finite hpt
  rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul] at hint
  have h1 : ∫ a, |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε (k + r) (childLeafSlice a.1 i))) -
      (∏ i : Fin d, bpSqrtRatio ε (bpBelief ε (k + r) (childLeafSlice a.1 i) -
        M (childLeafSlice a.1 i) (childLeafSlice a.2 i)))|
      ∂(condTrueSubtreeCoinsMeasure d ε 0 (k + (r + 1))) ≤
      (d : ℝ) * Real.exp (-(1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) *
        expectedSpreadErr c k d ε ψ r := hbase.1
  have h2 : ∫ a, |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε (k + r) (childLeafSlice a.1 i))) -
      (∏ i : Fin d, bpSqrtRatio ε (bpBelief ε (k + r) (childLeafSlice a.1 i) +
        M (childLeafSlice a.1 i) (childLeafSlice a.2 i)))|
      ∂(condTrueSubtreeCoinsMeasure d ε 0 (k + (r + 1))) ≤
      (d : ℝ) * Real.exp (-(1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) *
        expectedSpreadErr c k d ε ψ r := hbase.2
  linarith

/-- Large-`ε` inductive contraction step for the `(c, k)`-spread hybrid BP error. -/
theorem expectedSpreadErr_succ_le_large {ε_star : ℝ} (hεs : ε_star ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∀ (d c k r : ℕ) (ε ψ : ℝ), ε ∈ Set.Ico ε_star 1 →
      ψ ∈ Set.Icc (-1 : ℝ) 1 → C < ε ^ 2 * (d : ℝ) →
      expectedSpreadErr c k d ε ψ r ≤ (1 - ε) * largeEpsNu ε ε_star / (d : ℝ) →
      expectedSpreadErr c k d ε ψ (r + 1) ≤ (1 / 2 : ℝ) * expectedSpreadErr c k d ε ψ r := by
  obtain ⟨C, hC_pos, hbase_all⟩ := bpSqrtRatio_prod_contract_large_of_child_bound hεs
  refine ⟨C, hC_pos, fun d c k r ε ψ hε hψ hd hξ ↦ ?_⟩
  have hε₀ : 0 < ε := lt_of_lt_of_le hεs.1 hε.1
  have hε_oo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε₀, hε.2⟩
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hε.2.le⟩
  let M : LeafVec d (k + r) → LeafVec d (k + r) → ℝ := fun σ _ ↦ spreadErr c k ε ψ r σ
  have hM_bdd (σ x : LeafVec d (k + r)) : M σ x ∈ Set.Icc (0 : ℝ) 2 :=
    spreadErr_mem_Icc hε_icc hψ c k r σ
  have hM_flip (σ x : LeafVec d (k + r)) : M (flipConfig σ) x = M σ x :=
    spreadErr_flipConfig c k r ε ψ σ
  have hξ_eq : ∫ q, M q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε 0 (k + r)) =
      expectedSpreadErr c k d ε ψ r :=
    integral_fst_condTrueSubtreeCoinsMeasure d ε 0 (k + r) (spreadErr c k ε ψ r)
  have hbase := hbase_all d (k + r) ε 0 hε hd M hM_bdd hM_flip (hξ_eq.symm ▸ hξ)
  rw [hξ_eq] at hbase
  rw [expectedSpreadErr_def, ← integral_fst_condTrueSubtreeCoinsMeasure d ε 0 (k + (r + 1))]
  have hpt (q : LeafVec d (k + (r + 1)) × LeafVec d (k + (r + 1))) :
      spreadErr c k ε ψ (r + 1) q.1 ≤
        4 * |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε (k + r) (childLeafSlice q.1 i))) -
            (∏ i : Fin d, bpSqrtRatio ε (max (-1) (bpBelief ε (k + r) (childLeafSlice q.1 i) -
              M (childLeafSlice q.1 i) (childLeafSlice q.2 i))))| +
        4 * |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε (k + r) (childLeafSlice q.1 i))) -
            (∏ i : Fin d, bpSqrtRatio ε (min 1 (bpBelief ε (k + r) (childLeafSlice q.1 i) +
              M (childLeafSlice q.1 i) (childLeafSlice q.2 i))))| := by
    rw [spreadErr_def, spreadAdvMax_le_iff]; intro τ' hadm
    have hstep1 := abs_bpBelief_sub_spreadBpBelief_succ_le hε_oo hψ q.1 τ'
    have htrunc := abs_prod_bpSqrtRatio_sub_le_max_trunc hε₀.le hε.2
      (fun i ↦ bpBelief_mem_Icc hε_icc (k + r) (childLeafSlice q.1 i))
      (fun i ↦ spreadBpBelief_mem_Icc hε_icc hψ k r (childLeafSlice τ' i))
    simp_rw [← truncLow_def, ← truncHigh_def] at htrunc
    have hex := abs_prod_bpSqrtRatio_sub_le_extremal_trunc hε₀.le hε.2
      (x := fun i ↦ bpBelief ε (k + r) (childLeafSlice q.1 i))
      (z := fun i ↦ spreadBpBelief d ε ψ k r (childLeafSlice τ' i))
      (m := fun i ↦ M (childLeafSlice q.1 i) (childLeafSlice q.2 i))
      (fun i ↦ bpBelief_mem_Icc hε_icc (k + r) _)
      (fun i ↦ (hM_bdd (childLeafSlice q.1 i) (childLeafSlice q.2 i)).1) fun i ↦ by
        rw [abs_sub_comm]; dsimp [M]; rw [spreadErr_def]
        exact le_spreadAdvMax (f := fun w ↦
            |bpBelief ε (k + r) (childLeafSlice q.1 i) - spreadBpBelief d ε ψ k r w|)
          ((spreadAdmissible_succ_iff c k (Nat.le_add_right k r) q.1 τ').mp hadm i)
    have hmax_le : max
        |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε (k + r) (childLeafSlice q.1 i))) -
          (∏ i : Fin d, bpSqrtRatio ε (truncLow (bpBelief ε (k + r) (childLeafSlice q.1 i))
            (spreadBpBelief d ε ψ k r (childLeafSlice τ' i))))|
        |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε (k + r) (childLeafSlice q.1 i))) -
          (∏ i : Fin d, bpSqrtRatio ε (truncHigh (bpBelief ε (k + r) (childLeafSlice q.1 i))
            (spreadBpBelief d ε ψ k r (childLeafSlice τ' i))))| ≤
        |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε (k + r) (childLeafSlice q.1 i))) -
          (∏ i : Fin d, bpSqrtRatio ε (max (-1) (bpBelief ε (k + r) (childLeafSlice q.1 i) -
            M (childLeafSlice q.1 i) (childLeafSlice q.2 i))))| +
        |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε (k + r) (childLeafSlice q.1 i))) -
          (∏ i : Fin d, bpSqrtRatio ε (min 1 (bpBelief ε (k + r) (childLeafSlice q.1 i) +
            M (childLeafSlice q.1 i) (childLeafSlice q.2 i))))| :=
      max_le (hex.1.trans (le_add_of_nonneg_right (abs_nonneg _)))
        (hex.2.trans (le_add_of_nonneg_left (abs_nonneg _)))
    linarith
  have hint := integral_mono
    (.of_finite : Integrable _ (condTrueSubtreeCoinsMeasure d ε 0 (k + (r + 1)))) .of_finite hpt
  rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul] at hint
  have h1 : ∫ a, |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε (k + r) (childLeafSlice a.1 i))) -
      (∏ i : Fin d, bpSqrtRatio ε (max (-1) (bpBelief ε (k + r) (childLeafSlice a.1 i) -
        M (childLeafSlice a.1 i) (childLeafSlice a.2 i))))|
      ∂(condTrueSubtreeCoinsMeasure d ε 0 (k + (r + 1))) ≤
      (1 / 100 : ℝ) * expectedSpreadErr c k d ε ψ r := hbase.1
  have h2 : ∫ a, |(∏ i : Fin d, bpSqrtRatio ε (bpBelief ε (k + r) (childLeafSlice a.1 i))) -
      (∏ i : Fin d, bpSqrtRatio ε (min 1 (bpBelief ε (k + r) (childLeafSlice a.1 i) +
        M (childLeafSlice a.1 i) (childLeafSlice a.2 i))))|
      ∂(condTrueSubtreeCoinsMeasure d ε 0 (k + (r + 1))) ≤
      (1 / 100 : ℝ) * expectedSpreadErr c k d ε ψ r := hbase.2
  have hnn : 0 ≤ expectedSpreadErr c k d ε ψ r :=
    integral_nonneg fun σ ↦ (spreadErr_mem_Icc hε_icc hψ c k r σ).1
  linarith

private lemma threshold_pow_half_le_delta_spread {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    (hk : max 0 (2 * Real.log (1 / δ)) ≤ (k : ℝ)) : (1 / 2 : ℝ) ^ k ≤ δ := by
  rcases le_or_gt 1 δ with h1δ | hδ1
  · exact (pow_le_one₀ (by norm_num) (by norm_num)).trans h1δ
  · rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k), ← Real.exp_log hδ,
      Real.exp_le_exp, Real.log_pow, one_div, Real.log_inv]
    have hk' := (le_max_right (0 : ℝ) _).trans hk; rw [one_div, Real.log_inv] at hk'
    nlinarith [Real.log_neg hδ hδ1, Real.log_two_gt_d9]

/-- **Main `(c, k)`-spread adversary robustness theorem (`\label{thm:well-spread}`,
`main.tex:1696-1700`, proof `1850-1857`):** there exists a universal constant `C > 0` such that
for any `c, d : ℕ` and `ε ∈ (0, 1)` satisfying `C * log d < ε ^ 2 * d`, there exists `k : ℕ` such
that for every target accuracy `δ > 0`, there exists `t_0 ≥ k` such that for every `t ≥ t_0`,
there exists a randomized estimator `ALG` achieving expected total variation error at most `δ`
against every `(c, k)`-spread adversary `A`. -/
theorem thm_well_spread :
    ∃ C > 0, ∀ (c d : ℕ) (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 →
      C * Real.log (d : ℝ) < ε ^ 2 * (d : ℝ) →
      ∃ k : ℕ, ∀ δ > 0, ∃ t_0 : ℕ, k ≤ t_0 ∧ ∀ t ≥ t_0,
        ∃ ALG : LeafVec d t → Measure Bool,
          (∀ σ_L', IsProbabilityMeasure (ALG σ_L')) ∧
          ∀ (hk : k ≤ t) (A : LeafVec d t → PMF (LeafVec d t)),
            IsSpreadAdversary c k hk A →
            ∫ p, (∫ σ_L', probTvDist (posteriorRootGivenLeaves (Fin d) ε t p.2) (ALG σ_L')
                ∂(A p.2).toMeasure) ∂(rootLeafBroadcastMeasure (Fin d) ε t) ≤ δ := by
  obtain ⟨C_base, hC_base_pos, hbase⟩ := lem_contract_small_spread
  obtain ⟨C_large, hC_large_pos, hlarge⟩ :=
    expectedSpreadErr_succ_le_large (ε_star := 1 / 18) ⟨by norm_num, by norm_num⟩
  let C : ℝ := max (max C_base 5280) (2 * C_large)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5280)
    ((le_max_right C_base 5280).trans (le_max_left _ _))
  refine ⟨C, hC_pos, fun c d ε hε hd ↦ ?_⟩
  have hε_oo : ε ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hε.1], hε.2⟩
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨hε_oo.1.le, hε_oo.2.le⟩
  by_cases hd0 : d = 0
  · subst hd0; simp at hd
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨1, fun δ hδ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hε.2
    refine ⟨max 1 n, le_max_left _ _, fun t ht ↦ ?_⟩
    refine ⟨fun _ ↦ biasMeasure 0, fun _ ↦ inferInstance, fun _ A _ ↦ ?_⟩
    have hpt (p : Bool × LeafVec 1 t) :
        ∫ σ_L', probTvDist (posteriorRootGivenLeaves (Fin 1) ε t p.2) (biasMeasure 0)
            ∂(A p.2).toMeasure ≤ δ := by
      have htv : probTvDist (posteriorRootGivenLeaves (Fin 1) ε t p.2) (biasMeasure 0) ≤ δ := by
        rw [posteriorRootGivenLeaves_eq_biasMeasure (Fin 1) hε_oo t p.2,
          probTvDist_biasMeasure (bpBelief_mem_Icc hε_icc t p.2) (by norm_num), sub_zero]
        have h1 : |bpBelief ε t p.2| ≤ ε ^ t := abs_bpBelief_fin_one_le hε.1.le t p.2
        have h2 : ε ^ t ≤ ε ^ n :=
          pow_le_pow_of_le_one hε.1.le hε.2.le ((le_max_right 1 n).trans ht)
        linarith [abs_nonneg (bpBelief ε t p.2)]
      exact (integral_mono .of_finite (integrable_const _) fun _ ↦ htv).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    exact (integral_mono .of_finite (integrable_const _) hpt).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have hd2 : 2 ≤ d := by omega
  have hd2r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hlog2 : (1 / 2 : ℝ) < Real.log (d : ℝ) :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hd2r)
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have hd_base : C_base * Real.log (d : ℝ) ≤ ε ^ 2 * (d : ℝ) := by
    have hle : C_base ≤ C := (le_max_left C_base 5280).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right hle hlog_pos.le).trans hd.le
  have hd_5280 : 5280 * Real.log (d : ℝ) ≤ ε ^ 2 * (d : ℝ) := by
    have hle : (5280 : ℝ) ≤ C := (le_max_right C_base 5280).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right hle hlog_pos.le).trans hd.le
  have hd_large : C_large < ε ^ 2 * (d : ℝ) := by
    have hle : 2 * C_large ≤ C := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hle hlog_pos.le]
  obtain ⟨k, ψ, hψ, hinit⟩ := hbase c (1 / 18) ⟨by norm_num, by norm_num⟩ d ε hε hd_base
  have hψ_icc : ψ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
  have h0_eq : expectedSpreadErr c k d ε ψ 0 =
      ∫ σ_L, cFlipAdvMax c (fun σ_L' ↦
          |bpBelief ε k σ_L - expectedNoisyBpBelief d ε ψ k σ_L'|) σ_L
        ∂(leafBroadcastCondMeasure (Fin d) ε k true) := by
    rw [expectedSpreadErr_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ spreadErr_zero_eq_cFlipAdvMax c k
      ε ψ σ)
  have h0_le : expectedSpreadErr c k d ε ψ 0 ≤
      min (ε / 10) ((1 - ε) * largeEpsNu ε (1 / 18) / (10 * (d : ℝ))) := h0_eq.symm ▸ hinit
  have h0_nn : 0 ≤ expectedSpreadErr c k d ε ψ 0 :=
    integral_nonneg fun σ ↦ (spreadErr_mem_Icc hε_icc hψ_icc c k 0 σ).1
  have h0_le_two : expectedSpreadErr c k d ε ψ 0 ≤ 2 :=
    (integral_mono .of_finite (integrable_const _) fun σ ↦
      (spreadErr_mem_Icc hε_icc hψ_icc c k 0 σ).2).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have hstep (r : ℕ)
      (hr : expectedSpreadErr c k d ε ψ r ≤
        min (ε / 10) ((1 - ε) * largeEpsNu ε (1 / 18) / (10 * (d : ℝ)))) :
      expectedSpreadErr c k d ε ψ (r + 1) ≤ (1 / 2 : ℝ) * expectedSpreadErr c k d ε ψ r := by
    rcases le_or_gt ε (1 / 18) with hε_sm | hε_lg
    · have hd_33 : 33 < ε ^ 2 * (d : ℝ) := by linarith
      have hcontr : 8 * (d : ℝ) * Real.exp (-(1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) ≤ 1 / 2 := by
        have hd4 : (16 : ℝ) ≤ (d : ℝ) ^ 4 :=
          (by norm_num : (16 : ℝ) ≤ (2 : ℝ) ^ 4).trans (pow_le_pow_left₀ (by norm_num) hd2r 4)
        have h16 : 16 * (d : ℝ) ≤ Real.exp ((1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) :=
          (by nlinarith : 16 * (d : ℝ) ≤ (d : ℝ) ^ 5).trans
            ((show Real.exp ((5 : ℕ) * Real.log (d : ℝ)) = (d : ℝ) ^ 5 by
              rw [Real.exp_nat_mul, Real.exp_log (by positivity)]) ▸ Real.exp_le_exp.mpr (by
              norm_num; nlinarith [sq_pos_of_pos hε.1, hlog_pos]))
        rw [show -(1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2 = -((1 / 7 : ℝ) * ((d : ℝ) - 1) * ε ^ 2) by
          ring, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
      have hnn : 0 ≤ expectedSpreadErr c k d ε ψ r :=
        integral_nonneg fun σ ↦ (spreadErr_mem_Icc hε_icc hψ_icc c k r σ).1
      exact (expectedSpreadErr_succ_le_small ⟨hε.1, hε_sm⟩ hψ_icc hd_33
        (hr.trans (min_le_left _ _))).trans (mul_le_mul_of_nonneg_right hcontr hnn)
    · have hnu_pos : 0 < largeEpsNu ε (1 / 18) := largeEpsNu_pos (by norm_num) hε.2
      have h1m_pos : 0 < 1 - ε := by linarith [hε.2]
      have hr_lg : expectedSpreadErr c k d ε ψ r ≤ (1 - ε) * largeEpsNu ε (1 / 18) / (d : ℝ) :=
        (hr.trans (min_le_right _ _)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
      exact hlarge d c k r ε ψ ⟨hε_lg.le, hε.2⟩ hψ_icc hd_large hr_lg
  have hdecay (r : ℕ) :
      expectedSpreadErr c k d ε ψ r ≤ (1 / 2 : ℝ) ^ r * expectedSpreadErr c k d ε ψ 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hr : expectedSpreadErr c k d ε ψ r ≤
          min (ε / 10) ((1 - ε) * largeEpsNu ε (1 / 18) / (10 * (d : ℝ))) :=
        (ih.trans (mul_le_of_le_one_left h0_nn (pow_le_one₀ (by norm_num) (by norm_num)))).trans
          h0_le
      exact (hstep r hr).trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq
        (by rw [pow_succ']; ring))
  refine ⟨k, fun δ hδ ↦ ?_⟩
  let r₀ : ℕ := Nat.ceil (max 0 (2 * Real.log (1 / δ)))
  refine ⟨k + r₀, Nat.le_add_right k r₀, fun t ht ↦ ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = k + r := ⟨t - k, by omega⟩
  have hr_ge : r₀ ≤ r := by omega
  refine ⟨spreadBpAlg ε ψ k (Nat.le_add_right k r), fun _ ↦ inferInstance, fun hk A hA ↦ ?_⟩
  refine (expectedSpreadError_le_expectedSpreadAdvMax hk ε hA _).trans ?_
  have htv_eq (σ σ' : LeafVec d (k + r)) :
      probTvDist (posteriorRootGivenLeaves (Fin d) ε (k + r) σ)
          (spreadBpAlg ε ψ k (Nat.le_add_right k r) σ') =
        (1 / 2 : ℝ) * |bpBelief ε (k + r) σ - spreadBpBelief d ε ψ k r σ'| := by
    rw [spreadBpAlg_add_eq_biasMeasure, posteriorRootGivenLeaves_eq_biasMeasure (Fin d) hε_oo,
      probTvDist_biasMeasure (bpBelief_mem_Icc hε_icc (k + r) σ)
        (spreadBpBelief_mem_Icc hε_icc hψ_icc k r σ')]
    ring
  simp_rw [htv_eq, spreadAdvMax_const_mul c k hk (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [integral_const_mul]
  simp_rw [← spreadErr_def c k ε ψ r]
  rw [integral_rootLeafBroadcastMeasure_of_flip_invariant d ε (k + r)
      (spreadErr_flipConfig c k r ε ψ), ← expectedSpreadErr_def]
  have hpow : (1 / 2 : ℝ) ^ r ≤ δ :=
    threshold_pow_half_le_delta_spread hδ ((Nat.le_ceil _).trans (by exact_mod_cast hr_ge))
  have h1 := (hdecay r).trans (mul_le_mul_of_nonneg_left h0_le_two (pow_nonneg (by norm_num) r))
  linarith

end Papers.arxiv_2404_00768
