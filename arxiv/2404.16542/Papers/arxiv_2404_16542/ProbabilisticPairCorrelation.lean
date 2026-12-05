module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Hauke, Agamemnon Zafeiropoulos, "On
   inhomogeneous Poissonian pair correlations", arXiv:2404.16542v1,
   https://arxiv.org/abs/2404.16542v1, DOI: https://doi.org/10.1017/s0305004125000301. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.InhomPairCorrelation.Defs
public import PaperLib.NumberTheory.Equidistribution.InhomPairCorrelation.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2404_16542.ProbabilisticPairCorrelationMeasure
public import Papers.arxiv_2404_16542.ProbabilisticPairCorrelationDensity

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# Probabilistic Inhomogeneous Poissonian Pair Correlations

Proves the $O(N^{-1/2})$ variance bound and almost-sure convergence
$\lim_{N \to \infty} R_2(X, \gamma, s, N) = 2s \int_0^1 g(x)\,g(\{x + \gamma\})\,\mathrm{d}x$
for independent random variables distributed according to an $L^2([0, 1])$ probability density $g$.

## Main declarations

- `variance_pairCorrelationCount_le`
- `inhomPairCorrelation_ae_tendsto`
- `inhomPairCorrelation_ae_tendsto_iidMeasure`

## Source correspondence

- `main.tex`, Section 1 (`\label{wish_thm_}`, `\label{limit_}`)
  and Section 2.1 (`\label{second_moment}`).

## Formalization notes

In Section 2.1, the intermediate bound $\mathrm{Var}(R_2(\gamma; s, N)) \ll 1/N$ fails for general
unbounded $g \in L^2([0, 1])$ (see `Papers/arxiv_2404_16542/ErrataCounterexamples.lean`); the sharp
$O(N^{-1/2})$ bound proved here suffices for summability along $N_k = (k + 1)^3$.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2404_16542

private lemma sum_Icc_prod_ite_eq_le (N : ℕ) (π₁ π₂ : ℕ × ℕ → ℕ)
    (hπ₂ : π₂ = Prod.fst ∨ π₂ = Prod.snd) :
    ∑ p ∈ (Finset.Icc 1 N).offDiag, ∑ q ∈ (Finset.Icc 1 N).offDiag,
      (if π₁ p = π₂ q then (1 : ℝ) else 0) ≤ (N : ℝ) ^ 3 := by
  let S : Finset (ℕ × ℕ) := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
  have hsub : (Finset.Icc 1 N).offDiag ⊆ S := fun p hp ↦ by
    rw [Finset.mem_offDiag] at hp
    exact Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩
  have hnonneg : ∀ p q : ℕ × ℕ, 0 ≤ (if π₁ p = π₂ q then (1 : ℝ) else 0) := fun _ _ ↦ by
    split_ifs <;> norm_num
  have hle1 : ∑ p ∈ (Finset.Icc 1 N).offDiag, ∑ q ∈ (Finset.Icc 1 N).offDiag,
      (if π₁ p = π₂ q then (1 : ℝ) else 0) ≤
      ∑ p ∈ S, ∑ q ∈ S, (if π₁ p = π₂ q then (1 : ℝ) else 0) :=
    (Finset.sum_le_sum fun p _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ hnonneg p q).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
        Finset.sum_nonneg fun q _ ↦ hnonneg p q)
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hrow : ∀ a : ℕ, (∑ x ∈ Finset.Icc 1 N, if x = a then (N : ℝ) else 0) ≤ (N : ℝ) := fun a ↦ by
    rw [Finset.sum_ite_eq' (Finset.Icc 1 N) a (fun _ ↦ (N : ℝ))]
    split_ifs
    · exact le_rfl
    · exact Nat.cast_nonneg N
  have hinner : ∀ p : ℕ × ℕ, (∑ q ∈ S, if π₁ p = π₂ q then (1 : ℝ) else 0) ≤ (N : ℝ) := by
    intro p
    rcases hπ₂ with rfl | rfl
    · rw [Finset.sum_product]
      have h1 : ∀ m ∈ Finset.Icc 1 N, (∑ _n ∈ Finset.Icc 1 N, if π₁ p = m then (1 : ℝ) else 0) =
          if m = π₁ p then (N : ℝ) else 0 := fun m _ ↦ by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        by_cases hm : m = π₁ p
        · simp [hm]
        · simp [hm, Ne.symm hm]
      rw [Finset.sum_congr rfl h1]
      exact hrow (π₁ p)
    · rw [Finset.sum_product_right]
      have h1 : ∀ n ∈ Finset.Icc 1 N, (∑ _m ∈ Finset.Icc 1 N, if π₁ p = n then (1 : ℝ) else 0) =
          if n = π₁ p then (N : ℝ) else 0 := fun n _ ↦ by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        by_cases hn : n = π₁ p
        · simp [hn]
        · simp [hn, Ne.symm hn]
      rw [Finset.sum_congr rfl h1]
      exact hrow (π₁ p)
  have hS_card : (S.card : ℝ) = (N : ℝ) ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul, hcard, sq]
  calc ∑ p ∈ (Finset.Icc 1 N).offDiag, ∑ q ∈ (Finset.Icc 1 N).offDiag,
        (if π₁ p = π₂ q then (1 : ℝ) else 0)
      ≤ ∑ p ∈ S, ∑ q ∈ S, (if π₁ p = π₂ q then (1 : ℝ) else 0) := hle1
    _ ≤ ∑ _p ∈ S, (N : ℝ) := Finset.sum_le_sum fun p _ ↦ hinner p
    _ = (S.card : ℝ) * (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (N : ℝ) ^ 3 := by rw [hS_card]; ring

/-- $O(N^{-1/2})$ variance bound for $R_2(X, \gamma, s, N)$ when $N > 2s$. -/
theorem variance_pairCorrelationCount_le
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ℙ]
    (γ : ℝ) (g : ℝ → ℝ)
    (hgL2 : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    (hg1 : ∫ x in (0 : ℝ)..1, g x = 1)
    (X : ℕ → Ω → ℝ) (hXm : ∀ n : ℕ, Measurable (X n))
    (hXind : ProbabilityTheory.iIndepFun X ℙ)
    (hXunif : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ℙ.real {ω | X n ω < t} = ∫ x in (0 : ℝ)..t, g x)
    {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 * s < (N : ℝ) →
      ∫ ω, (Real.inhomPairCorrelationCount (fun n ↦ X n ω) γ s N -
        ∫ ω', Real.inhomPairCorrelationCount (fun n ↦ X n ω') γ s N ∂ℙ) ^ 2 ∂ℙ ≤
        C / Real.sqrt (N : ℝ) := by
  set M₂ : ℝ := ∫ u in (0 : ℝ)..1, g u ^ 2
  have hM₂_nn : 0 ≤ M₂ := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  refine ⟨4 * s * M₂ + 4 * M₂ * Real.sqrt M₂ * (2 * s) * Real.sqrt (2 * s), by positivity,
    fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ by subst h0; simp at hN_pos)
  let r : ℝ := s / (N : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 / 2 := by dsimp [r]; rw [div_lt_iff₀ hN_pos]; linarith
  have hprob_ν : IsProbabilityMeasure (densityMeasure g) :=
    isProbabilityMeasure_densityMeasure g hgL2 hgnn hg1
  let K : ℝ → ℝ → ℝ := fun x y ↦ pairInd γ r x y
  let μ : ℝ := ∫ x, (∫ y, K x y ∂(densityMeasure g)) ∂(densityMeasure g)
  have hK_meas : Measurable (Function.uncurry K) := measurable_pairInd γ r
  have hK_bdd : ∀ x y : ℝ, |K x y| ≤ 1 := abs_pairInd_le_one γ r
  have hK_int2 : Integrable (Function.uncurry K) ((densityMeasure g).prod (densityMeasure g)) :=
    integrable_of_abs_le hK_meas 1 (fun u ↦ hK_bdd u.1 u.2)
  have hpair_exp : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → a ≠ b →
      ∫ ω, K (X a ω) (X b ω) ∂ℙ = μ := fun {a b} ha hb hab ↦ by
    have hmap_a := measure_map_eq_withDensity_of_cdf ℙ g hgL2 hgnn hg1 (X a) (hXm a) (hXunif a ha)
    have hmap_b := measure_map_eq_withDensity_of_cdf ℙ g hgL2 hgnn hg1 (X b) (hXm b) (hXunif b hb)
    have hmap_ab : Measure.map (fun ω ↦ (X a ω, X b ω)) ℙ =
        (densityMeasure g).prod (densityMeasure g) := by
      rw [(hXind.indepFun hab).map_prod_eq_prod_map_map (hXm a).aemeasurable (hXm b).aemeasurable,
        hmap_a, hmap_b]
    change ∫ ω, (Function.uncurry K) (X a ω, X b ω) ∂ℙ = μ
    rw [← integral_map ((hXm a).prodMk (hXm b)).aemeasurable hK_meas.aestronglyMeasurable,
      hmap_ab, integral_prod _ hK_int2]
    rfl
  have hμ_nn : 0 ≤ μ :=
    integral_nonneg fun x ↦ integral_nonneg fun y ↦ pairInd_nonneg γ r x y
  have hμ_le_one : μ ≤ 1 := by
    have h1 : ∀ x : ℝ, (∫ y, K x y ∂(densityMeasure g)) ≤ 1 := fun x ↦ by
      have hnorm : ‖∫ y, K x y ∂(densityMeasure g)‖ ≤ (1 : ℝ) * (densityMeasure g).real Set.univ :=
        norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]; exact hK_bdd x y)
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at hnorm
      exact (abs_le.mp hnorm).2
    have hnorm2 : ‖∫ x, (∫ y, K x y ∂(densityMeasure g)) ∂(densityMeasure g)‖ ≤
        (1 : ℝ) * (densityMeasure g).real Set.univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y ↦ pairInd_nonneg γ r x y)]
        exact h1 x)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at hnorm2
    exact (abs_le.mp hnorm2).2
  have hμ_le_M₂ : μ ≤ 2 * r * M₂ := by
    let ψ : ℝ → ℝ := fun u ↦ if Real.distInt (u - γ) ≤ r then 1 else 0
    have hψ_meas : Measurable ψ :=
      Measurable.ite (measurableSet_Iic.preimage
        (Real.continuous_distInt.measurable.comp (measurable_id.sub measurable_const)))
        measurable_const measurable_const
    have hψ_per : Function.Periodic ψ 1 := fun u ↦ by
      simp only [ψ, show u + 1 - γ = (u - γ) + 1 by ring, Real.distInt_add_one]
    have hψ_bdd : ∀ u : ℝ, |ψ u| ≤ 1 := fun u ↦ by simp only [ψ]; split_ifs <;> norm_num
    rw [(hpair_exp (by omega) (by omega) (by decide : (1 : ℕ) ≠ 2)).symm]
    change ∫ ω, ψ (X 1 ω - X 2 ω) ∂ℙ ≤ 2 * r * M₂
    rw [integral_periodic_sub_eq_corrDensity ℙ g hgL2 hgnn hg1 X hXm hXind hXunif
      (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) (by decide : (1 : ℕ) ≠ 2) ψ hψ_meas hψ_per hψ_bdd]
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ ψ t * corrDensity g t) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (integrable_of_abs_le (hψ_meas.mul (continuous_corrDensity g hgL2 hgnn).measurable) M₂
          (fun t ↦ by
            rw [abs_mul]
            exact (mul_le_mul (hψ_bdd t) (abs_corrDensity_le g hgL2 hgnn t) (abs_nonneg _)
              zero_le_one).trans_eq (one_mul _)))
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ ψ t * M₂) volume 0 1 :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (integrable_of_abs_le hψ_meas 1 hψ_bdd)).mul_const M₂
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun t _ ↦ by
      have hψ_nn : 0 ≤ ψ t := by simp only [ψ]; split_ifs <;> norm_num
      exact mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_corrDensity_le g hgL2 hgnn t)) hψ_nn
    rw [intervalIntegral.integral_mul_const, integral_distInt_le_eq hr0 hr1] at hmono
    exact hmono.trans_eq (by ring)
  let D : Finset (ℕ × ℕ) := (Finset.Icc 1 N).offDiag
  have hD_mem : ∀ p ∈ D, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 := fun p hp ↦ by
    rw [Finset.mem_offDiag, Finset.mem_Icc, Finset.mem_Icc] at hp
    exact ⟨hp.1.1, hp.2.1.1, hp.2.2⟩
  let K₀ : ℝ → ℝ → ℝ := fun x y ↦ K x y - μ
  have hK₀_meas : Measurable (Function.uncurry K₀) := hK_meas.sub measurable_const
  have hK₀_bdd : ∀ x y : ℝ, |K₀ x y| ≤ 2 := fun x y ↦ by
    dsimp [K₀]
    calc |K x y - μ| ≤ |K x y| + |μ| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hK_bdd x y) (by rw [abs_of_nonneg hμ_nn]; exact hμ_le_one)
      _ = 2 := by norm_num
  have hint_K : ∀ p ∈ D, Integrable (fun ω : Ω ↦ K (X p.1 ω) (X p.2 ω)) ℙ := fun p _ ↦
    integrable_of_abs_le (hK_meas.comp ((hXm p.1).prodMk (hXm p.2))) 1 (fun _ ↦ hK_bdd _ _)
  have hpc : ∀ ω : Ω, Real.inhomPairCorrelationCount (fun n ↦ X n ω) γ s N =
      (1 / (N : ℝ)) * ∑ p ∈ D, K (X p.1 ω) (X p.2 ω) := fun ω ↦
    pairCorrelationCount_eq_sum _ γ s N
  have hexp_R2 : ∫ ω', Real.inhomPairCorrelationCount (fun n ↦ X n ω') γ s N ∂ℙ =
      (1 / (N : ℝ)) * ((D.card : ℝ) * μ) := by
    simp_rw [hpc]
    rw [integral_const_mul, integral_finsetSum D hint_K]
    have hsum : ∑ p ∈ D, ∫ ω', K (X p.1 ω') (X p.2 ω') ∂ℙ = (D.card : ℝ) * μ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨h1, h2, h12⟩ := hD_mem p hp
      exact hpair_exp h1 h2 h12
    rw [hsum]
  have hint_prod : ∀ p ∈ D, ∀ q ∈ D,
      Integrable (fun ω : Ω ↦ K₀ (X p.1 ω) (X p.2 ω) * K₀ (X q.1 ω) (X q.2 ω)) ℙ :=
    fun p _ q _ ↦ integrable_of_abs_le
      ((hK₀_meas.comp ((hXm p.1).prodMk (hXm p.2))).mul
        (hK₀_meas.comp ((hXm q.1).prodMk (hXm q.2))))
      4 (fun ω ↦ by
        rw [abs_mul]
        exact (mul_le_mul (hK₀_bdd (X p.1 ω) (X p.2 ω)) (hK₀_bdd (X q.1 ω) (X q.2 ω))
          (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
  have hvar_eq : ∫ ω, (Real.inhomPairCorrelationCount (fun n ↦ X n ω) γ s N -
      ∫ ω', Real.inhomPairCorrelationCount (fun n ↦ X n ω') γ s N ∂ℙ) ^ 2 ∂ℙ =
      (1 / (N : ℝ) ^ 2) * ∑ p ∈ D, ∑ q ∈ D,
        ∫ ω, K₀ (X p.1 ω) (X p.2 ω) * K₀ (X q.1 ω) (X q.2 ω) ∂ℙ := by
    have hsub : ∀ ω : Ω, (Real.inhomPairCorrelationCount (fun n ↦ X n ω) γ s N -
        ∫ ω', Real.inhomPairCorrelationCount (fun n ↦ X n ω') γ s N ∂ℙ) ^ 2 =
        (1 / (N : ℝ) ^ 2) * ∑ p ∈ D, ∑ q ∈ D,
          K₀ (X p.1 ω) (X p.2 ω) * K₀ (X q.1 ω) (X q.2 ω) := fun ω ↦ by
      rw [hexp_R2, hpc]
      have hdiff : (1 / (N : ℝ)) * ∑ p ∈ D, K (X p.1 ω) (X p.2 ω) -
          (1 / (N : ℝ)) * ((D.card : ℝ) * μ) =
          (1 / (N : ℝ)) * ∑ p ∈ D, K₀ (X p.1 ω) (X p.2 ω) := by
        have hcard : (D.card : ℝ) * μ = ∑ _p ∈ D, μ := by rw [Finset.sum_const, nsmul_eq_mul]
        rw [hcard, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [hdiff, mul_pow, one_div_pow, sq (∑ p ∈ D, K₀ (X p.1 ω) (X p.2 ω)),
        Finset.sum_mul_sum]
    simp_rw [hsub]
    rw [integral_const_mul, integral_finsetSum D fun p hp ↦
      integrable_finsetSum D fun q hq ↦ hint_prod p hp q hq]
    congr 1
    exact Finset.sum_congr rfl fun p hp ↦ integral_finsetSum D fun q hq ↦ hint_prod p hp q hq
  let B₀ : ℝ := M₂ * Real.sqrt M₂ * (2 * r) * Real.sqrt (2 * r)
  have hB₀_nn : 0 ≤ B₀ := by positivity
  have hslice_le : ∀ γ' : ℝ, ∫ x, condSlice g γ' r x ^ 2 ∂(densityMeasure g) ≤ B₀ := fun γ' ↦
    integral_densityMeasure_condSlice_sq_le hgL2 hgnn hr0 hr1
  have hslice_int2 : ∀ γ' : ℝ, Integrable (fun x : ℝ ↦ condSlice g γ' r x ^ 2) (densityMeasure g) :=
    fun γ' ↦ integrable_of_abs_le ((measurable_condSlice hgL2 hgnn γ' r).pow_const 2)
      (Real.sqrt (2 * r * M₂) ^ 2) (fun x ↦ by
        rw [abs_sq]
        have h1 := condSlice_nonneg g γ' r x
        have h2 : condSlice g γ' r x ≤ Real.sqrt (2 * r * M₂) :=
          condSlice_le_sqrt hgL2 hgnn hr0 hr1 x
        dsimp only [M₂]
        exact pow_le_pow_left₀ h1 h2 2)
  have hslice_int1 : ∀ γ' : ℝ, Integrable (condSlice g γ' r) (densityMeasure g) := fun γ' ↦
    integrable_of_abs_le (measurable_condSlice hgL2 hgnn γ' r) (Real.sqrt (2 * r * M₂))
      (fun x ↦ by
        rw [abs_of_nonneg (condSlice_nonneg g γ' r x)]
        exact condSlice_le_sqrt hgL2 hgnn hr0 hr1 x)
  have hslice_mean_pos : ∫ x, condSlice g γ r x ∂(densityMeasure g) = μ :=
    integral_congr_ae (ae_of_all _ fun x ↦ condSlice_eq_densityMeasure hgL2 γ r x)
  have hslice_mean_neg : ∫ x, condSlice g (-γ) r x ∂(densityMeasure g) = μ := by
    dsimp [μ]
    rw [integral_integral_swap hK_int2]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (condSlice_neg_eq hgL2 γ r x).symm)
  have hshared1 : ∀ {a b c : ℕ}, 1 ≤ a → 1 ≤ b → 1 ≤ c →
      a ≠ b → a ≠ c → b ≠ c →
      ∀ (φ ψ : ℝ → ℝ → ℝ) (γ₁ γ₂ : ℝ),
        Measurable (Function.uncurry φ) → Measurable (Function.uncurry ψ) →
        (∀ x y : ℝ, |φ x y| ≤ 2) → (∀ x z : ℝ, |ψ x z| ≤ 2) →
        (∀ x : ℝ, (∫ y, φ x y ∂(densityMeasure g)) = condSlice g γ₁ r x - μ) →
        (∀ x : ℝ, (∫ z, ψ x z ∂(densityMeasure g)) = condSlice g γ₂ r x - μ) →
        (∫ x, condSlice g γ₁ r x ∂(densityMeasure g) = μ) →
        (∫ x, condSlice g γ₂ r x ∂(densityMeasure g) = μ) →
        ∫ ω, φ (X a ω) (X b ω) * ψ (X a ω) (X c ω) ∂ℙ ≤ B₀ := by
    intro a b c ha hb hc hab hac hbc φ ψ γ₁ γ₂ hφ_m hψ_m hφ_b hψ_b hφ_i hψ_i hm1 hm2
    rw [integral_triple_indep ℙ g hgL2 hgnn hg1 X hXm hXind hXunif ha hb hc hab hac hbc
      φ ψ hφ_m hψ_m hφ_b hψ_b]
    simp_rw [hφ_i, hψ_i]
    have hexp : ∀ x : ℝ, (condSlice g γ₁ r x - μ) * (condSlice g γ₂ r x - μ) =
        condSlice g γ₁ r x * condSlice g γ₂ r x -
          μ * condSlice g γ₁ r x - μ * condSlice g γ₂ r x + μ ^ 2 := fun x ↦ by ring
    simp_rw [hexp]
    have hprod12 : Integrable (fun x : ℝ ↦ condSlice g γ₁ r x * condSlice g γ₂ r x)
        (densityMeasure g) :=
      integrable_mul_of_sq (measurable_condSlice hgL2 hgnn γ₁ r).aestronglyMeasurable
        (measurable_condSlice hgL2 hgnn γ₂ r).aestronglyMeasurable
        (hslice_int2 γ₁) (hslice_int2 γ₂)
    have hint_s1 : Integrable (fun x : ℝ ↦ condSlice g γ₁ r x * condSlice g γ₂ r x -
        μ * condSlice g γ₁ r x) (densityMeasure g) :=
      hprod12.sub ((hslice_int1 γ₁).const_mul μ)
    have hint_s2 : Integrable (fun x : ℝ ↦ (condSlice g γ₁ r x * condSlice g γ₂ r x -
        μ * condSlice g γ₁ r x) - μ * condSlice g γ₂ r x) (densityMeasure g) :=
      hint_s1.sub ((hslice_int1 γ₂).const_mul μ)
    rw [integral_add hint_s2 (integrable_const (μ ^ 2)),
      integral_sub hint_s1 ((hslice_int1 γ₂).const_mul μ),
      integral_sub hprod12 ((hslice_int1 γ₁).const_mul μ),
      integral_const_mul, integral_const_mul, hm1, hm2, integral_const, probReal_univ, one_smul]
    have hle_half : ∫ x, condSlice g γ₁ r x * condSlice g γ₂ r x ∂(densityMeasure g) ≤
        ∫ x, (1 / 2 : ℝ) * (condSlice g γ₁ r x ^ 2 + condSlice g γ₂ r x ^ 2)
          ∂(densityMeasure g) :=
      integral_mono hprod12 (((hslice_int2 γ₁).add (hslice_int2 γ₂)).const_mul (1 / 2))
        (fun x ↦ by nlinarith [sq_nonneg (condSlice g γ₁ r x - condSlice g γ₂ r x)])
    rw [integral_const_mul, integral_add (hslice_int2 γ₁) (hslice_int2 γ₂)] at hle_half
    have h1 := hslice_le γ₁
    have h2 := hslice_le γ₂
    nlinarith [sq_nonneg μ]
  have hK_rev_meas : Measurable (Function.uncurry fun x y : ℝ ↦ K₀ y x) :=
    hK₀_meas.comp measurable_swap
  have hK_rev_bdd : ∀ x y : ℝ, |K₀ y x| ≤ 2 := fun x y ↦ hK₀_bdd y x
  have hK_int_pos : ∀ x : ℝ, (∫ y, K₀ x y ∂(densityMeasure g)) = condSlice g γ r x - μ :=
    fun x ↦ by
      dsimp [K₀]
      have hint_row : Integrable (fun y : ℝ ↦ K x y) (densityMeasure g) :=
        integrable_of_abs_le (hK_meas.comp (measurable_const.prodMk measurable_id)) 1
          (fun y ↦ hK_bdd x y)
      rw [integral_sub hint_row (integrable_const μ),
        integral_const, probReal_univ, one_smul, condSlice_eq_densityMeasure hgL2 γ r x]
  have hK_int_neg : ∀ x : ℝ, (∫ y, K₀ y x ∂(densityMeasure g)) = condSlice g (-γ) r x - μ :=
    fun x ↦ by
      dsimp [K₀]
      have hint_col : Integrable (fun y : ℝ ↦ K y x) (densityMeasure g) :=
        integrable_of_abs_le (hK_meas.comp (measurable_id.prodMk measurable_const)) 1
          (fun y ↦ hK_bdd y x)
      rw [integral_sub hint_col (integrable_const μ),
        integral_const, probReal_univ, one_smul, condSlice_neg_eq hgL2 γ r x]
  have hsame_or_rev : ∀ {a b c d : ℕ}, 1 ≤ a → 1 ≤ b → a ≠ b →
      ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      ∫ ω, K₀ (X a ω) (X b ω) * K₀ (X c ω) (X d ω) ∂ℙ ≤ μ := by
    intro a b c d ha hb hab hor
    have hexp_ab : ∫ ω, K (X a ω) (X b ω) ∂ℙ = μ := hpair_exp ha hb hab
    have hint_a : Integrable (fun ω : Ω ↦ K (X a ω) (X b ω)) ℙ :=
      integrable_of_abs_le (hK_meas.comp ((hXm a).prodMk (hXm b))) 1 (fun _ ↦ hK_bdd _ _)
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hexp_sq : ∀ ω : Ω, K₀ (X a ω) (X b ω) * K₀ (X a ω) (X b ω) =
          K (X a ω) (X b ω) - 2 * μ * K (X a ω) (X b ω) + μ ^ 2 := fun ω ↦ by
        dsimp [K₀]
        have hsq := pairInd_sq γ r (X a ω) (X b ω)
        change (pairInd γ r (X a ω) (X b ω) - μ) * (pairInd γ r (X a ω) (X b ω) - μ) =
          pairInd γ r (X a ω) (X b ω) - 2 * μ * pairInd γ r (X a ω) (X b ω) + μ ^ 2
        nlinarith
      have hint_sub : Integrable (fun ω : Ω ↦ K (X a ω) (X b ω) - 2 * μ * K (X a ω) (X b ω)) ℙ :=
        hint_a.sub (hint_a.const_mul (2 * μ))
      simp_rw [hexp_sq]
      rw [integral_add hint_sub (integrable_const (μ ^ 2)),
        integral_sub hint_a (hint_a.const_mul (2 * μ)), integral_const_mul, hexp_ab,
        integral_const, probReal_univ, one_smul]
      nlinarith [sq_nonneg μ]
    · have hint_ba : Integrable (fun ω : Ω ↦ K (X b ω) (X a ω)) ℙ :=
        integrable_of_abs_le (hK_meas.comp ((hXm b).prodMk (hXm a))) 1 (fun _ ↦ hK_bdd _ _)
      have hint_ab_ba : Integrable (fun ω : Ω ↦ K (X a ω) (X b ω) * K (X b ω) (X a ω)) ℙ :=
        integrable_of_abs_le
          ((hK_meas.comp ((hXm a).prodMk (hXm b))).mul (hK_meas.comp ((hXm b).prodMk (hXm a))))
          1 (fun ω ↦ by
            rw [abs_mul]
            exact (mul_le_mul (hK_bdd (X a ω) (X b ω)) (hK_bdd (X b ω) (X a ω))
              (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      have hexp_rev : ∀ ω : Ω, K₀ (X a ω) (X b ω) * K₀ (X b ω) (X a ω) =
          K (X a ω) (X b ω) * K (X b ω) (X a ω) -
            μ * K (X a ω) (X b ω) - μ * K (X b ω) (X a ω) + μ ^ 2 := fun ω ↦ by
        dsimp [K₀]; ring
      have hint_r1 : Integrable
          (fun ω : Ω ↦ K (X a ω) (X b ω) * K (X b ω) (X a ω) - μ * K (X a ω) (X b ω)) ℙ :=
        hint_ab_ba.sub (hint_a.const_mul μ)
      have hint_r2 : Integrable
          (fun ω : Ω ↦ (K (X a ω) (X b ω) * K (X b ω) (X a ω) - μ * K (X a ω) (X b ω)) -
            μ * K (X b ω) (X a ω)) ℙ :=
        hint_r1.sub (hint_ba.const_mul μ)
      simp_rw [hexp_rev]
      rw [integral_add hint_r2 (integrable_const (μ ^ 2)),
        integral_sub hint_r1 (hint_ba.const_mul μ),
        integral_sub hint_ab_ba (hint_a.const_mul μ),
        integral_const_mul, integral_const_mul, hexp_ab, hpair_exp hb ha hab.symm,
        integral_const, probReal_univ, one_smul]
      have hle_k : ∫ ω, K (X a ω) (X b ω) * K (X b ω) (X a ω) ∂ℙ ≤ μ := by
        rw [← hexp_ab]
        exact integral_mono hint_ab_ba hint_a fun ω ↦
          mul_le_of_le_one_right (pairInd_nonneg γ r (X a ω) (X b ω))
            (pairInd_le_one γ r (X b ω) (X a ω))
      nlinarith [sq_nonneg μ]
  have hcov_bound : ∀ p ∈ D, ∀ q ∈ D,
      ∫ ω, K₀ (X p.1 ω) (X p.2 ω) * K₀ (X q.1 ω) (X q.2 ω) ∂ℙ ≤
        μ * (if p = q then (1 : ℝ) else 0) + μ * (if p = (q.2, q.1) then (1 : ℝ) else 0) +
        B₀ * ((if p.1 = q.1 then (1 : ℝ) else 0) + (if p.1 = q.2 then (1 : ℝ) else 0) +
          (if p.2 = q.1 then (1 : ℝ) else 0) + (if p.2 = q.2 then (1 : ℝ) else 0)) := by
    intro p hp q hq
    obtain ⟨hp1, hp2, hp12⟩ := hD_mem p hp
    obtain ⟨hq1, hq2, hq12⟩ := hD_mem q hq
    have h4 : ∀ (b1 b2 b3 b4 : Prop) [Decidable b1] [Decidable b2] [Decidable b3] [Decidable b4],
        b1 ∨ b2 ∨ b3 ∨ b4 →
        B₀ ≤ B₀ * ((if b1 then (1 : ℝ) else 0) + (if b2 then (1 : ℝ) else 0) +
          (if b3 then (1 : ℝ) else 0) + (if b4 then (1 : ℝ) else 0)) := by
      intro b1 b2 b3 b4 _ _ _ _ hor
      refine le_mul_of_one_le_right hB₀_nn ?_
      rcases hor with h | h | h | h <;> simp [h] <;> split_ifs <;> norm_num
    by_cases h11 : p.1 = q.1
    · by_cases h22 : p.2 = q.2
      · have hpq : p = q := Prod.ext h11 h22
        have hle := hsame_or_rev hp1 hp2 hp12 (Or.inl ⟨h11, h22⟩)
        rw [hpq] at hle
        simp only [hpq, ↓reduceIte, mul_one]
        have hnonneg : 0 ≤ μ * (if q = (q.2, q.1) then (1 : ℝ) else 0) +
            B₀ * (1 + (if q.1 = q.2 then (1 : ℝ) else 0) +
              (if q.2 = q.1 then (1 : ℝ) else 0) + 1) := by positivity
        linarith
      · have hle : ∫ ω, K₀ (X p.1 ω) (X p.2 ω) * K₀ (X q.1 ω) (X q.2 ω) ∂ℙ ≤ B₀ := by
          rw [← h11]
          exact hshared1 hp1 hp2 hq2 hp12 (h11 ▸ hq12) h22 K₀ K₀ γ γ hK₀_meas hK₀_meas
            hK₀_bdd hK₀_bdd hK_int_pos hK_int_pos hslice_mean_pos hslice_mean_pos
        have hB := h4 (p.1 = q.1) (p.1 = q.2) (p.2 = q.1) (p.2 = q.2) (Or.inl h11)
        have hnonneg : 0 ≤ μ * (if p = q then (1 : ℝ) else 0) +
            μ * (if p = (q.2, q.1) then (1 : ℝ) else 0) := by positivity
        linarith
    · by_cases h12 : p.1 = q.2
      · by_cases h21 : p.2 = q.1
        · have hprev : p = (q.2, q.1) := Prod.ext h12 h21
          have hle := hsame_or_rev hp1 hp2 hp12 (Or.inr ⟨h12, h21⟩)
          rw [hprev] at hle
          simp only [hprev, ↓reduceIte, mul_one]
          have hnonneg : 0 ≤ μ * (if (q.2, q.1) = q then (1 : ℝ) else 0) +
              B₀ * ((if q.2 = q.1 then (1 : ℝ) else 0) + 1 + 1 +
                (if q.1 = q.2 then (1 : ℝ) else 0)) := by positivity
          linarith
        · have hle : ∫ ω, K₀ (X p.1 ω) (X p.2 ω) * K₀ (X q.1 ω) (X q.2 ω) ∂ℙ ≤ B₀ := by
            rw [← h12]
            exact hshared1 hp1 hp2 hq1 hp12 (h12 ▸ hq12.symm) h21 K₀ (fun x y ↦ K₀ y x) γ (-γ)
              hK₀_meas hK_rev_meas hK₀_bdd hK_rev_bdd hK_int_pos hK_int_neg
              hslice_mean_pos hslice_mean_neg
          have hB := h4 (p.1 = q.1) (p.1 = q.2) (p.2 = q.1) (p.2 = q.2) (Or.inr (Or.inl h12))
          have hnonneg : 0 ≤ μ * (if p = q then (1 : ℝ) else 0) +
              μ * (if p = (q.2, q.1) then (1 : ℝ) else 0) := by positivity
          linarith
      · by_cases h21 : p.2 = q.1
        · have hle : ∫ ω, K₀ (X p.1 ω) (X p.2 ω) * K₀ (X q.1 ω) (X q.2 ω) ∂ℙ ≤ B₀ := by
            rw [← h21]
            exact hshared1 hp2 hp1 hq2 hp12.symm (h21 ▸ hq12) h12 (fun x y ↦ K₀ y x) K₀ (-γ) γ
              hK_rev_meas hK₀_meas hK_rev_bdd hK₀_bdd hK_int_neg hK_int_pos
              hslice_mean_neg hslice_mean_pos
          have hB := h4 (p.1 = q.1) (p.1 = q.2) (p.2 = q.1) (p.2 = q.2)
            (Or.inr (Or.inr (Or.inl h21)))
          have hnonneg : 0 ≤ μ * (if p = q then (1 : ℝ) else 0) +
              μ * (if p = (q.2, q.1) then (1 : ℝ) else 0) := by positivity
          linarith
        · by_cases h22 : p.2 = q.2
          · have hle : ∫ ω, K₀ (X p.1 ω) (X p.2 ω) * K₀ (X q.1 ω) (X q.2 ω) ∂ℙ ≤ B₀ := by
              rw [← h22]
              exact hshared1 hp2 hp1 hq1 hp12.symm (h22 ▸ hq12.symm) h11
                (fun x y ↦ K₀ y x) (fun x y ↦ K₀ y x) (-γ) (-γ) hK_rev_meas hK_rev_meas
                hK_rev_bdd hK_rev_bdd hK_int_neg hK_int_neg hslice_mean_neg hslice_mean_neg
            have hB := h4 (p.1 = q.1) (p.1 = q.2) (p.2 = q.1) (p.2 = q.2)
              (Or.inr (Or.inr (Or.inr h22)))
            have hnonneg : 0 ≤ μ * (if p = q then (1 : ℝ) else 0) +
                μ * (if p = (q.2, q.1) then (1 : ℝ) else 0) := by positivity
            linarith
          · have hind : ProbabilityTheory.IndepFun (fun ω ↦ (X p.1 ω, X p.2 ω))
                (fun ω ↦ (X q.1 ω, X q.2 ω)) ℙ :=
              hXind.indepFun_prodMk_prodMk hXm p.1 p.2 q.1 q.2 h11 h12 h21 h22
            have hint0 : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → a ≠ b →
                ∫ ω, (Function.uncurry K₀) (X a ω, X b ω) ∂ℙ = 0 := fun {a b} ha hb hab ↦ by
              dsimp only [Function.uncurry]
              have hint_a : Integrable (fun ω ↦ K (X a ω) (X b ω)) ℙ :=
                integrable_of_abs_le (hK_meas.comp ((hXm a).prodMk (hXm b))) 1
                  (fun _ ↦ hK_bdd _ _)
              have hconst : ∫ _ : Ω, μ ∂ℙ = μ := by simp
              change ∫ ω, (K (X a ω) (X b ω) - μ) ∂ℙ = 0
              rw [integral_sub hint_a (integrable_const μ), hpair_exp ha hb hab, hconst, sub_self]
            have heq0 : ∫ ω, K₀ (X p.1 ω) (X p.2 ω) * K₀ (X q.1 ω) (X q.2 ω) ∂ℙ = 0 := by
              change ∫ ω, (Function.uncurry K₀) (X p.1 ω, X p.2 ω) *
                (Function.uncurry K₀) (X q.1 ω, X q.2 ω) ∂ℙ = 0
              rw [hind.integral_fun_comp_mul_comp ((hXm p.1).prodMk (hXm p.2)).aemeasurable
                ((hXm q.1).prodMk (hXm q.2)).aemeasurable
                hK₀_meas.aestronglyMeasurable hK₀_meas.aestronglyMeasurable,
                hint0 hp1 hp2 hp12, hint0 hq1 hq2 hq12, mul_zero]
            rw [heq0]
            positivity
  have hsum_bound : ∑ p ∈ D, ∑ q ∈ D,
      ∫ ω, K₀ (X p.1 ω) (X p.2 ω) * K₀ (X q.1 ω) (X q.2 ω) ∂ℙ ≤
      2 * (N : ℝ) ^ 2 * μ + 4 * (N : ℝ) ^ 3 * B₀ := by
    have hle1 : ∑ p ∈ D, ∑ q ∈ D,
        ∫ ω, K₀ (X p.1 ω) (X p.2 ω) * K₀ (X q.1 ω) (X q.2 ω) ∂ℙ ≤
        ∑ p ∈ D, ∑ q ∈ D,
          (μ * (if p = q then (1 : ℝ) else 0) + μ * (if p = (q.2, q.1) then (1 : ℝ) else 0) +
          B₀ * ((if p.1 = q.1 then (1 : ℝ) else 0) + (if p.1 = q.2 then (1 : ℝ) else 0) +
            (if p.2 = q.1 then (1 : ℝ) else 0) + (if p.2 = q.2 then (1 : ℝ) else 0))) :=
      Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hcov_bound p hp q hq
    have hD_card_le : (D.card : ℝ) ≤ (N : ℝ) ^ 2 := by
      rw [card_offDiag_Icc]
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]
    have hsum_eq : (∑ p ∈ D, ∑ q ∈ D, (if p = q then (1 : ℝ) else 0)) ≤ (N : ℝ) ^ 2 := by
      have h1 : ∀ p ∈ D, (∑ q ∈ D, if p = q then (1 : ℝ) else 0) = (1 : ℝ) := fun p hp ↦ by
        have hswap : ∀ q : ℕ × ℕ,
            (if p = q then (1 : ℝ) else 0) = if q = p then (1 : ℝ) else 0 := fun q ↦ by
          by_cases h : p = q
          · subst h; simp
          · simp only [h, Ne.symm h, ↓reduceIte]
        simp_rw [hswap]
        rw [Finset.sum_ite_eq' D p (fun _ ↦ (1 : ℝ))]
        simp [hp]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact hD_card_le
    have hsum_rev : (∑ p ∈ D, ∑ q ∈ D, (if p = (q.2, q.1) then (1 : ℝ) else 0)) ≤ (N : ℝ) ^ 2 := by
      have h1 : ∀ p ∈ D, (∑ q ∈ D, if p = (q.2, q.1) then (1 : ℝ) else 0) ≤ (1 : ℝ) := fun p _ ↦ by
        have hswap : ∀ q : ℕ × ℕ,
            (if p = (q.2, q.1) then (1 : ℝ) else 0) =
              if q = (p.2, p.1) then (1 : ℝ) else 0 := fun q ↦ by
          by_cases h : p = (q.2, q.1)
          · subst h; simp
          · have h' : q ≠ (p.2, p.1) := fun heq ↦ h (by rw [heq])
            simp only [h, h', ↓reduceIte]
        simp_rw [hswap]
        rw [Finset.sum_ite_eq' D (p.2, p.1) (fun _ ↦ (1 : ℝ))]
        split_ifs <;> norm_num
      calc ∑ p ∈ D, ∑ q ∈ D, (if p = (q.2, q.1) then (1 : ℝ) else 0)
          ≤ ∑ _p ∈ D, (1 : ℝ) := Finset.sum_le_sum h1
        _ = (D.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (N : ℝ) ^ 2 := hD_card_le
    have h11_le := sum_Icc_prod_ite_eq_le N Prod.fst Prod.fst (Or.inl rfl)
    have h12_le := sum_Icc_prod_ite_eq_le N Prod.fst Prod.snd (Or.inr rfl)
    have h21_le := sum_Icc_prod_ite_eq_le N Prod.snd Prod.fst (Or.inl rfl)
    have h22_le := sum_Icc_prod_ite_eq_le N Prod.snd Prod.snd (Or.inr rfl)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle1
    have hstep1 : μ * (∑ x ∈ D, ∑ x_1 ∈ D, if x = x_1 then (1 : ℝ) else 0) ≤ μ * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum_eq hμ_nn
    have hstep2 : μ * (∑ x ∈ D, ∑ x_1 ∈ D, if x = (x_1.2, x_1.1) then (1 : ℝ) else 0) ≤
        μ * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum_rev hμ_nn
    have hstepB : B₀ * ((∑ x ∈ D, ∑ x_1 ∈ D, if x.1 = x_1.1 then (1 : ℝ) else 0) +
        (∑ x ∈ D, ∑ x_1 ∈ D, if x.1 = x_1.2 then (1 : ℝ) else 0) +
        (∑ x ∈ D, ∑ x_1 ∈ D, if x.2 = x_1.1 then (1 : ℝ) else 0) +
        (∑ x ∈ D, ∑ x_1 ∈ D, if x.2 = x_1.2 then (1 : ℝ) else 0)) ≤
        B₀ * ((N : ℝ) ^ 3 + (N : ℝ) ^ 3 + (N : ℝ) ^ 3 + (N : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) hB₀_nn
    linarith
  rw [hvar_eq]
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqrt_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ (by exact_mod_cast hN1) two_ne_zero⟩
  have h1_div : 2 * μ ≤ (4 * s * M₂) / Real.sqrt (N : ℝ) := by
    have h2μ : 2 * μ ≤ (4 * s * M₂) / (N : ℝ) := by
      calc 2 * μ ≤ 2 * (2 * r * M₂) := by linarith
        _ = (4 * s * M₂) / (N : ℝ) := by dsimp [r]; ring
    exact h2μ.trans (div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le_N)
  have h2_div : 4 * (N : ℝ) * B₀ =
      (4 * M₂ * Real.sqrt M₂ * (2 * s) * Real.sqrt (2 * s)) / Real.sqrt (N : ℝ) := by
    have hr_eq : 2 * r = (2 * s) / (N : ℝ) := by dsimp [r]; ring
    have hsqrt_r : Real.sqrt (2 * r) = Real.sqrt (2 * s) / Real.sqrt (N : ℝ) := by
      rw [hr_eq, Real.sqrt_div (by positivity)]
    dsimp [B₀]
    rw [hsqrt_r, hr_eq]
    have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := hsqrt_pos.ne'
    field_simp
  calc (1 / (N : ℝ) ^ 2) * ∑ p ∈ D, ∑ q ∈ D,
        ∫ ω, K₀ (X p.1 ω) (X p.2 ω) * K₀ (X q.1 ω) (X q.2 ω) ∂ℙ
      ≤ (1 / (N : ℝ) ^ 2) * (2 * (N : ℝ) ^ 2 * μ + 4 * (N : ℝ) ^ 3 * B₀) :=
          mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = 2 * μ + 4 * (N : ℝ) * B₀ := by field_simp
    _ ≤ (4 * s * M₂) / Real.sqrt (N : ℝ) +
          (4 * M₂ * Real.sqrt M₂ * (2 * s) * Real.sqrt (2 * s)) / Real.sqrt (N : ℝ) := by
          linarith
    _ = (4 * s * M₂ + 4 * M₂ * Real.sqrt M₂ * (2 * s) * Real.sqrt (2 * s)) / Real.sqrt (N : ℝ) := by
          ring

/-! ### 5. Chebyshev, Borel–Cantelli, and almost-sure convergence -/

/-- Almost-sure convergence of the inhomogeneous pair-correlation counting function
$R_2(X(\cdot, \omega), \gamma, s, N)$ to $2s \int_0^1 g(x)\,g(\{x + \gamma\})\,\mathrm{d}x$ for all
scales $s > 0$ simultaneously, for any independent sequence $(X_n)$ with marginal density $g$ on
$[0, 1]$. -/
theorem inhomPairCorrelation_ae_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ℙ]
    (γ : ℝ) (G g : ℝ → ℝ)
    (hgL2 : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    (hg1 : ∫ x in (0 : ℝ)..1, g x = 1)
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, G t = ∫ x in (0 : ℝ)..t, g x)
    (X : ℕ → Ω → ℝ) (hXm : ∀ n : ℕ, Measurable (X n))
    (hXind : ProbabilityTheory.iIndepFun X ℙ)
    (hXunif : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1, ℙ.real {ω | X n ω < t} = G t) :
    ∀ᵐ ω ∂ℙ, ∀ s : ℝ, 0 < s →
      Filter.Tendsto
        (fun N : ℕ ↦ Real.inhomPairCorrelationCount (fun n ↦ X n ω) γ s N)
        Filter.atTop
        (nhds (2 * s * ∫ x in (0 : ℝ)..1, g x * Real.periodicModOne g (x + γ))) := by
  have hXunif' : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ℙ.real {ω | X n ω < t} = ∫ x in (0 : ℝ)..t, g x := fun n hn t ht ↦
    (hXunif n hn t ht).trans (hG t ht)
  let f : ℕ → ℕ := fun k ↦ (k + 1) ^ 3
  have hf_mono : StrictMono f := fun a b hab ↦ Nat.pow_lt_pow_left (by omega) (by norm_num)
  have hf_pos : ∀ k : ℕ, 0 < f k := fun k ↦ by positivity
  have hf_ratio : Filter.Tendsto (fun k : ℕ ↦ (f (k + 1) : ℝ) / (f k : ℝ))
      Filter.atTop (nhds 1) := by
    have hform : (fun k : ℕ ↦ (f (k + 1) : ℝ) / (f k : ℝ)) =
        fun k : ℕ ↦ ((1 : ℝ) + 1 / (k + 1 : ℝ)) ^ 3 := by
      ext k
      simp only [f, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hform]
    have ht1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (k + 1 : ℝ)) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ht1.pow 3
  have hae_rat : ∀ q : {q : ℚ // 0 < q},
      ∀ᵐ ω ∂ℙ, Filter.Tendsto
        (fun k : ℕ ↦ Real.inhomPairCorrelationCount (fun n ↦ X n ω) γ (q.1 : ℝ) (f k))
        Filter.atTop
        (nhds (2 * (q.1 : ℝ) * corrDensity g γ)) := by
    rintro ⟨q, hq⟩
    set s : ℝ := (q : ℝ)
    have hs : 0 < s := Rat.cast_pos.mpr hq
    let R₂ : Ω → ℕ → ℝ := fun ω N ↦ Real.inhomPairCorrelationCount (fun n ↦ X n ω) γ s N
    let μ_N : ℕ → ℝ := fun N ↦ ∫ ω, R₂ ω N ∂ℙ
    have hμ_tend : Filter.Tendsto (fun k : ℕ ↦ μ_N (f k)) Filter.atTop
        (nhds (2 * s * corrDensity g γ)) :=
      (tendsto_integral_pairCorrelationCount ℙ γ g hgL2 hgnn hg1 X hXm hXind hXunif' hs).comp
        hf_mono.tendsto_atTop
    obtain ⟨C, hC_nn, hvar⟩ :=
      variance_pairCorrelationCount_le ℙ γ g hgL2 hgnn hg1 X hXm hXind hXunif' hs
    have hR₂_meas : ∀ N : ℕ, Measurable (fun ω : Ω ↦ R₂ ω N) := fun N ↦ by
      simp_rw [R₂, pairCorrelationCount_eq_sum]
      exact measurable_const.mul (Finset.measurable_sum _ fun p _ ↦
        Measurable.ite (measurableSet_Iic.preimage (Real.continuous_distInt.measurable.comp
          (((hXm p.1).sub (hXm p.2)).sub measurable_const))) measurable_const measurable_const)
    have hR₂_bdd : ∀ (N : ℕ) (ω : Ω), |R₂ ω N| ≤ (N : ℝ) := fun N ω ↦ by
      rcases eq_or_ne N 0 with rfl | hN0
      · simp [R₂]
      · rw [abs_of_nonneg (Real.inhomPairCorrelationCount_nonneg _ _ _ _)]
        exact (Real.inhomPairCorrelationCount_le_sub_one
          (Nat.pos_of_ne_zero hN0)).trans (by linarith)
    have hZ_int : ∀ k : ℕ, Integrable (fun ω : Ω ↦ (R₂ ω (f k) - μ_N (f k)) ^ 2) ℙ := fun k ↦
      integrable_of_abs_le (((hR₂_meas (f k)).sub measurable_const).pow_const 2)
        ((2 * (f k : ℝ)) ^ 2) (fun ω ↦ by
          rw [abs_sq]
          have h1 := hR₂_bdd (f k) ω
          have h2 : |μ_N (f k)| ≤ (f k : ℝ) := by
            have hle := norm_integral_le_of_norm_le_const (μ := ℙ) (f := fun ω' ↦ R₂ ω' (f k))
              (C := (f k : ℝ)) (ae_of_all _ fun ω' ↦ by
                rw [Real.norm_eq_abs]; exact hR₂_bdd (f k) ω')
            simpa [probReal_univ] using hle
          have habs : |R₂ ω (f k) - μ_N (f k)| ≤ 2 * (f k : ℝ) := (abs_sub _ _).trans (by linarith)
          rw [← sq_abs (R₂ ω (f k) - μ_N (f k))]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2)
    have hae_eps : ∀ m : ℕ,
        ∀ᵐ ω ∂ℙ, ∀ᶠ k in Filter.atTop, |R₂ ω (f k) - μ_N (f k)| < 1 / (m + 1 : ℝ) := by
      intro m
      set ε : ℝ := 1 / (m + 1 : ℝ)
      have hε : 0 < ε := by positivity
      let A : ℕ → Set Ω := fun k ↦ {ω : Ω | ε ≤ |R₂ ω (f k) - μ_N (f k)|}
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * s)
      have hsum_real : Summable (fun k : ℕ ↦ (C / ε ^ 2) * (k + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
        have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
          Real.summable_nat_rpow_inv.mpr (by norm_num)
        have h2 : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
          (summable_nat_add_iff 1).mpr h1
        have h3 : ∀ k : ℕ, (k + 1 : ℝ) ^ (-(3 / 2 : ℝ)) =
            (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := fun k ↦ by
          rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
        simp_rw [h3]
        exact h2.mul_left (C / ε ^ 2)
      have htsum_ne_top : (∑' k : ℕ, ℙ (A k)) ≠ ⊤ := by
        have hpt : ∀ k : ℕ, ℙ (A k) ≤
            (if k < K₀ then (1 : ℝ≥0∞) else 0) +
              ENNReal.ofReal ((C / ε ^ 2) * (k + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := fun k ↦ by
          by_cases hk : k < K₀
          · simp only [hk, ↓reduceIte]
            exact le_trans prob_le_one le_self_add
          · have hk_ge : K₀ ≤ k := not_lt.mp hk
            have hk_gt : 2 * s < (f k : ℝ) := by
              have hle : K₀ ≤ f k := calc K₀ ≤ k := hk_ge
                _ ≤ k + 1 := Nat.le_succ k
                _ ≤ (k + 1) ^ 3 := Nat.le_self_pow (by norm_num) (k + 1)
              exact lt_of_lt_of_le hK₀ (by exact_mod_cast hle)
            have hA_eq : A k = {ω : Ω | ε ^ 2 ≤ (R₂ ω (f k) - μ_N (f k)) ^ 2} := by
              ext ω
              simp only [A, Set.mem_ofPred_eq]
              rw [← sq_abs (R₂ ω (f k) - μ_N (f k))]
              exact ⟨fun h ↦ pow_le_pow_left₀ hε.le h 2,
                fun h ↦ nonneg_le_nonneg_of_sq_le_sq (abs_nonneg _) (by simpa only [sq] using h)⟩
            have hcheb_real : ε ^ 2 * ℙ.real (A k) ≤
                ∫ ω, (R₂ ω (f k) - μ_N (f k)) ^ 2 ∂ℙ := by
              rw [hA_eq]
              exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
                (hZ_int k) (ε ^ 2)
            have hvar_k := hvar (f k) hk_gt
            have hsqrt_fk : Real.sqrt (f k : ℝ) = (k + 1 : ℝ) ^ (3 / 2 : ℝ) := by
              set u : ℝ := (k + 1 : ℝ)
              have hu : 0 < u := by positivity
              have hfk_eq : (f k : ℝ) = u ^ 2 * u := by
                dsimp [f, u]
                push_cast
                ring
              rw [hfk_eq, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.le, Real.sqrt_eq_rpow]
              calc u * u ^ (1 / 2 : ℝ)
                  = u ^ (1 : ℝ) * u ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
                _ = u ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hu _ _).symm
                _ = u ^ (3 / 2 : ℝ) := by norm_num
            have hprob_le : ℙ.real (A k) ≤ (C / ε ^ 2) * (k + 1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hε)]
              refine hcheb_real.trans (hvar_k.trans_eq ?_)
              rw [hsqrt_fk, Real.rpow_neg (by positivity)]
              ring
            have hmeas_le : ℙ (A k) ≤
                ENNReal.ofReal ((C / ε ^ 2) * (k + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
              rw [← ENNReal.ofReal_toReal (measure_ne_top ℙ (A k)), ← measureReal_def]
              exact ENNReal.ofReal_le_ofReal hprob_le
            exact hmeas_le.trans le_add_self
        have hsum_le : (∑' k : ℕ, ℙ (A k)) ≤
            (∑' k : ℕ, if k < K₀ then (1 : ℝ≥0∞) else 0) +
              ∑' k : ℕ, ENNReal.ofReal ((C / ε ^ 2) * (k + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
          rw [← tsum_add]
          exact tsum_le_tsum hpt
        have hfin1 : (∑' k : ℕ, if k < K₀ then (1 : ℝ≥0∞) else 0) < ⊤ := by
          have hfin_supp : (Function.support fun k : ℕ ↦ if k < K₀ then (1 : ℝ≥0∞) else 0).Finite :=
            (Finset.range K₀).finite_toSet.subset fun k hk ↦ by
              rw [Function.mem_support] at hk
              rw [Finset.coe_range, Set.mem_Iio]
              by_contra hnot
              exact hk (by simp [hnot])
          rw [tsum_eq_sum (s := hfin_supp.toFinset) fun k hk ↦ by
            by_contra hne
            exact hk (hfin_supp.mem_toFinset.mpr (Function.mem_support.mpr hne))]
          exact ENNReal.sum_lt_top.mpr fun k _ ↦ by split_ifs <;> simp
        have hfin2 :
            (∑' k : ℕ, ENNReal.ofReal ((C / ε ^ 2) * (k + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) < ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_real]
          exact ENNReal.ofReal_lt_top
        exact (hsum_le.trans_lt (ENNReal.add_lt_top.mpr ⟨hfin1, hfin2⟩)).ne
      filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne_top] with ω hω
      refine hω.mono fun k hk ↦ ?_
      change ¬(ε ≤ |R₂ ω (f k) - μ_N (f k)|) at hk
      exact lt_of_not_ge hk
    filter_upwards [eventually_countable_forall.mpr hae_eps] with ω hω
    have hdiff0 : Filter.Tendsto (fun k : ℕ ↦ R₂ ω (f k) - μ_N (f k)) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hω m)
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero]
      exact (hK k hk).trans hm
    have hadd := hdiff0.add hμ_tend
    simpa [R₂, μ_N] using hadd
  filter_upwards [eventually_countable_forall.mpr hae_rat] with ω hω
  have hsub : ∀ q : ℚ, 0 < q → Filter.Tendsto
      (fun k : ℕ ↦ Real.inhomPairCorrelationCount (fun n ↦ X n ω) γ (q : ℝ) (f k))
      Filter.atTop (nhds (2 * (q : ℝ) * corrDensity g γ)) := fun q hq ↦ hω ⟨q, hq⟩
  simpa only [corrDensity_def] using
    Real.tendsto_inhomPairCorrelationCount_of_subseq (fun n ↦ X n ω) γ (corrDensity g γ)
      f hf_mono hf_pos hf_ratio hsub

/-- Almost-sure convergence of the inhomogeneous pair-correlation counting function under the
canonical i.i.d. product measure `iidMeasure g`. -/
theorem inhomPairCorrelation_ae_tendsto_iidMeasure
    (γ : ℝ) (g : ℝ → ℝ)
    (hgL2 : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    (hg1 : ∫ x in (0 : ℝ)..1, g x = 1) :
    ∀ᵐ ω ∂(iidMeasure g), ∀ s : ℝ, 0 < s →
      Filter.Tendsto
        (fun N : ℕ ↦ Real.inhomPairCorrelationCount ω γ s N)
        Filter.atTop
        (nhds (2 * s * ∫ x in (0 : ℝ)..1, g x * Real.periodicModOne g (x + γ))) := by
  have hprob : MeasureTheory.IsProbabilityMeasure (iidMeasure g) :=
    isProbabilityMeasure_iidMeasure g hgL2 hgnn hg1
  exact inhomPairCorrelation_ae_tendsto (iidMeasure g) γ (fun t ↦ ∫ x in (0 : ℝ)..t, g x) g
    hgL2 hgnn hg1 (fun _ _ ↦ rfl) (fun n ω ↦ ω n) measurable_pi_apply
    (iIndepFun_iidMeasure g hgL2 hgnn hg1)
    (fun n _ _ ht ↦ iidMeasure_eval_lt g hgL2 hgnn hg1 n ht)


end Papers.arxiv_2404_16542
