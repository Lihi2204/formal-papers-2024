module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v2), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.Defs
public import Papers.arxiv_2410_15187.PartitionMatrix

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Asymptotic Covariance and Variance of Polyspectral Mean Estimators (`arXiv:2410.15187v2`)

Defines the partition-pair frequency mapping (`blockFreqVec`, `blockPolyspectrumProd`), the
`m`-block asymptotic covariance layer `asympCovLayer`, cross-order `asympCov`
(`\eqref{eq:asymp-var}`, `\eqref{covTerm}`), and `asympVar`, together with hyperplane permutation
invariance, continuity and integrability of the block integrand, sesquilinearity, and
row-composition decomposition (`asympCovLayer_eq_sum_rowCompositions`), under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Asymptotic Covariance and Variance (`asympCov`, `asympVar`) -/
section AsymptoticCovariance

/-- Ordered frequency vector along row `j` of `(A, B)`, evaluating `Sum.elim {θ} (-{ω})`. -/
noncomputable def blockFreqVec {m k₁ k₂ : ℕ}
    (A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ) (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ)
    (j : Fin m) (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) :
    Fin ((pairRowBlock A B j).card - 1) → ℝ := fun i ↦
  let S := pairRowBlock A B j
  let ξ : (Fin (k₁ + 1)) ⊕ (Fin (k₂ + 1)) → ℝ := Sum.elim (zeroSumAugment θ) (-zeroSumAugment ω)
  ξ (S.equivFin.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1

/-- Product of `m` block polyspectral densities across `(A, B)`. -/
noncomputable def blockPolyspectrumProd {m k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ) (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ)
    (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) : ℂ :=
  ∏ j : Fin m, polyspectralDensity X P (blockFreqVec A B j θ ω)

/-- `m`-block layer of the asymptotic covariance `V_{g₁, g₂}` (`\eqref{eq:asymp-var}` with
`(2π)^{m-1} / m!`, `-ω` sign, and `mod 2π` constrained torus parametrization). -/
noncomputable def asympCovLayer {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (g₁ : (Fin k₁ → ℝ) → ℂ) (g₂ : (Fin k₂ → ℝ) → ℂ) (m : ℕ) (hm : 1 ≤ m) : ℂ :=
  (((2 * Real.pi) ^ (m - 1) / (m.factorial : ℝ) : ℝ) : ℂ) *
    ∑ A ∈ validPartitionMatrices m (k₁ + 1),
    ∑ B ∈ validPartitionMatrices m (k₂ + 1),
      if hA : IsBinaryPartitionMatrix A then
        ∫ z in torusBox (k₁ + 1 - m + k₂),
          g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z)) *
            blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z)
        ∂(torusMeasure (k₁ + 1 - m + k₂))
      else 0

/-- Asymptotic covariance `V_{g₁, g₂}` between `√T \widehat{M_{g₁}(f_{k₁})}` and
`√T \widehat{M_{g₂}(f_{k₂})}`. -/
noncomputable def asympCov {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (g₁ : (Fin k₁ → ℝ) → ℂ) (g₂ : (Fin k₂ → ℝ) → ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (min (k₁ + 1) (k₂ + 1)),
    if hm : 1 ≤ m then asympCovLayer X P g₁ g₂ m hm else 0

/-- Asymptotic variance `V_g` of `√T (\widehat{M_g(f_k)} - M_g(f_k))`. -/
noncomputable def asympVar {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (g : (Fin k → ℝ) → ℂ) : ℝ :=
  (asympCov X P g g).re

theorem blockFreqVec_def {m k₁ k₂ : ℕ}
    (A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ) (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ)
    (j : Fin m) (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) :
    blockFreqVec A B j θ ω = fun i ↦
      (Sum.elim (zeroSumAugment θ) (-zeroSumAugment ω))
        ((pairRowBlock A B j).equivFin.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1 :=
  rfl

theorem blockPolyspectrumProd_def {m k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ) (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ)
    (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) :
    blockPolyspectrumProd X P A B θ ω =
      ∏ j : Fin m, polyspectralDensity X P (blockFreqVec A B j θ ω) := rfl

theorem asympCovLayer_def {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (g₁ : (Fin k₁ → ℝ) → ℂ) (g₂ : (Fin k₂ → ℝ) → ℂ) (m : ℕ) (hm : 1 ≤ m) :
    asympCovLayer X P g₁ g₂ m hm =
      (((2 * Real.pi) ^ (m - 1) / (m.factorial : ℝ) : ℝ) : ℂ) *
        ∑ A ∈ validPartitionMatrices m (k₁ + 1),
        ∑ B ∈ validPartitionMatrices m (k₂ + 1),
          if hA : IsBinaryPartitionMatrix A then
            ∫ z in torusBox (k₁ + 1 - m + k₂),
              g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z)) *
                blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z)
            ∂(torusMeasure (k₁ + 1 - m + k₂))
          else 0 := rfl

theorem asympCov_def {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (g₁ : (Fin k₁ → ℝ) → ℂ) (g₂ : (Fin k₂ → ℝ) → ℂ) :
    asympCov X P g₁ g₂ =
      ∑ m ∈ Finset.Icc 1 (min (k₁ + 1) (k₂ + 1)),
        if hm : 1 ≤ m then asympCovLayer X P g₁ g₂ m hm else 0 := rfl

theorem asympVar_def {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (g : (Fin k → ℝ) → ℂ) : asympVar X P g = (asympCov X P g g).re := rfl

/-- Permutation invariance of `blockFreqVec` under any reindexing `e : Fin S.card ≃ S` when
`IsModRowCongruent A B θ ω`. -/
theorem blockPolyspectrumProd_eq_prod_of_equiv {m k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B)
    {θ : Fin k₁ → ℝ} {ω : Fin k₂ → ℝ} (hcong : IsModRowCongruent A B θ ω)
    (hX : IsMomentStationaryUpTo (k₁ + k₂ + 2) X P)
    (e : ∀ j : Fin m, Fin ((pairRowBlock A B j).card) ≃ pairRowBlock A B j) :
    blockPolyspectrumProd X P A B θ ω =
      ∏ j : Fin m, polyspectralDensity X P
        (fun i : Fin ((pairRowBlock A B j).card - 1) ↦
          let ξ := Sum.elim (zeroSumAugment θ) (-zeroSumAugment ω)
          ξ (e j ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1) := by
  refine prod_congr rfl fun j _ ↦ ?_
  let S := pairRowBlock A B j
  let ξ : (Fin (k₁ + 1)) ⊕ (Fin (k₂ + 1)) → ℝ := Sum.elim (zeroSumAugment θ) (-zeroSumAugment ω)
  have hS_ne : S.Nonempty := by
    obtain ⟨c, hc⟩ := hA.2.1 j
    exact ⟨Sum.inl c, inl_mem_pairRowBlock.mpr hc⟩
  have hk_eq : (S.card - 1) + 1 = S.card := Nat.sub_add_cancel (one_le_card.mpr hS_ne)
  have hS_le : S.card ≤ k₁ + k₂ + 2 :=
    (Finset.card_le_univ S).trans (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  let f₀ : Fin ((S.card - 1) + 1) → ℝ := fun u ↦ ξ ((S.equivFin.symm (Fin.cast hk_eq u)).1)
  let σ : Equiv.Perm (Fin ((S.card - 1) + 1)) :=
    ((Fin.castOrderIso hk_eq).toEquiv.trans (e j)).trans
      (S.equivFin.trans (Fin.castOrderIso hk_eq).symm.toEquiv)
  have hsum : ∃ q : ℤ, ∑ u : Fin ((S.card - 1) + 1), f₀ u = 2 * Real.pi * (q : ℝ) := by
    obtain ⟨q, hq⟩ := hcong j
    refine ⟨q, ?_⟩
    have hf₀_sum : ∑ u : Fin ((S.card - 1) + 1), f₀ u = ∑ x ∈ S, ξ x := by
      have hb := Fintype.sum_bijective (fun u ↦ S.equivFin.symm (Fin.cast hk_eq u))
        ((Equiv.bijective _).comp (Fin.castOrderIso hk_eq).bijective)
        _ (fun s : S ↦ ξ s.1) fun _ ↦ rfl
      exact hb.trans (Finset.sum_coe_sort S ξ)
    have hS_split : ∑ x ∈ S, ξ x = (∑ c ∈ rowSupport A j, zeroSumAugment θ c) -
        ∑ d ∈ rowSupport B j, zeroSumAugment ω d := by
      have hdisj : Disjoint ((rowSupport A j).map ⟨Sum.inl, Sum.inl_injective⟩)
          ((rowSupport B j).map ⟨Sum.inr, Sum.inr_injective⟩) :=
        disjoint_left.mpr fun x h₁ h₂ ↦ by
          obtain ⟨c, _, rfl⟩ := mem_map.mp h₁
          obtain ⟨d, _, hEq⟩ := mem_map.mp h₂
          exact Sum.inl_ne_inr hEq.symm
      change ∑ x ∈ (rowSupport A j).map _ ∪ (rowSupport B j).map _, ξ x = _
      rw [sum_union hdisj, sum_map, sum_map]
      simp [ξ, sum_neg_distrib, sub_eq_add_neg]
    have hA_sum : ∑ c ∈ rowSupport A j, zeroSumAugment θ c =
        ∑ c, (A j c : ℝ) * zeroSumAugment θ c := by
      calc ∑ c ∈ rowSupport A j, zeroSumAugment θ c
          = ∑ c ∈ Finset.univ.filter (fun c ↦ A j c = 1), zeroSumAugment θ c := rfl
        _ = ∑ c, (A j c : ℝ) * zeroSumAugment θ c := by
            rw [Finset.sum_filter]
            refine sum_congr rfl fun c _ ↦ ?_
            rcases hA.1 j c with hc | hc <;> simp [hc]
    have hB_sum : ∑ d ∈ rowSupport B j, zeroSumAugment ω d =
        ∑ d, (B j d : ℝ) * zeroSumAugment ω d := by
      calc ∑ d ∈ rowSupport B j, zeroSumAugment ω d
          = ∑ d ∈ Finset.univ.filter (fun d ↦ B j d = 1), zeroSumAugment ω d := rfl
        _ = ∑ d, (B j d : ℝ) * zeroSumAugment ω d := by
            rw [Finset.sum_filter]
            refine sum_congr rfl fun d _ ↦ ?_
            rcases hB.1 j d with hd | hd <;> simp [hd]
    rw [hf₀_sum, hS_split, hA_sum, hB_sum, hq]
  have hperm := polyspectralDensity_perm_hyperplane (hX.mono (by omega)) hsum σ
  refine hperm.symm.trans (congrArg (polyspectralDensity X P) (funext fun i ↦ ?_))
  dsimp only [f₀, σ, Equiv.trans_apply]
  have hcast : ∀ y : Fin S.card,
      Fin.cast hk_eq ((Fin.castOrderIso hk_eq).symm.toEquiv y) = y := fun _ ↦ Fin.ext rfl
  rw [hcast, S.equivFin.symm_apply_apply]
  have hi_eq : (Fin.castOrderIso hk_eq).toEquiv i.castSucc =
      ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ := Fin.ext rfl
  rw [hi_eq]

private lemma continuous_blockFreqVec {m k₁ k₂ : ℕ}
    (A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ) (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ)
    (j : Fin m) : Continuous (fun p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ) ↦
      blockFreqVec A B j p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  dsimp only [blockFreqVec]
  rcases h : ((pairRowBlock A B j).equivFin.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1
      with c | d
  · simp only [Sum.elim_inl]
    refine Fin.lastCases (motive := fun c ↦ Continuous fun p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ) ↦
        zeroSumAugment p.1 c)
      (by simp only [zeroSumAugment_last]; fun_prop)
      (fun r ↦ by simp only [zeroSumAugment_castSucc]; fun_prop) c
  · simp only [Sum.elim_inr, Pi.neg_apply]
    refine Continuous.neg ?_
    refine Fin.lastCases (motive := fun d ↦ Continuous fun p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ) ↦
        zeroSumAugment p.2 d)
      (by simp only [zeroSumAugment_last]; fun_prop)
      (fun s ↦ by simp only [zeroSumAugment_castSucc]; fun_prop) d

theorem continuous_blockPolyspectrumProd {m k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    (A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ) (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ)
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B) :
    Continuous (fun p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ) ↦ blockPolyspectrumProd X P A B p.1 p.2) := by
  refine continuous_finsetProd Finset.univ fun j _ ↦ ?_
  have hcard_ge : 2 ≤ (pairRowBlock A B j).card := by
    obtain ⟨c, hc⟩ := hA.2.1 j; obtain ⟨d, hd⟩ := hB.2.1 j
    have h2 : ({Sum.inl c, Sum.inr d} : Finset _) ⊆ pairRowBlock A B j :=
      Finset.insert_subset_iff.mpr
        ⟨inl_mem_pairRowBlock.mpr hc, Finset.singleton_subset_iff.mpr (inr_mem_pairRowBlock.mpr hd)⟩
    exact (card_pair Sum.inl_ne_inr).symm.trans_le (Finset.card_le_card h2)
  have hcard_le : (pairRowBlock A B j).card - 1 ≤ k₁ + k₂ + 1 := by
    have := Finset.card_le_univ (pairRowBlock A B j)
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  have hsum := summable_abs_autocumulant_of_hasCumulantFirstMoment
    (hh ((pairRowBlock A B j).card - 1) (by omega) hcard_le)
  exact (continuous_polyspectralDensity hsum).comp (continuous_blockFreqVec A B j)

theorem norm_blockPolyspectrumProd_le {m k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    (A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ) (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ)
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B)
    (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) :
    ‖blockPolyspectrumProd X P A B θ ω‖ ≤
      ∏ j : Fin m, cumulantZeroNorm ((pairRowBlock A B j).card - 1) X P := by
  rw [blockPolyspectrumProd, norm_prod]
  refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
  have hcard_ge : 2 ≤ (pairRowBlock A B j).card := by
    obtain ⟨c, hc⟩ := hA.2.1 j; obtain ⟨d, hd⟩ := hB.2.1 j
    have h2 : ({Sum.inl c, Sum.inr d} : Finset _) ⊆ pairRowBlock A B j :=
      Finset.insert_subset_iff.mpr
        ⟨inl_mem_pairRowBlock.mpr hc, Finset.singleton_subset_iff.mpr (inr_mem_pairRowBlock.mpr hd)⟩
    exact (card_pair Sum.inl_ne_inr).symm.trans_le (Finset.card_le_card h2)
  have hcard_le : (pairRowBlock A B j).card - 1 ≤ k₁ + k₂ + 1 := by
    have := Finset.card_le_univ (pairRowBlock A B j)
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  exact norm_polyspectralDensity_le (summable_abs_autocumulant_of_hasCumulantFirstMoment
    (hh ((pairRowBlock A B j).card - 1) (by omega) hcard_le)) _

private lemma constrainedTheta_aestronglyMeasurable {m k₁ k₂ : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} (hA : IsBinaryPartitionMatrix A)
    (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ) {g₁ : (Fin k₁ → ℝ) → ℂ}
    (hc₁ : IsAEContinuousOnTorus g₁) (hB : IsBinaryPartitionMatrix B) :
    AEStronglyMeasurable (fun z : Fin (k₁ + 1 - m + k₂) → ℝ ↦ g₁ (constrainedTheta hm hA B z))
      ((torusMeasure (k₁ + 1 - m + k₂)).restrict (torusBox (k₁ + 1 - m + k₂))) := by
  let d := k₁ + 1 - m + k₂
  have hmeas_g₁ : AEStronglyMeasurable g₁ ((torusMeasure k₁).restrict (torusBox k₁)) :=
    aestronglyMeasurable_of_isAEContinuousOnTorus hc₁
  have hθ_meas : Measurable (constrainedTheta hm hA B) := measurable_constrainedTheta hm hA B
  obtain ⟨g₁', hg₁'_sm, h_ae⟩ := hmeas_g₁
  refine ⟨g₁' ∘ constrainedTheta hm hA B, hg₁'_sm.comp_measurable hθ_meas, ?_⟩
  have hnull_k₁ : torusMeasure k₁ (torusBox k₁ ∩ {x | g₁ x ≠ g₁' x}) = 0 := by
    rw [Set.inter_comm, ← Measure.restrict_apply' (measurableSet_torusBox k₁)]
    exact ae_iff.mp h_ae
  have hnull_d := measure_preimage_constrainedTheta_eq_zero hm hA hB hnull_k₁
  have hae_eq : ∀ᵐ z ∂((torusMeasure d).restrict (torusBox d)),
      z ∈ torusBox d \ constrainedTheta hm hA B ⁻¹' (torusBox k₁ ∩ {x | g₁ x ≠ g₁' x}) := by
    rw [ae_restrict_iff' (measurableSet_torusBox d)]
    filter_upwards [compl_mem_ae_iff.mpr hnull_d] with z hz hzd
    exact ⟨hzd, fun hbad ↦ hz ⟨hzd, hbad⟩⟩
  filter_upwards [hae_eq] with z ⟨_, hz_good⟩
  by_contra hne
  apply hz_good
  exact ⟨fun j _ ↦ Ioc_subset_Icc_self (constrainedTheta_mem_Ioc hm hA B z j), hne⟩

private lemma constrainedOmega_aestronglyMeasurable {m k₁ k₂ : ℕ}
    {g₂ : (Fin k₂ → ℝ) → ℂ} (hc₂ : IsAEContinuousOnTorus g₂) :
    AEStronglyMeasurable (fun z : Fin (k₁ + 1 - m + k₂) → ℝ ↦ conj (g₂ (constrainedOmega z)))
      ((torusMeasure (k₁ + 1 - m + k₂)).restrict (torusBox (k₁ + 1 - m + k₂))) := by
  have hioo : ∀ᵐ z ∂((torusMeasure (k₁ + 1 - m + k₂)).restrict (torusBox (k₁ + 1 - m + k₂))),
      ∀ s : Fin k₂, constrainedOmega z s ∈ Ioo (-Real.pi) Real.pi ∧
        ContinuousAt g₂ (constrainedOmega z) := by
    let d := k₁ + 1 - m + k₂
    let fω : (Fin d → ℝ) → Fin k₂ → ℝ := fun z s ↦ torusMod2Pi (z (Fin.natAdd (k₁ + 1 - m) s))
    have hfω_meas : Measurable fω :=
      Measurable.of_eval fun s ↦ measurable_torusMod2Pi.comp (measurable_pi_apply _)
    have hπ : torusMeasure k₂ (⋃ s : Fin k₂, {ω : Fin k₂ → ℝ | ω s = Real.pi}) = 0 :=
      measure_iUnion_null fun s ↦ by
        let sp : Fin k₂ → Set ℝ := fun i ↦ if i = s then {Real.pi} else Set.univ
        rw [show {ω : Fin k₂ → ℝ | ω s = Real.pi} = Set.pi Set.univ sp by ext ω; simp [sp],
          torusMeasure_def, Measure.pi_pi, ← mul_prod_erase univ _ (mem_univ s)]
        simp [sp]
    have hG0 : torusMeasure k₂ (torusBox k₂ ∩ {ω | ¬ ContinuousAt g₂ ω}) = 0 := by
      rw [Set.inter_comm, ← Measure.restrict_apply' (measurableSet_torusBox k₂)]
      exact ae_iff.mp hc₂
    have hmap_ω : ∀ {N : Set (Fin k₂ → ℝ)}, torusMeasure k₂ N = 0 →
        torusMeasure d (torusBox d ∩ fω ⁻¹' N) = 0 := fun {N} hN ↦ by
      let μIoc : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
      have hm_mod : MeasurePreserving torusMod2Pi μIoc μIoc := by
        let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
        have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
        have hmk : MeasurePreserving (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi))
            μIoc volume := by simpa only [μIoc, hpi] using
          AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
        have heq : MeasurePreserving
            (Subtype.val ∘ AddCircle.equivIoc (2 * Real.pi) (-Real.pi)) volume μIoc := by
          simpa only [μIoc, hpi] using
            (⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_Ioc volume⟩ :
              MeasurePreserving (Subtype.val : Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) → ℝ) _
                _).comp (AddCircle.measurePreserving_equivIoc (T := 2 * Real.pi) (a := -Real.pi))
        rw [show torusMod2Pi = (Subtype.val ∘ AddCircle.equivIoc (2 * Real.pi) (-Real.pi)) ∘
            (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) from funext fun x ↦ by
          simp [AddCircle.equivIoc, QuotientAddGroup.equivIocMod_coe, torusMod2Pi_def]]
        exact heq.comp hmk
      obtain ⟨M, hNM, hM_m, hM_z⟩ := exists_measurable_superset_of_null hN
      refine measure_mono_null (Set.inter_subset_inter_right _ (Set.preimage_mono hNM)) ?_
      rw [measure_congr (ae_eq_set_inter (torusIocBox_ae_eq_torusBox d).symm (by rfl)),
        Set.inter_comm, ← Measure.restrict_apply (hfω_meas hM_m), ← Measure.map_apply hfω_meas hM_m]
      have hpush : Measure.map fω ((torusMeasure d).restrict (torusIocBox d)) =
          ENNReal.ofReal ((2 * Real.pi) ^ (k₁ + 1 - m)) •
            ((torusMeasure k₂).restrict (torusIocBox k₂)) := by
        let emb : Fin k₂ ↪ Fin d := ⟨Fin.natAdd (k₁ + 1 - m), Fin.natAdd_injective _ _⟩
        have hmod_pi : MeasurePreserving (fun z : Fin d → ℝ ↦ fun i ↦ torusMod2Pi (z i))
            (Measure.pi fun _ ↦ μIoc) (Measure.pi fun _ ↦ μIoc) :=
          measurePreserving_pi _ _ fun _ ↦ hm_mod
        rw [torusMeasure_def, torusMeasure_def, torusIocBox_def, torusIocBox_def,
          Measure.restrict_pi_pi, Measure.restrict_pi_pi, show fω = (fun w s ↦ w (emb s)) ∘
            (fun z i ↦ torusMod2Pi (z i)) from rfl,
          ← Measure.map_map (Measurable.of_eval fun s ↦ measurable_pi_apply _) hmod_pi.measurable,
          hmod_pi.map_eq]
        classical
        let pred (x : Fin d) : Prop := ∃ s, emb s = x
        let e₂ : Fin k₂ ≃ {x : Fin d // pred x} := ⟨fun s ↦ ⟨emb s, s, rfl⟩, fun x ↦ x.2.choose,
          fun s ↦ emb.injective (⟨s, rfl⟩ : ∃ q, emb q = emb s).choose_spec,
          fun x ↦ Subtype.ext x.2.choose_spec⟩
        have hmp := ((measurePreserving_piCongrLeft (fun _ ↦ μIoc) e₂.symm).prod
          (MeasurePreserving.id (Measure.pi fun _ : {x : Fin d // ¬ pred x} ↦ μIoc))).comp
          (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin d ↦ μIoc) pred)
        have hfp := congrArg (Measure.map Prod.fst) hmp.map_eq
        rw [Measure.map_map measurable_fst hmp.measurable, Measure.map_fst_prod, Measure.pi_univ,
          prod_const, card_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_neg_eq_add,
          ← two_mul, ← ENNReal.ofReal_pow (by positivity), Fintype.card_subtype_compl,
          Fintype.card_fin, Fintype.card_congr e₂.symm, Fintype.card_fin,
          show d - k₂ = k₁ + 1 - m by dsimp [d]; omega] at hfp
        rwa [show Prod.fst ∘ ((Prod.map (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e₂.symm) id) ∘
            MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) pred) =
            fun w : Fin d → ℝ ↦ fun s : Fin k₂ ↦ w (emb s) from funext fun w ↦ funext fun s ↦ by
          change Equiv.piCongrLeft (fun _ ↦ ℝ) e₂.symm (fun x : {x : Fin d // pred x} ↦ w x.1) s = _
          simp [Equiv.piCongrLeft, e₂]] at hfp
      rw [hpush, smul_apply, smul_eq_mul,
        show ((torusMeasure k₂).restrict (torusIocBox k₂)) M = 0 from
          nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ M).trans (le_of_eq hM_z)),
        mul_zero]
    rw [ae_restrict_iff' (measurableSet_torusBox (k₁ + 1 - m + k₂))]
    filter_upwards [compl_mem_ae_iff.mpr (hmap_ω hπ), compl_mem_ae_iff.mpr (hmap_ω hG0)]
      with z hz₁ hz₂ hzd
    refine fun s ↦ ⟨?_, ?_⟩
    · have hIoc := constrainedOmega_mem_Ioc z s
      exact ⟨hIoc.1, lt_of_le_of_ne hIoc.2 fun hEq ↦ hz₁ ⟨hzd, Set.mem_iUnion.mpr ⟨s, hEq⟩⟩⟩
    · by_contra hnc
      exact hz₂ ⟨hzd, fun s' _ ↦ Ioc_subset_Icc_self (constrainedOmega_mem_Ioc z s'), hnc⟩
  have hioo_z : ∀ᵐ z ∂((torusMeasure (k₁ + 1 - m + k₂)).restrict (torusBox (k₁ + 1 - m + k₂))),
      z ∈ Set.pi Set.univ fun _ : Fin (k₁ + 1 - m + k₂) ↦ Ioo (-Real.pi) Real.pi := by
    rw [torusMeasure_def, torusBox_def, Measure.restrict_congr_set Measure.pi_Ioc_ae_eq_pi_Icc.symm,
      Measure.restrict_congr_set Measure.pi_Ioo_ae_eq_pi_Ioc.symm]
    exact ae_restrict_mem (MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ioo)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun T ↦ (stronglyMeasurable_torusStepApprox T
      (fun z ↦ conj (g₂ (constrainedOmega z)))).aestronglyMeasurable) ?_
  filter_upwards [hioo_z, hioo] with z hz hω
  refine tendsto_torusStepApprox_of_continuousAt (fun j ↦ hz j trivial) ?_
  refine Complex.continuous_conj.continuousAt.comp
    (ContinuousAt.comp (f := constrainedOmega) ?_ ?_)
  · by_cases hk₂ : k₂ = 0
    · subst hk₂
      exact (continuous_of_discreteTopology (f := g₂)).continuousAt
    · exact (hω ⟨0, Nat.pos_of_ne_zero hk₂⟩).2
  · refine continuousAt_pi.mpr fun s ↦ ?_
    have hne : constrainedOmega z s ≠ Real.pi := (hω s).1.2.ne
    have hcont : ContinuousAt torusMod2Pi (z (Fin.natAdd (k₁ + 1 - m) s)) := by
      refine continuousAt_toIocMod Real.two_pi_pos (-Real.pi) fun hmod ↦ hne ?_
      rcases AddCommGroup.modEq_iff_zsmul'.mp hmod with ⟨q, hq⟩
      have hpi : torusMod2Pi (-Real.pi) = Real.pi := by
        rw [show (-Real.pi : ℝ) = Real.pi + 2 * Real.pi * ((-1 : ℤ) : ℝ) by push_cast; ring,
          torusMod2Pi_add_two_pi_int, torusMod2Pi_eq_self.mpr ⟨by linarith [Real.pi_pos], le_rfl⟩]
      rw [constrainedOmega_def, show z (Fin.natAdd (k₁ + 1 - m) s) = -Real.pi + 2 * Real.pi *
          ((-q : ℤ) : ℝ) by rw [zsmul_eq_mul] at hq; push_cast; linarith,
        torusMod2Pi_add_two_pi_int, hpi]
    change ContinuousAt (fun w : Fin (k₁ + 1 - m + k₂) → ℝ ↦
      torusMod2Pi (w (Fin.natAdd (k₁ + 1 - m) s))) z
    exact ContinuousAt.comp (x := z) hcont
      (continuous_apply (Fin.natAdd (k₁ + 1 - m) s)).continuousAt

theorem integrableOn_asympCov_integrand {k₁ k₂ m : ℕ} (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B)
    {g₁ : (Fin k₁ → ℝ) → ℂ} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁)
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂) :
    IntegrableOn (fun z : Fin (k₁ + 1 - m + k₂) → ℝ ↦
      g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z)) *
        blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z))
      (torusBox (k₁ + 1 - m + k₂)) (torusMeasure (k₁ + 1 - m + k₂)) := by
  let d := k₁ + 1 - m + k₂
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := hb₁.exists_nonneg
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := hb₂.exists_nonneg
  let Bf : ℝ := ∏ j : Fin m, cumulantZeroNorm ((pairRowBlock A B j).card - 1) X P
  have hBf_nn : 0 ≤ Bf := prod_nonneg fun _ _ ↦ cumulantZeroNorm_nonneg _ _ _
  have hm_prod : AEStronglyMeasurable
      (fun z : Fin d → ℝ ↦
        blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z))
      ((torusMeasure d).restrict (torusBox d)) := by
    have hθ_meas : Measurable (constrainedTheta hm hA B) := measurable_constrainedTheta hm hA B
    have hω_meas : Measurable (constrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂)) :=
      Measurable.of_eval fun _ ↦ measurable_torusMod2Pi.comp (measurable_pi_apply _)
    exact ((continuous_blockPolyspectrumProd hh A B hA hB).measurable.comp
      (hθ_meas.prodMk hω_meas)).aestronglyMeasurable
  have hm_all : AEStronglyMeasurable (fun z : Fin d → ℝ ↦
      g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z)) *
        blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z))
      ((torusMeasure d).restrict (torusBox d)) :=
    ((constrainedTheta_aestronglyMeasurable hm hA B hc₁ hB).mul
      (constrainedOmega_aestronglyMeasurable hc₂)).mul hm_prod
  refine IntegrableOn.of_bound (torusMeasure_torusBox_lt_top d) hm_all (B₁ * B₂ * Bf) ?_
  refine ae_of_all _ fun z ↦ ?_
  have hθ_in : constrainedTheta hm hA B z ∈ torusBox k₁ := fun j _ ↦
    Ioc_subset_Icc_self (constrainedTheta_mem_Ioc hm hA B z j)
  have hω_in : constrainedOmega z ∈ torusBox k₂ := fun s _ ↦
    Ioc_subset_Icc_self (constrainedOmega_mem_Ioc z s)
  refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
    (hB₁ _ hθ_in) (by simpa using hB₂ _ hω_in) (norm_nonneg _) hB₁_nn))
    (norm_blockPolyspectrumProd_le hh A B hA hB _ _) (norm_nonneg _) (mul_nonneg hB₁_nn hB₂_nn))

theorem asympCov_add_left {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} (hh : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    {g₁ g₁' : (Fin k₁ → ℝ) → ℂ} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁)
    (hb₁' : IsBoundedOnTorus g₁') (hc₁' : IsAEContinuousOnTorus g₁')
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂) :
    asympCov X P (fun θ ↦ g₁ θ + g₁' θ) g₂ = asympCov X P g₁ g₂ + asympCov X P g₁' g₂ := by
  simp only [asympCov, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  split_ifs with hm
  · simp only [asympCovLayer, ← mul_add, ← sum_add_distrib]
    congr 1; refine sum_congr rfl fun A hA ↦ sum_congr rfl fun B hB ↦ ?_
    have hAb := mem_validPartitionMatrices.mp hA
    have hBb := mem_validPartitionMatrices.mp hB
    simp only [hAb, ↓reduceDIte]
    have hi₁ := integrableOn_asympCov_integrand hm hh hAb hBb hb₁ hc₁ hb₂ hc₂
    have hi₂ := integrableOn_asympCov_integrand hm hh hAb hBb hb₁' hc₁' hb₂ hc₂
    rw [← integral_add hi₁ hi₂]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  · simp

theorem asympCov_smul_left {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ)
    (P : Measure Ω) (c : ℂ) (g₁ : (Fin k₁ → ℝ) → ℂ) (g₂ : (Fin k₂ → ℝ) → ℂ) :
    asympCov X P (fun θ ↦ c * g₁ θ) g₂ = c * asympCov X P g₁ g₂ := by
  simp only [asympCov, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  split_ifs with hm
  · simp only [asympCovLayer, mul_sum]
    refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
    rw [mul_left_comm]
    congr 1
    split_ifs with hA
    · rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    · simp
  · simp

theorem asympCov_add_right {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} (hh : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    {g₁ : (Fin k₁ → ℝ) → ℂ} {g₂ g₂' : (Fin k₂ → ℝ) → ℂ}
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁)
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂)
    (hb₂' : IsBoundedOnTorus g₂') (hc₂' : IsAEContinuousOnTorus g₂') :
    asympCov X P g₁ (fun ω ↦ g₂ ω + g₂' ω) = asympCov X P g₁ g₂ + asympCov X P g₁ g₂' := by
  simp only [asympCov, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  split_ifs with hm
  · simp only [asympCovLayer, ← mul_add, ← sum_add_distrib]
    congr 1; refine sum_congr rfl fun A hA ↦ sum_congr rfl fun B hB ↦ ?_
    have hAb := mem_validPartitionMatrices.mp hA
    have hBb := mem_validPartitionMatrices.mp hB
    simp only [hAb, ↓reduceDIte]
    have hi₁ := integrableOn_asympCov_integrand hm hh hAb hBb hb₁ hc₁ hb₂ hc₂
    have hi₂ := integrableOn_asympCov_integrand hm hh hAb hBb hb₁ hc₁ hb₂' hc₂'
    rw [← integral_add hi₁ hi₂]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [map_add]; ring)
  · simp

theorem asympCov_smul_right {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ)
    (P : Measure Ω) (c : ℂ) (g₁ : (Fin k₁ → ℝ) → ℂ) (g₂ : (Fin k₂ → ℝ) → ℂ) :
    asympCov X P g₁ (fun ω ↦ c * g₂ ω) = conj c * asympCov X P g₁ g₂ := by
  simp only [asympCov, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  split_ifs with hm
  · simp only [asympCovLayer, mul_sum]
    refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
    rw [mul_left_comm]
    congr 1
    split_ifs with hA
    · rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [map_mul]; ring)
    · simp
  · simp

theorem asympCov_sum_left {ι : Type*} {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} (hh : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    (s : Finset ι) {g₁ : ι → (Fin k₁ → ℝ) → ℂ} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (hb₁ : ∀ i ∈ s, IsBoundedOnTorus (g₁ i)) (hc₁ : ∀ i ∈ s, IsAEContinuousOnTorus (g₁ i))
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂) :
    asympCov X P (fun θ ↦ ∑ i ∈ s, g₁ i θ) g₂ = ∑ i ∈ s, asympCov X P (g₁ i) g₂ := by
  classical
  induction s using Finset.induction with
  | empty => simp [asympCov, asympCovLayer]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [asympCov_add_left hh (hb₁ a (mem_insert_self a s)) (hc₁ a (mem_insert_self a s))
        (IsBoundedOnTorus.sum s fun i hi ↦ hb₁ i (mem_insert_of_mem hi))
        (IsAEContinuousOnTorus.sum s fun i hi ↦ hc₁ i (mem_insert_of_mem hi)) hb₂ hc₂,
      ih (fun i hi ↦ hb₁ i (mem_insert_of_mem hi)) (fun i hi ↦ hc₁ i (mem_insert_of_mem hi))]

theorem asympCov_sum_right {ι : Type*} {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} (hh : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    (s : Finset ι) {g₁ : (Fin k₁ → ℝ) → ℂ} {g₂ : ι → (Fin k₂ → ℝ) → ℂ}
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁)
    (hb₂ : ∀ i ∈ s, IsBoundedOnTorus (g₂ i)) (hc₂ : ∀ i ∈ s, IsAEContinuousOnTorus (g₂ i)) :
    asympCov X P g₁ (fun ω ↦ ∑ i ∈ s, g₂ i ω) = ∑ i ∈ s, asympCov X P g₁ (g₂ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [asympCov, asympCovLayer]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [asympCov_add_right hh hb₁ hc₁ (hb₂ a (mem_insert_self a s)) (hc₂ a (mem_insert_self a s))
        (IsBoundedOnTorus.sum s fun i hi ↦ hb₂ i (mem_insert_of_mem hi))
        (IsAEContinuousOnTorus.sum s fun i hi ↦ hc₂ i (mem_insert_of_mem hi)),
      ih (fun i hi ↦ hb₂ i (mem_insert_of_mem hi)) (fun i hi ↦ hc₂ i (mem_insert_of_mem hi))]

/-- Row-composition (`L_m`, `\zeta_{\underline{l}}`) decomposition of `asympCovLayer` matching
`\eqref{eq:asymp-var}`. -/
theorem asympCovLayer_eq_sum_rowCompositions {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (g₁ : (Fin k₁ → ℝ) → ℂ) (g₂ : (Fin k₂ → ℝ) → ℂ)
    (m : ℕ) (hm : 1 ≤ m) :
    asympCovLayer X P g₁ g₂ m hm =
      (((2 * Real.pi) ^ (m - 1) / (m.factorial : ℝ) : ℝ) : ℂ) *
        ∑ l₁ ∈ rowCompositions m (k₁ + 1),
        ∑ l₂ ∈ rowCompositions m (k₂ + 1),
        ∑ A ∈ matrixStratum l₁,
        ∑ B ∈ matrixStratum l₂,
          if hA : IsBinaryPartitionMatrix A then
            ∫ z in torusBox (k₁ + 1 - m + k₂),
              g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z)) *
                blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z)
            ∂(torusMeasure (k₁ + 1 - m + k₂))
          else 0 := by
  rw [asympCovLayer]; congr 1
  rw [← biUnion_matrixStratum_eq_validPartitionMatrices m (k₁ + 1),
    sum_biUnion (fun _ _ _ _ h ↦ pairwiseDisjoint_matrixStratum m (k₁ + 1) h)]
  refine sum_congr rfl fun l₁ _ ↦ ?_
  have hinner : ∀ A ∈ matrixStratum l₁,
      (∑ B ∈ validPartitionMatrices m (k₂ + 1),
        if hA : IsBinaryPartitionMatrix A then
          ∫ z in torusBox (k₁ + 1 - m + k₂),
            g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z)) *
              blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z)
          ∂(torusMeasure (k₁ + 1 - m + k₂))
        else 0) =
      ∑ l₂ ∈ rowCompositions m (k₂ + 1), ∑ B ∈ matrixStratum l₂,
        if hA : IsBinaryPartitionMatrix A then
          ∫ z in torusBox (k₁ + 1 - m + k₂),
            g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z)) *
              blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z)
          ∂(torusMeasure (k₁ + 1 - m + k₂))
        else 0 := fun A _ ↦ by
    rw [← biUnion_matrixStratum_eq_validPartitionMatrices m (k₂ + 1),
      sum_biUnion (fun _ _ _ _ h ↦ pairwiseDisjoint_matrixStratum m (k₂ + 1) h)]
  rw [sum_congr rfl hinner, Finset.sum_comm]

end AsymptoticCovariance

end Papers.arxiv_2410_15187
