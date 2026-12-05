module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelia Dragazi, Shuaiqiang Liu, Antonis
   Papapantoleon, "Improved model-free bounds for multi-asset options using option-implied
   information and deep learning", arXiv:2404.02343 (v1), https://arxiv.org/abs/2404.02343.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.Daniell.BoundedContinuous
public import Papers.arxiv_2404_02343.Market

import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Fundamental Theorem of Asset Pricing and Superhedging Duality

This module formalizes the Fenchel–Legendre dual representation of the superhedging cost
functional, the characterization of its convex conjugate over consistent pricing measures,
superhedging and subhedging duality with primal/dual attainment, and the Fundamental Theorem of
Asset Pricing under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_02343.exists_measure_superhedgingPrice_eq_sub_conjugate` and
  `Papers.arxiv_2404_02343.superhedgingPrice_eq_iSup_measure`: dual representation of the
  superhedging functional via finite Borel measures and its Fenchel–Legendre conjugate.
* `Papers.arxiv_2404_02343.measureConvexConjugate_superhedgingPrice_of_mem`,
  `Papers.arxiv_2404_02343.measureConvexConjugate_superhedgingPrice_of_notMem`, and
  `Papers.arxiv_2404_02343.measureConvexConjugate_superhedgingPrice_eq`: evaluation of the
  convex conjugate of `superhedgingPrice` as the indicator (`0` on `consistentMeasures`, `⊤`
  outside).
* `Papers.arxiv_2404_02343.erealSuperhedgingConjugate`,
  `Papers.arxiv_2404_02343.erealSuperhedgingConjugate_eq`,
  `Papers.arxiv_2404_02343.exists_measure_erealSuperhedgingPrice_eq_sub_conjugate`, and
  `Papers.arxiv_2404_02343.erealSuperhedgingPrice_eq_iSup_measure`: unconditional indicator
  characterization and Fenchel–Legendre dual representation of `erealSuperhedgingPrice` without
  assuming absence of arbitrage.
* `Papers.arxiv_2404_02343.exists_mem_consistentMeasures_integral_eq_superhedgingPrice`,
  `Papers.arxiv_2404_02343.superhedgingPrice_eq_sSup_consistentMeasures`,
  `Papers.arxiv_2404_02343.exists_mem_consistentMeasures_integral_eq_subhedgingPrice`, and
  `Papers.arxiv_2404_02343.subhedgingPrice_eq_sInf_consistentMeasures`: superhedging and
  subhedging duality with attainment over consistent pricing measures.
* `Papers.arxiv_2404_02343.not_existsUniformStrongArbitrage_iff_nonempty`: Fundamental Theorem
  of Asset Pricing equating absence of uniform strong arbitrage with nonemptiness of
  `consistentMeasures`.

## Source correspondence

Formalizes Proposition 2.4, Proposition 2.6, Theorem 2.3 (superhedging duality and the
lower-bound subhedging problem), and Theorem 2.2 from Section 2 of `main.tex`
(`arXiv:2404.02343v1`).
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory
open scoped BoundedContinuousFunction ENNReal Topology

noncomputable section

namespace Papers.arxiv_2404_02343

/-! ### Dual Representation of the Superhedging Functional -/

/-- Dual representation of the superhedging price functional: under absence of uniform strong
arbitrage, for every bounded continuous payoff `f` there exists a finite Borel measure `μ` on
`Fin d → ℝ` attaining `Φ(f) = ∫ f dμ - Φ^*(μ)`. -/
theorem exists_measure_superhedgingPrice_eq_sub_conjugate {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hna : ¬ ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ) :
    ∃ μ : Measure (Fin d → ℝ), IsFiniteMeasure μ ∧
      (superhedgingPrice ν φ p f : EReal) =
        ((∫ x, f x ∂μ : ℝ) : EReal) - measureConvexConjugate (superhedgingPrice ν φ p) μ :=
  exists_measure_sub_measureConvexConjugate_eq_of_sublinear (superhedgingPrice ν φ p)
    (superhedgingPrice_add_le hd hna)
    (fun _ hc ↦ superhedgingPrice_smul_of_nonneg hd hna hc.le)
    (fun _ _ hfg ↦ superhedgingPrice_mono hd hna hfg)
    (fun _ hu_anti hu_lim ↦ tendsto_superhedgingPrice_of_antitone hd hna hu_anti hu_lim)
    f

/-- Supremum dual representation of `superhedgingPrice` over all finite Borel measures on
`Fin d → ℝ`. -/
theorem superhedgingPrice_eq_iSup_measure {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hna : ¬ ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ) :
    (superhedgingPrice ν φ p f : EReal) = ⨆ μ : FiniteMeasure (Fin d → ℝ),
      ((∫ x, f x ∂(μ : Measure (Fin d → ℝ)) : ℝ) : EReal) -
        measureConvexConjugate (superhedgingPrice ν φ p) (μ : Measure (Fin d → ℝ)) := by
  refine le_antisymm ?_ (iSup_le fun μ ↦ ?_)
  · obtain ⟨μ, hμ_fin, hμ_eq⟩ := exists_measure_superhedgingPrice_eq_sub_conjugate hd hna f
    exact hμ_eq.trans_le (le_iSup (fun ρ : FiniteMeasure (Fin d → ℝ) ↦
      ((∫ x, f x ∂(ρ : Measure (Fin d → ℝ)) : ℝ) : EReal) -
        measureConvexConjugate (superhedgingPrice ν φ p) (ρ : Measure (Fin d → ℝ)))
      ⟨μ, hμ_fin⟩)
  · have hsub := sub_le_measureConvexConjugate (superhedgingPrice ν φ p)
      (μ : Measure (Fin d → ℝ)) f
    have hadd : ((∫ x, f x ∂(μ : Measure (Fin d → ℝ)) : ℝ) : EReal) ≤
        (superhedgingPrice ν φ p f : EReal) +
          measureConvexConjugate (superhedgingPrice ν φ p) (μ : Measure (Fin d → ℝ)) := by
      rw [add_comm]
      exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
        (.inl (EReal.coe_ne_top _))).mp hsub
    exact EReal.sub_le_of_le_add hadd

/-! ### Convex Conjugate of the Superhedging Functional -/

/-- On every consistent pricing measure `μ ∈ consistentMeasures ν φ p`, the convex conjugate of
`superhedgingPrice ν φ p` vanishes. -/
theorem measureConvexConjugate_superhedgingPrice_of_mem {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) {ν : Fin d → Measure ℝ} {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    {μ : Measure (Fin d → ℝ)} (hμ : μ ∈ consistentMeasures ν φ p) :
    measureConvexConjugate (superhedgingPrice ν φ p) μ = 0 := by
  have hle : ∀ f : (Fin d → ℝ) →ᵇ ℝ, ∫ x, f x ∂μ ≤ superhedgingPrice ν φ p f := by
    intro f
    rw [superhedgingPrice_def]
    refine le_csInf ((superhedgingStrategies_nonempty hd φ f).image _) ?_
    rintro _ ⟨⟨ψ, b⟩, hsb, rfl⟩
    exact integral_le_strategyCost_of_mem_consistentMeasures hμ hsb
  refine le_antisymm ?_ ?_
  · refine measureConvexConjugate_le fun f ↦ ?_
    rw [← EReal.coe_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff, sub_nonpos]
    exact hle f
  · have h0_mem : ((0 : Fin d → (ℝ →ᵇ ℝ)), (0 : ι → ℝ)) ∈ superhedgingStrategies φ 0 := by
      intro x
      simp
    have h0_bdd : BddBelow ((fun sb ↦ strategyCost ν p sb.1 sb.2) ''
        superhedgingStrategies φ 0) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨⟨ψ, b⟩, hsb, rfl⟩
      simpa using integral_le_strategyCost_of_mem_consistentMeasures hμ hsb
    have h0_le : superhedgingPrice ν φ p 0 ≤ 0 := by
      rw [superhedgingPrice_def]
      refine (csInf_le h0_bdd ⟨(0, 0), h0_mem, rfl⟩).trans_eq ?_
      simp [strategyCost_def]
    have h0_eq : superhedgingPrice ν φ p 0 = 0 :=
      le_antisymm h0_le (by simpa using hle 0)
    have hsub := sub_le_measureConvexConjugate (superhedgingPrice ν φ p) μ 0
    simpa [h0_eq] using hsub

private lemma eq_top_of_forall_coe_le (z : EReal) (hz : ∀ M : ℝ, (M : EReal) ≤ z) : z = ⊤ := by
  by_contra hne
  induction z using EReal.rec with
  | bot => exact not_le_of_gt (by simp : (⊥ : EReal) < (0 : EReal)) (hz 0)
  | coe r =>
    have hcontr := hz (r + 1)
    rw [EReal.coe_le_coe_iff] at hcontr
    linarith
  | top => exact hne rfl

private lemma exists_lt_integral_of_notMem {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hna : ¬ ExistsUniformStrongArbitrage ν φ p) (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (hμ : μ ∉ consistentMeasures ν φ p) :
    ∃ f : (Fin d → ℝ) →ᵇ ℝ, superhedgingPrice ν φ p f < ∫ x, f x ∂μ := by
  classical
  rw [mem_consistentMeasures_iff] at hμ
  by_cases huniv : μ Set.univ = 1
  · have hprob : IsProbabilityMeasure μ := ⟨huniv⟩
    by_cases hmarg : ∀ j, μ.map (Function.eval j) = ν j
    · obtain ⟨i, hi⟩ := not_forall.mp fun hopt ↦ hμ ⟨hprob, hmarg, hopt⟩
      set s : ℝ := if p i < ∫ x, φ i x ∂μ then 1 else -1
      let f : (Fin d → ℝ) →ᵇ ℝ := s • φ i
      refine ⟨f, ?_⟩
      have hsuper : ((0 : Fin d → (ℝ →ᵇ ℝ)), Pi.single i s) ∈ superhedgingStrategies φ f := by
        intro x
        simp [f, strategyPayoff_apply, Pi.single_apply]
      have hcost : strategyCost ν p (0 : Fin d → (ℝ →ᵇ ℝ)) (Pi.single i s) = s * p i := by
        simp [strategyCost_def, Pi.single_apply]
      have hprice_le : superhedgingPrice ν φ p f ≤ s * p i := by
        rw [superhedgingPrice_def]
        exact (csInf_le (bddBelow_strategyCost_image hd hna f)
          ⟨(0, Pi.single i s), hsuper, rfl⟩).trans_eq hcost
      have hint_eq : ∫ x, f x ∂μ = s * ∫ x, φ i x ∂μ := by
        have hfun : (f : (Fin d → ℝ) → ℝ) = fun x ↦ s * φ i x := by
          ext x
          simp [f]
        rw [hfun, integral_const_mul]
      have hstrict : s * p i < s * ∫ x, φ i x ∂μ := by
        by_cases hlt : p i < ∫ x, φ i x ∂μ
        · simp [s, hlt]
        · have hlt' : ∫ x, φ i x ∂μ < p i := lt_of_le_of_ne (not_lt.mp hlt) hi
          simp [s, hlt]
          linarith
      exact hprice_le.trans_lt (hint_eq ▸ hstrict)
    · obtain ⟨j, hj⟩ := not_forall.mp hmarg
      have hex : ∃ h : ℝ →ᵇ ℝ, ∫ y, h y ∂(ν j) < ∫ y, h y ∂(μ.map (Function.eval j)) := by
        by_contra! hle
        apply hj
        refine eq_of_forall_integral_boundedContinuous_eq fun h ↦ le_antisymm (hle h) ?_
        have hneg := hle (-h)
        have hneg1 : ∫ y, (-h) y ∂(μ.map (Function.eval j)) =
            -∫ y, h y ∂(μ.map (Function.eval j)) := by
          simpa using integral_neg (fun y ↦ h y) (μ := μ.map (Function.eval j))
        have hneg2 : ∫ y, (-h) y ∂(ν j) = -∫ y, h y ∂(ν j) := by
          simpa using integral_neg (fun y ↦ h y) (μ := ν j)
        rw [hneg1, hneg2] at hneg
        linarith
      obtain ⟨h, hh⟩ := hex
      let f : (Fin d → ℝ) →ᵇ ℝ := h.compContinuous ⟨Function.eval j, continuous_apply j⟩
      let ψ : Fin d → (ℝ →ᵇ ℝ) := Pi.single j h
      refine ⟨f, ?_⟩
      have hsuper : (ψ, (0 : ι → ℝ)) ∈ superhedgingStrategies φ f := by
        intro x
        simp only [f, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
          strategyPayoff_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        have hsingle : ∀ k : Fin d, ψ k (x k) = if k = j then h (x j) else 0 := by
          intro k
          rcases eq_or_ne k j with rfl | hkj
          · simp [ψ]
          · simp [ψ, hkj]
        simp [hsingle]
      have hcost : strategyCost ν p ψ (0 : ι → ℝ) = ∫ y, h y ∂(ν j) := by
        simp only [strategyCost_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        have hsingle : ∀ k : Fin d, (∫ y, ψ k y ∂(ν k)) =
            if k = j then ∫ y, h y ∂(ν j) else 0 := by
          intro k
          rcases eq_or_ne k j with rfl | hkj
          · simp [ψ]
          · simp [ψ, hkj]
        simp [hsingle]
      have hprice_le : superhedgingPrice ν φ p f ≤ ∫ y, h y ∂(ν j) := by
        rw [superhedgingPrice_def]
        exact (csInf_le (bddBelow_strategyCost_image hd hna f)
          ⟨(ψ, 0), hsuper, rfl⟩).trans_eq hcost
      have hint_eq : ∫ x, f x ∂μ = ∫ y, h y ∂(μ.map (Function.eval j)) := by
        change ∫ x, h (Function.eval j x) ∂μ = ∫ y, h y ∂(μ.map (Function.eval j))
        exact (integral_map (measurable_pi_apply j).aemeasurable
          h.continuous.aestronglyMeasurable).symm
      exact hprice_le.trans_lt (hint_eq ▸ hh)
  · have hreal_ne : μ.real Set.univ ≠ 1 := by
      intro h1
      apply huniv
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← Measure.real_def, h1,
        ENNReal.ofReal_one]
    set m : ℝ := if 1 < μ.real Set.univ then 1 else -1
    let f : (Fin d → ℝ) →ᵇ ℝ := BoundedContinuousFunction.const (Fin d → ℝ) m
    refine ⟨f, ?_⟩
    rw [superhedgingPrice_const hd hna m]
    have hint_eq : ∫ x, f x ∂μ = m * μ.real Set.univ := by
      simp [f, integral_const, smul_eq_mul, mul_comm]
    rw [hint_eq]
    by_cases hgt : 1 < μ.real Set.univ
    · simp [m, hgt]
    · have hlt : μ.real Set.univ < 1 := lt_of_le_of_ne (not_lt.mp hgt) hreal_ne
      simp [m, hgt]
      linarith

/-- Outside `consistentMeasures ν φ p`, under absence of uniform strong arbitrage, the convex
conjugate of `superhedgingPrice ν φ p` equals `⊤` for every finite Borel measure `μ`. -/
theorem measureConvexConjugate_superhedgingPrice_of_notMem {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hna : ¬ ExistsUniformStrongArbitrage ν φ p) (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (hμ : μ ∉ consistentMeasures ν φ p) :
    measureConvexConjugate (superhedgingPrice ν φ p) μ = ⊤ := by
  obtain ⟨f, hf⟩ := exists_lt_integral_of_notMem hd hna μ hμ
  set δ : ℝ := ∫ x, f x ∂μ - superhedgingPrice ν φ p f
  have hδ : 0 < δ := sub_pos.mpr hf
  refine eq_top_of_forall_coe_le _ fun M ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (M / δ)
  set c : ℝ := (n : ℝ) + 1
  have hc_nonneg : 0 ≤ c := by positivity
  have hprice_smul : superhedgingPrice ν φ p (c • f) = c * superhedgingPrice ν φ p f :=
    superhedgingPrice_smul_of_nonneg hd hna hc_nonneg f
  have hint_smul : ∫ x, (c • f) x ∂μ = c * ∫ x, f x ∂μ := by
    have hfun : ((c • f : (Fin d → ℝ) →ᵇ ℝ) : (Fin d → ℝ) → ℝ) = fun x ↦ c * f x := by
      ext x
      simp
    rw [hfun, integral_const_mul]
  have hM_le : M ≤ ∫ x, (c • f) x ∂μ - superhedgingPrice ν φ p (c • f) := by
    rw [hint_smul, hprice_smul, ← mul_sub]
    have h1 : M ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp hn
    have h2 : (n : ℝ) * δ ≤ c * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    exact h1.trans h2
  exact (EReal.coe_le_coe_iff.mpr hM_le).trans
    (by simpa only [EReal.coe_sub] using
      sub_le_measureConvexConjugate (superhedgingPrice ν φ p) μ (c • f))

/-- Under absence of uniform strong arbitrage, the convex conjugate of `superhedgingPrice ν φ p`
at a finite Borel measure `μ` is `0` if `μ ∈ consistentMeasures ν φ p` and `⊤` otherwise. -/
theorem measureConvexConjugate_superhedgingPrice_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hna : ¬ ExistsUniformStrongArbitrage ν φ p) (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] :
    measureConvexConjugate (superhedgingPrice ν φ p) μ =
      @ite EReal (μ ∈ consistentMeasures ν φ p) (Classical.propDecidable _) 0 ⊤ := by
  classical
  split_ifs with hμ
  · exact measureConvexConjugate_superhedgingPrice_of_mem hd hμ
  · exact measureConvexConjugate_superhedgingPrice_of_notMem hd hna μ hμ

/-- The extended-real Fenchel–Legendre convex conjugate of `erealSuperhedgingPrice ν φ p` at a
measure `μ`. -/
def erealSuperhedgingConjugate {d : ℕ} {ι : Type*} [Fintype ι] (ν : Fin d → Measure ℝ)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (μ : Measure (Fin d → ℝ)) : EReal :=
  ⨆ f : (Fin d → ℝ) →ᵇ ℝ, ((∫ x, f x ∂μ : ℝ) : EReal) - erealSuperhedgingPrice ν φ p f

/-- Definitional equation for `erealSuperhedgingConjugate`. -/
theorem erealSuperhedgingConjugate_def {d : ℕ} {ι : Type*} [Fintype ι] (ν : Fin d → Measure ℝ)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (μ : Measure (Fin d → ℝ)) :
    erealSuperhedgingConjugate ν φ p μ =
      ⨆ f : (Fin d → ℝ) →ᵇ ℝ, ((∫ x, f x ∂μ : ℝ) : EReal) - erealSuperhedgingPrice ν φ p f := by
  rfl

/-- Whenever uniform strong arbitrage exists, the extended-real superhedging price of every
bounded continuous payoff equals `⊥` (`-∞`). -/
theorem erealSuperhedgingPrice_eq_bot_of_existsUniformStrongArbitrage
    {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (ha : ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ) :
    erealSuperhedgingPrice ν φ p f = ⊥ := by
  obtain ⟨⟨ψ₀, b₀⟩, hsb₀⟩ := superhedgingStrategies_nonempty hd φ f
  obtain ⟨ψ, b, ε, hε, hsuper, hcost⟩ := ha
  let ψ' : Fin d → (ℝ →ᵇ ℝ) := fun j ↦ ψ j - BoundedContinuousFunction.const ℝ (ε / d)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmul_d : (d : ℝ) * (ε / d) = ε := mul_div_cancel₀ ε hd_ne
  have hpayoff_nonneg : ∀ x : Fin d → ℝ, 0 ≤ strategyPayoff φ ψ' b x := by
    intro x
    have hx := hsuper x
    simp only [BoundedContinuousFunction.const_apply, strategyPayoff_apply, ψ', sub_apply] at hx ⊢
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hmul_d]
    linarith
  have hcost_le : strategyCost ν p ψ' b ≤ -ε := by
    simp only [strategyCost_def, ψ', sub_apply, BoundedContinuousFunction.const_apply]
    have hint : ∀ j : Fin d,
        (∫ t, (ψ j t - ε / d) ∂(ν j)) = (∫ t, ψ j t ∂(ν j)) - ε / d := by
      intro j
      rw [integral_sub ((ψ j).integrable (ν j)) (integrable_const (ε / d)), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    simp_rw [hint, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hmul_d]
    have hcost_def := strategyCost_def ν p ψ b
    linarith
  rw [eq_bot_iff]
  refine le_of_forall_gt fun z hz ↦ ?_
  induction z using EReal.rec with
  | bot => exact (lt_irrefl ⊥ hz).elim
  | top =>
    rw [erealSuperhedgingPrice_def]
    exact (sInf_le (Set.mem_image_of_mem _ hsb₀)).trans_lt (EReal.coe_lt_top _)
  | coe M =>
    set c : ℝ := max (strategyCost ν p ψ₀ b₀ - M + 1) 0 / ε
    have hc_nonneg : 0 ≤ c := div_nonneg (le_max_right _ 0) hε.le
    have hsuper_c : (ψ₀ + c • ψ', b₀ + c • b) ∈ superhedgingStrategies φ f := by
      intro x
      have hx₀ := hsb₀ x
      have hxc : 0 ≤ c * strategyPayoff φ ψ' b x := mul_nonneg hc_nonneg (hpayoff_nonneg x)
      simp only [strategyPayoff_apply, Pi.add_apply, add_apply, Pi.smul_apply, smul_apply,
        smul_eq_mul, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc] at hx₀ hxc ⊢
      linarith
    have hcost_c : strategyCost ν p (ψ₀ + c • ψ') (b₀ + c • b) < M := by
      rw [strategyCost_add, strategyCost_smul]
      have h1 : c * strategyCost ν p ψ' b ≤ c * (-ε) :=
        mul_le_mul_of_nonneg_left hcost_le hc_nonneg
      have h2 : c * (-ε) = -max (strategyCost ν p ψ₀ b₀ - M + 1) 0 := by
        dsimp [c]; field_simp [hε.ne']
      have h3 : strategyCost ν p ψ₀ b₀ - M + 1 ≤ max (strategyCost ν p ψ₀ b₀ - M + 1) 0 :=
        le_max_left _ 0
      linarith
    rw [erealSuperhedgingPrice_def]
    exact (sInf_le (Set.mem_image_of_mem
      (fun sb ↦ (strategyCost ν p sb.1 sb.2 : EReal)) hsuper_c)).trans_lt
      (EReal.coe_lt_coe_iff.mpr hcost_c)

/-- Unconditional characterization of `erealSuperhedgingConjugate`: for any finite Borel measure
`μ` (without assuming absence of uniform strong arbitrage), `erealSuperhedgingConjugate ν φ p μ`
equals `0` when `μ ∈ consistentMeasures ν φ p` and `⊤` otherwise. -/
theorem erealSuperhedgingConjugate_eq {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] :
    erealSuperhedgingConjugate ν φ p μ =
      @ite EReal (μ ∈ consistentMeasures ν φ p) (Classical.propDecidable _) 0 ⊤ := by
  classical
  by_cases hna : ExistsUniformStrongArbitrage ν φ p
  · have h_not_mem : μ ∉ consistentMeasures ν φ p := by
      intro hμ
      obtain ⟨ψ, b, ε, hε, hsuper, hcost⟩ := hna
      have hprob : IsProbabilityMeasure μ := (mem_consistentMeasures_iff ν φ p μ).mp hμ |>.1
      have hle := integral_le_strategyCost_of_mem_consistentMeasures hμ hsuper
      have hint : ∫ x, (BoundedContinuousFunction.const (Fin d → ℝ) ε) x ∂μ = ε := by
        simp [integral_const, smul_eq_mul]
      linarith
    split_ifs
    rw [erealSuperhedgingConjugate_def]
    have hbot := erealSuperhedgingPrice_eq_bot_of_existsUniformStrongArbitrage hd hna 0
    have htop : (((∫ x, (0 : (Fin d → ℝ) →ᵇ ℝ) x ∂μ : ℝ) : EReal) -
        erealSuperhedgingPrice ν φ p 0) = ⊤ := by
      rw [hbot]; simp
    exact top_unique (htop ▸ le_iSup (fun f : (Fin d → ℝ) →ᵇ ℝ ↦
      ((∫ x, f x ∂μ : ℝ) : EReal) - erealSuperhedgingPrice ν φ p f) 0)
  · have hcongr : erealSuperhedgingConjugate ν φ p μ =
        measureConvexConjugate (superhedgingPrice ν φ p) μ := by
      rw [erealSuperhedgingConjugate_def, measureConvexConjugate_def]
      refine iSup_congr fun f ↦ ?_
      rw [erealSuperhedgingPrice_eq_coe hd hna f]
    rw [hcongr, measureConvexConjugate_superhedgingPrice_eq hd hna μ]

/-- Unconditional extended-real dual representation (Proposition 2.4): for every bounded
continuous payoff `f` (without assuming absence of arbitrage), there exists a finite Borel measure
`μ` attaining `erealSuperhedgingPrice ν φ p f = ∫ f dμ - erealSuperhedgingConjugate ν φ p μ`. -/
theorem exists_measure_erealSuperhedgingPrice_eq_sub_conjugate
    {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ} (f : (Fin d → ℝ) →ᵇ ℝ) :
    ∃ μ : Measure (Fin d → ℝ), IsFiniteMeasure μ ∧
      erealSuperhedgingPrice ν φ p f =
        ((∫ x, f x ∂μ : ℝ) : EReal) - erealSuperhedgingConjugate ν φ p μ := by
  classical
  by_cases ha : ExistsUniformStrongArbitrage ν φ p
  · refine ⟨0, inferInstance, ?_⟩
    have hnot : (0 : Measure (Fin d → ℝ)) ∉ consistentMeasures ν φ p := by
      intro h0
      have hprob : IsProbabilityMeasure (0 : Measure (Fin d → ℝ)) := h0.1
      have h1 := hprob.measure_univ
      simp at h1
    rw [erealSuperhedgingPrice_eq_bot_of_existsUniformStrongArbitrage hd ha f,
      erealSuperhedgingConjugate_eq hd (0 : Measure (Fin d → ℝ))]
    simp [hnot]
  · obtain ⟨μ, hμ_fin, hμ_eq⟩ := exists_measure_superhedgingPrice_eq_sub_conjugate hd ha f
    refine ⟨μ, hμ_fin, ?_⟩
    have hconj : erealSuperhedgingConjugate ν φ p μ =
        measureConvexConjugate (superhedgingPrice ν φ p) μ := by
      rw [erealSuperhedgingConjugate_def, measureConvexConjugate_def]
      refine iSup_congr fun g ↦ ?_
      rw [erealSuperhedgingPrice_eq_coe hd ha g]
    rw [erealSuperhedgingPrice_eq_coe hd ha f, hconj, hμ_eq]

/-- Unconditional extended-real supremum dual representation of `erealSuperhedgingPrice` over all
finite Borel measures on `Fin d → ℝ`. -/
theorem erealSuperhedgingPrice_eq_iSup_measure
    {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ} (f : (Fin d → ℝ) →ᵇ ℝ) :
    erealSuperhedgingPrice ν φ p f = ⨆ μ : FiniteMeasure (Fin d → ℝ),
      ((∫ x, f x ∂(μ : Measure (Fin d → ℝ)) : ℝ) : EReal) -
        erealSuperhedgingConjugate ν φ p (μ : Measure (Fin d → ℝ)) := by
  refine le_antisymm ?_ (iSup_le fun μ ↦ ?_)
  · obtain ⟨μ, hμ_fin, hμ_eq⟩ :=
      exists_measure_erealSuperhedgingPrice_eq_sub_conjugate (ν := ν) (φ := φ) (p := p) hd f
    exact hμ_eq.trans_le (le_iSup (fun ρ : FiniteMeasure (Fin d → ℝ) ↦
      ((∫ x, f x ∂(ρ : Measure (Fin d → ℝ)) : ℝ) : EReal) -
        erealSuperhedgingConjugate ν φ p (ρ : Measure (Fin d → ℝ))) ⟨μ, hμ_fin⟩)
  · by_cases ha : ExistsUniformStrongArbitrage ν φ p
    · have hnot : (μ : Measure (Fin d → ℝ)) ∉ consistentMeasures ν φ p := by
        intro hμ
        obtain ⟨ψ, b, ε, hε, hsuper, hcost⟩ := ha
        have hprob : IsProbabilityMeasure (μ : Measure (Fin d → ℝ)) := hμ.1
        have hle := integral_le_strategyCost_of_mem_consistentMeasures hμ hsuper
        have hint : ∫ x, (BoundedContinuousFunction.const (Fin d → ℝ) ε) x
            ∂(μ : Measure (Fin d → ℝ)) = ε := by simp
        linarith
      rw [erealSuperhedgingConjugate_eq hd (μ : Measure (Fin d → ℝ))]
      simp [hnot]
    · have hconj : erealSuperhedgingConjugate ν φ p (μ : Measure (Fin d → ℝ)) =
          measureConvexConjugate (superhedgingPrice ν φ p) (μ : Measure (Fin d → ℝ)) := by
        rw [erealSuperhedgingConjugate_def, measureConvexConjugate_def]
        refine iSup_congr fun g ↦ ?_
        rw [erealSuperhedgingPrice_eq_coe hd ha g]
      rw [erealSuperhedgingPrice_eq_coe hd ha f, hconj, superhedgingPrice_eq_iSup_measure hd ha f]
      exact le_iSup (fun ρ : FiniteMeasure (Fin d → ℝ) ↦
        ((∫ x, f x ∂(ρ : Measure (Fin d → ℝ)) : ℝ) : EReal) -
          measureConvexConjugate (superhedgingPrice ν φ p) (ρ : Measure (Fin d → ℝ))) μ

/-! ### Superhedging Duality and Fundamental Theorem of Asset Pricing -/

/-- **Superhedging Duality (Upper Bound with Attainment)**: under absence of uniform strong
arbitrage, for every bounded continuous payoff `f`, there exists a consistent pricing measure
`μ ∈ consistentMeasures ν φ p` attaining `Φ(f) = max_{μ' ∈ Q} ∫ f dμ'`. -/
theorem exists_mem_consistentMeasures_integral_eq_superhedgingPrice
    {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hna : ¬ ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ) :
    ∃ μ ∈ consistentMeasures ν φ p,
      (∀ μ' ∈ consistentMeasures ν φ p, ∫ x, f x ∂μ' ≤ ∫ x, f x ∂μ) ∧
      superhedgingPrice ν φ p f = ∫ x, f x ∂μ := by
  obtain ⟨μ, hμ_fin, hμ_eq⟩ := exists_measure_superhedgingPrice_eq_sub_conjugate hd hna f
  have hμ_mem : μ ∈ consistentMeasures ν φ p := by
    by_contra h_not_mem
    have htop := measureConvexConjugate_superhedgingPrice_of_notMem hd hna μ h_not_mem
    rw [htop] at hμ_eq
    have hbot : ((∫ x, f x ∂μ : ℝ) : EReal) - ⊤ = ⊥ := by simp
    rw [hbot] at hμ_eq
    exact EReal.coe_ne_bot _ hμ_eq
  have hconj0 : measureConvexConjugate (superhedgingPrice ν φ p) μ = 0 :=
    measureConvexConjugate_superhedgingPrice_of_mem hd hμ_mem
  rw [hconj0, sub_zero, EReal.coe_eq_coe_iff] at hμ_eq
  refine ⟨μ, hμ_mem, fun μ' hμ' ↦ ?_, hμ_eq⟩
  rw [← hμ_eq, superhedgingPrice_def]
  refine le_csInf ((superhedgingStrategies_nonempty hd φ f).image _) ?_
  rintro _ ⟨⟨ψ, b⟩, hsb, rfl⟩
  exact integral_le_strategyCost_of_mem_consistentMeasures hμ' hsb

/-- **Superhedging Duality (Supremum Identity)**: under absence of uniform strong arbitrage,
`superhedgingPrice ν φ p f` equals the supremum of `∫ f dμ` over `μ ∈ consistentMeasures ν φ p`. -/
theorem superhedgingPrice_eq_sSup_consistentMeasures
    {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hna : ¬ ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ) :
    superhedgingPrice ν φ p f = sSup ((fun μ ↦ ∫ x, f x ∂μ) '' consistentMeasures ν φ p) := by
  obtain ⟨μ, hμ, hmax, heq⟩ :=
    exists_mem_consistentMeasures_integral_eq_superhedgingPrice hd hna f
  set S : Set ℝ := (fun ρ ↦ ∫ x, f x ∂ρ) '' consistentMeasures ν φ p
  have hS_ne : S.Nonempty := ⟨∫ x, f x ∂μ, ⟨μ, hμ, rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨∫ x, f x ∂μ, fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ hmax ρ hρ⟩
  refine le_antisymm ?_ ?_
  · rw [heq]
    exact le_csSup hS_bdd ⟨μ, hμ, rfl⟩
  · rw [heq]
    exact csSup_le hS_ne fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ hmax ρ hρ

/-- **Subhedging Duality (Lower Bound with Attainment)**: under absence of uniform strong
arbitrage, for every bounded continuous payoff `f`, there exists a consistent pricing measure
`μ ∈ consistentMeasures ν φ p` attaining `-Φ(-f) = min_{μ' ∈ Q} ∫ f dμ'`. -/
theorem exists_mem_consistentMeasures_integral_eq_subhedgingPrice
    {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hna : ¬ ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ) :
    ∃ μ ∈ consistentMeasures ν φ p,
      (∀ μ' ∈ consistentMeasures ν φ p, ∫ x, f x ∂μ ≤ ∫ x, f x ∂μ') ∧
      -superhedgingPrice ν φ p (-f) = ∫ x, f x ∂μ := by
  obtain ⟨μ, hμ, hmax, heq⟩ :=
    exists_mem_consistentMeasures_integral_eq_superhedgingPrice hd hna (-f)
  have hneg : ∀ ρ : Measure (Fin d → ℝ), ∫ x, (-f) x ∂ρ = -∫ x, f x ∂ρ := fun ρ ↦ by
    simpa using integral_neg (fun x ↦ f x) (μ := ρ)
  refine ⟨μ, hμ, fun μ' hμ' ↦ ?_, ?_⟩
  · have h := hmax μ' hμ'
    rw [hneg μ', hneg μ] at h
    linarith
  · rw [hneg μ] at heq
    linarith

/-- **Subhedging Duality (Infimum Identity)**: under absence of uniform strong arbitrage,
`-superhedgingPrice ν φ p (-f)` equals the infimum of `∫ f dμ` over
`μ ∈ consistentMeasures ν φ p`. -/
theorem subhedgingPrice_eq_sInf_consistentMeasures
    {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hna : ¬ ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ) :
    -superhedgingPrice ν φ p (-f) =
      sInf ((fun μ ↦ ∫ x, f x ∂μ) '' consistentMeasures ν φ p) := by
  obtain ⟨μ, hμ, hmin, heq⟩ :=
    exists_mem_consistentMeasures_integral_eq_subhedgingPrice hd hna f
  set S : Set ℝ := (fun ρ ↦ ∫ x, f x ∂ρ) '' consistentMeasures ν φ p
  have hS_ne : S.Nonempty := ⟨∫ x, f x ∂μ, ⟨μ, hμ, rfl⟩⟩
  have hS_bdd : BddBelow S := ⟨∫ x, f x ∂μ, fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ hmin ρ hρ⟩
  refine le_antisymm ?_ ?_
  · rw [heq]
    exact le_csInf hS_ne fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ hmin ρ hρ
  · rw [heq]
    exact csInf_le hS_bdd ⟨μ, hμ, rfl⟩

/-- **Fundamental Theorem of Asset Pricing**: there does not exist a uniform strong arbitrage
strategy if and only if the set `consistentMeasures ν φ p` of consistent pricing measures is
nonempty. -/
theorem not_existsUniformStrongArbitrage_iff_nonempty
    {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    (ν : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) :
    ¬ ExistsUniformStrongArbitrage ν φ p ↔ (consistentMeasures ν φ p).Nonempty := by
  refine ⟨fun hna ↦ ?_, fun ⟨μ, hμ⟩ ⟨ψ, b, ε, hε, hsuper, hcost⟩ ↦ ?_⟩
  · obtain ⟨μ, hμ, _⟩ :=
      exists_mem_consistentMeasures_integral_eq_superhedgingPrice hd hna 0
    exact ⟨μ, hμ⟩
  · have hprob : IsProbabilityMeasure μ := (mem_consistentMeasures_iff ν φ p μ).mp hμ |>.1
    have hle := integral_le_strategyCost_of_mem_consistentMeasures hμ hsuper
    have hint : ∫ x, (BoundedContinuousFunction.const (Fin d → ℝ) ε) x ∂μ = ε := by
      simp [integral_const, smul_eq_mul]
    linarith

end Papers.arxiv_2404_02343

end
