module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamin Jung, "The connectivity and phase
   transition in inhomogeneous random graphs of finite types", arXiv:2411.02898,
   https://arxiv.org/abs/2411.02898. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02898.Exploration
public import Papers.arxiv_2411_02898.LargeDeviations

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Process.Stopping
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Conditional Laws and One-Step MGF Bounds for Coupled Exploration Walks

This module proves the probabilistic one-step infrastructure for the coupled upper and lower
exploration walks `upperWalk` and `lowerWalk` on `(ExploreSample P n, exploreMeasure P p n)`:

1. **Inhomogeneous graph edge-splitting**: exact factorization of integrals over
   `SimpleGraph.inhomogeneousRandomMeasure` on events depending only on edges outside a finset `E`
   against functions of the edges inside `E`.
2. **Filtrations, stopping times, and conditional product laws**: measurability of stopping times
   under `upperFiltration` and `lowerFiltration`, independence of step-`t` edge indicators from
   the step-`t` history (`integral_mul_upperStep`, `integral_mul_lowerStep`), and one-step
   conditional Bernoulli moment-generating-function bounds.

## Main declarations

* `integral_indicator_mul_inhomogeneousRandomMeasure_split`
* `upperFiltration`, `lowerFiltration`, `lowerStepVars`, `ExploreAdapter`, `upperAdapter`,
  `lowerAdapter`
* `upperWalk_eq_of_exploreHist`, `lowerWalk_eq_of_exploreHist`,
  `upperStepType_eq_of_exploreHist`, `lowerStepType_eq_of_exploreHist`, `upperMartingale_adapted`
* `isStoppingTime_upperStopTime`, `isStoppingTime_lowerStopTime`,
  `isStoppingTime_truncatedHitZero_upper`, `isStoppingTime_truncatedHitZero_lower`
* `stepBernoulliWeight`, `stepBernoulliExpectation`, `stepBernoulliExpectation_const`,
  `stepBernoulliExpectation_prod`, `stepBernoulliExpectation_sum_indicator`,
  `stepBernoulliExpectation_exp_le_of_nonneg`, `stepBernoulliExpectation_exp_le_of_nonpos`
* `integral_mul_exploreStep_ad`, `integral_mul_upperStep`, `integral_mul_lowerStep`

## Source correspondence

Corresponds to `MultiGraph.tex` (`arXiv:2411.02898`) Section 3
(conditional step laws and one-step MGF estimates for the coupled upper and lower exploration
walks).
-/

@[expose] public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Edge-subset factorization for `inhomogeneousRandomMeasure` -/

section InhomogeneousFactorization

private lemma bernoulliPi_real_singleton {α : Type*} [Fintype α] (q : α → unitInterval)
    (b : α → Bool) :
    (Measure.pi fun i : α ↦ ProbabilityTheory.bernoulliMeasure true false (q i)).real {b} =
      ∏ i : α, if b i then (q i : ℝ) else 1 - (q i : ℝ) := by
  classical
  rw [measureReal_def, show ({b} : Set (α → Bool)) = Set.pi Set.univ fun i ↦ {b i} by
    ext f; simp [funext_iff], Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← measureReal_def]; cases h : b i <;> simp

/-- Exact edge-subset factorization under `SimpleGraph.inhomogeneousRandomMeasure V q`:
if `A` depends only on edges outside `E` (a finset of non-diagonal pairs), then
`∫ G in A, Φ (edges_E G) = μ.real A * ∫ b : E → Bool, Φ b` under independent Bernoullis. -/
theorem integral_indicator_mul_inhomogeneousRandomMeasure_split
    {V : Type*} [Fintype V] (q : Sym2 V → unitInterval)
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) {A : Set (SimpleGraph V)}
    (hA : ∀ G₁ G₂ : SimpleGraph V,
      (∀ e ∉ E, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → (G₁ ∈ A ↔ G₂ ∈ A))
    (Φ : (E → Bool) → ℝ) :
    ∫ G in A, Φ (fun e ↦ @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _))
        ∂(SimpleGraph.inhomogeneousRandomMeasure V q) =
      (SimpleGraph.inhomogeneousRandomMeasure V q).real A *
        ∫ b : E → Bool, Φ b ∂(Measure.pi fun e : E ↦
          ProbabilityTheory.bernoulliMeasure true false (q e.1)) := by
  classical
  let μ := SimpleGraph.inhomogeneousRandomMeasure V q
  let R := SimpleGraph.nonDiagSym2Finset V \ E
  have hE_sub : E ⊆ SimpleGraph.nonDiagSym2Finset V :=
    fun e he ↦ SimpleGraph.mem_nonDiagSym2Finset_iff.mpr (hE e he)
  let mkG : (R → Bool) × (E → Bool) → SimpleGraph V := fun p ↦ SimpleGraph.fromEdgeSet
    {e | (∃ h : e ∈ R, p.1 ⟨e, h⟩ = true) ∨ (∃ h : e ∈ E, p.2 ⟨e, h⟩ = true)}
  have hmk_mem : ∀ p (e : Sym2 V), e ∈ (mkG p).edgeSet ↔
      (∃ h : e ∈ R, p.1 ⟨e, h⟩ = true) ∨ (∃ h : e ∈ E, p.2 ⟨e, h⟩ = true) := fun p e ↦ by
    induction e using Sym2.ind with | _ u v =>
    simp only [mkG, SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, ne_eq]
    refine ⟨(·.1), fun h ↦ ⟨h, fun heq ↦ ?_⟩⟩
    rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact SimpleGraph.mem_nonDiagSym2Finset_iff.mp (Finset.mem_sdiff.mp h1).1 (by rw [heq]; simp)
    · exact hE s(u, v) h2 (by rw [heq]; simp)
  let eqv : SimpleGraph V ≃ (R → Bool) × (E → Bool) :=
    { toFun := fun G ↦ (fun e ↦ @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _),
        fun e ↦ @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _))
      invFun := mkG
      left_inv := fun G ↦ by
        ext u v; simp only [← SimpleGraph.mem_edgeSet, hmk_mem, decide_eq_true_eq]
        refine ⟨fun h ↦ h.elim (·.2) (·.2), fun h ↦ ?_⟩
        by_cases heE : s(u, v) ∈ E
        · exact Or.inr ⟨heE, h⟩
        · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_nonDiagSym2Finset_iff.mpr
            (G.not_isDiag_of_mem_edgeSet h), heE⟩, h⟩
      right_inv := fun ⟨b1, b2⟩ ↦ Prod.ext
        (funext fun e ↦ Bool.eq_iff_iff.mpr (by
          simp only [decide_eq_true_eq, hmk_mem]
          exact ⟨fun h ↦ h.elim (fun ⟨_, h1⟩ ↦ h1)
            (fun ⟨h2, _⟩ ↦ False.elim ((Finset.mem_sdiff.mp e.2).2 h2)), fun h ↦ Or.inl ⟨e.2, h⟩⟩))
        (funext fun e ↦ Bool.eq_iff_iff.mpr (by
          simp only [decide_eq_true_eq, hmk_mem]
          exact ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ False.elim ((Finset.mem_sdiff.mp h1).2 e.2))
            (fun ⟨_, h2⟩ ↦ h2), fun h ↦ Or.inr ⟨e.2, h⟩⟩)) }
  let wOld : (R → Bool) → ℝ := fun b ↦ ∏ e : R, if b e then (q e.1 : ℝ) else 1 - (q e.1 : ℝ)
  let wNew : (E → Bool) → ℝ := fun b ↦ ∏ e : E, if b e then (q e.1 : ℝ) else 1 - (q e.1 : ℝ)
  have hsum_gen : ∀ Ψ : (E → Bool) → ℝ,
      ∫ G in A, Ψ (fun e ↦ @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)) ∂μ =
        (∑ b1 : R → Bool, (if mkG (b1, fun _ ↦ false) ∈ A then 1 else 0) * wOld b1) *
          (∑ b2 : E → Bool, wNew b2 * Ψ b2) := fun Ψ ↦ by
    rw [← integral_indicator (Set.toFinite A).measurableSet, integral_fintype Integrable.of_finite]
    dsimp only [μ]; simp_rw [smul_eq_mul, SimpleGraph.inhomogeneousRandomMeasure_real_singleton,
      Set.indicator_apply, mul_ite, mul_zero]
    rw [← Fintype.sum_equiv eqv.symm (fun p ↦ if mkG p ∈ A then
        SimpleGraph.inhomogeneousWeight q (mkG p) * Ψ (fun e ↦ @decide (e.1 ∈ (mkG p).edgeSet)
          (Classical.propDecidable _)) else 0) _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hprod : ∀ b1 b2, (if mkG (b1, b2) ∈ A then
          SimpleGraph.inhomogeneousWeight q (mkG (b1, b2)) *
            Ψ (fun e ↦ @decide (e.1 ∈ (mkG (b1, b2)).edgeSet) (Classical.propDecidable _)) else 0) =
        ((if mkG (b1, fun _ ↦ false) ∈ A then 1 else 0) * wOld b1) * (wNew b2 * Ψ b2) :=
      fun b1 b2 ↦ by
        have hA' : mkG (b1, b2) ∈ A ↔ mkG (b1, fun _ ↦ false) ∈ A := hA _ _ fun e he ↦ by
          simp [hmk_mem, he]
        have hB2 : (fun e : E ↦ @decide (e.1 ∈ (mkG (b1, b2)).edgeSet)
            (Classical.propDecidable _)) = b2 := funext fun e ↦ Bool.eq_iff_iff.mpr <| by
          simp only [decide_eq_true_eq, hmk_mem]
          exact ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ False.elim ((Finset.mem_sdiff.mp h1).2 e.2))
            (·.2), fun h ↦ Or.inr ⟨e.2, h⟩⟩
        have hw : SimpleGraph.inhomogeneousWeight q (mkG (b1, b2)) = wOld b1 * wNew b2 := by
          rw [SimpleGraph.inhomogeneousWeight_def,
            Finset.prod_congr (Finset.sdiff_union_of_subset hE_sub).symm fun _ _ ↦ rfl,
            Finset.prod_union disjoint_sdiff_self_left]
          congr 1
          · rw [← Finset.prod_coe_sort R]
            exact Finset.prod_congr rfl fun e _ ↦ by
              simp [hmk_mem, (Finset.mem_sdiff.mp e.2).2]
          · rw [← Finset.prod_coe_sort E]
            exact Finset.prod_congr rfl fun e _ ↦ by
              have hR : e.1 ∉ R := fun h ↦ (Finset.mem_sdiff.mp h).2 e.2
              simp [hmk_mem, hR, e.2]
        rw [hA', hB2, hw]; by_cases h : mkG (b1, fun _ ↦ false) ∈ A <;> simp [h]; ring
    simp_rw [hprod, Finset.sum_mul_sum]
  have hν_int : ∀ Ψ : (E → Bool) → ℝ, ∑ b2 : E → Bool, wNew b2 * Ψ b2 =
      ∫ b : E → Bool, Ψ b ∂(Measure.pi fun e : E ↦
        ProbabilityTheory.bernoulliMeasure true false (q e.1)) := fun Ψ ↦ by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_eq_mul, bernoulliPi_real_singleton]
  have hA_val : (∑ b1 : R → Bool, (if mkG (b1, fun _ ↦ false) ∈ A then 1 else 0) * wOld b1) =
      μ.real A := by
    have h1 := hsum_gen (fun _ ↦ 1)
    have hν1 : ∑ b2 : E → Bool, wNew b2 * (1 : ℝ) = 1 := by simpa using hν_int (fun _ ↦ 1)
    rw [hν1, mul_one] at h1; simpa [setIntegral_const, smul_eq_mul, mul_one] using h1.symm
  rw [hsum_gen Φ, hA_val, hν_int Φ]

end InhomogeneousFactorization

/-! ### 2. Filtrations, Conditional Product Laws, and Step MGF Bounds -/

section ConditionalLaws

section ImportedBridge
variable {P : GraphModelParams} {n : ℕ}

private lemma exploreMeasure_eq (P : GraphModelParams) (p : ℝ) (n : ℕ) :
    exploreMeasure P p n =
      (P.measure (fun _ ↦ p) n).prod (Measure.infinitePi fun _ ↦ ghostStepMeasure P p n) := rfl

private lemma exploreHist_eq (cond : UpperState P n → Bool)
    (mask : Finset (P.Vertex n) → Finset (P.Vertex n)) (A₀ : Finset (P.Vertex n)) (t : ℕ)
    (ω : ExploreSample P n) :
    exploreHist cond mask A₀ t ω = (fun s ↦ exploreTraj cond mask ω.1 A₀ s.1, fun s ↦ ω.2 s.1) :=
  rfl

private lemma exploreStep_of_cond_aux {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} (G : SimpleGraph (P.Vertex n))
    {st : UpperState P n} (h : cond st = true ∧ st.A.Nonempty) :
    exploreStep cond mask G st = by
      classical
      let v := st.A.min' h.2
      let nbh := (mask st.U).filter (fun y ↦ G.Adj v y)
      exact ⟨insert v st.R, (st.A.erase v) ∪ nbh, st.U \ nbh⟩ := by
  classical exact dite_eq_left h

private lemma exploreStep_of_not_cond_aux {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} (G : SimpleGraph (P.Vertex n))
    {st : UpperState P n} (h : ¬ (cond st = true ∧ st.A.Nonempty)) :
    exploreStep cond mask G st = st := by
  classical exact dite_eq_right h

private lemma upperCond_eq (st : UpperState P n) : upperCond st = decide st.A.Nonempty := rfl

private lemma upperExplore_eq (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n)) (t : ℕ) :
    upperExplore G A₀ t = exploreTraj upperCond id G A₀ t := rfl

private lemma lowerExplore_eq (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (t : ℕ) :
    lowerExplore G A₀ δ t =
      exploreTraj (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) G A₀ t := rfl

private lemma upperChosenVertex_eq (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (t : ℕ) :
    upperChosenVertex G A₀ t =
      if hA : (upperActive G A₀ t).Nonempty then some ((upperActive G A₀ t).min' hA)
      else if hAU : (upperActive G A₀ t ∪ upperUnexplored G A₀ t).Nonempty then
        some ((upperActive G A₀ t ∪ upperUnexplored G A₀ t).min' hAU) else none := rfl

private lemma upperStepType_eq (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (t : ℕ) :
    upperStepType G A₀ t = (upperChosenVertex G A₀ t).elim ⟨0, P.hm⟩ GraphModelParams.Vertex.type :=
  rfl

private lemma upperEdgeVar_lt (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (ζ : ℕ → GhostStep P n) (t : ℕ) (y : P.Vertex n)
    (h : t < upperStopTime G A₀ ∧ y ∈ upperUnexplored G A₀ t) :
    upperEdgeVar G A₀ ζ t y =
      @decide (G.Adj ((upperActive G A₀ t).min' ((lt_upperStopTime_iff G A₀ t).mp h.1)) y)
        (Classical.propDecidable _) := by
  classical exact dite_eq_left h

private lemma upperEdgeVar_ge (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (ζ : ℕ → GhostStep P n) (t : ℕ) (y : P.Vertex n)
    (h : ¬ (t < upperStopTime G A₀ ∧ y ∈ upperUnexplored G A₀ t)) :
    upperEdgeVar G A₀ ζ t y = ζ t (upperStepType G A₀ t) y := by
  classical exact dite_eq_right h

private lemma lowerChosenVertex_eq (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (t : ℕ) :
    lowerChosenVertex G A₀ δ t =
      if hc : canContinueLower G A₀ δ t = true then
        some ((lowerActive G A₀ δ t).min' ((canContinueLower_eq_true_iff G A₀ δ t).mp hc).1)
      else if hAU : (lowerActive G A₀ δ t ∪ lowerUnexplored G A₀ δ t).Nonempty then
        some ((lowerActive G A₀ δ t ∪ lowerUnexplored G A₀ δ t).min' hAU) else none := rfl

private lemma lowerStepType_eq (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (t : ℕ) :
    lowerStepType G A₀ δ t =
      (lowerChosenVertex G A₀ δ t).elim ⟨0, P.hm⟩ GraphModelParams.Vertex.type := rfl

private lemma canContinueLower_eq (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (t : ℕ) :
    canContinueLower G A₀ δ t = canContinueLowerState P n δ (lowerExplore G A₀ δ t) := rfl

private lemma lowerTargetSet_eq (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (t : ℕ) :
    lowerTargetSet P G A₀ δ t =
      if t < lowerStopTime G A₀ δ then lowerSubsetDelta P n δ (lowerUnexplored G A₀ δ t)
      else Finset.univ.biUnion fun l ↦ takeSmallest (P.typeSet n l) (lowerCutoff P n δ l) := rfl

private lemma lowerEdgeVar_lt (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (ζ : ℕ → GhostStep P n) (t : ℕ) (y : P.Vertex n) (h : t < lowerStopTime G A₀ δ) :
    lowerEdgeVar G A₀ δ ζ t y =
      @decide (G.Adj ((lowerActive G A₀ δ t).min'
        ((canContinueLower_eq_true_iff G A₀ δ t).mp ((lt_lowerStopTime_iff G A₀ δ t).mp h)).1) y)
        (Classical.propDecidable _) := by
  classical exact dite_eq_left h

private lemma lowerEdgeVar_ge (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (ζ : ℕ → GhostStep P n) (t : ℕ) (y : P.Vertex n)
    (h : ¬ t < lowerStopTime G A₀ δ) :
    lowerEdgeVar G A₀ δ ζ t y = ζ t (lowerStepType G A₀ δ t) y := by
  classical exact dite_eq_right h

private lemma upperWalk_eq (A₀ : Finset (P.Vertex n)) (ω : ExploreSample P n) (t : ℕ) :
    upperWalk P A₀ ω t =
      walkFromOffspring A₀ (fun s ↦ upperStepType ω.1 A₀ s) (upperOffspring P A₀ ω) t := rfl

private lemma upperOffspring_eq (A₀ : Finset (P.Vertex n)) (ω : ExploreSample P n)
    (t : ℕ) (l : Fin P.m) :
    upperOffspring P A₀ ω t l =
      ∑ y ∈ P.typeSet n l, if upperEdgeVar ω.1 A₀ ω.2 t y then 1 else 0 := rfl

private lemma lowerWalk_eq (A₀ : Finset (P.Vertex n)) (δ : ℝ) (ω : ExploreSample P n) (t : ℕ) :
    lowerWalk P A₀ δ ω t =
      walkFromOffspring A₀ (fun s ↦ lowerStepType ω.1 A₀ δ s) (lowerOffspring P A₀ δ ω) t :=
  rfl

private lemma lowerOffspring_eq (A₀ : Finset (P.Vertex n)) (δ : ℝ) (ω : ExploreSample P n)
    (t : ℕ) (l : Fin P.m) :
    lowerOffspring P A₀ δ ω t l =
      ∑ y ∈ lowerTargetSet P ω.1 A₀ δ t ∩ P.typeSet n l,
        if lowerEdgeVar ω.1 A₀ δ ω.2 t y then 1 else 0 := rfl

private lemma upperMartingale_eq (A₀ : Finset (P.Vertex n)) (p : ℝ) (ω : ExploreSample P n)
    (t : ℕ) :
    upperMartingale P A₀ p ω t = uDotS P A₀ ω t - ∑ i ∈ Finset.range t,
      ((n : ℝ) * p * P.perronRoot - 1) * P.perronVec (upperStepType ω.1 A₀ i) := rfl

private lemma uDotS_eq (A₀ : Finset (P.Vertex n)) (ω : ExploreSample P n) (t : ℕ) :
    uDotS P A₀ ω t = uDotVec P (upperWalk P A₀ ω t) := rfl

end ImportedBridge

/-- Filtration generated by the upper exploration history. -/
noncomputable def upperFiltration (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n)) :
    Filtration ℕ (inferInstance : MeasurableSpace (ExploreSample P n)) :=
  exploreFiltration upperCond id A₀

/-- Filtration generated by the lower exploration history at truncation `δ`. -/
noncomputable def lowerFiltration (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (δ : ℝ) : Filtration ℕ (inferInstance : MeasurableSpace (ExploreSample P n)) :=
  exploreFiltration (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) A₀

section
variable {P : GraphModelParams} {n : ℕ}

/-- Functions measurable with respect to `MeasurableSpace.comap f mβ` agree on fibers of `f`. -/
lemma eq_of_measurable_comap {α β γ : Type*} {mβ : MeasurableSpace β}
    {mγ : MeasurableSpace γ} [MeasurableSingletonClass γ] {f : α → β} {g : α → γ}
    (hg : @Measurable α γ (MeasurableSpace.comap f mβ) mγ g) {a₁ a₂ : α} (hf : f a₁ = f a₂) :
    g a₁ = g a₂ := by
  obtain ⟨S, -, hS⟩ := hg (MeasurableSet.singleton (g a₁))
  have hf1 : f a₁ ∈ S := (Set.ext_iff.mp hS a₁).mpr (Set.mem_singleton _)
  have hf2 : f a₂ ∈ S := hf ▸ hf1
  exact ((Set.ext_iff.mp hS a₂).mp hf2).symm

/-- A function constant on fibers of `h` is measurable for `MeasurableSpace.comap h ⊤`. -/
lemma measurable_comap_top_of_eq {α β γ : Type*} [MeasurableSpace γ]
    {h : α → β} {f : α → γ} (hf : ∀ a₁ a₂, h a₁ = h a₂ → f a₁ = f a₂) :
    @Measurable α γ (MeasurableSpace.comap h ⊤) _ f := fun S _ ↦ ⟨h '' (f ⁻¹' S), trivial, by
  ext a; simp only [Set.mem_preimage, Set.mem_image]
  exact ⟨fun ⟨a', ha', ha'eq⟩ ↦ by simpa [← hf a' a ha'eq] using ha', fun ha ↦ ⟨a, ha, rfl⟩⟩⟩

/-- A set saturated under fibers of `h` is measurable for `MeasurableSpace.comap h ⊤`. -/
lemma measurableSet_comap_top_of_eq {α β : Type*} {h : α → β} {S : Set α}
    (hS : ∀ a₁ a₂, h a₁ = h a₂ → (a₁ ∈ S ↔ a₂ ∈ S)) :
    @MeasurableSet α (MeasurableSpace.comap h ⊤) S := ⟨h '' S, trivial, by
  ext a; simp only [Set.mem_preimage, Set.mem_image]
  exact ⟨fun ⟨a', ha', ha'eq⟩ ↦ (hS a' a ha'eq).mp ha', fun ha ↦ ⟨a, ha, rfl⟩⟩⟩

/-- Every bounded-horizon real function depending on `G` and the first `M` ghost steps is
integrable under `exploreMeasure P p n`. -/
lemma integrable_of_restrict_range {f : ExploreSample P n → ℝ} (M : ℕ)
    (hf : ∀ ω₁ ω₂, ω₁.1 = ω₂.1 → (Finset.range M).restrict ω₁.2 =
      (Finset.range M).restrict ω₂.2 → f ω₁ = f ω₂) (p : ℝ) :
    Integrable f (exploreMeasure P p n) := by
  classical
  let proj : ExploreSample P n → SimpleGraph (P.Vertex n) × (Fin M → GhostStep P n) :=
    fun ω ↦ (ω.1, fun i ↦ ω.2 i.1)
  have hproj : Measurable proj := measurable_fst.prodMk
    (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp measurable_snd)
  have heq : ∀ ω₁ ω₂, proj ω₁ = proj ω₂ → f ω₁ = f ω₂ := fun ω₁ ω₂ h ↦ hf ω₁ ω₂
    (congrArg (Prod.fst : SimpleGraph (P.Vertex n) × (Fin M → GhostStep P n) → _) h) (by
      ext ⟨i, hi⟩ k y; exact congrFun (congrFun (congrFun (congrArg
        (Prod.snd : SimpleGraph (P.Vertex n) × (Fin M → GhostStep P n) → _) h)
        ⟨i, Finset.mem_range.mp hi⟩) k) y)
  have hm : Measurable f := fun S _ ↦ by
    have hpre : f ⁻¹' S = proj ⁻¹' (proj '' (f ⁻¹' S)) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun h ↦ ⟨ω, h, rfl⟩, fun ⟨ω', hω', hωeq⟩ ↦ heq ω' ω hωeq ▸ hω'⟩
    rw [hpre]; exact (Set.toFinite _).measurableSet.preimage hproj
  let F : SimpleGraph (P.Vertex n) × (Fin M → GhostStep P n) → ℝ :=
    fun q ↦ if h : ∃ ω, proj ω = q then f h.choose else 0
  obtain ⟨C, hC⟩ := Set.Finite.bddAbove (Set.finite_range fun q ↦ |F q|)
  exact Integrable.of_bound hm.aestronglyMeasurable (max C 0) (ae_of_all _ fun ω ↦ by
    have hfF : f ω = F (proj ω) := by
      have hex : ∃ ω', proj ω' = proj ω := ⟨ω, rfl⟩
      simpa [F, hex] using heq ω hex.choose hex.choose_spec.symm
    rw [Real.norm_eq_abs, hfF]; exact (hC ⟨proj ω, rfl⟩).trans (le_max_left _ _))

/-- A function determined by `exploreHist cond mask A₀ t` is measurable for step `t` of
`exploreFiltration cond mask A₀`. -/
lemma measurable_of_comap_explore {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)} {t : ℕ}
    {f : ExploreSample P n → ℝ}
    (hf : ∀ ω₁ ω₂, exploreHist cond mask A₀ t ω₁ = exploreHist cond mask A₀ t ω₂ → f ω₁ = f ω₂) :
    Measurable[(exploreFiltration cond mask A₀ t)] f := measurable_comap_top_of_eq hf

/-- Every step-`t` `exploreFiltration`-strongly-measurable function is integrable under
`exploreMeasure P p n`. -/
lemma integrable_of_exploreFiltration {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)} {t : ℕ}
    {f : ExploreSample P n → ℝ} (hf : StronglyMeasurable[(exploreFiltration cond mask A₀ t)] f)
    (p : ℝ) : Integrable f (exploreMeasure P p n) :=
  integrable_of_restrict_range t (fun _ _ hG hζ ↦ eq_of_measurable_comap hf.measurable (by
    rw [exploreHist_eq, exploreHist_eq]
    exact Prod.ext (funext fun _ ↦ by rw [hG])
      (funext fun s ↦ congrFun hζ ⟨s.1, Finset.mem_range.mpr s.2⟩))) p

private lemma stronglyMeasurable_upper_of_eq {A₀ : Finset (P.Vertex n)} {t : ℕ}
    {f : ExploreSample P n → ℝ}
    (hf : ∀ ω₁ ω₂, exploreHist upperCond id A₀ t ω₁ = exploreHist upperCond id A₀ t ω₂ →
      f ω₁ = f ω₂) : StronglyMeasurable[(upperFiltration P A₀ t)] f :=
  (measurable_of_comap_explore hf).stronglyMeasurable

/-- Lower step indicator variable matched to `lowerTargetSet` (using ghost variable outside
`lowerSubsetDelta` when `t < lowerStopTime`). -/
noncomputable def lowerStepVars (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (ω : ExploreSample P n) (t : ℕ) (y : P.Vertex n) : Bool :=
  if y ∈ lowerTargetSet P ω.1 A₀ δ t then lowerEdgeVar ω.1 A₀ δ ω.2 t y
  else ω.2 t (lowerStepType ω.1 A₀ δ t) y

/-- Definitional unfolding of `lowerStepVars`. -/
theorem lowerStepVars_def (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (ω : ExploreSample P n) (t : ℕ) (y : P.Vertex n) :
    lowerStepVars P A₀ δ ω t y =
      if y ∈ lowerTargetSet P ω.1 A₀ δ t then lowerEdgeVar ω.1 A₀ δ ω.2 t y
      else ω.2 t (lowerStepType ω.1 A₀ δ t) y := rfl

private lemma filter_congr_mem {V : Type*} (S₁ S₂ : Finset V) (Q₁ Q₂ : V → Prop)
    [DecidablePred Q₁] [DecidablePred Q₂] (hS : S₁ = S₂) (hQ : ∀ y ∈ S₁, Q₁ y ↔ Q₂ y) :
    S₁.filter Q₁ = S₂.filter Q₂ := by
  subst hS; ext y; simp only [Finset.mem_filter]; exact and_congr_right (hQ y)

private lemma decide_eq_decide_poly {p : Prop} (d₁ d₂ : Decidable p) :
    @decide p d₁ = @decide p d₂ :=
  Bool.eq_iff_iff.mpr
    ⟨fun h ↦ @decide_eq_true p d₂ (@of_decide_eq_true p d₁ h),
     fun h ↦ @decide_eq_true p d₁ (@of_decide_eq_true p d₂ h)⟩

/-- Unified trajectory adapter packaging stopping time, step vertex type, and step edge
indicators for `exploreTraj cond mask`. -/
structure ExploreAdapter (P : GraphModelParams) (n : ℕ)
    (cond : UpperState P n → Bool) (mask : Finset (P.Vertex n) → Finset (P.Vertex n))
    (A₀ : Finset (P.Vertex n)) where
  /-- Stopping time of the exploration trajectory on graph `G`. -/
  stopTime : SimpleGraph (P.Vertex n) → ℕ
  /-- Vertex type selected at step `t` (defaulting to `0` past stopping time). -/
  chosenType : SimpleGraph (P.Vertex n) → ℕ → Fin P.m
  /-- Step-`t` edge indicator vector (graph edges on `mask U` and ghost variables elsewhere). -/
  stepVars : ExploreSample P n → ℕ → P.Vertex n → Bool
  /-- Removed and active vertex sets remain disjoint at every step. -/
  disj_RA : ∀ G t, Disjoint (exploreTraj cond mask G A₀ t).R (exploreTraj cond mask G A₀ t).A
  /-- Removed and unexplored vertex sets remain disjoint at every step. -/
  disj_RU : ∀ G t, Disjoint (exploreTraj cond mask G A₀ t).R (exploreTraj cond mask G A₀ t).U
  /-- Active and unexplored vertex sets remain disjoint at every step. -/
  disj_AU : ∀ G t, Disjoint (exploreTraj cond mask G A₀ t).A (exploreTraj cond mask G A₀ t).U
  /-- The removed vertex set grows monotonically along the trajectory. -/
  removed_mono : ∀ G, Monotone (fun t ↦ (exploreTraj cond mask G A₀ t).R)
  /-- The candidate mask always selects a subset of unexplored vertices. -/
  mask_sub : ∀ U, mask U ⊆ U
  /-- Characterization of `t < stopTime G` via continuation condition and active nonemptiness. -/
  lt_stop_iff : ∀ G t, t < stopTime G ↔
    cond (exploreTraj cond mask G A₀ t) = true ∧ (exploreTraj cond mask G A₀ t).A.Nonempty
  /-- Before `stopTime G`, `chosenType G t` equals the type of the minimum active vertex. -/
  chosenType_lt : ∀ G t (ht : t < stopTime G),
    chosenType G t = ((exploreTraj cond mask G A₀ t).A.min' ((lt_stop_iff G t).mp ht).2).type
  /-- `chosenType G t` depends only on the step-`t` trajectory state. -/
  chosenType_eq : ∀ G₁ G₂ t, exploreTraj cond mask G₁ A₀ t = exploreTraj cond mask G₂ A₀ t →
    chosenType G₁ t = chosenType G₂ t
  /-- Before `stopTime G`, `stepVars` reads `G.Adj` on `mask U` and ghost coins outside. -/
  stepVars_lt : ∀ G ζ t (ht : t < stopTime G) y,
    stepVars (G, ζ) t y =
      if y ∈ mask (exploreTraj cond mask G A₀ t).U then
        @decide (G.Adj ((exploreTraj cond mask G A₀ t).A.min' ((lt_stop_iff G t).mp ht).2) y)
          (Classical.propDecidable _)
      else ζ t (chosenType G t) y
  /-- At or after `stopTime G`, `stepVars` reads exclusively from ghost coins. -/
  stepVars_ge : ∀ G ζ t, stopTime G ≤ t → ∀ y, stepVars (G, ζ) t y = ζ t (chosenType G t) y

/-- Active set nonemptiness before `ad.stopTime G`. -/
theorem ad_nonempty {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) {G : SimpleGraph (P.Vertex n)} {t : ℕ}
    (ht : t < ad.stopTime G) : (exploreTraj cond mask G A₀ t).A.Nonempty :=
  ((ad.lt_stop_iff G t).mp ht).2

/-- The minimum active vertex at step `t < ad.stopTime G` enters `R` at step `t + 1`. -/
theorem ad_mem_removed_succ {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) (G : SimpleGraph (P.Vertex n)) {t : ℕ}
    (ht : t < ad.stopTime G) :
    (exploreTraj cond mask G A₀ t).A.min' (ad_nonempty ad ht) ∈
      (exploreTraj cond mask G A₀ (t + 1)).R := by
  classical
  change _ ∈ (exploreStep cond mask G (exploreTraj cond mask G A₀ t)).R
  rw [exploreStep_of_cond_aux G ((ad.lt_stop_iff G t).mp ht)]; exact Finset.mem_insert_self _ _

private lemma ad_mem_active_succ_iff {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) (G : SimpleGraph (P.Vertex n)) {t : ℕ}
    (ht : t < ad.stopTime G) (y : P.Vertex n) :
    let st := exploreTraj cond mask G A₀ t; let v := st.A.min' (ad_nonempty ad ht)
    y ∈ (exploreTraj cond mask G A₀ (t + 1)).A ↔
      y ∈ st.A.erase v ∨ (y ∈ mask st.U ∧ G.Adj v y) := by
  classical
  change y ∈ (exploreStep cond mask G (exploreTraj cond mask G A₀ t)).A ↔ _
  rw [exploreStep_of_cond_aux G ((ad.lt_stop_iff G t).mp ht), Finset.mem_union, Finset.mem_erase]
  exact or_congr Iff.rfl Finset.mem_filter

private lemma ad_succ_congr {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) (G₁ G₂ : SimpleGraph (P.Vertex n)) (t : ℕ)
    (h : exploreTraj cond mask G₁ A₀ t = exploreTraj cond mask G₂ A₀ t)
    (hAdj : ∀ ht : t < ad.stopTime G₁, ∀ y ∈ mask (exploreTraj cond mask G₁ A₀ t).U,
      G₁.Adj ((exploreTraj cond mask G₁ A₀ t).A.min' (ad_nonempty ad ht)) y ↔
        G₂.Adj ((exploreTraj cond mask G₁ A₀ t).A.min' (ad_nonempty ad ht)) y) :
    exploreTraj cond mask G₁ A₀ (t + 1) = exploreTraj cond mask G₂ A₀ (t + 1) := by
  classical
  change exploreStep cond mask G₁ _ = exploreStep cond mask G₂ _
  by_cases h1 : t < ad.stopTime G₁
  · have h2 : t < ad.stopTime G₂ := by rwa [ad.lt_stop_iff, ← h, ← ad.lt_stop_iff]
    rw [exploreStep_of_cond_aux G₁ ((ad.lt_stop_iff G₁ t).mp h1),
      exploreStep_of_cond_aux G₂ ((ad.lt_stop_iff G₂ t).mp h2)]
    have hmin : (exploreTraj cond mask G₁ A₀ t).A.min' (ad_nonempty ad h1) =
        (exploreTraj cond mask G₂ A₀ t).A.min' (ad_nonempty ad h2) := by simp_rw [h]
    have hflt := filter_congr_mem (mask (exploreTraj cond mask G₁ A₀ t).U)
      (mask (exploreTraj cond mask G₂ A₀ t).U) _ _ (by rw [h]) fun y hyU ↦
        (hAdj h1 y hyU).trans (by rw [hmin])
    simp only [UpperState.ext_iff]
    refine ⟨by simp [h], ?_, ?_⟩ <;> [rw [hflt, hmin, h]; rw [hflt, h]]
  · have h2 : ¬ t < ad.stopTime G₂ := fun hlt ↦ h1 (by rwa [ad.lt_stop_iff, h, ← ad.lt_stop_iff])
    rw [exploreStep_of_not_cond_aux G₁ (mt (ad.lt_stop_iff G₁ t).mpr h1),
      exploreStep_of_not_cond_aux G₂ (mt (ad.lt_stop_iff G₂ t).mpr h2), h]

/-- `ExploreAdapter` instance for the upper exploration trajectory `upperExplore`. -/
noncomputable def upperAdapter (A₀ : Finset (P.Vertex n)) :
    ExploreAdapter P n upperCond id A₀ where
  stopTime G := upperStopTime G A₀
  chosenType G t := upperStepType G A₀ t
  stepVars ω t := upperEdgeVar ω.1 A₀ ω.2 t
  disj_RA G := upperState_disjoint_RA G A₀
  disj_RU G := upperState_disjoint_RU G A₀
  disj_AU G := upperState_disjoint_AU G A₀
  removed_mono G := upperRemoved_mono G A₀
  mask_sub _ _ h := h
  lt_stop_iff G t := by
    classical
    change t < upperStopTime G A₀ ↔
      upperCond (upperExplore G A₀ t) = true ∧ (upperExplore G A₀ t).A.Nonempty
    rw [lt_upperStopTime_iff, upperCond_eq, ← upperActive_def]
    exact ⟨fun h ↦ ⟨decide_eq_true h, h⟩, (·.2)⟩
  chosenType_lt G t ht := by
    rw [upperStepType_eq_of_chosen G A₀ (upperChosenVertex_of_lt G A₀ ht)]; rfl
  chosenType_eq G₁ G₂ t h := by
    change upperExplore G₁ A₀ t = upperExplore G₂ A₀ t at h
    have hA : upperActive G₁ A₀ t = upperActive G₂ A₀ t := by
      rw [upperActive_def, upperActive_def, h]
    have hU : upperUnexplored G₁ A₀ t = upperUnexplored G₂ A₀ t := by
      rw [upperUnexplored_def, upperUnexplored_def, h]
    rw [upperStepType_eq, upperStepType_eq]; congr 1
    rw [upperChosenVertex_eq, upperChosenVertex_eq]
    simp only [hA, hU]
  stepVars_lt G ζ t ht y := by
    classical
    by_cases hy : y ∈ (upperExplore G A₀ t).U
    · have h1 : t < upperStopTime G A₀ ∧ y ∈ upperUnexplored G A₀ t := ⟨ht, hy⟩
      have hy' : y ∈ id (exploreTraj upperCond id G A₀ t).U := hy
      rw [upperEdgeVar_lt G A₀ ζ t y h1, ite_eq_left hy']
      exact decide_eq_decide_poly _ _
    · have h1 : ¬ (t < upperStopTime G A₀ ∧ y ∈ upperUnexplored G A₀ t) := fun h ↦ hy h.2
      have hy' : y ∉ id (exploreTraj upperCond id G A₀ t).U := hy
      rw [upperEdgeVar_ge G A₀ ζ t y h1, ite_eq_right hy']
  stepVars_ge G ζ t ht y := by
    rw [upperEdgeVar_ge G A₀ ζ t y (fun h ↦ ht.not_gt h.1)]

/-- `ExploreAdapter` instance for the truncated lower exploration trajectory `lowerExplore`. -/
noncomputable def lowerAdapter (A₀ : Finset (P.Vertex n)) (δ : ℝ) :
    ExploreAdapter P n (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) A₀ where
  stopTime G := lowerStopTime G A₀ δ
  chosenType G t := lowerStepType G A₀ δ t
  stepVars := lowerStepVars P A₀ δ
  disj_RA G := lowerState_disjoint_RA G A₀ δ
  disj_RU G := lowerState_disjoint_RU G A₀ δ
  disj_AU G := lowerState_disjoint_AU G A₀ δ
  removed_mono G := lowerRemoved_mono G A₀ δ
  mask_sub := lowerSubsetDelta_subset δ
  lt_stop_iff G t := by
    change t < lowerStopTime G A₀ δ ↔
      canContinueLower G A₀ δ t = true ∧ (lowerExplore G A₀ δ t).A.Nonempty
    rw [lt_lowerStopTime_iff]
    exact ⟨fun h ↦ ⟨h, ((canContinueLower_eq_true_iff G A₀ δ t).mp h).1⟩, (·.1)⟩
  chosenType_lt G t ht := by
    rw [lowerStepType_eq_of_chosen G A₀ δ (lowerChosenVertex_of_lt G A₀ δ ht)]; rfl
  chosenType_eq G₁ G₂ t h := by
    change lowerExplore G₁ A₀ δ t = lowerExplore G₂ A₀ δ t at h
    have hc : canContinueLower G₁ A₀ δ t = canContinueLower G₂ A₀ δ t := by
      rw [canContinueLower_eq, canContinueLower_eq, h]
    have hA : lowerActive G₁ A₀ δ t = lowerActive G₂ A₀ δ t := by
      rw [lowerActive_def, lowerActive_def, h]
    have hU : lowerUnexplored G₁ A₀ δ t = lowerUnexplored G₂ A₀ δ t := by
      rw [lowerUnexplored_def, lowerUnexplored_def, h]
    rw [lowerStepType_eq, lowerStepType_eq]; congr 1
    rw [lowerChosenVertex_eq, lowerChosenVertex_eq]
    simp only [hc, hA, hU]
  stepVars_lt G ζ t ht y := by
    classical
    dsimp only [lowerStepVars]
    rw [lowerTargetSet_eq, ite_eq_left ht, lowerEdgeVar_lt G A₀ δ ζ t y ht]
    by_cases hy : y ∈ lowerSubsetDelta P n δ (exploreTraj (canContinueLowerState P n δ)
        (lowerSubsetDelta P n δ) G A₀ t).U
    · have hy' : y ∈ lowerSubsetDelta P n δ (lowerUnexplored G A₀ δ t) := hy
      rw [ite_eq_left hy', ite_eq_left hy]
      exact decide_eq_decide_poly _ _
    · have hy' : y ∉ lowerSubsetDelta P n δ (lowerUnexplored G A₀ δ t) := hy
      rw [ite_eq_right hy', ite_eq_right hy]
  stepVars_ge G ζ t ht y := by
    dsimp only [lowerStepVars]
    rw [lowerEdgeVar_ge G A₀ δ ζ t y (not_lt.mpr ht), ite_self]

private lemma ad_adj_iff_mem_active_succ {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) (H : SimpleGraph (P.Vertex n)) {s : ℕ}
    (hH : s < ad.stopTime H) {y : P.Vertex n} (hyH : y ∈ mask (exploreTraj cond mask H A₀ s).U) :
    H.Adj ((exploreTraj cond mask H A₀ s).A.min' (ad_nonempty ad hH)) y ↔
      y ∈ (exploreTraj cond mask H A₀ (s + 1)).A := by
  have hsucc := ad_mem_active_succ_iff ad H hH y; dsimp only at hsucc; rw [hsucc]
  have hyA := Finset.disjoint_right.mp (ad.disj_AU H s) (ad.mask_sub _ hyH)
  exact ⟨fun ha ↦ Or.inr ⟨hyH, ha⟩,
    (·.elim (fun h1 ↦ False.elim (hyA (Finset.mem_of_mem_erase h1))) (·.2))⟩

private lemma exploreHist_eq_stepVars_ad {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) {t : ℕ} {ω₁ ω₂ : ExploreSample P n}
    (h : exploreHist cond mask A₀ t ω₁ = exploreHist cond mask A₀ t ω₂) {s : ℕ} (hs : s < t) :
    ad.stepVars ω₁ s = ad.stepVars ω₂ s := by
  classical
  have htr : exploreTraj cond mask ω₁.1 A₀ s = exploreTraj cond mask ω₂.1 A₀ s :=
    congrFun (congrArg Prod.fst h) ⟨s, Nat.lt_trans hs (Nat.lt_succ_self t)⟩
  have htr1 : exploreTraj cond mask ω₁.1 A₀ (s + 1) = exploreTraj cond mask ω₂.1 A₀ (s + 1) :=
    congrFun (congrArg Prod.fst h) ⟨s + 1, Nat.succ_lt_succ hs⟩
  have hζ : ω₁.2 s = ω₂.2 s := congrFun (congrArg Prod.snd h) ⟨s, hs⟩
  have hty := ad.chosenType_eq ω₁.1 ω₂.1 s htr
  have hlt : s < ad.stopTime ω₁.1 ↔ s < ad.stopTime ω₂.1 := by
    rw [ad.lt_stop_iff, ad.lt_stop_iff, htr]
  ext y; by_cases hs1 : s < ad.stopTime ω₁.1
  · have hs2 := hlt.mp hs1
    rw [← Prod.eta ω₁, ← Prod.eta ω₂, ad.stepVars_lt ω₁.1 ω₁.2 s hs1 y,
      ad.stepVars_lt ω₂.1 ω₂.2 s hs2 y]
    by_cases hyM : y ∈ mask (exploreTraj cond mask ω₁.1 A₀ s).U
    · have hyM2 : y ∈ mask (exploreTraj cond mask ω₂.1 A₀ s).U := htr ▸ hyM
      have h1 := ad_adj_iff_mem_active_succ ad ω₁.1 hs1 hyM
      have h2 := ad_adj_iff_mem_active_succ ad ω₂.1 hs2 hyM2; rw [htr1] at h1
      simp only [hyM, hyM2, ↓reduceIte, decide_eq_decide]; exact h1.trans h2.symm
    · have hyM2 : y ∉ mask (exploreTraj cond mask ω₂.1 A₀ s).U := htr ▸ hyM
      simp [hyM, hyM2, hζ, hty]
  · rw [← Prod.eta ω₁, ← Prod.eta ω₂, ad.stepVars_ge ω₁.1 ω₁.2 s (not_lt.mp hs1) y,
      ad.stepVars_ge ω₂.1 ω₂.2 s (not_lt.mp fun h2 ↦ hs1 (hlt.mpr h2)) y, hζ, hty]

/-- The upper random walk up to step `t` depends only on the step-`t` upper history. -/
theorem upperWalk_eq_of_exploreHist {A₀ : Finset (P.Vertex n)} {t : ℕ}
    {ω₁ ω₂ : ExploreSample P n}
    (h : exploreHist upperCond id A₀ t ω₁ = exploreHist upperCond id A₀ t ω₂) :
    ∀ s ≤ t, upperWalk P A₀ ω₁ s = upperWalk P A₀ ω₂ s := fun s hs ↦ by
  induction s with
  | zero =>
    ext l
    rw [upperWalk_eq, upperWalk_eq, walkFromOffspring_zero, walkFromOffspring_zero]
  | succ s ih =>
    have hs' : s < t := hs
    have htr := congrFun (congrArg Prod.fst h) ⟨s, Nat.lt_trans hs' (Nat.lt_succ_self t)⟩
    have hv := exploreHist_eq_stepVars_ad (upperAdapter A₀) h hs'
    have hoff : upperOffspring P A₀ ω₁ s = upperOffspring P A₀ ω₂ s := by
      ext l
      rw [upperOffspring_eq, upperOffspring_eq,
        show upperEdgeVar ω₁.1 A₀ ω₁.2 s = upperEdgeVar ω₂.1 A₀ ω₂.2 s from hv]
    ext l; have ihs := congrFun (ih hs'.le) l
    rw [upperWalk_eq, upperWalk_eq] at ihs ⊢
    rw [walkFromOffspring_succ, walkFromOffspring_succ, ihs, congrFun hoff l]
    exact congrArg (fun x ↦ _ - if l = x then (1 : ℤ) else 0)
      ((upperAdapter A₀).chosenType_eq ω₁.1 ω₂.1 s htr)

/-- The lower random walk up to step `t` depends only on the step-`t` lower history. -/
theorem lowerWalk_eq_of_exploreHist {A₀ : Finset (P.Vertex n)} {δ : ℝ} {t : ℕ}
    {ω₁ ω₂ : ExploreSample P n}
    (h : exploreHist (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) A₀ t ω₁ =
      exploreHist (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) A₀ t ω₂) :
    ∀ s ≤ t, lowerWalk P A₀ δ ω₁ s = lowerWalk P A₀ δ ω₂ s := fun s hs ↦ by
  induction s with
  | zero =>
    ext l
    rw [lowerWalk_eq, lowerWalk_eq, walkFromOffspring_zero, walkFromOffspring_zero]
  | succ s ih =>
    have hs' : s < t := hs
    have htr : lowerExplore ω₁.1 A₀ δ s = lowerExplore ω₂.1 A₀ δ s :=
      congrFun (congrArg Prod.fst h) ⟨s, Nat.lt_trans hs' (Nat.lt_succ_self t)⟩
    have hlt : s < lowerStopTime ω₁.1 A₀ δ ↔ s < lowerStopTime ω₂.1 A₀ δ := by
      change s < (lowerAdapter A₀ δ).stopTime ω₁.1 ↔ s < (lowerAdapter A₀ δ).stopTime ω₂.1
      rw [(lowerAdapter A₀ δ).lt_stop_iff, (lowerAdapter A₀ δ).lt_stop_iff]
      rw [lowerExplore_eq, lowerExplore_eq] at htr; rw [htr]
    have hT : lowerTargetSet P ω₁.1 A₀ δ s = lowerTargetSet P ω₂.1 A₀ δ s := by
      rw [lowerTargetSet_eq, lowerTargetSet_eq]
      simp only [hlt, lowerUnexplored_def, htr]
    have hv := exploreHist_eq_stepVars_ad (lowerAdapter A₀ δ) h hs'
    have hoff : lowerOffspring P A₀ δ ω₁ s = lowerOffspring P A₀ δ ω₂ s := by
      ext l; rw [lowerOffspring_eq, lowerOffspring_eq, ← hT]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy1 := (Finset.mem_inter.mp hy).1
      have hy2 : y ∈ lowerTargetSet P ω₂.1 A₀ δ s := hT ▸ hy1
      have hvy := congrFun hv y
      change lowerStepVars P A₀ δ ω₁ s y = lowerStepVars P A₀ δ ω₂ s y at hvy
      simp only [lowerStepVars, hy1, hy2, ↓reduceIte] at hvy; rw [hvy]
    ext l; have ihs := congrFun (ih hs'.le) l
    rw [lowerWalk_eq, lowerWalk_eq] at ihs ⊢
    rw [walkFromOffspring_succ, walkFromOffspring_succ, ihs, congrFun hoff l]
    exact congrArg (fun x ↦ _ - if l = x then (1 : ℤ) else 0)
      ((lowerAdapter A₀ δ).chosenType_eq ω₁.1 ω₂.1 s htr)

/-- The upper chosen vertex type at step `s ≤ t` is determined by the step-`t` upper history. -/
theorem upperStepType_eq_of_exploreHist {A₀ : Finset (P.Vertex n)} {t : ℕ}
    {ω₁ ω₂ : ExploreSample P n}
    (h : exploreHist upperCond id A₀ t ω₁ = exploreHist upperCond id A₀ t ω₂) {s : ℕ}
    (hs : s ≤ t) : upperStepType ω₁.1 A₀ s = upperStepType ω₂.1 A₀ s :=
  (upperAdapter A₀).chosenType_eq ω₁.1 ω₂.1 s
    (congrFun (congrArg Prod.fst h) ⟨s, Nat.lt_succ_of_le hs⟩)

/-- The lower chosen vertex type at step `s ≤ t` is determined by the step-`t` lower history. -/
theorem lowerStepType_eq_of_exploreHist {A₀ : Finset (P.Vertex n)} {δ : ℝ} {t : ℕ}
    {ω₁ ω₂ : ExploreSample P n}
    (h : exploreHist (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) A₀ t ω₁ =
      exploreHist (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) A₀ t ω₂) {s : ℕ}
    (hs : s ≤ t) : lowerStepType ω₁.1 A₀ δ s = lowerStepType ω₂.1 A₀ δ s :=
  (lowerAdapter A₀ δ).chosenType_eq ω₁.1 ω₂.1 s
    (congrFun (congrArg Prod.fst h) ⟨s, Nat.lt_succ_of_le hs⟩)

/-- The compensated upper process `upperMartingale P A₀ p` is strongly adapted to
`upperFiltration P A₀`. -/
theorem upperMartingale_adapted (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) (p : ℝ) :
    StronglyAdapted (upperFiltration P A₀) (fun t ω ↦ upperMartingale P A₀ p ω t) := fun t ↦
  (measurable_of_comap_explore fun ω₁ ω₂ h ↦ by
    dsimp only
    rw [upperMartingale_eq, upperMartingale_eq, uDotS_eq, uDotS_eq,
      upperWalk_eq_of_exploreHist h t le_rfl]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [upperStepType_eq_of_exploreHist h (Finset.mem_range.mp hi).le]).stronglyMeasurable

/-- `upperStopTime` is a stopping time with respect to `upperFiltration P A₀`. -/
theorem isStoppingTime_upperStopTime (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n)) :
    IsStoppingTime (upperFiltration P A₀) (fun ω ↦ (upperStopTime ω.1 A₀ : ℕ∞)) := fun t ↦ by
  refine measurableSet_comap_top_of_eq fun ω₁ ω₂ h ↦ ?_
  have htr : upperExplore ω₁.1 A₀ t = upperExplore ω₂.1 A₀ t :=
    congrFun (congrArg Prod.fst h) (Fin.last t)
  change (upperStopTime ω₁.1 A₀ : ℕ∞) ≤ t ↔ (upperStopTime ω₂.1 A₀ : ℕ∞) ≤ t; norm_cast
  rw [← upperActive_eq_empty_iff, ← upperActive_eq_empty_iff, upperActive_def, upperActive_def, htr]

/-- `lowerStopTime` is a stopping time with respect to `lowerFiltration P A₀ δ`. -/
theorem isStoppingTime_lowerStopTime (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) (δ : ℝ) :
    IsStoppingTime (lowerFiltration P A₀ δ) (fun ω ↦ (lowerStopTime ω.1 A₀ δ : ℕ∞)) := fun t ↦ by
  refine measurableSet_comap_top_of_eq fun ω₁ ω₂ h ↦ ?_
  have htr : lowerExplore ω₁.1 A₀ δ t = lowerExplore ω₂.1 A₀ δ t :=
    congrFun (congrArg Prod.fst h) (Fin.last t)
  change (lowerStopTime ω₁.1 A₀ δ : ℕ∞) ≤ t ↔ (lowerStopTime ω₂.1 A₀ δ : ℕ∞) ≤ t; norm_cast
  rw [← canContinueLower_eq_false_iff, ← canContinueLower_eq_false_iff,
    canContinueLower_eq, canContinueLower_eq, htr]

private lemma isStoppingTime_truncatedHitZero_of {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (X : ExploreSample P n → ℕ → Fin P.m → ℤ)
    (hX : ∀ {t : ℕ} {ω₁ ω₂ : ExploreSample P n},
      exploreHist cond mask A₀ t ω₁ = exploreHist cond mask A₀ t ω₂ → ∀ s ≤ t, X ω₁ s = X ω₂ s)
    (N : ℕ) : IsStoppingTime (exploreFiltration cond mask A₀)
      (fun ω ↦ (truncatedHitZero (X ω) N : ℕ∞)) := fun t ↦ by
  refine measurableSet_comap_top_of_eq fun ω₁ ω₂ h ↦ ?_
  have heq : truncatedHitZero (X ω₁) N ≤ t ↔ truncatedHitZero (X ω₂) N ≤ t := by
    by_cases ht : t < N
    · rw [truncatedHitZero_le_iff_of_lt (X ω₁) ht, truncatedHitZero_le_iff_of_lt (X ω₂) ht]
      exact exists_congr fun s ↦ and_congr_right fun hs ↦ by rw [hX h s hs]
    · simp [(truncatedHitZero_le _ N).trans (not_lt.mp ht)]
  change (truncatedHitZero (X ω₁) N : ℕ∞) ≤ t ↔ (truncatedHitZero (X ω₂) N : ℕ∞) ≤ t
  exact_mod_cast heq

/-- The truncated zero-hitting time of `upperWalk` is a stopping time for
`upperFiltration P A₀`. -/
theorem isStoppingTime_truncatedHitZero_upper (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) (N : ℕ) :
    IsStoppingTime (upperFiltration P A₀)
      (fun ω ↦ (truncatedHitZero (upperWalk P A₀ ω) N : ℕ∞)) :=
  isStoppingTime_truncatedHitZero_of (upperWalk P A₀) upperWalk_eq_of_exploreHist N

/-- The truncated zero-hitting time of `lowerWalk` is a stopping time for
`lowerFiltration P A₀ δ`. -/
theorem isStoppingTime_truncatedHitZero_lower (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) (δ : ℝ) (N : ℕ) :
    IsStoppingTime (lowerFiltration P A₀ δ)
      (fun ω ↦ (truncatedHitZero (lowerWalk P A₀ δ ω) N : ℕ∞)) :=
  isStoppingTime_truncatedHitZero_of (lowerWalk P A₀ δ) lowerWalk_eq_of_exploreHist N

/-- Product Bernoulli weight for `b : P.Vertex n → Bool` at step type `k`. -/
noncomputable def stepBernoulliWeight (P : GraphModelParams) (p : ℝ) {n : ℕ}
    (k : Fin P.m) (b : P.Vertex n → Bool) : ℝ :=
  ∏ y : P.Vertex n, if b y then (clampedProb (P.c k y.type * p) : ℝ)
    else 1 - (clampedProb (P.c k y.type * p) : ℝ)

/-- Expectation of `Φ : (P.Vertex n → Bool) → ℝ` under `stepBernoulliWeight P p k`. -/
noncomputable def stepBernoulliExpectation (P : GraphModelParams) (p : ℝ) {n : ℕ}
    (k : Fin P.m) (Φ : (P.Vertex n → Bool) → ℝ) : ℝ :=
  ∑ b : (P.Vertex n → Bool), stepBernoulliWeight P p k b * Φ b

private lemma sum_stepBernoulliWeight_eq_one (P : GraphModelParams) (p : ℝ) {n : ℕ}
    (k : Fin P.m) : ∑ b : P.Vertex n → Bool, stepBernoulliWeight P p k b = 1 := by
  classical
  let f : P.Vertex n → Bool → ℝ := fun y c ↦
    if c then (clampedProb (P.c k y.type * p) : ℝ) else 1 - (clampedProb (P.c k y.type * p) : ℝ)
  change ∑ b : P.Vertex n → Bool, ∏ y : P.Vertex n, f y (b y) = 1
  rw [← Fintype.prod_sum f]; exact Finset.prod_eq_one fun y _ ↦ by simp [f]

/-- Constant functions evaluate to themselves under `stepBernoulliExpectation`. -/
theorem stepBernoulliExpectation_const (P : GraphModelParams) (p : ℝ) (n : ℕ)
    (k : Fin P.m) (c : ℝ) : @stepBernoulliExpectation P p n k (fun _ ↦ c) = c := by
  simp only [stepBernoulliExpectation, ← Finset.sum_mul, sum_stepBernoulliWeight_eq_one, one_mul]

/-- Product expectation formula under independent step-`k` Bernoulli coordinates. -/
theorem stepBernoulliExpectation_prod (P : GraphModelParams) (p : ℝ) {n : ℕ}
    (k : Fin P.m) (S : Finset (P.Vertex n)) (c : ℝ) (f : P.Vertex n → ℝ) :
    stepBernoulliExpectation P p k (fun b ↦ c * ∏ y ∈ S, (if b y then f y else 1)) =
      c * ∏ y ∈ S, (1 + (clampedProb (P.c k y.type * p) : ℝ) * (f y - 1)) := by
  classical unfold stepBernoulliExpectation stepBernoulliWeight
  let g : P.Vertex n → Bool → ℝ := fun y d ↦
    (if d then (clampedProb (P.c k y.type * p) : ℝ)
      else 1 - (clampedProb (P.c k y.type * p) : ℝ)) *
      (if y ∈ S then (if d then f y else 1) else 1)
  simp_rw [show ∀ b : P.Vertex n → Bool,
      (∏ y : P.Vertex n, if b y then (clampedProb (P.c k y.type * p) : ℝ)
          else 1 - (clampedProb (P.c k y.type * p) : ℝ)) *
        (c * ∏ y ∈ S, (if b y then f y else 1)) = c * ∏ y : P.Vertex n, g y (b y) from fun b ↦ by
    rw [show ∏ y ∈ S, (if b y then f y else 1) =
        ∏ y : P.Vertex n, if y ∈ S then (if b y then f y else 1) else 1 from by
      rw [← Finset.prod_filter (p := fun y ↦ y ∈ S) (s := Finset.univ)]
      exact Finset.prod_congr (by ext y; simp) fun _ _ ↦ rfl,
      mul_left_comm, ← Finset.prod_mul_distrib], ← Finset.mul_sum, ← Fintype.prod_sum g]
  congr 1; rw [show ∏ y ∈ S, (1 + (clampedProb (P.c k y.type * p) : ℝ) * (f y - 1)) =
      ∏ y : P.Vertex n, if y ∈ S then (1 + (clampedProb (P.c k y.type * p) : ℝ) * (f y - 1))
        else 1 from by
    rw [← Finset.prod_filter (p := fun y ↦ y ∈ S) (s := Finset.univ)]
    exact Finset.prod_congr (by ext y; simp) fun _ _ ↦ rfl]
  refine Finset.prod_congr rfl fun y _ ↦ ?_; by_cases hy : y ∈ S <;> simp [g, hy]; ring

/-- Expectation of a weighted sum of step-`k` Bernoulli indicators. -/
theorem stepBernoulliExpectation_sum_indicator (P : GraphModelParams) (p : ℝ) {n : ℕ}
    (k : Fin P.m) (S : Finset (P.Vertex n)) (w : P.Vertex n → ℝ) :
    stepBernoulliExpectation P p k (fun b ↦ ∑ y ∈ S, if b y then w y else 0) =
      ∑ y ∈ S, (clampedProb (P.c k y.type * p) : ℝ) * w y := by
  classical unfold stepBernoulliExpectation; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  let f : P.Vertex n → Bool → ℝ := fun z c ↦
    (if c then (clampedProb (P.c k z.type * p) : ℝ)
      else 1 - (clampedProb (P.c k z.type * p) : ℝ)) *
      (if z = y then (if c then w y else 0) else 1)
  simp_rw [show ∀ b : P.Vertex n → Bool,
      stepBernoulliWeight P p k b * (if b y then w y else 0) = ∏ z : P.Vertex n, f z (b z) from
    fun b ↦ by unfold stepBernoulliWeight; rw [show (if b y then w y else 0) =
        ∏ z : P.Vertex n, if z = y then (if b z then w y else 0) else 1 from by
      rw [Finset.prod_ite_eq']; simp, ← Finset.prod_mul_distrib], ← Fintype.prod_sum f]
  rw [Finset.prod_eq_single y (fun z _ hz ↦ by simp [f, hz])
    (fun hy ↦ False.elim (hy (Finset.mem_univ _)))]; simp [f]

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s); have hag := hfg a (Finset.mem_insert_self a s)
    exact mul_le_mul hag (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (ha0.trans hag)

/-- Decomposition of a sum over a vertex finset `S` by vertex types. -/
lemma sum_vertex_by_type (P : GraphModelParams) (n : ℕ) (S : Finset (P.Vertex n))
    (g : P.Vertex n → ℝ) : ∑ y ∈ S, g y = ∑ l : Fin P.m, (S ∩ P.typeSet n l).sum g := by
  classical
  have hunion : (Finset.univ : Finset (Fin P.m)).biUnion (fun l ↦ S ∩ P.typeSet n l) = S := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, P.mem_typeSet_iff, true_and]
    exact ⟨fun ⟨_, hy, _⟩ ↦ hy, fun hy ↦ ⟨y.type, hy, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin P.m))
      (fun l ↦ S ∩ P.typeSet n l) := fun l₁ _ l₂ _ hne ↦ Finset.disjoint_left.mpr fun y h1 h2 ↦
    hne (((P.mem_typeSet_iff n l₁ y).mp (Finset.mem_inter.mp h1).2).symm.trans
      ((P.mem_typeSet_iff n l₂ y).mp (Finset.mem_inter.mp h2).2))
  conv_lhs => rw [← hunion]
  exact Finset.sum_biUnion hdisj

private lemma stepBernoulliExpectation_exp_le_aux (P : GraphModelParams) (p : ℝ)
    (n : ℕ) (k : Fin P.m) (S : Finset (P.Vertex n)) (θ r : ℝ)
    (hfactor : ∀ y ∈ S, (clampedProb (P.c k y.type * p) : ℝ) *
      (Real.exp (θ * P.perronVec y.type) - 1) ≤ (P.c k y.type * p) * P.perronVec y.type *
        (Real.exp θ - 1))
    (hcard : ∑ l : Fin P.m, ((S ∩ P.typeSet n l).card : ℝ) *
        ((P.c k l * p) * P.perronVec l * (Real.exp θ - 1)) ≤
      ∑ l : Fin P.m, (r * (P.a l * (n : ℝ))) *
        ((P.c k l * p) * P.perronVec l * (Real.exp θ - 1))) :
    stepBernoulliExpectation P p k (fun b ↦ Real.exp (θ *
        ((∑ l : Fin P.m, P.perronVec l *
          ((S ∩ P.typeSet n l).sum fun y ↦ if b y then (1 : ℝ) else 0)) -
          P.perronVec k))) ≤
      Real.exp (P.perronVec k * (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) := by
  classical
  have hsum_b : ∀ b : P.Vertex n → Bool, (∑ l : Fin P.m, P.perronVec l *
        ((S ∩ P.typeSet n l).sum fun y ↦ if b y then (1 : ℝ) else 0)) =
        ∑ y ∈ S, if b y then P.perronVec y.type else 0 := fun b ↦ by
    rw [sum_vertex_by_type P n S]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyl := (P.mem_typeSet_iff n l y).mp (Finset.mem_inter.mp hy).2
    by_cases hb : b y <;> simp [hb, hyl]
  simp_rw [show ∀ b : P.Vertex n → Bool, Real.exp (θ * ((∑ l : Fin P.m, P.perronVec l *
        ((S ∩ P.typeSet n l).sum fun y ↦ if b y then (1 : ℝ) else 0)) - P.perronVec k)) =
      Real.exp (-θ * P.perronVec k) *
        ∏ y ∈ S, (if b y then Real.exp (θ * P.perronVec y.type) else 1) from fun b ↦ by
    rw [hsum_b b, mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, mul_comm, Finset.mul_sum,
      Real.exp_sum]
    simp_rw [show ∀ y : P.Vertex n, Real.exp (θ * (if b y then P.perronVec y.type else 0)) =
      if b y then Real.exp (θ * P.perronVec y.type) else 1 from
      fun y ↦ by by_cases hb : b y <;> simp [hb]]; ring_nf, stepBernoulliExpectation_prod]
  have hprod_le := finset_prod_le_prod_real S
    (fun y ↦ 1 + (clampedProb (P.c k y.type * p) : ℝ) * (Real.exp (θ * P.perronVec y.type) - 1))
    (fun y ↦ Real.exp ((P.c k y.type * p) * P.perronVec y.type * (Real.exp θ - 1)))
    (fun y _ ↦ by
      have := unitInterval.nonneg (clampedProb (P.c k y.type * p))
      have := unitInterval.le_one (clampedProb (P.c k y.type * p))
      have := (Real.exp_pos (θ * P.perronVec y.type)).le; nlinarith)
    (fun y hy ↦ by
      linarith [hfactor y hy,
        Real.add_one_le_exp ((P.c k y.type * p) * P.perronVec y.type * (Real.exp θ - 1))])
  have hsplit : ∑ y ∈ S, (P.c k y.type * p) * P.perronVec y.type * (Real.exp θ - 1) =
      ∑ l : Fin P.m, ((S ∩ P.typeSet n l).card : ℝ) *
        ((P.c k l * p) * P.perronVec l * (Real.exp θ - 1)) := by
    rw [sum_vertex_by_type P n S]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_congr rfl fun y hy ↦ by
      rw [(P.mem_typeSet_iff n l y).mp (Finset.mem_inter.mp hy).2], Finset.sum_const, nsmul_eq_mul]
  have hperron : ∑ l : Fin P.m, (r * (P.a l * (n : ℝ))) *
        ((P.c k l * p) * P.perronVec l * (Real.exp θ - 1)) =
      P.perronVec k * (r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1)) := by
    have hsum : ∑ l : Fin P.m, P.c k l * P.a l * P.perronVec l = P.perronRoot * P.perronVec k := by
      simpa [Matrix.mulVec, dotProduct, P.lambdaMatrix_apply, mul_comm, mul_left_comm, mul_assoc]
        using congrFun P.lambdaMatrix_mulVec_perronVec k
    calc ∑ l : Fin P.m, (r * (P.a l * (n : ℝ))) *
          ((P.c k l * p) * P.perronVec l * (Real.exp θ - 1))
        = r * (n : ℝ) * p * (Real.exp θ - 1) * ∑ l : Fin P.m, P.c k l * P.a l * P.perronVec l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ = P.perronVec k * (r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1)) := by
          rw [hsum]; ring
  calc Real.exp (-θ * P.perronVec k) * ∏ y ∈ S, (1 + (clampedProb (P.c k y.type * p) : ℝ) *
          (Real.exp (θ * P.perronVec y.type) - 1))
      ≤ Real.exp (-θ * P.perronVec k) *
          ∏ y ∈ S, Real.exp ((P.c k y.type * p) * P.perronVec y.type * (Real.exp θ - 1)) :=
        mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
    _ = Real.exp (-θ * P.perronVec k +
          ∑ y ∈ S, (P.c k y.type * p) * P.perronVec y.type * (Real.exp θ - 1)) := by
        rw [← Real.exp_sum, ← Real.exp_add]
    _ ≤ Real.exp (P.perronVec k * (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) :=
        Real.exp_le_exp.mpr (by linarith [hsplit, hcard, hperron])

/-- One-step Bernoulli MGF upper bound for `θ ≥ 0`. -/
theorem stepBernoulliExpectation_exp_le_of_nonneg (P : GraphModelParams) {p : ℝ} (hp : 0 ≤ p)
    {n : ℕ} (k : Fin P.m) (S : Finset (P.Vertex n)) {θ : ℝ} (hθ : 0 ≤ θ) :
    stepBernoulliExpectation P p k (fun b ↦ Real.exp (θ *
        ((∑ l : Fin P.m, P.perronVec l *
          ((S ∩ P.typeSet n l).sum fun y ↦ if b y then (1 : ℝ) else 0)) -
          P.perronVec k))) ≤
      Real.exp (P.perronVec k * (-θ + (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) := by
  have heθ : 0 ≤ Real.exp θ - 1 := sub_nonneg.mpr (Real.one_le_exp hθ)
  simpa using stepBernoulliExpectation_exp_le_aux P p n k S θ 1
    (fun y _ ↦ by
      have hchord := exp_mul_sub_one_le_mul_exp_sub_one
        (P.perronVec_nonneg y.type) (P.perronVec_le_one y.type) θ
      rw [mul_comm (P.perronVec y.type) θ] at hchord
      have hq := clampedProb_coe_le (mul_nonneg (P.hc_nonneg k y.type) hp)
      linarith [(mul_le_mul_of_nonneg_left hchord (unitInterval.nonneg _)).trans
        (mul_le_mul_of_nonneg_right hq (mul_nonneg (P.perronVec_nonneg y.type) heθ))])
    (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans (by
        rw [one_mul, P.card_typeSet, P.typeCard_def]
        exact Nat.floor_le (mul_nonneg (P.ha l).le (Nat.cast_nonneg n))))
      (mul_nonneg (mul_nonneg (mul_nonneg (P.hc_nonneg k l) hp) (P.perronVec_nonneg l)) heθ))

/-- One-step Bernoulli MGF upper bound for `θ ≤ 0` when each type count in `S` is at least
`r * P.a l * n`. -/
theorem stepBernoulliExpectation_exp_le_of_nonpos (P : GraphModelParams) {p : ℝ} (hp : 0 ≤ p)
    (hp1 : ∀ k l, P.c k l * p ≤ 1) {n : ℕ} (k : Fin P.m) (S : Finset (P.Vertex n))
    {r : ℝ} (hr : ∀ l : Fin P.m, r * (P.a l * (n : ℝ)) ≤ ((S ∩ P.typeSet n l).card : ℝ))
    {θ : ℝ} (hθ : θ ≤ 0) :
    stepBernoulliExpectation P p k (fun b ↦ Real.exp (θ *
        ((∑ l : Fin P.m, P.perronVec l *
          ((S ∩ P.typeSet n l).sum fun y ↦ if b y then (1 : ℝ) else 0)) -
          P.perronVec k))) ≤
      Real.exp (P.perronVec k * (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) := by
  have heθ : Real.exp θ - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr hθ)
  refine stepBernoulliExpectation_exp_le_aux P p n k S θ r
    (fun y _ ↦ by
      have hchord := exp_mul_sub_one_le_mul_exp_sub_one
        (P.perronVec_nonneg y.type) (P.perronVec_le_one y.type) θ
      rw [mul_comm (P.perronVec y.type) θ] at hchord
      rw [clampedProb_eq_of_mem_Icc ⟨mul_nonneg (P.hc_nonneg k y.type) hp, hp1 k y.type⟩]
      linarith [mul_le_mul_of_nonneg_left hchord (mul_nonneg (P.hc_nonneg k y.type) hp)])
    (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonpos_right (hr l)
      (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (P.hc_nonneg k l) hp) (P.perronVec_nonneg l)) heθ))

/-- Vertex pairs queried at step `s` of an `ExploreAdapter` trajectory on `G`. -/
noncomputable def stepPairsAd {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) (G : SimpleGraph (P.Vertex n)) (s : ℕ) :
    Finset (Sym2 (P.Vertex n)) := by
  classical
  exact if hs : s < ad.stopTime G then (mask (exploreTraj cond mask G A₀ s).U).image
    (fun y ↦ s((exploreTraj cond mask G A₀ s).A.min' (ad_nonempty ad hs), y)) else ∅

/-- Union of all vertex pairs queried during steps `s < t` of an `ExploreAdapter` trajectory. -/
noncomputable def revealedPairsAd {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) (G : SimpleGraph (P.Vertex n)) (t : ℕ) :
    Finset (Sym2 (P.Vertex n)) := by
  classical exact (Finset.range t).biUnion (stepPairsAd ad G)

/-- Every pair in `stepPairsAd ad G s` is non-diagonal. -/
theorem stepPairsAd_nonDiag {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) (G : SimpleGraph (P.Vertex n)) (s : ℕ) :
    ∀ e ∈ stepPairsAd ad G s, ¬ e.IsDiag := fun e he ↦ by
  classical dsimp only [stepPairsAd] at he; split_ifs at he with hs
  · obtain ⟨y, hyM, rfl⟩ := Finset.mem_image.mp he; rw [Sym2.mk_isDiag_iff]
    exact fun hEq ↦ Finset.disjoint_left.mp (ad.disj_AU G s)
      (hEq ▸ Finset.min'_mem _ (ad_nonempty ad hs)) (ad.mask_sub _ hyM)
  · simp at he

/-- Every pair in `revealedPairsAd ad G t` is non-diagonal. -/
theorem revealedPairsAd_nonDiag {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) (G : SimpleGraph (P.Vertex n)) (t : ℕ) :
    ∀ e ∈ revealedPairsAd ad G t, ¬ e.IsDiag := fun e he ↦ by
  obtain ⟨s, _, hes⟩ := Finset.mem_biUnion.mp he
  exact stepPairsAd_nonDiag ad G s e hes

/-- Any `e ∈ revealedPairsAd ad G t` joins `A.min'` and some `y ∈ mask st.U` at `s < t`. -/
theorem exists_endpoints_of_mem_revealedPairsAd {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) (G : SimpleGraph (P.Vertex n)) (t : ℕ)
    {e : Sym2 (P.Vertex n)} (he : e ∈ revealedPairsAd ad G t) :
    ∃ s < t, ∃ hs : s < ad.stopTime G, ∃ y ∈ mask (exploreTraj cond mask G A₀ s).U,
      e = s((exploreTraj cond mask G A₀ s).A.min' (ad_nonempty ad hs), y) := by
  classical obtain ⟨s, hs, heS⟩ := Finset.mem_biUnion.mp he; dsimp only [stepPairsAd] at heS
  split_ifs at heS with hs_lt
  · obtain ⟨y, hyM, rfl⟩ := Finset.mem_image.mp heS
    exact ⟨s, Finset.mem_range.mp hs, hs_lt, y, hyM, rfl⟩
  · simp at heS

/-- Every pair in `revealedPairsAd ad G t` has an endpoint in the removed set at step `t`. -/
theorem exists_mem_removed_of_mem_revealedPairsAd {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) (G : SimpleGraph (P.Vertex n)) (t : ℕ)
    {e : Sym2 (P.Vertex n)} (he : e ∈ revealedPairsAd ad G t) :
    ∃ u ∈ (exploreTraj cond mask G A₀ t).R, u ∈ e := by
  obtain ⟨s, hst, hs_lt, _, _, rfl⟩ := exists_endpoints_of_mem_revealedPairsAd ad G t he
  exact ⟨_, ad.removed_mono G hst (ad_mem_removed_succ ad G hs_lt), Sym2.mem_mk_left _ _⟩

/-- Pairs queried at step `t` are disjoint from those queried during steps `< t`. -/
theorem stepPairsAd_disjoint {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) (G : SimpleGraph (P.Vertex n)) (t : ℕ) :
    Disjoint (revealedPairsAd ad G t) (stepPairsAd ad G t) := by
  classical
  refine Finset.disjoint_left.mpr fun e heR heF ↦ ?_
  obtain ⟨s, hs, heS⟩ := Finset.mem_biUnion.mp heR; dsimp only [stepPairsAd] at heS heF
  split_ifs at heS with hs_lt <;> split_ifs at heF with ht_lt
  · obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp heS
    obtain ⟨y, hyM, heq⟩ := Finset.mem_image.mp heF
    have hv_t := ad.removed_mono G (Finset.mem_range.mp hs) (ad_mem_removed_succ ad G hs_lt)
    have hmem : (exploreTraj cond mask G A₀ s).A.min' (ad_nonempty ad hs_lt) ∈
        s((exploreTraj cond mask G A₀ t).A.min' (ad_nonempty ad ht_lt), y) :=
      heq ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem with h1 | h1
    · exact Finset.disjoint_left.mp (ad.disj_RA G t) hv_t
        (h1 ▸ Finset.min'_mem _ (ad_nonempty ad ht_lt))
    · exact Finset.disjoint_left.mp (ad.disj_RU G t) hv_t (h1 ▸ ad.mask_sub _ hyM)
  all_goals simp at *

/-- Equivalence between matching the prefix trajectory on `0..t` and agreeing on
`revealedPairsAd ad G₀ t`. -/
theorem trajPrefixAd_eq_iff {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) (G₀ G : SimpleGraph (P.Vertex n)) (t : ℕ) :
    (∀ s : Fin (t + 1), exploreTraj cond mask G A₀ s.1 = exploreTraj cond mask G₀ A₀ s.1) ↔
      (∀ e ∈ revealedPairsAd ad G₀ t, e ∈ G.edgeSet ↔ e ∈ G₀.edgeSet) := by
  classical
  constructor
  · intro htr e he
    obtain ⟨s, hs, heS⟩ := Finset.mem_biUnion.mp he; have hst : s < t := Finset.mem_range.mp hs
    dsimp only [stepPairsAd] at heS; split_ifs at heS with hs₀
    · obtain ⟨y, hyM, rfl⟩ := Finset.mem_image.mp heS
      have hs_eq := htr ⟨s, Nat.lt_trans hst (Nat.lt_succ_self t)⟩
      have hs1_eq := htr ⟨s + 1, Nat.succ_lt_succ hst⟩
      have hsG : s < ad.stopTime G := by rwa [ad.lt_stop_iff, hs_eq, ← ad.lt_stop_iff]
      have h1 := ad_adj_iff_mem_active_succ ad G hsG (hs_eq ▸ hyM)
      have h2 := ad_adj_iff_mem_active_succ ad G₀ hs₀ hyM
      have hmin : (exploreTraj cond mask G A₀ s).A.min' (ad_nonempty ad hsG) =
          (exploreTraj cond mask G₀ A₀ s).A.min' (ad_nonempty ad hs₀) := by simp_rw [hs_eq]
      rw [hs1_eq] at h1; simp only [SimpleGraph.mem_edgeSet]
      rw [hmin] at h1; exact h1.trans h2.symm
    · simp at heS
  · intro hrev ⟨s, hs⟩
    induction s with
    | zero => rfl
    | succ s ih =>
      have ihs := ih (Nat.lt_of_succ_lt hs)
      refine ad_succ_congr ad G G₀ s ihs fun hsG y hyM ↦ ?_
      have hs₀ : s < ad.stopTime G₀ := by rwa [ad.lt_stop_iff, ← ihs, ← ad.lt_stop_iff]
      have hmin : (exploreTraj cond mask G A₀ s).A.min' (ad_nonempty ad hsG) =
          (exploreTraj cond mask G₀ A₀ s).A.min' (ad_nonempty ad hs₀) := by simp_rw [ihs]
      have he : s((exploreTraj cond mask G₀ A₀ s).A.min' (ad_nonempty ad hs₀), y) ∈
          revealedPairsAd ad G₀ t := by
        refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr (Nat.lt_of_succ_lt_succ hs), ?_⟩
        dsimp only [stepPairsAd]; split_ifs
        exact Finset.mem_image_of_mem _ (by rw [← ihs]; exact hyM)
      simpa [SimpleGraph.mem_edgeSet, hmin] using hrev _ he

private lemma sum_ghostStep_eq_stepBernoulliExpectation (P : GraphModelParams) (p : ℝ) {n : ℕ}
    (k : Fin P.m) (Φ : (P.Vertex n → Bool) → ℝ) :
    ∑ ζ : GhostStep P n, (ghostStepMeasure P p n).real {ζ} * Φ (ζ k) =
      stepBernoulliExpectation P p k Φ := by
  classical
  let w : Fin P.m → (P.Vertex n → Bool) → ℝ := fun l b ↦
    ∏ y : P.Vertex n, if b y then (clampedProb (P.c l y.type * p) : ℝ)
      else 1 - (clampedProb (P.c l y.type * p) : ℝ)
  have hw_sum : ∀ l : Fin P.m, ∑ b : P.Vertex n → Bool, w l b = 1 := fun l ↦ by
    let g : P.Vertex n → Bool → ℝ := fun y c ↦
      if c then (clampedProb (P.c l y.type * p) : ℝ) else 1 - (clampedProb (P.c l y.type * p) : ℝ)
    change ∑ b : P.Vertex n → Bool, ∏ y : P.Vertex n, g y (b y) = 1
    rw [← Fintype.prod_sum g]; exact Finset.prod_eq_one fun y _ ↦ by simp [g]
  let e : GhostStep P n ≃ (P.Vertex n → Bool) × ({l : Fin P.m // l ≠ k} → P.Vertex n → Bool) :=
    { toFun := fun ζ ↦ (ζ k, fun l ↦ ζ l.1)
      invFun := fun pr l ↦ if h : l = k then pr.1 else pr.2 ⟨l, h⟩
      left_inv := fun ζ ↦ by ext l y; by_cases h : l = k <;> simp [h]
      right_inv := fun pr ↦ Prod.ext (by simp) (by ext ⟨l, hl⟩ y; simp [hl]) }
  have hterm : ∀ ζ : GhostStep P n, (ghostStepMeasure P p n).real {ζ} * Φ (ζ k) =
      (w k (ζ k) * Φ (ζ k)) * ∏ l : {l : Fin P.m // l ≠ k}, w l.1 (ζ l.1) := fun ζ ↦ by
    rw [ghostStepMeasure_real_singleton]
    have hmul : (∏ l : Fin P.m, w l (ζ l)) =
        w k (ζ k) * ∏ l : {l : Fin P.m // l ≠ k}, w l.1 (ζ l.1) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ w l (ζ l)) (Finset.mem_univ k)]
      exact congrArg _ (Finset.prod_subtype (Finset.univ.erase k) (p := (· ≠ k))
        (fun _ ↦ by simp) (fun l ↦ w l (ζ l)))
    change (∏ l : Fin P.m, w l (ζ l)) * Φ (ζ k) = _; rw [hmul]; ring
  simp_rw [hterm]
  rw [← Equiv.sum_comp e.symm (fun ζ ↦ (w k (ζ k) * Φ (ζ k)) *
    ∏ l : {l : Fin P.m // l ≠ k}, w l.1 (ζ l.1))]
  simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte, Fintype.sum_prod_type]
  simp_rw [show ∀ (b : P.Vertex n → Bool) (r : {l : Fin P.m // l ≠ k} → P.Vertex n → Bool),
      w k b * Φ b * ∏ l : {l : Fin P.m // l ≠ k}, w l.1 (if h : l.1 = k then b else r ⟨l.1, h⟩) =
      (w k b * Φ b) * ∏ l : {l : Fin P.m // l ≠ k}, w l.1 (r l) from fun b r ↦
    congrArg _ (Finset.prod_congr rfl fun l _ ↦ by simp [l.2]), ← Finset.mul_sum,
    ← Fintype.prod_sum (fun (l : {l : Fin P.m // l ≠ k}) (b : P.Vertex n → Bool) ↦ w l.1 b)]
  rw [Finset.prod_eq_one (fun l _ ↦ hw_sum l.1)]; simp_rw [mul_one]; rfl

private lemma integral_exploreMeasure_restrict (P : GraphModelParams) (p : ℝ) {n : ℕ} (t : ℕ)
    (F : ExploreSample P n → ℝ)
    (hF : ∀ ω₁ ω₂, ω₁.1 = ω₂.1 → (Finset.range (t + 1)).restrict ω₁.2 =
      (Finset.range (t + 1)).restrict ω₂.2 → F ω₁ = F ω₂) :
    ∫ ω, F ω ∂(exploreMeasure P p n) =
      ∑ ζ_lt : ((_ : Finset.range t) → GhostStep P n),
        (∏ i : Finset.range t, (ghostStepMeasure P p n).real {ζ_lt i}) *
          ∫ G : SimpleGraph (P.Vertex n),
            ∑ ζ_t : GhostStep P n, (ghostStepMeasure P p n).real {ζ_t} *
              F (G, fun s ↦ if hs : s < t then ζ_lt ⟨s, Finset.mem_range.mpr hs⟩ else ζ_t)
            ∂(P.measure (fun _ ↦ p) n) := by
  classical
  let rangeSucc : (Π _ : Finset.range (t + 1), GhostStep P n) ≃
      (Π _ : Finset.range t, GhostStep P n) × GhostStep P n :=
    { toFun := fun f ↦ (fun i ↦ f ⟨i.1, Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩,
        f ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩)
      invFun := fun pr i ↦ if hi : i.1 < t then pr.1 ⟨i.1, Finset.mem_range.mpr hi⟩ else pr.2
      left_inv := fun f ↦ by
        ext ⟨i, hi⟩; by_cases h : i < t
        · simp [h]
        · obtain rfl : i = t := by have := Finset.mem_range.mp hi; omega
          simp
      right_inv := fun _ ↦ Prod.ext
        (by ext ⟨i, hi⟩ k y; simp [Finset.mem_range.mp hi]) (by simp) }
  rw [exploreMeasure_eq, integral_prod _ (integrable_of_restrict_range (t + 1) hF p)]
  have hG_eq : ∀ G : SimpleGraph (P.Vertex n),
      (∫ ζ, F (G, ζ) ∂(Measure.infinitePi fun _ ↦ ghostStepMeasure P p n)) =
        ∑ ζ_lt : (Π _ : Finset.range t, GhostStep P n),
          (∏ i : Finset.range t, (ghostStepMeasure P p n).real {ζ_lt i}) *
            ∑ ζ_t : GhostStep P n, (ghostStepMeasure P p n).real {ζ_t} *
              F (G, fun s ↦ if hs : s < t then ζ_lt ⟨s, Finset.mem_range.mpr hs⟩ else ζ_t) :=
    fun G ↦ by
      let F' : (Π _ : Finset.range (t + 1), GhostStep P n) → ℝ := fun ζr ↦
        F (G, fun s ↦ if hs : s < t + 1 then ζr ⟨s, Finset.mem_range.mpr hs⟩ else default)
      rw [show (fun ζ ↦ F (G, ζ)) = fun ζ ↦ F' ((Finset.range (t + 1)).restrict ζ) from
          funext fun ζ ↦ hF (G, ζ) _ rfl (by ext ⟨i, hi⟩ k y; simp [Finset.mem_range.mp hi]),
        integral_restrict_infinitePi (μ := fun _ ↦ ghostStepMeasure P p n)
          (s := Finset.range (t + 1)) (f := F') Measurable.of_discrete.aestronglyMeasurable,
        integral_fintype Integrable.of_finite]
      simp_rw [smul_eq_mul, show ∀ ζr : (Π _ : Finset.range (t + 1), GhostStep P n),
          (Measure.pi fun _ : Finset.range (t + 1) ↦ ghostStepMeasure P p n).real {ζr} =
            ∏ i : Finset.range (t + 1), (ghostStepMeasure P p n).real {ζr i} from fun ζr ↦ by
          rw [measureReal_def, show ({ζr} : Set _) = Set.pi Set.univ fun i ↦ {ζr i} by
            ext f; simp [funext_iff], Measure.pi_pi, ENNReal.toReal_prod]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [← measureReal_def]]
      rw [← Equiv.sum_comp rangeSucc.symm (fun ζr ↦
        (∏ i : Finset.range (t + 1), (ghostStepMeasure P p n).real {ζr i}) * F' ζr),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ζ_lt _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ζ_t _ ↦ ?_
      let val : ℕ → ℝ := fun s ↦ if hs : s < t then
        (ghostStepMeasure P p n).real {ζ_lt ⟨s, Finset.mem_range.mpr hs⟩}
        else (ghostStepMeasure P p n).real {ζ_t}
      rw [show (∏ i : Finset.range (t + 1), (ghostStepMeasure P p n).real
            {rangeSucc.symm (ζ_lt, ζ_t) i}) =
            (∏ i : Finset.range t, (ghostStepMeasure P p n).real {ζ_lt i}) *
              (ghostStepMeasure P p n).real {ζ_t} from by
          rw [show (∏ i : Finset.range (t + 1), (ghostStepMeasure P p n).real
                {rangeSucc.symm (ζ_lt, ζ_t) i}) = ∏ s ∈ Finset.range (t + 1), val s from by
              rw [← Finset.prod_coe_sort (Finset.range (t + 1))]
              exact Finset.prod_congr rfl fun ⟨i, _⟩ _ ↦ by
                by_cases hit : i < t <;> simp [rangeSucc, val, hit],
            show (∏ i : Finset.range t, (ghostStepMeasure P p n).real {ζ_lt i}) =
                ∏ s ∈ Finset.range t, val s from by
              rw [← Finset.prod_coe_sort (Finset.range t)]
              exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [val, Finset.mem_range.mp hi],
            Finset.prod_range_succ]; simp [val],
        show F' (rangeSucc.symm (ζ_lt, ζ_t)) = F (G, fun s ↦ if hs : s < t then
            ζ_lt ⟨s, Finset.mem_range.mpr hs⟩ else ζ_t) from hF _ _ rfl (by
          ext ⟨i, hi⟩ k y; by_cases hit : i < t
          · simp [rangeSucc, Finset.mem_range.mp hi, hit]
          · obtain rfl : i = t := by have := Finset.mem_range.mp hi; omega
            simp [rangeSucc])]; ring
  simp_rw [hG_eq]; rw [integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ζ_lt _ ↦ ?_
  simp_rw [mul_left_comm ((P.measure (fun _ ↦ p) n).real {_})
    (∏ i : Finset.range t, (ghostStepMeasure P p n).real {ζ_lt i}),
    ← Finset.mul_sum, integral_fintype Integrable.of_finite, smul_eq_mul]

/-- Conditional step-`t` expectation law for an arbitrary `ExploreAdapter`: replacing
`ad.stepVars ω t` by its step-`ad.chosenType ω.1 t` product Bernoulli expectation leaves
the integral against any step-`t` measurable test function `g` unchanged. -/
theorem integral_mul_exploreStep_ad {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) (p : ℝ) (t : ℕ) {g : ExploreSample P n → ℝ}
    (hg : StronglyMeasurable[(exploreFiltration cond mask A₀ t)] g)
    (Φ : Fin P.m → (P.Vertex n → Bool) → ℝ) :
    ∫ ω, g ω * Φ (ad.chosenType ω.1 t) (ad.stepVars ω t) ∂(exploreMeasure P p n) =
      ∫ ω, g ω * stepBernoulliExpectation P p (ad.chosenType ω.1 t)
        (Φ (ad.chosenType ω.1 t)) ∂(exploreMeasure P p n) := by
  classical
  have hg_dep : ∀ ω₁ ω₂ : ExploreSample P n, exploreHist cond mask A₀ t ω₁ =
      exploreHist cond mask A₀ t ω₂ → g ω₁ = g ω₂ :=
    fun _ _ h ↦ eq_of_measurable_comap hg.measurable h
  have hg_range : ∀ ω₁ ω₂ : ExploreSample P n, ω₁.1 = ω₂.1 →
      (Finset.range (t + 1)).restrict ω₁.2 = (Finset.range (t + 1)).restrict ω₂.2 →
      g ω₁ = g ω₂ := fun ω₁ ω₂ hG hζ ↦ hg_dep ω₁ ω₂ <| by
    rw [exploreHist_eq, exploreHist_eq]
    exact Prod.ext (funext fun _ ↦ by rw [hG])
      (funext fun s ↦ funext fun k ↦ funext fun y ↦ congrFun (congrFun (congrFun hζ
        ⟨s.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt s.2)⟩) k) y)
  rw [integral_exploreMeasure_restrict P p t _ (fun ω₁ ω₂ hG hζ ↦ by
    have hvars : ad.stepVars ω₁ t = ad.stepVars ω₂ t := by
      have hζt : ω₁.2 t = ω₂.2 t := congrFun hζ ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩
      ext y; by_cases hlt : t < ad.stopTime ω₁.1
      · rw [← Prod.eta ω₁, ← Prod.eta ω₂, ad.stepVars_lt ω₁.1 ω₁.2 t hlt y,
          ad.stepVars_lt ω₂.1 ω₂.2 t (hG ▸ hlt) y]; simp [hG, hζt]
      · rw [← Prod.eta ω₁, ← Prod.eta ω₂, ad.stepVars_ge ω₁.1 ω₁.2 t (not_lt.mp hlt) y,
          ad.stepVars_ge ω₂.1 ω₂.2 t (hG ▸ not_lt.mp hlt) y]; simp [hG, hζt]
    simp [hg_range ω₁ ω₂ hG hζ, hG, hvars]),
    integral_exploreMeasure_restrict P p t _ (fun ω₁ ω₂ hG hζ ↦ by
      simp [hg_range ω₁ ω₂ hG hζ, hG])]
  refine Finset.sum_congr rfl fun ζ_lt _ ↦ congrArg _ ?_
  let trajPrefix : SimpleGraph (P.Vertex n) → Fin (t + 1) → UpperState P n :=
    fun G s ↦ exploreTraj cond mask G A₀ s.1
  let cells := Finset.univ.image trajPrefix
  have hpart : ∀ H : SimpleGraph (P.Vertex n) → ℝ,
      (∫ G : SimpleGraph (P.Vertex n), H G ∂(P.measure (fun _ ↦ p) n)) =
        ∑ traj₀ ∈ cells, ∫ G in {G | trajPrefix G = traj₀}, H G ∂(P.measure (fun _ ↦ p) n) :=
    fun H ↦ by
      rw [integral_fintype Integrable.of_finite]
      have hset : ∀ traj₀, (∫ G in {G | trajPrefix G = traj₀}, H G ∂(P.measure (fun _ ↦ p) n)) =
          ∑ G ∈ Finset.univ with trajPrefix G = traj₀,
            (P.measure (fun _ ↦ p) n).real {G} * H G := fun traj₀ ↦ by
        rw [← integral_indicator (Set.toFinite _).measurableSet,
          integral_fintype Integrable.of_finite]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, smul_eq_mul, mul_ite, mul_zero]
        rw [← Finset.sum_filter (p := fun G ↦ trajPrefix G = traj₀) (s := Finset.univ)]
      simp_rw [hset]; rw [← Finset.sum_fiberwise_of_maps_to (t := cells)
        (fun G _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ G))]
      exact Finset.sum_congr rfl fun G _ ↦ by simp [smul_eq_mul]
  rw [hpart, hpart]; refine Finset.sum_congr rfl fun traj₀ htraj₀ ↦ ?_
  obtain ⟨G₀, -, hG₀⟩ := Finset.mem_image.mp htraj₀
  let g₀ : ℝ := g (G₀, fun s ↦ if hs : s < t then ζ_lt ⟨s, Finset.mem_range.mpr hs⟩ else default)
  let k₀ : Fin P.m := ad.chosenType G₀ t
  have hg_fib : ∀ G (ζ_t : GhostStep P n), trajPrefix G = traj₀ →
      g (G, fun s ↦ if hs : s < t then ζ_lt ⟨s, Finset.mem_range.mpr hs⟩ else ζ_t) = g₀ :=
    fun G _ hG ↦ hg_dep _ _ <| by
      rw [exploreHist_eq, exploreHist_eq]
      exact Prod.ext (funext fun s ↦ congrFun (hG.trans hG₀.symm) s)
        (funext fun s ↦ by simp only [s.isLt, ↓reduceDIte])
  have hk_fib : ∀ G, trajPrefix G = traj₀ → ad.chosenType G t = k₀ := fun G hG ↦
    ad.chosenType_eq G G₀ t (congrFun (hG.trans hG₀.symm) (Fin.last t))
  have h1Z : ∑ ζ_t : GhostStep P n, (ghostStepMeasure P p n).real {ζ_t} = 1 := by
    have hs := sum_ghostStep_eq_stepBernoulliExpectation P p (n := n) k₀ (fun _ ↦ (1 : ℝ))
    rw [stepBernoulliExpectation_const P p n k₀ 1] at hs; simp only [mul_one] at hs; exact hs
  rw [show (∫ G in {G | trajPrefix G = traj₀},
        ∑ ζ_t : GhostStep P n, (ghostStepMeasure P p n).real {ζ_t} *
          (g (G, fun s ↦ if hs : s < t then ζ_lt ⟨s, Finset.mem_range.mpr hs⟩ else ζ_t) *
            stepBernoulliExpectation P p (ad.chosenType G t) (Φ (ad.chosenType G t)))
          ∂(P.measure (fun _ ↦ p) n)) =
      (P.measure (fun _ ↦ p) n).real {G | trajPrefix G = traj₀} *
        (g₀ * stepBernoulliExpectation P p k₀ (Φ k₀)) from by
    rw [setIntegral_congr_fun (Set.toFinite _).measurableSet
        (g := fun _ ↦ g₀ * stepBernoulliExpectation P p k₀ (Φ k₀)) (fun G hG ↦ by
          simp_rw [fun ζ_t ↦ hg_fib G ζ_t hG, hk_fib G hG, ← Finset.sum_mul, h1Z, one_mul]),
      setIntegral_const, smul_eq_mul]]
  by_cases ht : t < ad.stopTime G₀
  · let E := stepPairsAd ad G₀ t
    have hA_inv : ∀ G₁ G₂ : SimpleGraph (P.Vertex n),
        (∀ e ∉ E, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) →
        (trajPrefix G₁ = traj₀ ↔ trajPrefix G₂ = traj₀) := fun G₁ G₂ hext ↦ by
      have hiff : ∀ H : SimpleGraph (P.Vertex n), trajPrefix H = traj₀ ↔
          ∀ e ∈ revealedPairsAd ad G₀ t, e ∈ H.edgeSet ↔ e ∈ G₀.edgeSet := fun H ↦ by
        rw [← hG₀, funext_iff]; exact trajPrefixAd_eq_iff ad G₀ H t
      rw [hiff G₁, hiff G₂]; exact forall₂_congr fun e heR ↦
        iff_congr (hext e (Finset.disjoint_left.mp (stepPairsAd_disjoint ad G₀ t) heR)) Iff.rfl
    let st₀ := exploreTraj cond mask G₀ A₀ t
    let v₀ := st₀.A.min' (ad_nonempty ad ht); let M := mask st₀.U
    have hv₀M : v₀ ∉ M := fun hv ↦ Finset.disjoint_left.mp (ad.disj_AU G₀ t)
      (Finset.min'_mem _ (ad_nonempty ad ht)) (ad.mask_sub st₀.U hv)
    have hE_eq : E = M.image (fun y ↦ s(v₀, y)) := by simp [E, stepPairsAd, ht, st₀, v₀, M]
    let eOf (y : P.Vertex n) (hy : y ∈ M) : E :=
      ⟨s(v₀, y), by rw [hE_eq]; exact Finset.mem_image_of_mem _ hy⟩
    let yOf (e : E) : P.Vertex n := (Finset.mem_image.mp (by rw [← hE_eq]; exact e.2)).choose
    have hyOf_mem : ∀ e : E, yOf e ∈ M := fun e ↦
      (Finset.mem_image.mp (by rw [← hE_eq]; exact e.2)).choose_spec.1
    have hyOf_eq : ∀ e : E, s(v₀, yOf e) = e.1 := fun e ↦
      (Finset.mem_image.mp (by rw [← hE_eq]; exact e.2)).choose_spec.2
    have hy_eOf : ∀ y (hy : y ∈ M), yOf (eOf y hy) = y := fun y hy ↦ by
      rcases Sym2.eq_iff.mp (hyOf_eq (eOf y hy)) with ⟨_, hy2⟩ | ⟨h1, _⟩
      · exact hy2
      · rw [h1] at hv₀M; exact False.elim (hv₀M hy)
    have he_yOf : ∀ e : E, eOf (yOf e) (hyOf_mem e) = e := fun e ↦ Subtype.ext (hyOf_eq e)
    let varsFrom (b : E → Bool) (ζ_t : GhostStep P n) (y : P.Vertex n) : Bool :=
      if hy : y ∈ M then b (eOf y hy) else ζ_t k₀ y
    have hvars_eq : ∀ G (ζ_t : GhostStep P n), trajPrefix G = traj₀ →
        ad.stepVars (G, fun s ↦ if hs : s < t then ζ_lt ⟨s, Finset.mem_range.mpr hs⟩ else ζ_t) t =
          varsFrom (fun e ↦ @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)) ζ_t :=
      fun G ζ_t hG ↦ by
        have htr : exploreTraj cond mask G A₀ t = st₀ := congrFun (hG.trans hG₀.symm) (Fin.last t)
        have hltG : t < ad.stopTime G := by rwa [ad.lt_stop_iff, htr, ← ad.lt_stop_iff]
        ext y; rw [ad.stepVars_lt G _ t hltG y, hk_fib G hG]
        by_cases hy : y ∈ M
        · have hyG : y ∈ mask (exploreTraj cond mask G A₀ t).U := by rw [htr]; exact hy
          have hmin : (exploreTraj cond mask G A₀ t).A.min' (ad_nonempty ad hltG) = v₀ := by
            dsimp only [v₀]; simp only [htr]
          simp only [hyG, ↓reduceIte, varsFrom, hy, eOf, SimpleGraph.mem_edgeSet, hmin]
          exact decide_eq_decide_poly _ _
        · have hyG : y ∉ mask (exploreTraj cond mask G A₀ t).U := by rw [htr]; exact hy
          simp [hyG, hy, varsFrom]
    let Φ' : (E → Bool) → ℝ := fun b ↦
      ∑ ζ_t : GhostStep P n, (ghostStepMeasure P p n).real {ζ_t} * (g₀ * Φ k₀ (varsFrom b ζ_t))
    rw [show (∫ G in {G | trajPrefix G = traj₀},
          ∑ ζ_t : GhostStep P n, (ghostStepMeasure P p n).real {ζ_t} *
            (g (G, fun s ↦ if hs : s < t then ζ_lt ⟨s, Finset.mem_range.mpr hs⟩ else ζ_t) *
              Φ (ad.chosenType G t) (ad.stepVars (G, fun s ↦ if hs : s < t then
                ζ_lt ⟨s, Finset.mem_range.mpr hs⟩ else ζ_t) t)) ∂(P.measure (fun _ ↦ p) n)) =
        ∫ G in {G | trajPrefix G = traj₀},
          Φ' (fun e ↦ @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _))
          ∂(SimpleGraph.inhomogeneousRandomMeasure (P.Vertex n) (P.edgeProb p n)) from by
        rw [P.measure_def]; exact setIntegral_congr_fun (Set.toFinite _).measurableSet fun G hG ↦
          Finset.sum_congr rfl fun ζ_t _ ↦ by rw [hg_fib G ζ_t hG, hk_fib G hG, hvars_eq G ζ_t hG],
      integral_indicator_mul_inhomogeneousRandomMeasure_split _ E
        (stepPairsAd_nonDiag ad G₀ t) hA_inv Φ', ← P.measure_def (fun _ ↦ p) n]
    congr 1; rw [integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul, bernoulliPi_real_singleton, Φ', Finset.mul_sum]; rw [Finset.sum_comm]
    let wE : (E → Bool) → ℝ := fun b ↦
      ∏ e : E, if b e then (P.edgeProb p n e.1 : ℝ) else 1 - (P.edgeProb p n e.1 : ℝ)
    let wZ : GhostStep P n → ℝ := fun ζ_t ↦ (ghostStepMeasure P p n).real {ζ_t}
    rw [Finset.sum_comm, show (∑ b : E → Bool, ∑ ζ_t : GhostStep P n,
          wE b * (wZ ζ_t * (g₀ * Φ k₀ (varsFrom b ζ_t)))) =
        ∑ pr : (E → Bool) × GhostStep P n,
          wE pr.1 * (wZ pr.2 * (g₀ * Φ k₀ (varsFrom pr.1 pr.2)))
      from (Fintype.sum_prod_type (f := fun pr : (E → Bool) × GhostStep P n ↦
        wE pr.1 * (wZ pr.2 * (g₀ * Φ k₀ (varsFrom pr.1 pr.2))))).symm]
    let swapFn : (E → Bool) × GhostStep P n → (E → Bool) × GhostStep P n := fun ⟨b, ζ⟩ ↦
      (fun e ↦ ζ k₀ (yOf e),
       fun l y ↦ if l = k₀ then if hy : y ∈ M then b (eOf y hy) else ζ l y else ζ l y)
    have hswap_id : ∀ x, swapFn (swapFn x) = x := fun ⟨b, ζ⟩ ↦ Prod.ext
      (funext fun e ↦ by simp [swapFn, hyOf_mem, he_yOf])
      (funext fun l ↦ funext fun y ↦ by
        by_cases hl : l = k₀
        · by_cases hy : y ∈ M <;> simp [swapFn, hl, hy, hy_eOf]
        · simp [swapFn, hl])
    let swap : (E → Bool) × GhostStep P n ≃ (E → Bool) × GhostStep P n :=
      ⟨swapFn, swapFn, hswap_id, hswap_id⟩
    have hk₀_type : k₀ = v₀.type := ad.chosenType_lt G₀ t ht
    have hweight : ∀ pr : (E → Bool) × GhostStep P n,
        wE (swap pr).1 * wZ (swap pr).2 = wE pr.1 * wZ pr.2 := fun ⟨b, ζ⟩ ↦ by
      let q : Fin P.m → P.Vertex n → ℝ := fun l y ↦ (clampedProb (P.c l y.type * p) : ℝ)
      have hwE_M : ∀ f : E → Bool, wE f = ∏ y ∈ M,
          if hy : y ∈ M then (if f (eOf y hy) then q k₀ y else 1 - q k₀ y) else 1 := fun f ↦ by
        refine Finset.prod_bij (fun (e : E) _ ↦ yOf e) (fun e _ ↦ hyOf_mem e)
          (fun e₁ _ e₂ _ heq ↦ Subtype.ext (by rw [← hyOf_eq e₁, ← hyOf_eq e₂, heq]))
          (fun y hy ↦ ⟨eOf y hy, Finset.mem_univ _, hy_eOf y hy⟩) (fun e _ ↦ ?_)
        simp only [hyOf_mem e, ↓reduceDIte, he_yOf e]
        simp [q, show P.edgeProb p n e.1 = clampedProb (P.c k₀ (yOf e).type * p) by
          rw [← hyOf_eq e, P.edgeProb_mk, hk₀_type]]
      have hwZ_eq : ∀ ζ' : GhostStep P n, wZ ζ' =
          (∏ l ∈ Finset.univ.erase k₀, ∏ y : P.Vertex n, if ζ' l y then q l y else 1 - q l y) *
          (∏ y ∈ M, if ζ' k₀ y then q k₀ y else 1 - q k₀ y) *
          (∏ y ∈ Finset.univ.filter (· ∉ M), if ζ' k₀ y then q k₀ y else 1 - q k₀ y) := fun ζ' ↦ by
        dsimp only [wZ]; rw [ghostStepMeasure_real_singleton, ← Finset.mul_prod_erase Finset.univ
          (fun l ↦ ∏ y : P.Vertex n, if ζ' l y then q l y else 1 - q l y) (Finset.mem_univ k₀),
          ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (P.Vertex n)) (· ∈ M)
            (f := fun y ↦ if ζ' k₀ y then q k₀ y else 1 - q k₀ y),
          show Finset.univ.filter (· ∈ M) = M from by ext y; simp]; ring
      rw [hwE_M, hwZ_eq, hwE_M, hwZ_eq]
      rw [show (∏ y ∈ M, if hy : y ∈ M then (if (swap (b, ζ)).1 (eOf y hy) then q k₀ y
              else 1 - q k₀ y) else 1) = ∏ y ∈ M, if ζ k₀ y then q k₀ y else 1 - q k₀ y from
          Finset.prod_congr rfl fun y hy ↦ by simp [swap, swapFn, hy, hy_eOf],
        show (∏ y ∈ M, if (swap (b, ζ)).2 k₀ y then q k₀ y else 1 - q k₀ y) = ∏ y ∈ M,
            if hy : y ∈ M then (if b (eOf y hy) then q k₀ y else 1 - q k₀ y) else 1 from
          Finset.prod_congr rfl fun y hy ↦ by simp [swap, swapFn, hy],
        show (∏ l ∈ Finset.univ.erase k₀, ∏ y : P.Vertex n, if (swap (b, ζ)).2 l y then q l y
              else 1 - q l y) = ∏ l ∈ Finset.univ.erase k₀, ∏ y : P.Vertex n,
            if ζ l y then q l y else 1 - q l y from
          Finset.prod_congr rfl fun l hl ↦ Finset.prod_congr rfl fun y _ ↦ by
            simp [swap, swapFn, (Finset.mem_erase.mp hl).1],
        show (∏ y ∈ Finset.univ.filter (· ∉ M), if (swap (b, ζ)).2 k₀ y then q k₀ y
              else 1 - q k₀ y) = ∏ y ∈ Finset.univ.filter (· ∉ M),
            if ζ k₀ y then q k₀ y else 1 - q k₀ y from
          Finset.prod_congr rfl fun y hy ↦ by
            simp [swap, swapFn, (Finset.mem_filter.mp hy).2]]; ring
    have hval : ∀ pr : (E → Bool) × GhostStep P n, varsFrom (swap pr).1 (swap pr).2 = pr.2 k₀ :=
      fun ⟨_, _⟩ ↦ by ext y; by_cases hy : y ∈ M <;> simp [varsFrom, swap, swapFn, hy, hy_eOf]
    rw [← Equiv.sum_comp swap.symm (fun pr ↦ wE pr.1 * (wZ pr.2 * (g₀ *
      Φ k₀ (varsFrom pr.1 pr.2))))]
    simp_rw [show ∀ pr : (E → Bool) × GhostStep P n, wE (swap.symm pr).1 * (wZ (swap.symm pr).2 *
          (g₀ * Φ k₀ (varsFrom (swap.symm pr).1 (swap.symm pr).2))) =
        wE pr.1 * (wZ pr.2 * (g₀ * Φ k₀ (pr.2 k₀))) from fun pr ↦ by
      have hw := hweight (swap.symm pr); simp only [Equiv.apply_symm_apply] at hw
      have hv : varsFrom (swap.symm pr).1 (swap.symm pr).2 = pr.2 k₀ := hval pr
      rw [← mul_assoc, ← hw, hv, mul_assoc]]
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [show ∑ b : E → Bool, wE b = 1 from by
        let gE : E → Bool → ℝ := fun e c ↦
          if c then (P.edgeProb p n e.1 : ℝ) else 1 - (P.edgeProb p n e.1 : ℝ)
        change ∑ b : E → Bool, ∏ e : E, gE e (b e) = 1
        rw [← Fintype.prod_sum gE]; exact Finset.prod_eq_one fun e _ ↦ by simp [gE],
      one_mul]; simp_rw [mul_left_comm (wZ _) g₀]; rw [← Finset.mul_sum]
    exact congrArg (g₀ * ·) (sum_ghostStep_eq_stepBernoulliExpectation P p k₀ (Φ k₀))
  · rw [setIntegral_congr_fun (Set.toFinite _).measurableSet fun G hG ↦ by
      have htr : exploreTraj cond mask G A₀ t = exploreTraj cond mask G₀ A₀ t :=
        congrFun (hG.trans hG₀.symm) (Fin.last t)
      have hge : ad.stopTime G ≤ t := not_lt.mp fun hlt ↦ ht (by
        rwa [ad.lt_stop_iff, ← htr, ← ad.lt_stop_iff])
      have hvars : ∀ ζ_t : GhostStep P n, ad.stepVars (G, fun s ↦ if hs : s < t then
          ζ_lt ⟨s, Finset.mem_range.mpr hs⟩ else ζ_t) t = ζ_t k₀ := fun ζ_t ↦ by
        ext y; rw [ad.stepVars_ge G _ t hge y, hk_fib G hG]; simp
      simp_rw [fun ζ_t ↦ hg_fib G ζ_t hG, hk_fib G hG, hvars, ← mul_assoc,
        mul_comm _ g₀, mul_assoc, ← Finset.mul_sum]
      exact congrArg (g₀ * ·) (sum_ghostStep_eq_stepBernoulliExpectation P p k₀ (Φ k₀)),
      setIntegral_const, smul_eq_mul]

/-- Conditional step-`t` expectation law for the upper exploration edge variables. -/
theorem integral_mul_upperStep (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (p : ℝ) (t : ℕ) {g : ExploreSample P n → ℝ}
    (hg : StronglyMeasurable[(upperFiltration P A₀ t)] g)
    (Φ : Fin P.m → (P.Vertex n → Bool) → ℝ) :
    ∫ ω, g ω * Φ (upperStepType ω.1 A₀ t) (upperEdgeVar ω.1 A₀ ω.2 t) ∂(exploreMeasure P p n) =
      ∫ ω, g ω * stepBernoulliExpectation P p (upperStepType ω.1 A₀ t)
        (Φ (upperStepType ω.1 A₀ t)) ∂(exploreMeasure P p n) :=
  integral_mul_exploreStep_ad (upperAdapter A₀) p t hg Φ

/-- Conditional step-`t` expectation law for the lower exploration edge variables. -/
theorem integral_mul_lowerStep (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (δ p : ℝ) (t : ℕ) {g : ExploreSample P n → ℝ}
    (hg : StronglyMeasurable[(lowerFiltration P A₀ δ t)] g)
    (Φ : Fin P.m → (P.Vertex n → Bool) → ℝ) :
    ∫ ω, g ω * Φ (lowerStepType ω.1 A₀ δ t) (lowerStepVars P A₀ δ ω t) ∂(exploreMeasure P p n) =
      ∫ ω, g ω * stepBernoulliExpectation P p (lowerStepType ω.1 A₀ δ t)
        (Φ (lowerStepType ω.1 A₀ δ t)) ∂(exploreMeasure P p n) :=
  integral_mul_exploreStep_ad (lowerAdapter A₀ δ) p t hg Φ

end

end ConditionalLaws

end Papers.arxiv_2411_02898
