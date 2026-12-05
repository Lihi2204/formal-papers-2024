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

public import Papers.arxiv_2411_02898.ExplorationLaw

import Mathlib.Probability.Process.Stopping

/-!
# Martingale Steps, Stopped MGF Bounds, and Tail Bounds for Exploration Walks

This module proves the supermartingale property, optional-stopping survival bounds, tower MGF
exponential tail bounds, and ghost-birth discrepancy estimates for `upperWalk` and `lowerWalk`:

* `upperMartingale_step_le`: exact supermartingale step inequality for `upperMartingale`.
* `integral_mul_exp_uDotS_succ_le_of_nonneg`, `integral_mul_exp_uDotS_succ_le_of_nonpos`:
  one-step conditional MGF bounds for `uDotS`.
* `integral_mul_exp_uDotW_succ_le_of_nonneg`, `integral_mul_exp_uDotW_succ_le_of_nonpos`:
  one-step conditional MGF bounds for `uDotW`.
* `prob_upperStopTime_ge_le`, `prob_lowerWalk_hitZero_le`: stopped exponential tail bounds.
* `prob_uDotS_add_upperITerm_ge_le`, `prob_uDotS_sub_init_le_le`,
  `prob_uDotW_add_lowerITerm_ge_le`, `prob_uDotW_sub_init_le_and_le_stop_le`: tower-property
  exponential tail bounds for both walks (proved directly via conditional MGF bounds rather than
  independent Hoeffding bounds on adaptive `I_t` steps).
* `prob_not_uDotS_add_upperITerm_and_hasUpperGhostBirth_le`: ghost-birth discrepancy bound.

## Source correspondence

Corresponds to `MultiGraph.tex` (`arXiv:2411.02898`) Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal NNReal Topology

/-! ### 3. Stopped MGF Bounds, Martingale Tails, and Ghost-Birth Bounds -/

section StoppedMGFTails

section
variable {P : GraphModelParams} {n : ℕ}

/-- Initial Perron-weighted walk projection on `A₀`. -/
theorem uDotVec_init_eq (A₀ : Finset (P.Vertex n)) (st : ℕ → Fin P.m)
    (off : ℕ → Fin P.m → ℤ) :
    uDotVec P (walkFromOffspring A₀ st off 0) =
      ∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ) := by
  rw [uDotVec_def]; simp

/-- Monotonicity of `exploreFiltration cond mask A₀`. -/
theorem exploreFiltration_mono {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    {s t : ℕ} (hst : s ≤ t) :
    exploreFiltration cond mask A₀ s ≤ exploreFiltration cond mask A₀ t := fun _ hS ↦ by
  obtain ⟨T, -, rfl⟩ := hS
  refine ⟨(fun h ↦ (fun i ↦ h.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hst)⟩,
    fun i ↦ h.2 ⟨i.1, lt_of_lt_of_le i.2 hst⟩)) ⁻¹' T, trivial, ?_⟩
  ext ω; rfl

/-- Events measurable at time `t` of `exploreFiltration` are determined by `exploreHist ... t`. -/
theorem measurableSet_exploreHist_le {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    {t : ℕ} {S : Set (ExploreSample P n)}
    (hS : MeasurableSet[(exploreFiltration cond mask A₀ t)] S) :
    ∀ ω₁ ω₂, exploreHist cond mask A₀ t ω₁ = exploreHist cond mask A₀ t ω₂ → (ω₁ ∈ S ↔ ω₂ ∈ S) :=
  fun _ _ h ↦ by obtain ⟨T, -, rfl⟩ := hS; simp only [Set.mem_preimage, h]

/-- Exact supermartingale step property (`uS increment`):
when `0 ≤ p`, `upperMartingale P A₀ p` is a supermartingale for `upperFiltration P A₀`. -/
theorem upperMartingale_step_le (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    {p : ℝ} (hp : 0 ≤ p) (t : ℕ) {g : ExploreSample P n → ℝ}
    (hg : StronglyMeasurable[(upperFiltration P A₀ t)] g) (hg0 : ∀ ω, 0 ≤ g ω) :
    ∫ ω, g ω * upperMartingale P A₀ p ω (t + 1) ∂(exploreMeasure P p n) ≤
      ∫ ω, g ω * upperMartingale P A₀ p ω t ∂(exploreMeasure P p n) := by
  have hint0 := integrable_of_exploreFiltration
    ((hg.mul (upperMartingale_adapted P A₀ p t)).mono (exploreFiltration_mono t.le_succ)) p
  have hint1 := integrable_of_exploreFiltration
    ((hg.mono (exploreFiltration_mono t.le_succ)).mul (upperMartingale_adapted P A₀ p (t + 1))) p
  have hdiff : ∀ ω, upperMartingale P A₀ p ω (t + 1) - upperMartingale P A₀ p ω t =
      (∑ y : P.Vertex n, if upperEdgeVar ω.1 A₀ ω.2 t y then P.perronVec y.type else 0) -
        (n : ℝ) * p * P.perronRoot * P.perronVec (upperStepType ω.1 A₀ t) := fun ω ↦ by
    have hstep := uDotVec_walk_step (fun s ↦ upperStepType ω.1 A₀ s)
      (upperOffspring P A₀ ω) A₀ t
    have hsum_off : uDotVec P (upperOffspring P A₀ ω t) =
        ∑ y : P.Vertex n, if upperEdgeVar ω.1 A₀ ω.2 t y then P.perronVec y.type else 0 := by
      rw [uDotVec_def, sum_vertex_by_type P n Finset.univ]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [upperOffspring_def, Finset.univ_inter]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [(P.mem_typeSet_iff n l y).mp hy]; by_cases h : upperEdgeVar ω.1 A₀ ω.2 t y <;> simp [h]
    rw [uDotVec_def] at hsum_off
    rw [upperMartingale_def, upperMartingale_def, uDotS_def, uDotS_def]
    change (uDotVec P (walkFromOffspring A₀ (fun s ↦ upperStepType ω.1 A₀ s)
        (upperOffspring P A₀ ω) (t + 1)) - ∑ i ∈ Finset.range (t + 1),
        ((n : ℝ) * p * P.perronRoot - 1) * P.perronVec (upperStepType ω.1 A₀ i)) -
      (uDotVec P (walkFromOffspring A₀ (fun s ↦ upperStepType ω.1 A₀ s)
        (upperOffspring P A₀ ω) t) - ∑ i ∈ Finset.range t,
        ((n : ℝ) * p * P.perronRoot - 1) * P.perronVec (upperStepType ω.1 A₀ i)) = _
    rw [Finset.sum_range_succ]; linarith
  suffices h : ∫ ω, g ω * (upperMartingale P A₀ p ω (t + 1) - upperMartingale P A₀ p ω t)
      ∂(exploreMeasure P p n) ≤ 0 by
    have hsub := integral_sub hint1 hint0
    have heq : (∫ a, (g * (fun t ω ↦ upperMartingale P A₀ p ω t) (t + 1)) a -
          (g * (fun t ω ↦ upperMartingale P A₀ p ω t) t) a ∂(exploreMeasure P p n)) =
        ∫ ω, g ω * (upperMartingale P A₀ p ω (t + 1) -
          upperMartingale P A₀ p ω t) ∂(exploreMeasure P p n) :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp [Pi.mul_apply]; ring)
    rw [heq] at hsub; dsimp [Pi.mul_apply] at hsub; linarith
  simp_rw [hdiff, mul_sub]
  have h1 := integral_mul_upperStep P A₀ p t hg
    (fun _ b ↦ ∑ y : P.Vertex n, if b y then P.perronVec y.type else 0)
  simp only [stepBernoulliExpectation_sum_indicator] at h1
  have hint_a : Integrable (fun ω ↦ g ω * ∑ y : P.Vertex n,
      if upperEdgeVar ω.1 A₀ ω.2 t y then P.perronVec y.type else 0) (exploreMeasure P p n) :=
    integrable_of_restrict_range (t + 1) (fun ω₁ ω₂ hG hζ ↦ by
      rcases ω₁ with ⟨G₁, ζ₁⟩; rcases ω₂ with ⟨G₂, ζ₂⟩; dsimp at hG hζ; subst hG
      have hhist := exploreHist_eq_of_restrict (cond := upperCond) (mask := id) (A₀ := A₀)
        (ω₁ := (G₁, ζ₁)) (ω₂ := (G₁, ζ₂)) t.le_succ rfl hζ
      have hζt : ζ₁ t = ζ₂ t := congrFun hζ ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩
      have hvar : upperEdgeVar G₁ A₀ ζ₁ t = upperEdgeVar G₁ A₀ ζ₂ t :=
        upperEdgeVar_congr_ghost G₁ A₀ hζt
      dsimp only; rw [eq_of_measurable_comap hg.measurable hhist, hvar]) p
  have hint_b : Integrable (fun ω ↦ g ω * ((n : ℝ) * p * P.perronRoot *
      P.perronVec (upperStepType ω.1 A₀ t))) (exploreMeasure P p n) :=
    integrable_of_exploreFiltration (hg.mul ((measurable_of_comap_explore fun _ _ h ↦ by
      rw [upperStepType_eq_of_exploreHist h le_rfl]).stronglyMeasurable)) p
  rw [integral_sub hint_a hint_b, h1]
  have h1' : Integrable (fun ω ↦ g ω * ∑ y : P.Vertex n,
      (clampedProb (P.c (upperStepType ω.1 A₀ t) y.type * p) : ℝ) * P.perronVec y.type)
      (exploreMeasure P p n) :=
    integrable_of_exploreFiltration (hg.mul ((measurable_of_comap_explore fun _ _ h ↦ by
      rw [upperStepType_eq_of_exploreHist h le_rfl]).stronglyMeasurable)) p
  refine sub_nonpos.mpr (integral_mono h1' hint_b fun ω ↦ mul_le_mul_of_nonneg_left ?_ (hg0 ω))
  set k := upperStepType ω.1 A₀ t
  have hsum : ∑ l : Fin P.m, P.c k l * P.a l * P.perronVec l = P.perronRoot * P.perronVec k := by
    simpa [Matrix.mulVec, dotProduct, P.lambdaMatrix_apply, mul_comm, mul_left_comm, mul_assoc]
      using congrFun P.lambdaMatrix_mulVec_perronVec k
  calc ∑ y : P.Vertex n, (clampedProb (P.c k y.type * p) : ℝ) * P.perronVec y.type
      ≤ ∑ y : P.Vertex n, (P.c k y.type * p) * P.perronVec y.type :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
          (clampedProb_coe_le (mul_nonneg (P.hc_nonneg k y.type) hp)) (P.perronVec_nonneg y.type)
    _ = ∑ l : Fin P.m, (P.typeCard n l : ℝ) * ((P.c k l * p) * P.perronVec l) := by
        rw [sum_vertex_by_type P n Finset.univ]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.univ_inter, Finset.sum_congr rfl fun y hy ↦ by
          rw [(P.mem_typeSet_iff n l y).mp hy], Finset.sum_const, P.card_typeSet, nsmul_eq_mul]
    _ ≤ ∑ l : Fin P.m, (P.a l * (n : ℝ)) * ((P.c k l * p) * P.perronVec l) :=
        Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (by
          rw [P.typeCard_def]; exact Nat.floor_le (mul_nonneg (P.ha l).le (Nat.cast_nonneg n)))
          (mul_nonneg (mul_nonneg (P.hc_nonneg k l) hp) (P.perronVec_nonneg l))
    _ = (n : ℝ) * p * P.perronRoot * P.perronVec k := by
        rw [show (∑ l : Fin P.m, (P.a l * (n : ℝ)) * ((P.c k l * p) * P.perronVec l)) =
            (n : ℝ) * p * ∑ l : Fin P.m, P.c k l * P.a l * P.perronVec l from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring, hsum]; ring

/-- Generic one-step exponential MGF bound for a walk driven by an `ExploreAdapter`. -/
theorem integral_mul_exp_walk_step_ad_le {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) (p : ℝ) (t : ℕ)
    (W : ExploreSample P n → ℕ → Fin P.m → ℤ)
    (hW_sm : ∀ ω₁ ω₂, exploreHist cond mask A₀ t ω₁ = exploreHist cond mask A₀ t ω₂ →
      W ω₁ t = W ω₂ t)
    (S : ExploreSample P n → Finset (P.Vertex n))
    (hS_sm : ∀ ω₁ ω₂, exploreHist cond mask A₀ t ω₁ = exploreHist cond mask A₀ t ω₂ → S ω₁ = S ω₂)
    (hW_step : ∀ ω l, W ω (t + 1) l = W ω t l +
      ((S ω ∩ P.typeSet n l).sum fun y ↦ if ad.stepVars ω t y then (1 : ℤ) else 0) -
      if l = ad.chosenType ω.1 t then (1 : ℤ) else 0)
    {θ : ℝ} {B : Fin P.m → ℝ} {g : ExploreSample P n → ℝ}
    (hg : StronglyMeasurable[(exploreFiltration cond mask A₀ t)] g) (hg0 : ∀ ω, 0 ≤ g ω)
    (hB : ∀ ω, g ω ≠ 0 → stepBernoulliExpectation P p (ad.chosenType ω.1 t)
      (fun b ↦ Real.exp (θ * ((∑ l : Fin P.m, P.perronVec l *
        ((S ω ∩ P.typeSet n l).sum fun y ↦ if b y then (1 : ℝ) else 0)) -
        P.perronVec (ad.chosenType ω.1 t)))) ≤ B (ad.chosenType ω.1 t)) :
    ∫ ω, g ω * Real.exp (θ * uDotVec P (W ω (t + 1))) ∂(exploreMeasure P p n) ≤
      ∫ ω, (g ω * B (ad.chosenType ω.1 t)) *
        Real.exp (θ * uDotVec P (W ω t)) ∂(exploreMeasure P p n) := by
  classical
  let Φ : Finset (P.Vertex n) → Fin P.m → (P.Vertex n → Bool) → ℝ := fun S₀ k b ↦ Real.exp (θ *
    ((∑ l : Fin P.m, P.perronVec l * ((S₀ ∩ P.typeSet n l).sum fun y ↦ if b y then (1 : ℝ) else 0))
      - P.perronVec k))
  let gS : Finset (P.Vertex n) → ExploreSample P n → ℝ := fun S₀ ω ↦
    if S ω = S₀ then g ω * Real.exp (θ * uDotVec P (W ω t)) else 0
  have hgS_sm : ∀ S₀,
      StronglyMeasurable[(exploreFiltration cond mask A₀ t)] (gS S₀) := fun S₀ ↦
    (measurable_of_comap_explore fun ω₁ ω₂ h ↦ by
      simp [gS, hS_sm ω₁ ω₂ h, hW_sm ω₁ ω₂ h,
        eq_of_measurable_comap hg.measurable h]).stronglyMeasurable
  have hsum_lhs : ∀ ω, g ω * Real.exp (θ * uDotVec P (W ω (t + 1))) =
      ∑ S₀ : Finset (P.Vertex n), gS S₀ ω * Φ S₀ (ad.chosenType ω.1 t) (ad.stepVars ω t) := by
    intro ω
    have hdiff : uDotVec P (W ω (t + 1)) = uDotVec P (W ω t) +
        ((∑ l : Fin P.m, P.perronVec l * ((S ω ∩ P.typeSet n l).sum fun y ↦
          if ad.stepVars ω t y then (1 : ℝ) else 0)) - P.perronVec (ad.chosenType ω.1 t)) := by
      simp only [uDotVec_def]
      have h1 : ∀ l : Fin P.m, (W ω (t + 1) l : ℝ) = (W ω t l : ℝ) +
          ((S ω ∩ P.typeSet n l).sum fun y ↦ if ad.stepVars ω t y then (1 : ℝ) else 0) -
          if l = ad.chosenType ω.1 t then (1 : ℝ) else 0 := fun l ↦ by
        have hs := congrArg (Int.cast (R := ℝ)) (hW_step ω l)
        push_cast [Finset.sum_ite] at hs ⊢; simpa using hs
      simp_rw [h1, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [Finset.sum_eq_single (S ω) (fun S₀ _ hne ↦ by simp [gS, hne.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [gS, Φ, hdiff, mul_add, Real.exp_add]; ring
  have hsum_rhs : ∀ ω, (g ω * B (ad.chosenType ω.1 t)) * Real.exp (θ * uDotVec P (W ω t)) =
      ∑ S₀ : Finset (P.Vertex n), gS S₀ ω * B (ad.chosenType ω.1 t) := fun ω ↦ by
    rw [Finset.sum_eq_single (S ω) (fun S₀ _ hne ↦ by simp [gS, hne.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [gS]; ring
  have hintL : ∀ S₀, Integrable (fun ω ↦ gS S₀ ω *
      Φ S₀ (ad.chosenType ω.1 t) (ad.stepVars ω t)) (exploreMeasure P p n) := fun S₀ ↦
    integrable_of_restrict_range (t + 1) (fun ω₁ ω₂ hG hζ ↦ by
      have hhist := exploreHist_eq_of_restrict (cond := cond) (mask := mask) (A₀ := A₀)
        t.le_succ hG hζ
      have hvars : ad.stepVars ω₁ t = ad.stepVars ω₂ t := by
        have hζt : ω₁.2 t = ω₂.2 t := congrFun hζ ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩
        ext y; by_cases hlt : t < ad.stopTime ω₁.1
        · rw [← Prod.eta ω₁, ← Prod.eta ω₂, ad.stepVars_lt ω₁.1 ω₁.2 t hlt y,
            ad.stepVars_lt ω₂.1 ω₂.2 t (hG ▸ hlt) y]; simp [hG, hζt]
        · rw [← Prod.eta ω₁, ← Prod.eta ω₂, ad.stepVars_ge ω₁.1 ω₁.2 t (not_lt.mp hlt) y,
            ad.stepVars_ge ω₂.1 ω₂.2 t (hG ▸ not_lt.mp hlt) y]; simp [hG, hζt]
      rw [eq_of_measurable_comap (hgS_sm S₀).measurable hhist,
        ad.chosenType_eq ω₁.1 ω₂.1 t (by simp [hG]), hvars]) p
  have hint_t : ∀ S₀ (Ψ : Fin P.m → ℝ), Integrable (fun ω ↦ gS S₀ ω * Ψ (ad.chosenType ω.1 t))
      (exploreMeasure P p n) := fun S₀ Ψ ↦
    integrable_of_exploreFiltration ((hgS_sm S₀).mul ((measurable_of_comap_explore fun _ _ h ↦ by
      rw [ad.chosenType_eq _ _ t
        (congrFun (congrArg Prod.fst h) (Fin.last t))]).stronglyMeasurable)) p
  simp_rw [hsum_lhs, hsum_rhs]
  rw [integral_finsetSum _ fun S₀ _ ↦ hintL S₀, integral_finsetSum _ fun S₀ _ ↦ hint_t S₀ B]
  refine Finset.sum_le_sum fun S₀ _ ↦ ?_
  rw [integral_mul_exploreStep_ad ad p t (hgS_sm S₀) (Φ S₀)]
  refine integral_mono (hint_t S₀ (fun k ↦ stepBernoulliExpectation P p k (Φ S₀ k)))
    (hint_t S₀ B) fun ω ↦ ?_
  by_cases hS : S ω = S₀
  · by_cases hgz : g ω = 0
    · simp [gS, hgz]
    · exact mul_le_mul_of_nonneg_left (hS ▸ hB ω hgz) (by
        simp only [gS, hS, ↓reduceIte]; exact mul_nonneg (hg0 ω) (Real.exp_pos _).le)
  · simp [gS, hS]

private lemma upperStep_eq_walk {A₀ : Finset (P.Vertex n)} (ω : ExploreSample P n) (t : ℕ)
    (l : Fin P.m) :
    upperWalk P A₀ ω (t + 1) l = upperWalk P A₀ ω t l +
      ((Finset.univ ∩ P.typeSet n l).sum fun y ↦
        if upperEdgeVar ω.1 A₀ ω.2 t y then (1 : ℤ) else 0) -
      if l = upperStepType ω.1 A₀ t then (1 : ℤ) else 0 := by
  rw [upperWalk_def, walkFromOffspring_succ, ← upperWalk_def]; simp [upperOffspring_def]

private lemma lowerStep_eq_walk {A₀ : Finset (P.Vertex n)} (δ : ℝ) (ω : ExploreSample P n)
    (t : ℕ) (l : Fin P.m) :
    lowerWalk P A₀ δ ω (t + 1) l = lowerWalk P A₀ δ ω t l +
      ((lowerTargetSet P ω.1 A₀ δ t ∩ P.typeSet n l).sum fun y ↦
        if lowerStepVars P A₀ δ ω t y then (1 : ℤ) else 0) -
      if l = lowerStepType ω.1 A₀ δ t then (1 : ℤ) else 0 := by
  rw [lowerWalk_def, walkFromOffspring_succ, lowerOffspring_def]
  congr 2; refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [lowerStepVars_def, ite_eq_left (Finset.mem_inter.mp hy).1]

private lemma lowerTargetSet_eq_of_exploreHist {A₀ : Finset (P.Vertex n)} {δ : ℝ} {t : ℕ}
    {ω₁ ω₂ : ExploreSample P n}
    (h : exploreHist (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) A₀ t ω₁ =
      exploreHist (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) A₀ t ω₂) :
    lowerTargetSet P ω₁.1 A₀ δ t = lowerTargetSet P ω₂.1 A₀ δ t := by
  have htr : lowerExplore ω₁.1 A₀ δ t = lowerExplore ω₂.1 A₀ δ t :=
    congrFun (congrArg Prod.fst h) (Fin.last t)
  have hlt : t < lowerStopTime ω₁.1 A₀ δ ↔ t < lowerStopTime ω₂.1 A₀ δ := by
    rw [lt_lowerStopTime_iff, lt_lowerStopTime_iff]
    change canContinueLowerState P n δ (lowerExplore ω₁.1 A₀ δ t) = true ↔
      canContinueLowerState P n δ (lowerExplore ω₂.1 A₀ δ t) = true
    rw [htr]
  rw [lowerTargetSet_def, lowerTargetSet_def]; simp only [hlt, lowerUnexplored_def, htr]

/-- Uniform bound on a step-type factor `B (ad.chosenType ω.1 s) ≤ C` in the walk MGF integral. -/
theorem integral_mul_B_le_const {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) (s : ℕ) {B : Fin P.m → ℝ} {C : ℝ}
    (hBC : ∀ k, B k ≤ C) {W : ExploreSample P n → ℕ → Fin P.m → ℤ}
    (hW_sm : ∀ ω₁ ω₂, exploreHist cond mask A₀ s ω₁ = exploreHist cond mask A₀ s ω₂ →
      W ω₁ s = W ω₂ s)
    {g : ExploreSample P n → ℝ} (hg : StronglyMeasurable[(exploreFiltration cond mask A₀ s)] g)
    (hg0 : ∀ ω, 0 ≤ g ω) (θ pr : ℝ) :
    ∫ ω, (g ω * B (ad.chosenType ω.1 s)) * Real.exp (θ * uDotVec P (W ω s))
        ∂(exploreMeasure P pr n) ≤
      C * ∫ ω, g ω * Real.exp (θ * uDotVec P (W ω s)) ∂(exploreMeasure P pr n) := by
  rw [← integral_const_mul C]
  refine integral_mono (integrable_of_exploreFiltration ((hg.mul ((measurable_of_comap_explore
    fun _ _ h ↦ congrArg B <| ad.chosenType_eq _ _ s (congrFun (congrArg Prod.fst h)
      (Fin.last s))).stronglyMeasurable)).mul ((measurable_of_comap_explore fun _ _ h ↦ by
      rw [hW_sm _ _ h]).stronglyMeasurable)) pr)
    ((integrable_of_exploreFiltration (hg.mul ((measurable_of_comap_explore fun _ _ h ↦ by
      rw [hW_sm _ _ h]).stronglyMeasurable)) pr).const_mul C) fun ω ↦ by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hBC (ad.chosenType ω.1 s)) (hg0 ω))
      (Real.exp_pos (θ * uDotVec P (W ω s))).le
    exact hm.trans_eq (by ring)

theorem integral_mul_exp_uDotS_succ_le_of_nonneg (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) {p θ C : ℝ} (hp : 0 ≤ p) (hθ : 0 ≤ θ) (t : ℕ)
    {g : ExploreSample P n → ℝ} (hg : StronglyMeasurable[(upperFiltration P A₀ t)] g)
    (hg0 : ∀ ω, 0 ≤ g ω)
    (hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * (-θ + (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) ≤ C) :
    ∫ ω, g ω * Real.exp (θ * uDotS P A₀ ω (t + 1)) ∂(exploreMeasure P p n) ≤
      C * ∫ ω, g ω * Real.exp (θ * uDotS P A₀ ω t) ∂(exploreMeasure P p n) :=
  (integral_mul_exp_walk_step_ad_le (upperAdapter A₀) p t (upperWalk P A₀)
    (fun _ _ h ↦ upperWalk_eq_of_exploreHist h t le_rfl) (fun _ ↦ Finset.univ) (fun _ _ _ ↦ rfl)
    (fun ω l ↦ upperStep_eq_walk ω t l) hg hg0 (fun ω _ ↦ stepBernoulliExpectation_exp_le_of_nonneg
      P hp (upperStepType ω.1 A₀ t) Finset.univ hθ) (B := fun k ↦ Real.exp
      (P.perronVec k * (-θ + (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))))).trans
    (integral_mul_B_le_const (upperAdapter A₀) t hC
      (fun _ _ h ↦ upperWalk_eq_of_exploreHist h t le_rfl) hg hg0 θ p)

theorem integral_mul_exp_uDotS_succ_le_of_nonpos (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) {p r θ C : ℝ} (hp : 0 ≤ p) (hp1 : ∀ k l, P.c k l * p ≤ 1)
    (hr : ∀ l : Fin P.m, r * (P.a l * (n : ℝ)) ≤ (P.typeCard n l : ℝ)) (hθ : θ ≤ 0) (t : ℕ)
    {g : ExploreSample P n → ℝ} (hg : StronglyMeasurable[(upperFiltration P A₀ t)] g)
    (hg0 : ∀ ω, 0 ≤ g ω)
    (hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) ≤ C) :
    ∫ ω, g ω * Real.exp (θ * uDotS P A₀ ω (t + 1)) ∂(exploreMeasure P p n) ≤
      C * ∫ ω, g ω * Real.exp (θ * uDotS P A₀ ω t) ∂(exploreMeasure P p n) :=
  (integral_mul_exp_walk_step_ad_le (upperAdapter A₀) p t (upperWalk P A₀)
    (fun _ _ h ↦ upperWalk_eq_of_exploreHist h t le_rfl) (fun _ ↦ Finset.univ) (fun _ _ _ ↦ rfl)
    (fun ω l ↦ upperStep_eq_walk ω t l) hg hg0 (fun ω _ ↦ stepBernoulliExpectation_exp_le_of_nonpos
      P hp hp1 (upperStepType ω.1 A₀ t) Finset.univ
      (fun l ↦ by simpa [Finset.univ_inter, P.card_typeSet] using hr l) hθ)
    (B := fun k ↦ Real.exp
      (P.perronVec k * (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))))).trans
    (integral_mul_B_le_const (upperAdapter A₀) t hC
      (fun _ _ h ↦ upperWalk_eq_of_exploreHist h t le_rfl) hg hg0 θ p)

theorem integral_mul_exp_uDotW_succ_le_of_nonneg (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) {δ p θ C : ℝ} (hp : 0 ≤ p) (hθ : 0 ≤ θ) (t : ℕ)
    {g : ExploreSample P n → ℝ} (hg : StronglyMeasurable[(lowerFiltration P A₀ δ t)] g)
    (hg0 : ∀ ω, 0 ≤ g ω)
    (hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * (-θ + (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) ≤ C) :
    ∫ ω, g ω * Real.exp (θ * uDotW P A₀ δ ω (t + 1)) ∂(exploreMeasure P p n) ≤
      C * ∫ ω, g ω * Real.exp (θ * uDotW P A₀ δ ω t) ∂(exploreMeasure P p n) :=
  (integral_mul_exp_walk_step_ad_le (lowerAdapter A₀ δ) p t (lowerWalk P A₀ δ)
    (fun _ _ h ↦ lowerWalk_eq_of_exploreHist h t le_rfl)
    (fun ω ↦ lowerTargetSet P ω.1 A₀ δ t) (fun _ _ h ↦ lowerTargetSet_eq_of_exploreHist h)
    (fun ω l ↦ lowerStep_eq_walk δ ω t l) hg hg0 (fun ω _ ↦
      stepBernoulliExpectation_exp_le_of_nonneg P hp (lowerStepType ω.1 A₀ δ t)
        (lowerTargetSet P ω.1 A₀ δ t) hθ)
    (B := fun k ↦ Real.exp
      (P.perronVec k * (-θ + (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))))).trans
    (integral_mul_B_le_const (lowerAdapter A₀ δ) t hC
      (fun _ _ h ↦ lowerWalk_eq_of_exploreHist h t le_rfl) hg hg0 θ p)

theorem integral_mul_exp_uDotW_succ_le_of_nonpos (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) {δ p r θ C : ℝ} (hp : 0 ≤ p) (hp1 : ∀ k l, P.c k l * p ≤ 1)
    (hr : ∀ l : Fin P.m, r * (P.a l * (n : ℝ)) ≤ (lowerCutoff P n δ l : ℝ)) (hθ : θ ≤ 0) (t : ℕ)
    {g : ExploreSample P n → ℝ} (hg : StronglyMeasurable[(lowerFiltration P A₀ δ t)] g)
    (hg0 : ∀ ω, 0 ≤ g ω) (hg_lt : ∀ ω, g ω ≠ 0 → t < lowerStopTime ω.1 A₀ δ)
    (hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) ≤ C) :
    ∫ ω, g ω * Real.exp (θ * uDotW P A₀ δ ω (t + 1)) ∂(exploreMeasure P p n) ≤
      C * ∫ ω, g ω * Real.exp (θ * uDotW P A₀ δ ω t) ∂(exploreMeasure P p n) :=
  (integral_mul_exp_walk_step_ad_le (lowerAdapter A₀ δ) p t (lowerWalk P A₀ δ)
    (fun _ _ h ↦ lowerWalk_eq_of_exploreHist h t le_rfl)
    (fun ω ↦ lowerTargetSet P ω.1 A₀ δ t) (fun _ _ h ↦ lowerTargetSet_eq_of_exploreHist h)
    (fun ω l ↦ lowerStep_eq_walk δ ω t l) hg hg0 (fun ω hgz ↦ by
      have ht := hg_lt ω hgz
      refine stepBernoulliExpectation_exp_le_of_nonpos P hp hp1 (lowerStepType ω.1 A₀ δ t)
        (lowerTargetSet P ω.1 A₀ δ t) (fun l ↦ ?_) hθ
      have hle := ((canContinueLower_eq_true_iff ω.1 A₀ δ t).mp
        ((lt_lowerStopTime_iff ω.1 A₀ δ t).mp ht)).2 l
      rw [show (lowerTargetSet P ω.1 A₀ δ t ∩ P.typeSet n l).card = lowerCutoff P n δ l from by
        rw [lowerTargetSet_of_lt P ht, lowerSubsetDelta_inter_typeSet]
        exact card_lowerSubsetDeltaType hle]
      exact hr l) (B := fun k ↦ Real.exp
      (P.perronVec k * (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))))).trans
    (integral_mul_B_le_const (lowerAdapter A₀ δ) t hC
      (fun _ _ h ↦ lowerWalk_eq_of_exploreHist h t le_rfl) hg hg0 θ p)

/-- Generic stopped exponential supermartingale expectation inequality for `exploreFiltration`. -/
theorem stopped_exp_integral_le {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (p C : ℝ) (hC : 0 < C) (X : ExploreSample P n → ℕ → ℝ)
    (hX_ad : StronglyAdapted (exploreFiltration cond mask A₀) (fun t ω ↦ X ω t))
    (τ : ExploreSample P n → ℕ)
    (hτ : IsStoppingTime (exploreFiltration cond mask A₀) (fun ω ↦ (τ ω : ℕ∞)))
    (hstep : ∀ t g, StronglyMeasurable[(exploreFiltration cond mask A₀ t)] g →
      (∀ ω, 0 ≤ g ω) → (∀ ω, g ω ≠ 0 → t < τ ω) →
      ∫ ω, g ω * X ω (t + 1) ∂(exploreMeasure P p n) ≤
        C * ∫ ω, g ω * X ω t ∂(exploreMeasure P p n)) (N : ℕ) :
    ∫ ω, C ^ (-(Nat.cast (min (τ ω) N) : ℤ)) * X ω (min (τ ω) N) ∂(exploreMeasure P p n) ≤
      ∫ ω, X ω 0 ∂(exploreMeasure P p n) := by
  let Y : ℕ → ExploreSample P n → ℝ := fun k ω ↦
    C ^ (-(Nat.cast (min (τ ω) k) : ℤ)) * X ω (min (τ ω) k)
  have hY_sm : ∀ k, StronglyMeasurable[(exploreFiltration cond mask A₀ k)] (Y k) := fun k ↦
    (measurable_of_comap_explore fun ω₁ ω₂ h ↦ by
      have hm_eq : min (τ ω₁) k = min (τ ω₂) k := by
        have hle : ∀ j ≤ k, τ ω₁ ≤ j ↔ τ ω₂ ≤ j := fun j hj ↦ by
          have h' := measurableSet_exploreHist_le (exploreFiltration_mono hj _ (hτ j)) ω₁ ω₂ h
          change (τ ω₁ : ℕ∞) ≤ j ↔ (τ ω₂ : ℕ∞) ≤ j at h'
          exact_mod_cast h'
        rcases le_total (τ ω₁) k with h1 | h1
        · have h2 := (hle (τ ω₁) h1).mp le_rfl
          have h1' := (hle (τ ω₂) (h2.trans h1)).mpr le_rfl
          simp [le_antisymm h1' h2]
        · have h2 : k ≤ τ ω₂ := by
            by_contra hk; have := (hle (τ ω₂) (not_le.mp hk).le).mpr le_rfl; omega
          simp [min_eq_right h1, min_eq_right h2]
      have hX_eq : X ω₁ (min (τ ω₁) k) = X ω₂ (min (τ ω₁) k) := eq_of_measurable_comap
        ((hX_ad (min (τ ω₁) k)).mono (exploreFiltration_mono (min_le_right _ _)) |>.measurable) h
      dsimp only [Y]; rw [← hm_eq, hX_eq]).stronglyMeasurable
  have hdec : ∀ k, ∫ ω, Y (k + 1) ω ∂(exploreMeasure P p n) ≤
      ∫ ω, Y k ω ∂(exploreMeasure P p n) := fun k ↦ by
    let g : ExploreSample P n → ℝ := fun ω ↦ if k < τ ω then C ^ (-(k + 1 : ℤ)) else 0
    let r : ExploreSample P n → ℝ := fun ω ↦ if τ ω ≤ k then Y k ω else 0
    have hgt : MeasurableSet[(exploreFiltration cond mask A₀ k)] {ω | k < τ ω} := by
      rw [show {ω | k < τ ω} = {ω | (τ ω : ℕ∞) ≤ k}ᶜ from by ext ω; simp [Nat.cast_le]]
      exact (hτ k).compl
    have hg_sm : StronglyMeasurable[(exploreFiltration cond mask A₀ k)] g :=
      (measurable_of_comap_explore fun ω₁ ω₂ h ↦ by
        simp only [g]
        exact if_congr (by simpa [Set.mem_ofPred_eq] using
          measurableSet_exploreHist_le hgt ω₁ ω₂ h) rfl rfl).stronglyMeasurable
    have hr_sm : StronglyMeasurable[(exploreFiltration cond mask A₀ k)] r :=
      (measurable_of_comap_explore fun ω₁ ω₂ h ↦ by
        have hiff : τ ω₁ ≤ k ↔ τ ω₂ ≤ k := by
          have h' := measurableSet_exploreHist_le (hτ k) ω₁ ω₂ h
          change (τ ω₁ : ℕ∞) ≤ k ↔ (τ ω₂ : ℕ∞) ≤ k at h'
          exact_mod_cast h'
        simp [r, hiff, eq_of_measurable_comap (hY_sm k).measurable h]).stronglyMeasurable
    have hg0 : ∀ ω, 0 ≤ g ω := fun ω ↦ by
      dsimp only [g]; split_ifs
      · exact (zpow_pos hC _).le
      · exact le_rfl
    have hg_lt : ∀ ω, g ω ≠ 0 → k < τ ω := fun ω hne ↦ by
      by_contra hnot; simp [g, hnot] at hne
    have hY1 : ∀ ω, Y (k + 1) ω = r ω + g ω * X ω (k + 1) := fun ω ↦ by
      by_cases h : k < τ ω
      · have hnot : ¬ τ ω ≤ k := not_le.mpr h
        dsimp only [Y, r, g]; rw [min_eq_right h]
        simp only [h, hnot, ↓reduceIte, Nat.cast_add, Nat.cast_one, zero_add]
      · have hle := not_lt.mp h
        dsimp only [Y, r, g]; rw [min_eq_left (hle.trans k.le_succ), min_eq_left hle]
        simp only [h, hle, ↓reduceIte, zero_mul, add_zero]
    have hY0 : ∀ ω, Y k ω = r ω + C * (g ω * X ω k) := fun ω ↦ by
      by_cases h : k < τ ω
      · have hnot : ¬ τ ω ≤ k := not_le.mpr h
        have hc : C * C ^ (-(k + 1 : ℤ)) = C ^ (-(k : ℤ)) := by
          rw [← zpow_one_add₀ hC.ne']; congr 1; ring
        dsimp only [Y, r, g]; rw [min_eq_right h.le]
        simp only [h, hnot, ↓reduceIte, zero_add, ← mul_assoc, hc]
      · have hle := not_lt.mp h
        dsimp only [Y, r, g]; rw [min_eq_left hle]; simp only [h, hle, ↓reduceIte]; ring
    have hint_r1 :=
      integrable_of_exploreFiltration (hr_sm.mono (exploreFiltration_mono k.le_succ)) p
    have hint_g1 : Integrable (fun ω ↦ g ω * X ω (k + 1)) (exploreMeasure P p n) :=
      integrable_of_exploreFiltration ((hg_sm.mono (exploreFiltration_mono k.le_succ)).mul
        (hX_ad (k + 1))) p
    have hint_r0 := integrable_of_exploreFiltration hr_sm p
    have hint_g0 : Integrable (fun ω ↦ C * (g ω * X ω k)) (exploreMeasure P p n) :=
      (integrable_of_exploreFiltration (hg_sm.mul (hX_ad k)) p).const_mul C
    simp_rw [hY1, hY0]
    rw [integral_add hint_r1 hint_g1, integral_add hint_r0 hint_g0, integral_const_mul]
    exact add_le_add (le_refl _) (hstep k g hg_sm hg0 hg_lt)
  have hN : ∫ ω, Y N ω ∂(exploreMeasure P p n) ≤ ∫ ω, Y 0 ω ∂(exploreMeasure P p n) := by
    induction N with
    | zero => exact le_rfl
    | succ m ih => exact (hdec m).trans ih
  simpa [Y] using hN

/-- Subcritical upper stopping-time tail (`ineq: component`). -/
theorem prob_upperStopTime_ge_le (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    {p θ C : ℝ} (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hC0 : 0 < C)
    (hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * (-θ + (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) ≤ C)
    (k : ℕ) :
    (exploreMeasure P p n).real {ω | k ≤ upperStopTime ω.1 A₀} ≤
      Real.exp (θ * ∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ)) * C ^ k := by
  let X : ExploreSample P n → ℕ → ℝ := fun ω t ↦ Real.exp (θ * uDotS P A₀ ω t)
  have hX_ad : StronglyAdapted (upperFiltration P A₀) (fun t ω ↦ X ω t) := fun t ↦
    (measurable_of_comap_explore fun _ _ h ↦ by
      simp [X, uDotS_def, upperWalk_eq_of_exploreHist h t le_rfl]).stronglyMeasurable
  have hstop := stopped_exp_integral_le (cond := upperCond) (mask := id) (A₀ := A₀) p C hC0 X
    hX_ad (fun ω ↦ upperStopTime ω.1 A₀) (isStoppingTime_upperStopTime P A₀)
    (fun t g hg hg0 _ ↦ integral_mul_exp_uDotS_succ_le_of_nonneg P A₀ hp hθ t hg hg0 hC) k
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := exploreMeasure P p n)
    (f := fun ω ↦ C ^ (-(Nat.cast (min (upperStopTime ω.1 A₀) k) : ℤ)) *
      X ω (min (upperStopTime ω.1 A₀) k))
    (ae_of_all _ fun _ ↦ mul_nonneg (zpow_pos hC0 _).le (Real.exp_pos _).le)
    (integrable_of_restrict_range k (fun ω₁ ω₂ hG hζ ↦ by
      have hhist := exploreHist_eq_of_restrict (cond := upperCond) (mask := id) (A₀ := A₀)
        le_rfl hG hζ
      simp [X, uDotS_def, hG,
        upperWalk_eq_of_exploreHist hhist _ (min_le_right _ _)]) p) (C ^ (-(k : ℤ)))
  have hsub : {ω : ExploreSample P n | k ≤ upperStopTime ω.1 A₀} ⊆
      {ω : ExploreSample P n | C ^ (-(k : ℤ)) ≤
        C ^ (-(Nat.cast (min (upperStopTime ω.1 A₀) k) : ℤ)) *
          X ω (min (upperStopTime ω.1 A₀) k)} :=
    fun ω hω ↦ by
      have hudot : 0 ≤ uDotS P A₀ ω k := by
        rw [uDotS_def, uDotVec_def]
        refine Finset.sum_nonneg fun l _ ↦ mul_nonneg (P.perronVec_nonneg l) ?_
        exact_mod_cast (Int.natCast_nonneg _).trans (upperActive_card_le_upperWalk A₀ ω hω l)
      dsimp only [Set.mem_ofPred_eq]; rw [min_eq_right (show k ≤ upperStopTime ω.1 A₀ from hω)]
      exact le_mul_of_one_le_right (zpow_pos hC0 _).le (Real.one_le_exp (mul_nonneg hθ hudot))
  have h0 : ∫ ω, X ω 0 ∂(exploreMeasure P p n) =
      Real.exp (θ * ∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ)) := by
    simp_rw [show ∀ ω, X ω 0 = Real.exp (θ * ∑ l : Fin P.m, P.perronVec l *
        ((A₀ ∩ P.typeSet n l).card : ℝ)) from fun ω ↦ by
      dsimp only [X]; rw [uDotS_def, upperWalk_def, uDotVec_init_eq],
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hle : C ^ (-(k : ℤ)) * (exploreMeasure P p n).real {ω | k ≤ upperStopTime ω.1 A₀} ≤
      Real.exp (θ * ∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ)) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (zpow_pos hC0 _).le).trans
      (hmarkov.trans (hstop.trans h0.le))
  calc (exploreMeasure P p n).real {ω | k ≤ upperStopTime ω.1 A₀}
      = C ^ k * (C ^ (-(k : ℤ)) * (exploreMeasure P p n).real {ω | k ≤ upperStopTime ω.1 A₀}) := by
        rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hC0.ne']; simp
    _ ≤ _ := by rw [mul_comm _ (C ^ k)]; exact mul_le_mul_of_nonneg_left hle (pow_nonneg hC0.le k)

/-- Supercritical Step 1 survival tail (`ineq: step 1`). -/
theorem prob_lowerWalk_hitZero_le (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    {δ p r θ : ℝ} (hp : 0 ≤ p) (hp1 : ∀ k l, P.c k l * p ≤ 1)
    (hr : ∀ l : Fin P.m, r * (P.a l * (n : ℝ)) ≤ (lowerCutoff P n δ l : ℝ)) (hθ : θ ≤ 0)
    (hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) ≤ 1)
    (N : ℕ) :
    (exploreMeasure P p n).real
        {ω | ∃ t ≤ min N (lowerStopTime ω.1 A₀ δ), lowerWalk P A₀ δ ω t = 0} ≤
      Real.exp (θ * ∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ)) := by
  let τ₁ : ExploreSample P n → ℕ := fun ω ↦ truncatedHitZero (lowerWalk P A₀ δ ω) N
  let τ : ExploreSample P n → ℕ := fun ω ↦ min (τ₁ ω) (lowerStopTime ω.1 A₀ δ)
  have hτ : IsStoppingTime (lowerFiltration P A₀ δ) (fun ω ↦ (τ ω : ℕ∞)) := fun t ↦ by
    refine measurableSet_comap_top_of_eq fun ω₁ ω₂ h ↦ ?_
    have h1 := measurableSet_exploreHist_le
      (isStoppingTime_truncatedHitZero_lower P A₀ δ N t) ω₁ ω₂ h
    have h2 := measurableSet_exploreHist_le (isStoppingTime_lowerStopTime P A₀ δ t) ω₁ ω₂ h
    change (τ₁ ω₁ : ℕ∞) ≤ t ↔ (τ₁ ω₂ : ℕ∞) ≤ t at h1
    change (lowerStopTime ω₁.1 A₀ δ : ℕ∞) ≤ t ↔ (lowerStopTime ω₂.1 A₀ δ : ℕ∞) ≤ t at h2
    have h1' : τ₁ ω₁ ≤ t ↔ τ₁ ω₂ ≤ t := by exact_mod_cast h1
    have h2' : lowerStopTime ω₁.1 A₀ δ ≤ t ↔ lowerStopTime ω₂.1 A₀ δ ≤ t := by exact_mod_cast h2
    change (τ ω₁ : ℕ∞) ≤ t ↔ (τ ω₂ : ℕ∞) ≤ t; norm_cast
    simp only [τ, min_le_iff, h1', h2']
  let X : ExploreSample P n → ℕ → ℝ := fun ω t ↦ Real.exp (θ * uDotW P A₀ δ ω t)
  have hX_ad : StronglyAdapted (lowerFiltration P A₀ δ) (fun t ω ↦ X ω t) := fun t ↦
    (measurable_of_comap_explore fun _ _ h ↦ by
      simp [X, uDotW_def, lowerWalk_eq_of_exploreHist h t le_rfl]).stronglyMeasurable
  have hstop := stopped_exp_integral_le (cond := canContinueLowerState P n δ)
    (mask := lowerSubsetDelta P n δ) (A₀ := A₀) p 1 one_pos X hX_ad τ hτ
    (fun t g hg hg0 hg_lt ↦ integral_mul_exp_uDotW_succ_le_of_nonpos P A₀ hp hp1 hr hθ t hg hg0
      (fun ω hgz ↦ (hg_lt ω hgz).trans_le (min_le_right _ _)) hC) N
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := exploreMeasure P p n)
    (f := fun ω ↦ (1 : ℝ) ^ (-(Nat.cast (min (τ ω) N) : ℤ)) * X ω (min (τ ω) N))
    (ae_of_all _ fun _ ↦ mul_nonneg (by simp) (Real.exp_pos _).le)
    (integrable_of_restrict_range N (fun ω₁ ω₂ hG hζ ↦ by
      have hhist := exploreHist_eq_of_restrict (cond := canContinueLowerState P n δ)
        (mask := lowerSubsetDelta P n δ) (A₀ := A₀) le_rfl hG hζ
      have heqW := lowerWalk_eq_of_exploreHist hhist
      have hτ1 : τ₁ ω₁ = τ₁ ω₂ := truncatedHitZero_congr fun s hs ↦ heqW s hs
      have hmin_eq : min (τ ω₁) N = min (τ ω₂) N := by simp [τ, hτ1, hG]
      dsimp only [X]; rw [uDotW_def, uDotW_def, hmin_eq, heqW _ (min_le_right _ _)]) p) 1
  rw [one_mul] at hmarkov
  have hsub : {ω : ExploreSample P n |
        ∃ t ≤ min N (lowerStopTime ω.1 A₀ δ), lowerWalk P A₀ δ ω t = 0} ⊆
      {ω : ExploreSample P n |
        1 ≤ (1 : ℝ) ^ (-(Nat.cast (min (τ ω) N) : ℤ)) * X ω (min (τ ω) N)} := by
    rintro ω ⟨t, ht, ht0⟩
    have hex : ∃ s ≤ N, lowerWalk P A₀ δ ω s = 0 := ⟨t, ht.trans (min_le_left _ _), ht0⟩
    have hfind : τ₁ ω ≤ t :=
      truncatedHitZero_min_of_exists (lowerWalk P A₀ δ ω) N (ht.trans (min_le_left _ _)) ht0
    have hτ_eq : min (τ ω) N = τ₁ ω := by
      dsimp only [τ]
      rw [min_eq_left (hfind.trans (ht.trans (min_le_right _ _))),
        min_eq_left (hfind.trans (ht.trans (min_le_left _ _)))]
    have hW0 : lowerWalk P A₀ δ ω (τ₁ ω) = 0 :=
      truncatedHitZero_eq_zero_of_exists (lowerWalk P A₀ δ ω) N hex
    dsimp only [Set.mem_ofPred_eq]; rw [hτ_eq]
    simp [X, uDotW_def, uDotVec_def, hW0]
  have h0 : ∫ ω, X ω 0 ∂(exploreMeasure P p n) =
      Real.exp (θ * ∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ)) := by
    simp_rw [show ∀ ω, X ω 0 = Real.exp (θ * ∑ l : Fin P.m, P.perronVec l *
        ((A₀ ∩ P.typeSet n l).card : ℝ)) from fun ω ↦ by
      dsimp only [X]; rw [uDotW_def, lowerWalk_def, uDotVec_init_eq],
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  exact (measureReal_mono hsub).trans (hmarkov.trans (hstop.trans h0.le))

/-- Generic tower-property exponential tail bound for adapted processes `M` with `M 0 = 0`. -/
theorem tower_mgf_prob_le {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (p θ C : ℝ) (hC0 : 0 ≤ C) (M : ExploreSample P n → ℕ → ℝ)
    (hM_ad : StronglyAdapted (exploreFiltration cond mask A₀) (fun t ω ↦ M ω t))
    (hM0 : ∀ ω, M ω 0 = 0)
    (hstep : ∀ t g, StronglyMeasurable[(exploreFiltration cond mask A₀ t)] g → (∀ ω, 0 ≤ g ω) →
      ∫ ω, g ω * Real.exp (θ * M ω (t + 1)) ∂(exploreMeasure P p n) ≤
        C * ∫ ω, g ω * Real.exp (θ * M ω t) ∂(exploreMeasure P p n))
    (t : ℕ) (B : ℝ) :
    (exploreMeasure P p n).real {ω | Real.exp (θ * B) ≤ Real.exp (θ * M ω t)} ≤
      Real.exp (-θ * B) * C ^ t := by
  have hmgf : ∀ s : ℕ, ∫ ω, Real.exp (θ * M ω s) ∂(exploreMeasure P p n) ≤ C ^ s := fun s ↦ by
    induction s with
    | zero => simp [hM0]
    | succ s ih =>
      have h1 := hstep s (fun _ ↦ 1) stronglyMeasurable_const (fun _ ↦ zero_le_one)
      simp only [one_mul] at h1; rw [pow_succ']
      exact h1.trans (mul_le_mul_of_nonneg_left ih hC0)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := exploreMeasure P p n)
    (f := fun ω ↦ Real.exp (θ * M ω t)) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (integrable_of_exploreFiltration
      ((Real.measurable_exp.comp ((measurable_const.mul (hM_ad t).measurable))).stronglyMeasurable)
      p) (Real.exp (θ * B))
  calc (exploreMeasure P p n).real {ω | Real.exp (θ * B) ≤ Real.exp (θ * M ω t)}
      = Real.exp (-θ * B) * (Real.exp (θ * B) *
          (exploreMeasure P p n).real {ω | Real.exp (θ * B) ≤ Real.exp (θ * M ω t)}) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-θ * B) * C ^ t :=
        mul_le_mul_of_nonneg_left (hmarkov.trans (hmgf t)) (Real.exp_pos _).le

/-- Generic one-step exponential MGF bound for `u · (W t - W 0) + stepITerm t`. -/
theorem integral_mul_exp_add_I_step_ad_le {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) (p : ℝ) (s : ℕ)
    (W : ExploreSample P n → ℕ → Fin P.m → ℤ)
    (hW_sm : ∀ {t} {ω₁ ω₂}, exploreHist cond mask A₀ t ω₁ = exploreHist cond mask A₀ t ω₂ →
      ∀ i ≤ t, W ω₁ i = W ω₂ i)
    (S : ExploreSample P n → Finset (P.Vertex n))
    (hS_sm : ∀ ω₁ ω₂, exploreHist cond mask A₀ s ω₁ = exploreHist cond mask A₀ s ω₂ → S ω₁ = S ω₂)
    (hW_step : ∀ ω l, W ω (s + 1) l = W ω s l +
      ((S ω ∩ P.typeSet n l).sum fun y ↦ if ad.stepVars ω s y then (1 : ℤ) else 0) -
      if l = ad.chosenType ω.1 s then (1 : ℤ) else 0)
    (θ C : ℝ) {g : ExploreSample P n → ℝ}
    (hg : StronglyMeasurable[(exploreFiltration cond mask A₀ s)] g) (hg0 : ∀ ω, 0 ≤ g ω)
    (hB : ∀ ω, g ω ≠ 0 → stepBernoulliExpectation P p (ad.chosenType ω.1 s)
      (fun b ↦ Real.exp (θ * ((∑ l : Fin P.m, P.perronVec l *
        ((S ω ∩ P.typeSet n l).sum fun y ↦ if b y then (1 : ℝ) else 0)) -
        P.perronVec (ad.chosenType ω.1 s)))) ≤
      C * Real.exp (-θ * P.perronVec (ad.chosenType ω.1 s))) :
    let IT := fun ω t ↦ stepITerm P (fun i ↦ ad.chosenType ω.1 i) t
    ∫ ω, g ω * Real.exp (θ * (uDotVec P (W ω (s + 1)) - uDotVec P (W ω 0) + IT ω (s + 1)))
        ∂(exploreMeasure P p n) ≤
      C * ∫ ω, g ω * Real.exp (θ * (uDotVec P (W ω s) - uDotVec P (W ω 0) + IT ω s))
        ∂(exploreMeasure P p n) := by
  intro IT
  let g' : ExploreSample P n → ℝ := fun ω ↦
    g ω * Real.exp (θ * (-uDotVec P (W ω 0) + IT ω (s + 1)))
  have hg' : StronglyMeasurable[(exploreFiltration cond mask A₀ s)] g' :=
    (hg.mul ((measurable_of_comap_explore fun ω₁ ω₂ h ↦ by
      simp only [IT, stepITerm_def]
      rw [hW_sm h 0 (Nat.zero_le s)]
      refine congrArg (fun x ↦ Real.exp (θ * (-uDotVec P (W ω₂ 0) + x)))
        (Finset.sum_congr rfl fun i hi ↦ congrArg P.perronVec <|
          ad.chosenType_eq ω₁.1 ω₂.1 i (congrFun (congrArg Prod.fst h)
            ⟨i, Nat.lt_succ_of_le
              (Nat.le_of_lt_succ (Finset.mem_range.mp hi))⟩))).stronglyMeasurable))
  have hstep := integral_mul_exp_walk_step_ad_le ad p s W (fun _ _ h ↦ hW_sm h s le_rfl) S hS_sm
    hW_step hg' (fun ω ↦ mul_nonneg (hg0 ω) (Real.exp_pos _).le)
    (fun ω hgz ↦ hB ω (fun h0 ↦ hgz (by simp [g', h0])))
    (B := fun k ↦ C * Real.exp (-θ * P.perronVec k))
  have hL : ∀ ω, g ω * Real.exp (θ * (uDotVec P (W ω (s + 1)) - uDotVec P (W ω 0) + IT ω (s + 1))) =
      g' ω * Real.exp (θ * uDotVec P (W ω (s + 1))) := fun ω ↦ by
    dsimp only [g']; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hR : ∀ ω, (g' ω * (C * Real.exp (-θ * P.perronVec (ad.chosenType ω.1 s)))) *
        Real.exp (θ * uDotVec P (W ω s)) =
      C * (g ω * Real.exp (θ * (uDotVec P (W ω s) - uDotVec P (W ω 0) + IT ω s))) := fun ω ↦ by
    have hI : IT ω (s + 1) = IT ω s + P.perronVec (ad.chosenType ω.1 s) := by
      simp [IT, stepITerm_def, Finset.sum_range_succ]
    dsimp only [g']
    calc g ω * Real.exp (θ * (-uDotVec P (W ω 0) + IT ω (s + 1))) *
          (C * Real.exp (-θ * P.perronVec (ad.chosenType ω.1 s))) * Real.exp (θ * uDotVec P (W ω s))
        = C * (g ω * (Real.exp (θ * (-uDotVec P (W ω 0) + IT ω (s + 1))) *
            Real.exp (-θ * P.perronVec (ad.chosenType ω.1 s)) *
              Real.exp (θ * uDotVec P (W ω s)))) := by
          ring
      _ = C * (g ω * Real.exp (θ * (uDotVec P (W ω s) - uDotVec P (W ω 0) + IT ω s))) := by
          rw [← Real.exp_add, ← Real.exp_add, hI]; congr 3; ring
  simp_rw [hL]
  refine hstep.trans_eq (by simp_rw [hR]; exact integral_const_mul C _)

/-- Tower exponential upper tail for `uDotS - uDotS_0 + upperITerm` (`ineq: 4th dev`). -/
theorem prob_uDotS_add_upperITerm_ge_le (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) {p θ C : ℝ} (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hC0 : 0 ≤ C)
    (hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * ((n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) ≤ C)
    (t : ℕ) (B : ℝ) :
    (exploreMeasure P p n).real
        {ω | B ≤ uDotS P A₀ ω t - uDotS P A₀ ω 0 + upperITerm P A₀ ω t} ≤
      Real.exp (-θ * B) * C ^ t := by
  let M : ExploreSample P n → ℕ → ℝ := fun ω s ↦
    uDotS P A₀ ω s - uDotS P A₀ ω 0 + upperITerm P A₀ ω s
  have hsub : {ω : ExploreSample P n | B ≤ M ω t} ⊆
      {ω : ExploreSample P n | Real.exp (θ * B) ≤ Real.exp (θ * M ω t)} := fun ω hω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ)
  refine (measureReal_mono hsub).trans (tower_mgf_prob_le (cond := upperCond)
    (mask := id) (A₀ := A₀) p θ C hC0 M (fun s ↦ (measurable_of_comap_explore fun _ _ h ↦ by
      simp only [M, uDotS_def, upperITerm_def, stepITerm_def]
      rw [upperWalk_eq_of_exploreHist h s le_rfl, upperWalk_eq_of_exploreHist h 0 (Nat.zero_le s)]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [upperStepType_eq_of_exploreHist h (Finset.mem_range.mp hi).le]).stronglyMeasurable)
    (fun ω ↦ by simp [M, upperITerm_def, stepITerm_def]) (fun s g hg hg0 ↦ by
      refine integral_mul_exp_add_I_step_ad_le (upperAdapter A₀) p s (upperWalk P A₀)
        (fun h i hi ↦ upperWalk_eq_of_exploreHist h i hi) (fun _ ↦ Finset.univ) (fun _ _ _ ↦ rfl)
        (fun ω l ↦ upperStep_eq_walk ω s l) θ C hg hg0 fun ω _ ↦ ?_
      refine (stepBernoulliExpectation_exp_le_of_nonneg P hp (upperStepType ω.1 A₀ s)
        Finset.univ hθ).trans ?_
      have heq : P.perronVec (upperStepType ω.1 A₀ s) *
            (-θ + (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1)) =
          -θ * P.perronVec (upperStepType ω.1 A₀ s) + P.perronVec (upperStepType ω.1 A₀ s) *
            ((n : ℝ) * p * P.perronRoot * (Real.exp θ - 1)) := by ring
      rw [heq, Real.exp_add]
      exact (mul_le_mul_of_nonneg_left (hC (upperStepType ω.1 A₀ s)) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)) t B)

/-- Tower exponential lower tail for `uDotS - uDotS_0` (`ineq: 3rd dev`). -/
theorem prob_uDotS_sub_init_le_le (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    {p r θ C : ℝ} (hp : 0 ≤ p) (hp1 : ∀ k l, P.c k l * p ≤ 1)
    (hr : ∀ l : Fin P.m, r * (P.a l * (n : ℝ)) ≤ (P.typeCard n l : ℝ)) (hθ : θ ≤ 0)
    (hC0 : 0 ≤ C) (hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) ≤ C)
    (t : ℕ) (B : ℝ) :
    (exploreMeasure P p n).real {ω | uDotS P A₀ ω t - uDotS P A₀ ω 0 ≤ B} ≤
      Real.exp (-θ * B) * C ^ t := by
  let M : ExploreSample P n → ℕ → ℝ := fun ω s ↦ uDotS P A₀ ω s - uDotS P A₀ ω 0
  have hsub : {ω : ExploreSample P n | M ω t ≤ B} ⊆
      {ω : ExploreSample P n | Real.exp (θ * B) ≤ Real.exp (θ * M ω t)} := fun ω hω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω hθ)
  refine (measureReal_mono hsub).trans (tower_mgf_prob_le (cond := upperCond)
    (mask := id) (A₀ := A₀) p θ C hC0 M (fun s ↦ (measurable_of_comap_explore fun _ _ h ↦ by
      simp only [M, uDotS_def]
      rw [upperWalk_eq_of_exploreHist h s le_rfl,
        upperWalk_eq_of_exploreHist h 0 (Nat.zero_le s)]).stronglyMeasurable)
    (fun ω ↦ by simp [M]) (fun s g hg hg0 ↦ by
      let g' : ExploreSample P n → ℝ := fun ω ↦ g ω * Real.exp (θ * (-uDotS P A₀ ω 0))
      have hg' : StronglyMeasurable[(upperFiltration P A₀ s)] g' :=
        (hg.mul ((measurable_of_comap_explore fun _ _ h ↦ by
          simp [uDotS_def, upperWalk_eq_of_exploreHist h 0 (Nat.zero_le s)]).stronglyMeasurable))
      have hs := integral_mul_exp_uDotS_succ_le_of_nonpos P A₀ hp hp1 hr hθ s hg'
        (fun ω ↦ mul_nonneg (hg0 ω) (Real.exp_pos _).le) hC
      have heq : ∀ s' ω, g ω * Real.exp (θ * (uDotS P A₀ ω s' - uDotS P A₀ ω 0)) =
          g' ω * Real.exp (θ * uDotS P A₀ ω s') := fun s' ω ↦ by
        dsimp only [g']; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      simpa [M, heq] using hs) t B)

/-- Tower exponential upper tail for `uDotW - uDotW_0 + lowerITerm` (`ineq: 2nd dev lb`). -/
theorem prob_uDotW_add_lowerITerm_ge_le (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) {δ p θ C : ℝ} (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hC0 : 0 ≤ C)
    (hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * ((n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) ≤ C)
    (t : ℕ) (B : ℝ) :
    (exploreMeasure P p n).real
        {ω | B ≤ uDotW P A₀ δ ω t - uDotW P A₀ δ ω 0 + lowerITerm P A₀ δ ω t} ≤
      Real.exp (-θ * B) * C ^ t := by
  let M : ExploreSample P n → ℕ → ℝ := fun ω s ↦
    uDotW P A₀ δ ω s - uDotW P A₀ δ ω 0 + lowerITerm P A₀ δ ω s
  have hsub : {ω : ExploreSample P n | B ≤ M ω t} ⊆
      {ω : ExploreSample P n | Real.exp (θ * B) ≤ Real.exp (θ * M ω t)} := fun ω hω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ)
  refine (measureReal_mono hsub).trans (tower_mgf_prob_le
    (cond := canContinueLowerState P n δ) (mask := lowerSubsetDelta P n δ) (A₀ := A₀) p θ C hC0 M
    (fun s ↦ (measurable_of_comap_explore fun _ _ h ↦ by
      simp only [M, uDotW_def, lowerITerm_def, stepITerm_def]
      rw [lowerWalk_eq_of_exploreHist h s le_rfl, lowerWalk_eq_of_exploreHist h 0 (Nat.zero_le s)]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [lowerStepType_eq_of_exploreHist h (Finset.mem_range.mp hi).le]).stronglyMeasurable)
    (fun ω ↦ by simp [M, lowerITerm_def, stepITerm_def]) (fun s g hg hg0 ↦ by
      refine integral_mul_exp_add_I_step_ad_le (lowerAdapter A₀ δ) p s (lowerWalk P A₀ δ)
        (fun h i hi ↦ lowerWalk_eq_of_exploreHist h i hi) (fun ω ↦ lowerTargetSet P ω.1 A₀ δ s)
        (fun _ _ h ↦ lowerTargetSet_eq_of_exploreHist h) (fun ω l ↦ lowerStep_eq_walk δ ω s l)
        θ C hg hg0 fun ω _ ↦ ?_
      refine (stepBernoulliExpectation_exp_le_of_nonneg P hp (lowerStepType ω.1 A₀ δ s)
        (lowerTargetSet P ω.1 A₀ δ s) hθ).trans ?_
      have heq : P.perronVec (lowerStepType ω.1 A₀ δ s) *
            (-θ + (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1)) =
          -θ * P.perronVec (lowerStepType ω.1 A₀ δ s) + P.perronVec (lowerStepType ω.1 A₀ δ s) *
            ((n : ℝ) * p * P.perronRoot * (Real.exp θ - 1)) := by ring
      rw [heq, Real.exp_add]
      exact (mul_le_mul_of_nonneg_left (hC (lowerStepType ω.1 A₀ δ s)) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)) t B)

/-- Tower exponential lower tail for `uDotW - uDotW_0` before `lowerStopTime`
(`ineq: 1st dev lb`). -/
theorem prob_uDotW_sub_init_le_and_le_stop_le (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) {δ p r θ C : ℝ} (hp : 0 ≤ p) (hp1 : ∀ k l, P.c k l * p ≤ 1)
    (hr : ∀ l : Fin P.m, r * (P.a l * (n : ℝ)) ≤ (lowerCutoff P n δ l : ℝ)) (hθ : θ ≤ 0)
    (hC0 : 0 < C) (hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) ≤ C)
    (t : ℕ) (B : ℝ) :
    (exploreMeasure P p n).real
        {ω | t ≤ lowerStopTime ω.1 A₀ δ ∧ uDotW P A₀ δ ω t - uDotW P A₀ δ ω 0 ≤ B} ≤
      Real.exp (-θ * B) * C ^ t := by
  let X : ExploreSample P n → ℕ → ℝ := fun ω s ↦
    Real.exp (θ * (uDotW P A₀ δ ω s - uDotW P A₀ δ ω 0))
  have hX_ad : StronglyAdapted (lowerFiltration P A₀ δ) (fun s ω ↦ X ω s) := fun s ↦
    (measurable_of_comap_explore fun _ _ h ↦ by
      simp [X, uDotW_def, lowerWalk_eq_of_exploreHist h s le_rfl,
        lowerWalk_eq_of_exploreHist h 0 (Nat.zero_le s)]).stronglyMeasurable
  have hstop := stopped_exp_integral_le (cond := canContinueLowerState P n δ)
    (mask := lowerSubsetDelta P n δ) (A₀ := A₀) p C hC0 X hX_ad (fun ω ↦ lowerStopTime ω.1 A₀ δ)
    (isStoppingTime_lowerStopTime P A₀ δ) (fun s g hg hg0 hg_lt ↦ by
      let g' : ExploreSample P n → ℝ := fun ω ↦ g ω * Real.exp (θ * (-uDotW P A₀ δ ω 0))
      have hg' : StronglyMeasurable[(lowerFiltration P A₀ δ s)] g' :=
        (hg.mul ((measurable_of_comap_explore fun _ _ h ↦ by
          simp [uDotW_def, lowerWalk_eq_of_exploreHist h 0 (Nat.zero_le s)]).stronglyMeasurable))
      have hs := integral_mul_exp_uDotW_succ_le_of_nonpos P A₀ hp hp1 hr hθ s hg'
        (fun ω ↦ mul_nonneg (hg0 ω) (Real.exp_pos _).le)
        (fun ω hgz ↦ hg_lt ω fun h0 ↦ hgz (by simp [g', h0])) hC
      have heq : ∀ s' ω, g ω * Real.exp (θ * (uDotW P A₀ δ ω s' - uDotW P A₀ δ ω 0)) =
          g' ω * Real.exp (θ * uDotW P A₀ δ ω s') := fun s' ω ↦ by
        dsimp only [g']; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      simpa [X, heq] using hs) t
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := exploreMeasure P p n)
    (f := fun ω ↦ C ^ (-(Nat.cast (min (lowerStopTime ω.1 A₀ δ) t) : ℤ)) *
      X ω (min (lowerStopTime ω.1 A₀ δ) t))
    (ae_of_all _ fun _ ↦ mul_nonneg (zpow_pos hC0 _).le (Real.exp_pos _).le)
    (integrable_of_restrict_range t (fun ω₁ ω₂ hG hζ ↦ by
      have hhist := exploreHist_eq_of_restrict (cond := canContinueLowerState P n δ)
        (mask := lowerSubsetDelta P n δ) (A₀ := A₀) le_rfl hG hζ
      have heqW := lowerWalk_eq_of_exploreHist hhist
      simp [X, uDotW_def, hG, heqW _ (min_le_right _ _), heqW 0 (Nat.zero_le t)]) p)
    (C ^ (-(t : ℤ)) * Real.exp (θ * B))
  have hsub : {ω : ExploreSample P n | t ≤ lowerStopTime ω.1 A₀ δ ∧
        uDotW P A₀ δ ω t - uDotW P A₀ δ ω 0 ≤ B} ⊆
      {ω : ExploreSample P n | C ^ (-(t : ℤ)) * Real.exp (θ * B) ≤
        C ^ (-(Nat.cast (min (lowerStopTime ω.1 A₀ δ) t) : ℤ)) *
          X ω (min (lowerStopTime ω.1 A₀ δ) t)} :=
    fun ω ⟨ht, hB⟩ ↦ by
      dsimp only [Set.mem_ofPred_eq]; rw [min_eq_right ht]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hB hθ))
        (zpow_pos hC0 _).le
  have h0 : ∫ ω, X ω 0 ∂(exploreMeasure P p n) = 1 := by simp [X]
  have hle : C ^ (-(t : ℤ)) * Real.exp (θ * B) * (exploreMeasure P p n).real
        {ω | t ≤ lowerStopTime ω.1 A₀ δ ∧ uDotW P A₀ δ ω t - uDotW P A₀ δ ω 0 ≤ B} ≤ 1 :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub)
      (mul_nonneg (zpow_pos hC0 _).le (Real.exp_pos _).le)).trans
      (hmarkov.trans (hstop.trans h0.le))
  have hinv : Real.exp (-θ * B) * C ^ t * (C ^ (-(t : ℤ)) * Real.exp (θ * B)) = 1 := by
    rw [← zpow_natCast, show Real.exp (-θ * B) * C ^ (t : ℤ) * (C ^ (-(t : ℤ)) * Real.exp (θ * B)) =
      (Real.exp (-θ * B) * Real.exp (θ * B)) * (C ^ (t : ℤ) * C ^ (-(t : ℤ))) from by ring,
      ← Real.exp_add, ← zpow_add₀ hC0.ne']
    simp
  calc (exploreMeasure P p n).real
        {ω | t ≤ lowerStopTime ω.1 A₀ δ ∧ uDotW P A₀ δ ω t - uDotW P A₀ δ ω 0 ≤ B}
      = (Real.exp (-θ * B) * C ^ t) * (C ^ (-(t : ℤ)) * Real.exp (θ * B) *
          (exploreMeasure P p n).real {ω | t ≤ lowerStopTime ω.1 A₀ δ ∧
            uDotW P A₀ δ ω t - uDotW P A₀ δ ω 0 ≤ B}) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ Real.exp (-θ * B) * C ^ t := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left hle
          (mul_nonneg (Real.exp_pos _).le (pow_nonneg hC0.le t))

/-- Ghost-birth discrepancy bound (`ineq: 5th dev`):
on `{uDotS t - uDotS 0 + upperITerm t < B}`, the probability of a ghost birth before `min t τ`
is at most `(t * (uDotS_0 + B) / P.uMin) * qMax`. -/
theorem prob_not_uDotS_add_upperITerm_and_hasUpperGhostBirth_le (P : GraphModelParams) {n : ℕ}
    (hconn : P.IsConnectedCollapsed) (A₀ : Finset (P.Vertex n)) {p qMax : ℝ}
    (hq : ∀ k l : Fin P.m, (clampedProb (P.c k l * p) : ℝ) ≤ qMax) (hq0 : 0 ≤ qMax)
    (t : ℕ) {B : ℝ}
    (hM0 : 0 ≤ (∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ)) + B) :
    (exploreMeasure P p n).real
        {ω | uDotS P A₀ ω t - uDotS P A₀ ω 0 + upperITerm P A₀ ω t < B ∧
          hasUpperGhostBirth P A₀ ω t} ≤
      (t : ℝ) * (((∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ)) + B) /
        P.uMin) * qMax := by
  classical
  let M₀ := (∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ)) + B
  let G : ℕ → Set (ExploreSample P n) := fun s ↦
    {ω | s < upperStopTime ω.1 A₀ ∧
      P.uMin * ((Finset.univ \ upperUnexplored ω.1 A₀ s).card : ℝ) ≤ M₀}
  let N : ExploreSample P n → ℝ := fun ω ↦ ∑ s ∈ Finset.range t,
    if ω ∈ G s then ∑ y : P.Vertex n,
      if y ∉ upperUnexplored ω.1 A₀ s ∧ upperEdgeVar ω.1 A₀ ω.2 s y = true then (1 : ℝ) else 0
    else 0
  have huMin : 0 < P.uMin := P.uMin_pos hconn
  have hsub : {ω : ExploreSample P n |
        uDotS P A₀ ω t - uDotS P A₀ ω 0 + upperITerm P A₀ ω t < B ∧ hasUpperGhostBirth P A₀ ω t} ⊆
      {ω : ExploreSample P n | 1 ≤ N ω} := by
    rintro ω ⟨hltB, s, hs, y, hyU, hyζ⟩
    have hst : s < t := lt_of_lt_of_le hs (min_le_left _ _)
    have hsτ : s < upperStopTime ω.1 A₀ := lt_of_lt_of_le hs (min_le_right _ _)
    have hyU' : y ∉ upperUnexplored ω.1 A₀ s := (Finset.mem_sdiff.mp hyU).2
    have hvar : upperEdgeVar ω.1 A₀ ω.2 s y = true := by
      rw [upperEdgeVar_of_not_lt ω.1 A₀ ω.2 s y fun h ↦ hyU' h.2]; exact hyζ
    have hcard_le : P.uMin * ((Finset.univ \ upperUnexplored ω.1 A₀ s).card : ℝ) ≤ M₀ := by
      have hsub_RA : Finset.univ \ upperUnexplored ω.1 A₀ s ⊆
          upperRemoved ω.1 A₀ s ∪ upperActive ω.1 A₀ s := fun x hx ↦ by
        have hu := upperState_union_univ ω.1 A₀ s
        have hx' : x ∈ (upperRemoved ω.1 A₀ s ∪ upperActive ω.1 A₀ s) ∪
            upperUnexplored ω.1 A₀ s := by rw [hu]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hx' with h1 | h2
        · exact h1
        · exact False.elim ((Finset.mem_sdiff.mp hx).2 h2)
      have hcardR : (upperRemoved ω.1 A₀ s).card = s := by
        rw [card_upperRemoved, min_eq_left hsτ.le]
      have hIR : P.uMin * ((upperRemoved ω.1 A₀ s).card : ℝ) ≤ upperITerm P A₀ ω s := by
        rw [hcardR, upperITerm_def, stepITerm_def]
        calc P.uMin * (s : ℝ) = ∑ _i ∈ Finset.range s, P.uMin := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun i _ ↦ P.uMin_le_perronVec _
      have hAS : P.uMin * ((upperActive ω.1 A₀ s).card : ℝ) ≤ uDotS P A₀ ω s := by
        have hpart : (upperActive ω.1 A₀ s).card =
            ∑ l : Fin P.m, (upperActive ω.1 A₀ s ∩ P.typeSet n l).card := by
          rw [← Finset.card_biUnion (fun l₁ _ l₂ _ hne ↦ Finset.disjoint_left.mpr fun x h1 h2 ↦
            hne (((P.mem_typeSet_iff n l₁ x).mp (Finset.mem_inter.mp h1).2).symm.trans
              ((P.mem_typeSet_iff n l₂ x).mp (Finset.mem_inter.mp h2).2)))]
          congr 1; ext x
          exact ⟨fun hx ↦ Finset.mem_biUnion.mpr ⟨x.type, Finset.mem_univ _,
            Finset.mem_inter.mpr ⟨hx, (P.mem_typeSet_iff n x.type x).mpr rfl⟩⟩,
            fun hx ↦ by
              rcases Finset.mem_biUnion.mp hx with ⟨l, _, hl⟩
              exact (Finset.mem_inter.mp hl).1⟩
        rw [hpart, Nat.cast_sum, Finset.mul_sum, uDotS_def, uDotVec_def]
        refine Finset.sum_le_sum fun l _ ↦ mul_le_mul (P.uMin_le_perronVec l) ?_
          (Nat.cast_nonneg _) (P.perronVec_nonneg l)
        exact_mod_cast upperActive_card_le_upperWalk A₀ ω hsτ.le l
      have hcomb : P.uMin * ((Finset.univ \ upperUnexplored ω.1 A₀ s).card : ℝ) ≤
          (P.uMin * ((upperRemoved ω.1 A₀ s).card : ℝ) +
            P.uMin * ((upperActive ω.1 A₀ s).card : ℝ)) := by
        rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ huMin.le
        exact_mod_cast (Finset.card_le_card hsub_RA).trans (Finset.card_union_le _ _)
      have h0 : uDotS P A₀ ω 0 = ∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ) :=
        uDotVec_init_eq A₀ _ _
      have hmono := uDotS_add_upperITerm_mono A₀ ω hst.le
      linarith
    have hGs : ω ∈ G s := ⟨hsτ, hcard_le⟩
    have hy1 : (1 : ℝ) ≤ ∑ y' : P.Vertex n,
        if y' ∉ upperUnexplored ω.1 A₀ s ∧ upperEdgeVar ω.1 A₀ ω.2 s y' = true
          then (1 : ℝ) else 0 :=
      (Finset.single_le_sum (fun y' _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ y)).trans_eq'
        (by simp only [hyU', not_false_eq_true, hvar, and_self, ↓reduceIte])
    have hterm := Finset.single_le_sum (s := Finset.range t)
      (f := fun s' ↦ if ω ∈ G s' then ∑ y' : P.Vertex n,
        if y' ∉ upperUnexplored ω.1 A₀ s' ∧ upperEdgeVar ω.1 A₀ ω.2 s' y' = true
          then (1 : ℝ) else 0
        else 0)
      (fun s' _ ↦ by
        split_ifs
        · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
        · exact le_rfl) (Finset.mem_range.mpr hst)
    simp only [hGs, ↓reduceIte] at hterm; exact hy1.trans hterm
  have hintN : Integrable N (exploreMeasure P p n) :=
    integrable_of_restrict_range t (fun ω₁ ω₂ hG hζ ↦ by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hζs : ω₁.2 s = ω₂.2 s := congrFun hζ ⟨s, Finset.mem_range.mpr (Finset.mem_range.mp hs)⟩
      have hGs : ω₁ ∈ G s ↔ ω₂ ∈ G s := by simp [G, hG]
      by_cases h1 : ω₁ ∈ G s
      · have h2 := hGs.mp h1; simp only [h1, h2, ↓reduceIte]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hev : upperEdgeVar ω₁.1 A₀ ω₁.2 s y = upperEdgeVar ω₂.1 A₀ ω₂.2 s y := by
          rw [hG]; exact congrFun (upperEdgeVar_congr_ghost ω₂.1 A₀ hζs) y
        rw [hev, hG]
      · have h2 : ω₂ ∉ G s := fun h ↦ h1 (hGs.mpr h); simp [h1, h2]) p
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := exploreMeasure P p n)
    (f := N) (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun s _ ↦ by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      · exact le_rfl) hintN 1
  rw [one_mul] at hmarkov
  refine (measureReal_mono hsub).trans (hmarkov.trans ?_)
  have hsum_int : ∫ ω, N ω ∂(exploreMeasure P p n) = ∑ s ∈ Finset.range t,
      ∑ y : P.Vertex n, ∫ ω, (if ω ∈ G s ∧ y ∉ upperUnexplored ω.1 A₀ s then (1 : ℝ) else 0) *
        (if upperEdgeVar ω.1 A₀ ω.2 s y = true then (1 : ℝ) else 0) ∂(exploreMeasure P p n) := by
    have hN_eq : ∀ ω, N ω = ∑ s ∈ Finset.range t, ∑ y : P.Vertex n,
        (if ω ∈ G s ∧ y ∉ upperUnexplored ω.1 A₀ s then (1 : ℝ) else 0) *
          (if upperEdgeVar ω.1 A₀ ω.2 s y = true then (1 : ℝ) else 0) := fun ω ↦
      Finset.sum_congr rfl fun s _ ↦ by
        by_cases hGs : ω ∈ G s
        · simp only [hGs, true_and, ↓reduceIte]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hyU : y ∉ upperUnexplored ω.1 A₀ s <;>
            by_cases hv : upperEdgeVar ω.1 A₀ ω.2 s y = true <;> simp [hyU, hv]
        · simp [hGs]
    have hint_sy : ∀ s ∈ Finset.range t, ∀ y : P.Vertex n, Integrable (fun ω ↦
        (if ω ∈ G s ∧ y ∉ upperUnexplored ω.1 A₀ s then (1 : ℝ) else 0) *
          (if upperEdgeVar ω.1 A₀ ω.2 s y = true then (1 : ℝ) else 0))
        (exploreMeasure P p n) := fun s hs y ↦
      integrable_of_restrict_range t (fun ω₁ ω₂ hG hζ ↦ by
        have hζs : ω₁.2 s = ω₂.2 s := congrFun hζ ⟨s, Finset.mem_range.mpr (Finset.mem_range.mp hs)⟩
        have hGs : ω₁ ∈ G s ↔ ω₂ ∈ G s := by simp [G, hG]
        have hev : upperEdgeVar ω₁.1 A₀ ω₁.2 s y = upperEdgeVar ω₂.1 A₀ ω₂.2 s y := by
          rw [hG]; exact congrFun (upperEdgeVar_congr_ghost ω₂.1 A₀ hζs) y
        have hind : (if ω₁ ∈ G s ∧ y ∉ upperUnexplored ω₁.1 A₀ s then (1 : ℝ) else 0) =
            (if ω₂ ∈ G s ∧ y ∉ upperUnexplored ω₂.1 A₀ s then (1 : ℝ) else 0) := by
          by_cases h : ω₁ ∈ G s ∧ y ∉ upperUnexplored ω₁.1 A₀ s
          · have h2 : ω₂ ∈ G s ∧ y ∉ upperUnexplored ω₂.1 A₀ s := ⟨hGs.mp h.1, hG ▸ h.2⟩
            simp [h, h2]
          · have h2 : ¬ (ω₂ ∈ G s ∧ y ∉ upperUnexplored ω₂.1 A₀ s) :=
              fun ⟨ha, hb⟩ ↦ h ⟨hGs.mpr ha, hG ▸ hb⟩
            simp [h, h2]
        rw [hind, hev]) p
    simp_rw [hN_eq]
    rw [integral_finsetSum _ fun s hs ↦ integrable_finsetSum _ fun y _ ↦ hint_sy s hs y]
    refine Finset.sum_congr rfl fun s hs ↦ integral_finsetSum _ fun y _ ↦ hint_sy s hs y
  rw [hsum_int]
  have hs_le : ∀ s ∈ Finset.range t,
      (∑ y : P.Vertex n, ∫ ω, (if ω ∈ G s ∧ y ∉ upperUnexplored ω.1 A₀ s then (1 : ℝ) else 0) *
        (if upperEdgeVar ω.1 A₀ ω.2 s y = true then (1 : ℝ) else 0) ∂(exploreMeasure P p n)) ≤
      (M₀ / P.uMin) * qMax := fun s hs ↦ by
    have hstep_y : ∀ y : P.Vertex n,
        ∫ ω, (if ω ∈ G s ∧ y ∉ upperUnexplored ω.1 A₀ s then (1 : ℝ) else 0) *
          (if upperEdgeVar ω.1 A₀ ω.2 s y = true then (1 : ℝ) else 0) ∂(exploreMeasure P p n) ≤
        qMax * ∫ ω, (if ω ∈ G s ∧ y ∉ upperUnexplored ω.1 A₀ s then (1 : ℝ) else 0)
          ∂(exploreMeasure P p n) := fun y ↦ by
      let g_y : ExploreSample P n → ℝ := fun ω ↦
        if ω ∈ G s ∧ y ∉ upperUnexplored ω.1 A₀ s then 1 else 0
      have hg_y : StronglyMeasurable[(upperFiltration P A₀ s)] g_y :=
        (measurable_of_comap_explore fun ω₁ ω₂ h ↦ by
          have htr : upperExplore ω₁.1 A₀ s = upperExplore ω₂.1 A₀ s :=
            congrFun (congrArg Prod.fst h) (Fin.last s)
          have hlt : s < upperStopTime ω₁.1 A₀ ↔ s < upperStopTime ω₂.1 A₀ := by
            rw [lt_upperStopTime_iff, lt_upperStopTime_iff, upperActive_def, upperActive_def, htr]
          have hU : upperUnexplored ω₁.1 A₀ s = upperUnexplored ω₂.1 A₀ s := by
            simp only [upperUnexplored_def, htr]
          simp [g_y, G, hlt, hU]).stronglyMeasurable
      have h1 := integral_mul_upperStep P A₀ p s hg_y (fun _ b ↦ if b y = true then (1 : ℝ) else 0)
      have hbe : ∀ k : Fin P.m,
          stepBernoulliExpectation P p k (fun b ↦ if b y = true then 1 else 0) =
            (clampedProb (P.c k y.type * p) : ℝ) := fun k ↦ by
        have h := stepBernoulliExpectation_sum_indicator P p k {y} (fun _ ↦ (1 : ℝ))
        simpa only [Finset.sum_singleton, mul_one] using h
      simp_rw [hbe] at h1
      rw [h1, ← integral_const_mul qMax]
      refine integral_mono (integrable_of_exploreFiltration (hg_y.mul ((measurable_of_comap_explore
        fun _ _ h ↦ by rw [upperStepType_eq_of_exploreHist h le_rfl]).stronglyMeasurable)) p)
        ((integrable_of_exploreFiltration hg_y p).const_mul qMax) fun ω ↦ ?_
      dsimp only [g_y]; split_ifs with hgy
      · simpa using hq (upperStepType ω.1 A₀ s) y.type
      · simp
    calc (∑ y : P.Vertex n, ∫ ω, (if ω ∈ G s ∧ y ∉ upperUnexplored ω.1 A₀ s then (1 : ℝ) else 0) *
            (if upperEdgeVar ω.1 A₀ ω.2 s y = true then (1 : ℝ) else 0) ∂(exploreMeasure P p n))
        ≤ ∑ y : P.Vertex n, qMax * ∫ ω, (if ω ∈ G s ∧ y ∉ upperUnexplored ω.1 A₀ s then (1 : ℝ)
            else 0) ∂(exploreMeasure P p n) := Finset.sum_le_sum fun y _ ↦ hstep_y y
      _ = qMax * ∫ ω, (∑ y : P.Vertex n,
            if ω ∈ G s ∧ y ∉ upperUnexplored ω.1 A₀ s then (1 : ℝ) else 0)
            ∂(exploreMeasure P p n) := by
          rw [← Finset.mul_sum, ← integral_finsetSum _ fun y _ ↦ integrable_of_restrict_range s
            (fun ω₁ ω₂ hG _ ↦ by simp [G, hG]) p]
      _ ≤ qMax * ∫ _ω, M₀ / P.uMin ∂(exploreMeasure P p n) := by
          refine mul_le_mul_of_nonneg_left (integral_mono (integrable_of_restrict_range s
            (fun ω₁ ω₂ hG _ ↦ Finset.sum_congr rfl fun y _ ↦ by simp [G, hG]) p)
            (integrable_const _) fun ω ↦ ?_) hq0
          by_cases hGs : ω ∈ G s
          · have hsum : (∑ y : P.Vertex n,
                if ω ∈ G s ∧ y ∉ upperUnexplored ω.1 A₀ s then (1 : ℝ) else 0) =
                ((Finset.univ \ upperUnexplored ω.1 A₀ s).card : ℝ) := by
              have h1 : (∑ y : P.Vertex n,
                  if ω ∈ G s ∧ y ∉ upperUnexplored ω.1 A₀ s then (1 : ℝ) else 0) =
                  ∑ _y ∈ Finset.univ.filter (· ∉ upperUnexplored ω.1 A₀ s), (1 : ℝ) := by
                simp only [hGs, true_and, Finset.sum_filter]
              rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sdiff_eq_filter]
            rw [hsum, le_div_iff₀ huMin, mul_comm]; exact hGs.2
          · simpa [hGs] using div_nonneg hM0 huMin.le
      _ = (M₀ / P.uMin) * qMax := by
          simp [integral_const, measureReal_def, mul_comm]
  calc ∑ s ∈ Finset.range t, ∑ y : P.Vertex n, ∫ ω, (if ω ∈ G s ∧ y ∉ upperUnexplored ω.1 A₀ s
          then (1 : ℝ) else 0) * (if upperEdgeVar ω.1 A₀ ω.2 s y = true then (1 : ℝ) else 0)
          ∂(exploreMeasure P p n)
      ≤ ∑ _s ∈ Finset.range t, (M₀ / P.uMin) * qMax := Finset.sum_le_sum hs_le
    _ = (t : ℝ) * (M₀ / P.uMin) * qMax := by simp [mul_assoc]

end

end StoppedMGFTails

end Papers.arxiv_2411_02898
