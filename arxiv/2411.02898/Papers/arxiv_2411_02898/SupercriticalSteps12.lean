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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2411_02898.ExplorationTails

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Supercritical Phase Transition: Steps 1 and 2

Formalizes Steps 1 and 2 (`P.perronRoot * lam > 1`) of `MultiGraph.tex` Section 3.2 under standard
Lean axioms: unstopped `lowerWalk` survival (`step1_lower_survival`), quantitative ghost-birth
count and MGF tail (`upperGhostCount`, `prob_upperGhostCount_ge_four_le`), and Step 2 singleton and
general `o(n / log n)` active-frontier gap bounds (`step2_singleton_prob_le`,
`step2_upper_active_gap`).
-/

public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal NNReal Topology

private lemma sum_card_inter_typeSet (P : GraphModelParams) {n : ℕ} (S : Finset (P.Vertex n)) :
    ∑ l : Fin P.m, (S ∩ P.typeSet n l).card = S.card := by
  classical
  rw [← Finset.card_biUnion fun _ _ _ _ hne ↦
    (P.disjoint_typeSet n hne).mono Finset.inter_subset_right Finset.inter_subset_right]
  refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, P.mem_typeSet_iff, true_and]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨x.type, hx, rfl⟩⟩

private lemma uDotVec_le_card (P : GraphModelParams) {n : ℕ} (S : Finset (P.Vertex n)) :
    ∑ l : Fin P.m, P.perronVec l * ((S ∩ P.typeSet n l).card : ℝ) ≤ (S.card : ℝ) :=
  (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (P.perronVec_le_one l)
    (Nat.cast_nonneg _)).trans_eq (by simp_rw [one_mul]; exact_mod_cast sum_card_inter_typeSet P S)

private lemma uMin_mul_card_le_uDotVec (P : GraphModelParams) {n : ℕ} (S : Finset (P.Vertex n)) :
    P.uMin * (S.card : ℝ) ≤ ∑ l : Fin P.m, P.perronVec l * ((S ∩ P.typeSet n l).card : ℝ) := by
  rw [show (S.card : ℝ) = ∑ l : Fin P.m, ((S ∩ P.typeSet n l).card : ℝ) from by
    exact_mod_cast (sum_card_inter_typeSet P S).symm, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ ↦
    mul_le_mul_of_nonneg_right (P.uMin_le_perronVec l) (by positivity)

private lemma exists_neg_theta_mgf_le {α : ℝ} (hα : 1 < α) :
    ∃ θ₀ < 0, ∃ d > 0, -θ₀ + α * (Real.exp θ₀ - 1) ≤ -d := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  let θ₀ : ℝ := -(α - 1) / α; let d : ℝ := (α - 1) ^ 2 / (2 * α)
  have hθ₀ : θ₀ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hα)) hα_pos
  let f : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 / 2 - Real.exp t
  have hderiv : ∀ t : ℝ, HasDerivAt f (1 + t - Real.exp t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    convert (h1.add h2).sub (Real.hasDerivAt_exp t) using 1
  have hanti := antitone_of_deriv_nonpos (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ by rw [(hderiv t).deriv]; linarith [Real.add_one_le_exp t]) hθ₀.le
  dsimp only [f] at hanti; norm_num at hanti
  have hid : -θ₀ + α * (θ₀ + θ₀ ^ 2 / 2) = -d := by dsimp only [θ₀, d]; field_simp; ring
  exact ⟨θ₀, hθ₀, d, div_pos (sq_pos_of_pos (sub_pos.mpr hα)) (by positivity), by
    linarith [mul_le_mul_of_nonneg_left (by linarith : Real.exp θ₀ - 1 ≤ θ₀ + θ₀ ^ 2 / 2)
      hα_pos.le]⟩

private noncomputable def maxC (P : GraphModelParams) : ℝ :=
  Finset.univ.sup' ⟨(⟨0, P.hm⟩, ⟨0, P.hm⟩), Finset.mem_univ _⟩ fun kl ↦ P.c kl.1 kl.2

private lemma c_le_maxC (P : GraphModelParams) (k l : Fin P.m) : P.c k l ≤ maxC P :=
  Finset.le_sup' (fun kl : Fin P.m × Fin P.m ↦ P.c kl.1 kl.2) (Finset.mem_univ (k, l))

private lemma clampedProb_mul_div_le (P : GraphModelParams) {lam : ℝ} (hlam : 0 ≤ lam)
    {n : ℕ} (hn : (0 : ℝ) < n) (k l : Fin P.m) :
    (clampedProb (P.c k l * (lam / n)) : ℝ) ≤ maxC P * lam / n := by
  refine (clampedProb_coe_le (mul_nonneg (P.hc_nonneg k l) (div_nonneg hlam hn.le))).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (c_le_maxC P k l) hlam) hn.le

private lemma eventually_mul_c_div_nat_le_one (P : GraphModelParams) (lam : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ k l : Fin P.m, P.c k l * (lam / (n : ℝ)) ≤ 1 := by
  filter_upwards [eventually_ge_atTop (Nat.ceil (maxC P * |lam|) + 1)] with n hn k l
  rw [← mul_div_assoc, div_le_one (Nat.cast_pos.mpr (by omega))]
  exact ((mul_le_mul_of_nonneg_left (le_abs_self lam) (P.hc_nonneg k l)).trans
    (mul_le_mul_of_nonneg_right (c_le_maxC P k l) (abs_nonneg lam))).trans
    ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (maxC P * |lam|) ≤ n)))

private lemma uDotS_init_nonneg (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) : 0 ≤ uDotS P A₀ ω 0 := by
  rw [uDotS_def, upperWalk_def, uDotVec_init_eq]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (P.perronVec_nonneg l) (Nat.cast_nonneg _)

private lemma two_mul_sub_lt_mul_floor {ε₀ β y c : ℝ} (hε₀ : 0 < ε₀) (hy : 0 ≤ y)
    (hc : c ≤ ε₀ * β) : c * y - ε₀ < ε₀ * (⌊β * y⌋₊ : ℝ) := by
  nlinarith [mul_le_mul_of_nonneg_right hc hy, Nat.lt_floor_add_one (β * y)]

/-! ### 1. Unstopped `lowerWalk` survival (`step1_lower_survival`) -/

private lemma lowerStep_eq_walk {P : GraphModelParams} {n : ℕ} {A₀ : Finset (P.Vertex n)}
    (δ : ℝ) (ω : ExploreSample P n) (t : ℕ) (l : Fin P.m) :
    lowerWalk P A₀ δ ω (t + 1) l = lowerWalk P A₀ δ ω t l +
      ((lowerTargetSet P ω.1 A₀ δ t ∩ P.typeSet n l).sum fun y ↦
        if lowerStepVars P A₀ δ ω t y then (1 : ℤ) else 0) -
      if l = lowerStepType ω.1 A₀ δ t then (1 : ℤ) else 0 := by
  rw [lowerWalk_def, walkFromOffspring_succ, lowerOffspring_def]
  congr 2; refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [lowerStepVars_def, ite_eq_left (Finset.mem_inter.mp hy).1]

private lemma lowerTargetSet_eq_of_exploreHist {P : GraphModelParams} {n : ℕ}
    {A₀ : Finset (P.Vertex n)} {δ : ℝ} {t : ℕ} {ω₁ ω₂ : ExploreSample P n}
    (h : exploreHist (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) A₀ t ω₁ =
      exploreHist (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) A₀ t ω₂) :
    lowerTargetSet P ω₁.1 A₀ δ t = lowerTargetSet P ω₂.1 A₀ δ t := by
  have htr : lowerExplore ω₁.1 A₀ δ t = lowerExplore ω₂.1 A₀ δ t :=
    congrFun (congrArg Prod.fst h) (Fin.last t)
  have hlt : t < lowerStopTime ω₁.1 A₀ δ ↔ t < lowerStopTime ω₂.1 A₀ δ := by
    rw [lt_lowerStopTime_iff, lt_lowerStopTime_iff]
    exact (congrArg (fun s ↦ canContinueLowerState P n δ s = true) htr).to_iff
  rw [lowerTargetSet_def, lowerTargetSet_def]; simp only [hlt, lowerUnexplored_def, htr]

/-- Even past `lowerStopTime`, each type block of `lowerTargetSet` has exact cardinality
`lowerCutoff P n δ l` whenever `0 ≤ δ`. -/
theorem card_lowerTargetSet_inter_typeSet (P : GraphModelParams) {n : ℕ}
    (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n)) {δ : ℝ} (hδ : 0 ≤ δ)
    (t : ℕ) (l : Fin P.m) :
    (lowerTargetSet P G A₀ δ t ∩ P.typeSet n l).card = lowerCutoff P n δ l := by
  by_cases ht : t < lowerStopTime G A₀ δ
  · rw [lowerTargetSet_of_lt P ht, lowerSubsetDelta_inter_typeSet]
    exact card_lowerSubsetDeltaType (((canContinueLower_eq_true_iff G A₀ δ t).mp
      ((lt_lowerStopTime_iff G A₀ δ t).mp ht)).2 l)
  · rw [lowerTargetSet_of_ge P (not_lt.mp ht), show (Finset.univ.biUnion fun k ↦
        takeSmallest (P.typeSet n k) (lowerCutoff P n δ k)) ∩ P.typeSet n l =
        takeSmallest (P.typeSet n l) (lowerCutoff P n δ l) by
      ext y; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        P.mem_typeSet_iff]
      exact ⟨fun ⟨⟨k, hyk⟩, hyl⟩ ↦ ((P.mem_typeSet_iff n k y).mp
        (takeSmallest_subset _ _ hyk) ▸ hyl) ▸ hyk, fun hy ↦ ⟨⟨l, hy⟩,
          (P.mem_typeSet_iff n l y).mp (takeSmallest_subset _ _ hy)⟩⟩,
      card_takeSmallest, P.card_typeSet, min_eq_left (lowerCutoff_le_typeCard P n hδ l)]

/-- Unstopped one-step conditional MGF bound for `uDotW` when `θ ≤ 0` and `0 ≤ δ`. -/
theorem integral_mul_exp_uDotW_succ_le_of_nonpos_unstopped (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) {δ p r θ C : ℝ} (hδ : 0 ≤ δ) (hp : 0 ≤ p)
    (hp1 : ∀ k l, P.c k l * p ≤ 1)
    (hr : ∀ l : Fin P.m, r * (P.a l * (n : ℝ)) ≤ (lowerCutoff P n δ l : ℝ))
    (hθ : θ ≤ 0) (t : ℕ) {g : ExploreSample P n → ℝ}
    (hg : StronglyMeasurable[(lowerFiltration P A₀ δ t)] g) (hg0 : ∀ ω, 0 ≤ g ω)
    (hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) ≤ C) :
    ∫ ω, g ω * Real.exp (θ * uDotW P A₀ δ ω (t + 1)) ∂(exploreMeasure P p n) ≤
      C * ∫ ω, g ω * Real.exp (θ * uDotW P A₀ δ ω t) ∂(exploreMeasure P p n) :=
  (integral_mul_exp_walk_step_ad_le (lowerAdapter A₀ δ) p t (lowerWalk P A₀ δ)
    (fun _ _ h ↦ lowerWalk_eq_of_exploreHist h t le_rfl)
    (fun ω ↦ lowerTargetSet P ω.1 A₀ δ t) (fun _ _ h ↦ lowerTargetSet_eq_of_exploreHist h)
    (fun ω l ↦ lowerStep_eq_walk δ ω t l) hg hg0 (fun ω _ ↦
      stepBernoulliExpectation_exp_le_of_nonpos P hp hp1 (lowerStepType ω.1 A₀ δ t)
        (lowerTargetSet P ω.1 A₀ δ t) (fun l ↦ by
          rw [card_lowerTargetSet_inter_typeSet P ω.1 A₀ hδ t l]; exact hr l) hθ)
    (B := fun k ↦ Real.exp
      (P.perronVec k * (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))))).trans
    (integral_mul_B_le_const (lowerAdapter A₀ δ) t hC
      (fun _ _ h ↦ lowerWalk_eq_of_exploreHist h t le_rfl) hg hg0 θ p)

/-- Unstopped finite-horizon hitting probability bound for `lowerWalk` reaching `0` by time `N`. -/
theorem prob_lowerWalk_hitZero_within_le (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) {δ p r θ : ℝ} (hδ : 0 ≤ δ) (hp : 0 ≤ p)
    (hp1 : ∀ k l, P.c k l * p ≤ 1)
    (hr : ∀ l : Fin P.m, r * (P.a l * (n : ℝ)) ≤ (lowerCutoff P n δ l : ℝ)) (hθ : θ ≤ 0)
    (hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) ≤ 1)
    (N : ℕ) :
    (exploreMeasure P p n).real {ω | ∃ t ≤ N, lowerWalk P A₀ δ ω t = 0} ≤
      Real.exp (θ * ∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ)) := by
  let τ : ExploreSample P n → ℕ := fun ω ↦ truncatedHitZero (lowerWalk P A₀ δ ω) N
  let X : ExploreSample P n → ℕ → ℝ := fun ω t ↦ Real.exp (θ * uDotW P A₀ δ ω t)
  have hstop := stopped_exp_integral_le (cond := canContinueLowerState P n δ)
    (mask := lowerSubsetDelta P n δ) (A₀ := A₀) p 1 one_pos X
    (fun t ↦ (measurable_of_comap_explore fun _ _ h ↦ by
      simp [X, uDotW_def, lowerWalk_eq_of_exploreHist h t le_rfl]).stronglyMeasurable)
    τ (isStoppingTime_truncatedHitZero_lower P A₀ δ N) (fun t g hg hg0 _ ↦
      integral_mul_exp_uDotW_succ_le_of_nonpos_unstopped P A₀ hδ hp hp1 hr hθ t hg hg0 hC) N
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := exploreMeasure P p n)
    (f := fun ω ↦ (1 : ℝ) ^ (-(Nat.cast (min (τ ω) N) : ℤ)) * X ω (min (τ ω) N))
    (ae_of_all _ fun _ ↦ mul_nonneg (by simp) (Real.exp_pos _).le)
    (integrable_of_restrict_range N (fun ω₁ ω₂ hG hζ ↦ by
      have heqW := lowerWalk_eq_of_exploreHist (exploreHist_eq_of_restrict
        (cond := canContinueLowerState P n δ) (mask := lowerSubsetDelta P n δ) (A₀ := A₀)
        le_rfl hG hζ)
      dsimp only [X]
      rw [uDotW_def, uDotW_def, show min (τ ω₁) N = min (τ ω₂) N from by
        simp [τ, truncatedHitZero_congr fun s hs ↦ heqW s hs], heqW _ (min_le_right _ _)]) p) 1
  have hsub : {ω : ExploreSample P n | ∃ t ≤ N, lowerWalk P A₀ δ ω t = 0} ⊆
      {ω | 1 ≤ (1 : ℝ) ^ (-(Nat.cast (min (τ ω) N) : ℤ)) * X ω (min (τ ω) N)} := by
    rintro ω ⟨t, ht, ht0⟩; change 1 ≤ _
    rw [min_eq_left (truncatedHitZero_le _ N)]
    simp [X, uDotW_def, uDotVec_def,
      truncatedHitZero_eq_zero_of_exists (lowerWalk P A₀ δ ω) N ⟨t, ht, ht0⟩]
  have h0 : ∫ ω, X ω 0 ∂(exploreMeasure P p n) =
      Real.exp (θ * ∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ)) := by
    simp [X, uDotW_def, lowerWalk_def, uDotVec_init_eq]
  rw [one_mul] at hmarkov; exact (measureReal_mono hsub).trans (hmarkov.trans (hstop.trans h0.le))

/-- Unstopped eventual zero-hitting bound for `lowerWalk` over all `t : ℕ`. -/
theorem prob_lowerWalk_hitZero_unstopped_le (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) {δ p r θ : ℝ} (hδ : 0 ≤ δ) (hp : 0 ≤ p)
    (hp1 : ∀ k l, P.c k l * p ≤ 1)
    (hr : ∀ l : Fin P.m, r * (P.a l * (n : ℝ)) ≤ (lowerCutoff P n δ l : ℝ)) (hθ : θ ≤ 0)
    (hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) ≤ 1) :
    (exploreMeasure P p n).real {ω | ∃ t : ℕ, lowerWalk P A₀ δ ω t = 0} ≤
      Real.exp (θ * ∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ)) := by
  let E : ℕ → Set (ExploreSample P n) := fun N ↦ {ω | ∃ t ≤ N, lowerWalk P A₀ δ ω t = 0}
  rw [show {ω : ExploreSample P n | ∃ t : ℕ, lowerWalk P A₀ δ ω t = 0} = ⋃ N : ℕ, E N from by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, t, le_rfl, ht⟩, fun ⟨_, t, _, ht⟩ ↦ ⟨t, ht⟩⟩,
    measureReal_def, (show Monotone E from fun _ _ hN ω ⟨t, ht, ht0⟩ ↦
      ⟨t, ht.trans hN, ht0⟩).measure_iUnion]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le fun N ↦
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mpr
      (prob_lowerWalk_hitZero_within_le P A₀ hδ hp hp1 hr hθ hC N))).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

/-- **Step 1 (`MultiGraph.tex:722-724`)**: when `1 < P.perronRoot * lam * (1 - δ)`, there exists
`γ > 0` such that eventually in `n`, for all `A₀` with `|A₀| ≥ γ * log n`, the unstopped
`lowerWalk` dies out with probability at most `n ^ (-3)` (and at most `n ^ (-2)`). -/
theorem step1_lower_survival (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hsup : 1 < P.perronRoot * lam * (1 - δ)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ A₀ : Finset (P.Vertex n),
      γ * Real.log n ≤ (A₀.card : ℝ) →
      (exploreMeasure P (lam / n) n).real {ω | ∃ t : ℕ, lowerWalk P A₀ δ ω t = 0} ≤
          (n : ℝ) ^ (-(3 : ℝ)) ∧
        (exploreMeasure P (lam / n) n).real {ω | ∃ t : ℕ, lowerWalk P A₀ δ ω t = 0} ≤
          (n : ℝ) ^ (-(2 : ℝ)) := by
  have hμlam : 0 < P.perronRoot * lam := mul_pos (pos_of_mul_pos_left
    (by linarith : 0 < P.perronRoot * (lam * (1 - δ))) (mul_pos hlam (sub_pos.mpr hδ1)).le) hlam
  let r : ℝ := (1 / (P.perronRoot * lam) + (1 - δ)) / 2
  have h1lt : 1 / (P.perronRoot * lam) < 1 - δ := (div_lt_iff₀ hμlam).mpr (by linarith)
  obtain ⟨θ₀, hθ₀_neg, d, hd_pos, hd_le⟩ := exists_neg_theta_mgf_le (by
    have h1 := (div_lt_iff₀ hμlam).mp (by dsimp only [r]; linarith : 1 / (P.perronRoot * lam) < r)
    linarith : 1 < r * lam * P.perronRoot)
  have huMin : 0 < P.uMin := P.uMin_pos hconn
  let γ : ℝ := 3 / (P.uMin * (-θ₀))
  refine ⟨γ, div_pos (by norm_num) (mul_pos huMin (neg_pos.mpr hθ₀_neg)), ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_lowerCutoff_ge P
    (by dsimp only [r]; linarith : r < 1 - δ), eventually_mul_c_div_nat_le_one P lam] with
    n hn hcut hc A₀ hA₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hC : ∀ k : Fin P.m, Real.exp (P.perronVec k * (-θ₀ +
      r * (n : ℝ) * (lam / (n : ℝ)) * P.perronRoot * (Real.exp θ₀ - 1))) ≤ 1 := fun k ↦ by
    rw [Real.exp_le_one_iff, mul_assoc r, mul_div_cancel₀ lam hn_pos.ne']
    exact mul_nonpos_of_nonneg_of_nonpos (P.perronVec_nonneg k) (by linarith)
  have hdot : γ * P.uMin * Real.log (n : ℝ) ≤
      ∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ) :=
    (by ring : γ * P.uMin * Real.log (n : ℝ) = P.uMin * (γ * Real.log (n : ℝ))) ▸
      (mul_le_mul_of_nonneg_left hA₀ huMin.le).trans (uMin_mul_card_le_uDotVec P A₀)
  have h3 : (exploreMeasure P (lam / n) n).real {ω | ∃ t : ℕ, lowerWalk P A₀ δ ω t = 0} ≤
      (n : ℝ) ^ (-(3 : ℝ)) := by
    refine (prob_lowerWalk_hitZero_unstopped_le P A₀ hδ0 (div_nonneg hlam.le hn_pos.le)
      hc hcut hθ₀_neg.le hC).trans ?_
    rw [Real.rpow_def_of_pos hn_pos, Real.exp_le_exp]
    exact (mul_le_mul_of_nonpos_left hdot hθ₀_neg.le).trans_eq (by
      dsimp only [γ]; field_simp [huMin.ne', hθ₀_neg.ne])
  exact ⟨h3, h3.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))⟩

/-! ### 2. Quantitative Ghost-Birth Count and Exponential MGF Bound -/

/-- Bounded-active-support count of ghost births on steps `s < min t τ` where
`uMin * |V \ U_s| ≤ M₀`. -/
@[expose] noncomputable def upperGhostCount (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) (ω : ExploreSample P n) (t : ℕ) (M₀ : ℝ) : ℕ :=
  ∑ s ∈ Finset.range t, if s < upperStopTime ω.1 A₀ ∧
      P.uMin * ((Finset.univ \ upperUnexplored ω.1 A₀ s).card : ℝ) ≤ M₀ then
    ((Finset.univ \ upperUnexplored ω.1 A₀ s).filter
      fun y ↦ ω.2 s (upperStepType ω.1 A₀ s) y = true).card else 0

/-- Definitional unfolding of `upperGhostCount`. -/
theorem upperGhostCount_def (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) (t : ℕ) (M₀ : ℝ) :
    upperGhostCount P A₀ ω t M₀ = ∑ s ∈ Finset.range t, if s < upperStopTime ω.1 A₀ ∧
        P.uMin * ((Finset.univ \ upperUnexplored ω.1 A₀ s).card : ℝ) ≤ M₀ then
      ((Finset.univ \ upperUnexplored ω.1 A₀ s).filter
        fun y ↦ ω.2 s (upperStepType ω.1 A₀ s) y = true).card else 0 := rfl

/-- At `t = 0`, `upperGhostCount` vanishes. -/
@[simp] theorem upperGhostCount_zero (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) (M₀ : ℝ) : upperGhostCount P A₀ ω 0 M₀ = 0 := by
  rw [upperGhostCount_def, Finset.range_zero, Finset.sum_empty]

/-- One-step recurrence for `upperGhostCount`. -/
@[simp] theorem upperGhostCount_succ (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) (t : ℕ) (M₀ : ℝ) :
    upperGhostCount P A₀ ω (t + 1) M₀ = upperGhostCount P A₀ ω t M₀ +
      if t < upperStopTime ω.1 A₀ ∧
          P.uMin * ((Finset.univ \ upperUnexplored ω.1 A₀ t).card : ℝ) ≤ M₀ then
        ((Finset.univ \ upperUnexplored ω.1 A₀ t).filter
          fun y ↦ ω.2 t (upperStepType ω.1 A₀ t) y = true).card else 0 := by
  rw [upperGhostCount_def, upperGhostCount_def, Finset.sum_range_succ]

/-- Monotonicity of `upperGhostCount` in the threshold `M₀`. -/
theorem upperGhostCount_mono (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) (t : ℕ) {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) :
    upperGhostCount P A₀ ω t M₁ ≤ upperGhostCount P A₀ ω t M₂ := by
  rw [upperGhostCount_def, upperGhostCount_def]
  refine Finset.sum_le_sum fun s _ ↦ ?_; split_ifs with h1 h2 h2
  exacts [le_rfl, False.elim (h2 ⟨h1.1, h1.2.trans hM⟩), Nat.zero_le _, le_rfl]

private lemma upperWalk_sub_upperActive_eq (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) (ω : ExploreSample P n) :
    ∀ {t : ℕ}, t ≤ upperStopTime ω.1 A₀ → ∀ l : Fin P.m,
      upperWalk P A₀ ω t l - ((upperActive ω.1 A₀ t ∩ P.typeSet n l).card : ℤ) =
        ∑ s ∈ Finset.range t, ((((Finset.univ \ upperUnexplored ω.1 A₀ s).filter
          fun y ↦ ω.2 s (upperStepType ω.1 A₀ s) y = true) ∩ P.typeSet n l).card : ℤ) := by
  classical
  intro t ht l; induction t with
  | zero => simp
  | succ t ih =>
    have htlt : t < upperStopTime ω.1 A₀ := Nat.lt_of_succ_le ht
    have hAne : (upperActive ω.1 A₀ t).Nonempty := (lt_upperStopTime_iff ω.1 A₀ t).mp htlt
    set v := (upperActive ω.1 A₀ t).min' hAne
    have hk : upperStepType ω.1 A₀ t = v.type :=
      upperStepType_eq_of_chosen ω.1 A₀ (upperChosenVertex_of_lt ω.1 A₀ htlt)
    have hA_succ : ((upperActive ω.1 A₀ (t + 1) ∩ P.typeSet n l).card : ℤ) =
        ((upperActive ω.1 A₀ t ∩ P.typeSet n l).card : ℤ) -
          (if l = upperStepType ω.1 A₀ t then 1 else 0) +
          (((upperUnexplored ω.1 A₀ t).filter (fun y ↦ ω.1.Adj v y) ∩ P.typeSet n l).card : ℤ) := by
      rw [upperActive_def, upperExplore_succ, upperStep_of_nonempty ω.1 hAne,
        Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
          ((upperState_disjoint_AU ω.1 A₀ t).mono (Finset.inter_subset_left.trans
            (Finset.erase_subset _ _)) (Finset.inter_subset_left.trans (Finset.filter_subset _ _))),
        Nat.cast_add, show (upperExplore ω.1 A₀ t).A.min' hAne = v from rfl,
        show (upperActive ω.1 A₀ t).erase v ∩ P.typeSet n l =
          (upperActive ω.1 A₀ t ∩ P.typeSet n l).erase v by ext y; simp]
      by_cases hl : l = upperStepType ω.1 A₀ t
      · have hvm : v ∈ upperActive ω.1 A₀ t ∩ P.typeSet n l := Finset.mem_inter.mpr
          ⟨Finset.min'_mem _ hAne, (P.mem_typeSet_iff n l v).mpr (hl.trans hk).symm⟩
        rw [Finset.card_erase_of_mem hvm]; zify [Finset.card_pos.mpr ⟨v, hvm⟩]; simp [hl]
      · rw [Finset.erase_eq_of_notMem fun h ↦
          hl ((P.mem_typeSet_iff n l v).mp (Finset.mem_inter.mp h).2 ▸ hk).symm]; simp [hl]
    have hoff : upperOffspring P A₀ ω t l =
        (((upperUnexplored ω.1 A₀ t).filter (fun y ↦ ω.1.Adj v y) ∩ P.typeSet n l).card : ℤ) +
        ((((Finset.univ \ upperUnexplored ω.1 A₀ t).filter fun y ↦
          ω.2 t (upperStepType ω.1 A₀ t) y = true) ∩ P.typeSet n l).card : ℤ) := by
      have hs1 : ∑ y ∈ (P.typeSet n l).filter (fun y ↦ y ∈ upperUnexplored ω.1 A₀ t),
          (if upperEdgeVar ω.1 A₀ ω.2 t y then (1 : ℤ) else 0) =
          ∑ y ∈ (P.typeSet n l).filter (fun y ↦ y ∈ upperUnexplored ω.1 A₀ t),
            if ω.1.Adj v y then (1 : ℤ) else 0 := Finset.sum_congr rfl fun y hy ↦ by
        rw [upperEdgeVar_of_lt ω.1 A₀ ω.2 t y ⟨htlt, (Finset.mem_filter.mp hy).2⟩]
        by_cases ha : ω.1.Adj v y <;> simp [v, ha]
      have hs2 : ∑ y ∈ (P.typeSet n l).filter (fun y ↦ ¬ y ∈ upperUnexplored ω.1 A₀ t),
          (if upperEdgeVar ω.1 A₀ ω.2 t y then (1 : ℤ) else 0) =
          ∑ y ∈ (P.typeSet n l).filter (fun y ↦ ¬ y ∈ upperUnexplored ω.1 A₀ t),
            if ω.2 t (upperStepType ω.1 A₀ t) y = true then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun y hy ↦ by
          rw [upperEdgeVar_of_not_lt ω.1 A₀ ω.2 t y (fun h ↦ (Finset.mem_filter.mp hy).2 h.2)]
      rw [upperOffspring_def, ← Finset.sum_filter_add_sum_filter_not (P.typeSet n l)
        (fun y ↦ y ∈ upperUnexplored ω.1 A₀ t), hs1, hs2, Finset.sum_boole, Finset.sum_boole]
      congr 1 <;> exact congrArg (Nat.cast (R := ℤ)) (congrArg Finset.card (by
        ext y; simp [Finset.mem_sdiff]; tauto))
    rw [upperWalk_succ, hA_succ, hoff, Finset.sum_range_succ, ← ih htlt.le]; ring

/-- On `{t ≤ upperStopTime ω.1 A₀}` and `{uDotS t - uDotS 0 + upperITerm t < B}`, every step
`s < t` satisfies `uMin * |V \ U_s| ≤ uDotS 0 + B`, and `uDotS - uDot(upperActive)` is bounded
by `upperGhostCount`. -/
theorem uDotS_sub_uDot_upperActive_le_upperGhostCount (P : GraphModelParams) {n : ℕ}
    (A₀ : Finset (P.Vertex n)) (ω : ExploreSample P n) {t : ℕ} {B : ℝ}
    (ht : t ≤ upperStopTime ω.1 A₀)
    (hlt : uDotS P A₀ ω t - uDotS P A₀ ω 0 + upperITerm P A₀ ω t < B) :
    (∀ s < t, s < upperStopTime ω.1 A₀ ∧
      P.uMin * ((Finset.univ \ upperUnexplored ω.1 A₀ s).card : ℝ) ≤ uDotS P A₀ ω 0 + B) ∧
    uDotS P A₀ ω t - ∑ l : Fin P.m, P.perronVec l *
        ((upperActive ω.1 A₀ t ∩ P.typeSet n l).card : ℝ) ≤
      (upperGhostCount P A₀ ω t (uDotS P A₀ ω 0 + B) : ℝ) := by
  let M₀ : ℝ := uDotS P A₀ ω 0 + B
  have hcond : ∀ s < t, s < upperStopTime ω.1 A₀ ∧
      P.uMin * ((Finset.univ \ upperUnexplored ω.1 A₀ s).card : ℝ) ≤ M₀ := fun s hs ↦ by
    have hsτ : s < upperStopTime ω.1 A₀ := hs.trans_le ht
    have hIR : P.uMin * ((upperRemoved ω.1 A₀ s).card : ℝ) ≤ upperITerm P A₀ ω s := by
      rw [card_upperRemoved, min_eq_left hsτ.le, upperITerm_def, stepITerm_def]
      exact (by simp [mul_comm] : P.uMin * (s : ℝ) = ∑ _ ∈ Finset.range s, P.uMin).trans_le
        (Finset.sum_le_sum fun _ _ ↦ P.uMin_le_perronVec _)
    have hAS : P.uMin * ((upperActive ω.1 A₀ s).card : ℝ) ≤ uDotS P A₀ ω s :=
      (uMin_mul_card_le_uDotVec P _).trans (by
        rw [uDotS_def, uDotVec_def]; exact Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
          (by exact_mod_cast upperActive_card_le_upperWalk A₀ ω hsτ.le l) (P.perronVec_nonneg l))
    have hcomb : P.uMin * ((Finset.univ \ upperUnexplored ω.1 A₀ s).card : ℝ) ≤ P.uMin *
        ((upperRemoved ω.1 A₀ s).card : ℝ) + P.uMin * ((upperActive ω.1 A₀ s).card : ℝ) := by
      rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ P.uMin_nonneg
      exact_mod_cast (Finset.card_le_card fun x hx ↦ (Finset.mem_union.mp (by
        rw [upperState_union_univ]; exact Finset.mem_univ _)).resolve_right
          (Finset.mem_sdiff.mp hx).2).trans (Finset.card_union_le _ _)
    exact ⟨hsτ, by linarith [uDotS_add_upperITerm_mono A₀ ω hs.le]⟩
  refine ⟨hcond, ?_⟩
  have heq : ∀ l : Fin P.m, (upperWalk P A₀ ω t l : ℝ) -
      ((upperActive ω.1 A₀ t ∩ P.typeSet n l).card : ℝ) =
      ∑ s ∈ Finset.range t, ((((Finset.univ \ upperUnexplored ω.1 A₀ s).filter fun y ↦
        ω.2 s (upperStepType ω.1 A₀ s) y = true) ∩ P.typeSet n l).card : ℝ) := fun l ↦ by
    have hz := congrArg (Int.cast (R := ℝ)) (upperWalk_sub_upperActive_eq P A₀ ω ht l)
    push_cast at hz; exact hz
  rw [show (upperGhostCount P A₀ ω t M₀ : ℝ) = ∑ s ∈ Finset.range t,
      (((Finset.univ \ upperUnexplored ω.1 A₀ s).filter fun y ↦
        ω.2 s (upperStepType ω.1 A₀ s) y = true).card : ℝ) from by
    rw [upperGhostCount_def, Nat.cast_sum]
    exact Finset.sum_congr rfl fun s hs ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hcond s (Finset.mem_range.mp hs)))],
    uDotS_def, uDotVec_def, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, heq, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun s _ ↦ uDotVec_le_card P _

private lemma upperGhostCount_eq_of_exploreHist {P : GraphModelParams} {n : ℕ}
    {A₀ : Finset (P.Vertex n)} {M₀ : ℝ} {t : ℕ} {ω₁ ω₂ : ExploreSample P n}
    (h : exploreHist upperCond id A₀ t ω₁ = exploreHist upperCond id A₀ t ω₂)
    {s : ℕ} (hs : s ≤ t) :
    upperGhostCount P A₀ ω₁ s M₀ = upperGhostCount P A₀ ω₂ s M₀ := by
  rw [upperGhostCount_def, upperGhostCount_def]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hit : i < t := (Finset.mem_range.mp hi).trans_le hs
  have htr : upperExplore ω₁.1 A₀ i = upperExplore ω₂.1 A₀ i :=
    congrFun (congrArg Prod.fst h) ⟨i, hit.trans (Nat.lt_succ_self t)⟩
  have hlt : i < upperStopTime ω₁.1 A₀ ↔ i < upperStopTime ω₂.1 A₀ := by
    rw [lt_upperStopTime_iff, lt_upperStopTime_iff, upperActive_def, upperActive_def, htr]
  have hζ : ω₁.2 i = ω₂.2 i := congrFun (congrArg Prod.snd h) ⟨i, hit⟩
  simp only [hlt, upperUnexplored_def, htr, upperStepType_eq_of_exploreHist h hit.le, hζ]

/-- Exponential MGF bound for `upperGhostCount P A₀ ω t M₀` when `θ ≥ 0` and `M₀ ≥ 0`. -/
theorem integral_exp_mul_upperGhostCount_le (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {n : ℕ} (A₀ : Finset (P.Vertex n))
    {p θ qMax M₀ : ℝ} (hθ : 0 ≤ θ) (hM₀ : 0 ≤ M₀)
    (hq : ∀ k l : Fin P.m, (clampedProb (P.c k l * p) : ℝ) ≤ qMax) (t : ℕ) :
    ∫ ω, Real.exp (θ * (upperGhostCount P A₀ ω t M₀ : ℝ)) ∂(exploreMeasure P p n) ≤
      Real.exp ((t : ℝ) * (M₀ / P.uMin) * qMax * (Real.exp θ - 1)) := by
  classical
  have huMin : 0 < P.uMin := P.uMin_pos hconn
  have hq0 : 0 ≤ qMax := (clampedProb_coe_nonneg _).trans (hq ⟨0, P.hm⟩ ⟨0, P.hm⟩)
  have heθ : 0 ≤ Real.exp θ - 1 := sub_nonneg.mpr (Real.one_le_exp hθ)
  let C : ℝ := Real.exp ((M₀ / P.uMin) * qMax * (Real.exp θ - 1))
  have hstep : ∀ s : ℕ,
      ∫ ω, Real.exp (θ * (upperGhostCount P A₀ ω (s + 1) M₀ : ℝ)) ∂(exploreMeasure P p n) ≤
        C * ∫ ω, Real.exp (θ * (upperGhostCount P A₀ ω s M₀ : ℝ)) ∂(exploreMeasure P p n) :=
    fun s ↦ by
      let S : ExploreSample P n → Finset (P.Vertex n) := fun ω ↦
        if s < upperStopTime ω.1 A₀ ∧
            P.uMin * ((Finset.univ \ upperUnexplored ω.1 A₀ s).card : ℝ) ≤ M₀
        then Finset.univ \ upperUnexplored ω.1 A₀ s else ∅
      have hS_sm : ∀ ω₁ ω₂, exploreHist upperCond id A₀ s ω₁ = exploreHist upperCond id A₀ s ω₂ →
          S ω₁ = S ω₂ := fun ω₁ ω₂ h ↦ by
        have htr : upperExplore ω₁.1 A₀ s = upperExplore ω₂.1 A₀ s :=
          congrFun (congrArg Prod.fst h) (Fin.last s)
        have hlt : s < upperStopTime ω₁.1 A₀ ↔ s < upperStopTime ω₂.1 A₀ := by
          rw [lt_upperStopTime_iff, lt_upperStopTime_iff, upperActive_def, upperActive_def, htr]
        simp only [S, hlt, upperUnexplored_def, htr]
      have hS_card : ∀ ω, ((S ω).card : ℝ) ≤ M₀ / P.uMin := fun ω ↦ by
        dsimp only [S]; split_ifs with h
        exacts [(le_div_iff₀ huMin).mpr (by linarith [h.2]), by simp [div_nonneg hM₀ huMin.le]]
      have hΔ_eq : ∀ ω, (upperGhostCount P A₀ ω (s + 1) M₀ : ℝ) =
          (upperGhostCount P A₀ ω s M₀ : ℝ) +
          ((S ω).filter fun y ↦ upperEdgeVar ω.1 A₀ ω.2 s y = true).card := fun ω ↦ by
        rw [upperGhostCount_succ, Nat.cast_add]; congr 1; dsimp only [S]; split_ifs with h
        · exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (Finset.filter_congr fun y hy ↦
            by rw [upperEdgeVar_of_not_lt ω.1 A₀ ω.2 s y
              (fun hlt ↦ (Finset.mem_sdiff.mp hy).2 hlt.2)]))
        · simp
      let gS : Finset (P.Vertex n) → ExploreSample P n → ℝ := fun S₀ ω ↦
        if S ω = S₀ then Real.exp (θ * (upperGhostCount P A₀ ω s M₀ : ℝ)) else 0
      have hgS_sm : ∀ S₀, StronglyMeasurable[(upperFiltration P A₀ s)] (gS S₀) := fun S₀ ↦
        (measurable_of_comap_explore fun ω₁ ω₂ h ↦ by
          simp [gS, hS_sm ω₁ ω₂ h, upperGhostCount_eq_of_exploreHist h le_rfl]).stronglyMeasurable
      let Φ : Finset (P.Vertex n) → Fin P.m → (P.Vertex n → Bool) → ℝ := fun S₀ _ b ↦
        Real.exp (θ * ((S₀.filter fun y ↦ b y = true).card : ℝ))
      have hΦ_eval : ∀ S₀ k, stepBernoulliExpectation P p k (Φ S₀ k) ≤
          Real.exp ((S₀.card : ℝ) * qMax * (Real.exp θ - 1)) := fun S₀ k ↦ by
        rw [show Φ S₀ k = fun b ↦ 1 * ∏ y ∈ S₀, if b y then Real.exp θ else 1 from by
          ext b; dsimp only [Φ]; rw [one_mul, Finset.prod_ite, Finset.prod_const_one, mul_one,
            Finset.prod_const, ← Real.exp_nat_mul]; congr 1; simp [mul_comm],
          stepBernoulliExpectation_prod, one_mul]
        have hprod : ∏ y ∈ S₀, (1 + (clampedProb (P.c k y.type * p) : ℝ) * (Real.exp θ - 1)) ≤
            ∏ _y ∈ S₀, Real.exp (qMax * (Real.exp θ - 1)) := Finset.prod_le_prod₀
          (fun _ _ ↦ add_nonneg zero_le_one (mul_nonneg (clampedProb_coe_nonneg _) heθ))
          fun y _ ↦ by
            have := mul_le_mul_of_nonneg_right (hq k y.type) heθ
            linarith [Real.add_one_le_exp (qMax * (Real.exp θ - 1))]
        exact hprod.trans_eq (by rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring)
      have hL : ∀ ω, Real.exp (θ * (upperGhostCount P A₀ ω (s + 1) M₀ : ℝ)) =
          ∑ S₀ : Finset (P.Vertex n), gS S₀ ω *
            Φ S₀ (upperStepType ω.1 A₀ s) (upperEdgeVar ω.1 A₀ ω.2 s) := fun ω ↦ by
        rw [Finset.sum_eq_single (S ω) (fun S₀ _ hne ↦ by simp [gS, hne.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h), hΔ_eq ω]; simp [gS, Φ, mul_add, Real.exp_add]
      have hR : ∀ ω, C * Real.exp (θ * (upperGhostCount P A₀ ω s M₀ : ℝ)) =
          ∑ S₀ : Finset (P.Vertex n), gS S₀ ω * C := fun ω ↦ by
        rw [Finset.sum_eq_single (S ω) (fun S₀ _ hne ↦ by simp [gS, hne.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [gS, mul_comm]
      have hintL : ∀ S₀, Integrable (fun ω ↦ gS S₀ ω * Φ S₀ (upperStepType ω.1 A₀ s)
          (upperEdgeVar ω.1 A₀ ω.2 s)) (exploreMeasure P p n) := fun S₀ ↦
        integrable_of_restrict_range (s + 1) (fun ω₁ ω₂ hG hζ ↦ by
          have hvar : upperEdgeVar ω₁.1 A₀ ω₁.2 s = upperEdgeVar ω₂.1 A₀ ω₂.2 s :=
            hG ▸ upperEdgeVar_congr_ghost ω₂.1 A₀ (congrFun hζ ⟨s, by simp⟩)
          rw [eq_of_measurable_comap (hgS_sm S₀).measurable
            (exploreHist_eq_of_restrict s.le_succ hG hζ), hvar, hG]) p
      have hintR : ∀ S₀, Integrable (fun ω ↦ gS S₀ ω * C) (exploreMeasure P p n) := fun S₀ ↦
        ((integrable_of_exploreFiltration (hgS_sm S₀) p).const_mul C).congr
          (ae_of_all _ fun _ ↦ mul_comm _ _)
      simp_rw [hL]; rw [integral_finsetSum _ fun S₀ _ ↦ hintL S₀]
      refine (Finset.sum_congr rfl fun S₀ _ ↦ integral_mul_upperStep P A₀ p s (hgS_sm S₀)
        (Φ S₀)).trans_le ((Finset.sum_le_sum fun S₀ _ ↦ integral_mono
          (integrable_of_exploreFiltration ((hgS_sm S₀).mul ((measurable_of_comap_explore
            fun _ _ h ↦ by rw [upperStepType_eq_of_exploreHist h le_rfl]).stronglyMeasurable)) p)
          (hintR S₀) fun ω ↦ by
            by_cases hS : S ω = S₀
            · refine mul_le_mul_of_nonneg_left ((hΦ_eval S₀ _).trans (Real.exp_le_exp.mpr ?_))
                (by simp [gS, hS, (Real.exp_pos _).le])
              have := mul_le_mul_of_nonneg_right (hS ▸ hS_card ω) (mul_nonneg hq0 heθ); linarith
            · simp [gS, hS]).trans_eq ?_)
      rw [← integral_finsetSum _ fun S₀ _ ↦ hintR S₀, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ (hR ω).symm)
  have hind : ∀ s : ℕ, ∫ ω, Real.exp (θ * (upperGhostCount P A₀ ω s M₀ : ℝ))
      ∂(exploreMeasure P p n) ≤ C ^ s := Nat.rec (by simp) fun s ih ↦ by
    rw [pow_succ']; exact (hstep s).trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
  exact (hind t).trans_eq (by dsimp only [C]; rw [← Real.exp_nat_mul]; congr 1; ring)

/-- Markov tail bound at level `4` and `θ = (3 / 4) * log n` for `upperGhostCount`, uniform
across all singleton starts `{x}` when `t = ⌊β * log n⌋₊` and `M₀ = 1 + Y₀ * t`. -/
theorem prob_upperGhostCount_ge_four_le (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam β Y₀ : ℝ} (hlam : 0 ≤ lam) (hβ : 0 ≤ β)
    (hY₀ : 0 ≤ Y₀) :
    ∀ᶠ n : ℕ in atTop, ∀ x : P.Vertex n,
      let t := ⌊β * Real.log n⌋₊
      (exploreMeasure P (lam / n) n).real
          {ω | 4 ≤ upperGhostCount P {x} ω t (1 + Y₀ * (t : ℝ))} ≤
        Real.exp 1 * (n : ℝ) ^ (-(3 : ℝ)) := by
  have huMin : 0 < P.uMin := P.uMin_pos hconn
  let K : ℝ := β * ((1 + Y₀ * β) / P.uMin) * (maxC P * lam)
  have hlog2_lim : Tendsto (fun n : ℕ ↦ K * (Real.log n / (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_const_nhds.mul
      (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).pow 2)
  filter_upwards [eventually_ge_atTop (max 3 (Nat.ceil (Real.exp 1))),
    hlog2_lim.eventually (Iic_mem_nhds zero_lt_one)] with n hn hK x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num)
    ((le_max_left _ _).trans hn))
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    simpa using Real.log_le_log (Real.exp_pos 1)
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn))
  let t : ℕ := ⌊β * Real.log n⌋₊; let M₀ : ℝ := 1 + Y₀ * (t : ℝ)
  let θ : ℝ := (3 / 4 : ℝ) * Real.log n
  have hθ : 0 ≤ θ := mul_nonneg (by norm_num) (zero_le_one.trans hlog1)
  let qMax : ℝ := maxC P * lam / n
  have hmgf := integral_exp_mul_upperGhostCount_le P hconn {x} (M₀ := M₀) hθ (by positivity)
    (clampedProb_mul_div_le P hlam hn_pos) t
  have hexp_θ : Real.exp θ = (n : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp only [θ]; rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  have ht_le : (t : ℝ) ≤ β * Real.log n := Nat.floor_le (mul_nonneg hβ (zero_le_one.trans hlog1))
  have hM₀_le : M₀ ≤ (1 + Y₀ * β) * Real.log n := by dsimp only [M₀]; nlinarith [ht_le, hlog1]
  have hq0 : 0 ≤ qMax := (clampedProb_coe_nonneg _).trans
    (clampedProb_mul_div_le P hlam hn_pos ⟨0, P.hm⟩ ⟨0, P.hm⟩)
  have hrate : (t : ℝ) * (M₀ / P.uMin) * qMax * (Real.exp θ - 1) ≤ 1 := by
    have hexp_sub : Real.exp θ - 1 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by rw [hexp_θ]; linarith
    have hnum : (t : ℝ) * (M₀ / P.uMin) * qMax * (Real.exp θ - 1) ≤
        K * ((Real.log n) ^ 2 * (n : ℝ) ^ (3 / 4 : ℝ) / n) :=
      (mul_le_mul (mul_le_mul (mul_le_mul ht_le (div_le_div_of_nonneg_right hM₀_le huMin.le)
        (by positivity) (mul_nonneg hβ (zero_le_one.trans hlog1))) le_rfl hq0
        (by positivity)) hexp_sub (sub_nonneg.mpr (Real.one_le_exp hθ)) (by positivity)).trans_eq
        (by dsimp only [K, qMax]; ring)
    have hrpow : (n : ℝ) ^ (3 / 4 : ℝ) / n = (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; norm_num
    rw [mul_div_assoc, hrpow, ← div_eq_mul_inv (Real.log n ^ 2), ← div_pow] at hnum
    exact hnum.trans (Set.mem_Iic.mp hK)
  have hint : Integrable (fun ω ↦ Real.exp (θ * (upperGhostCount P {x} ω t M₀ : ℝ)))
      (exploreMeasure P (lam / n) n) := integrable_of_restrict_range t (fun _ _ hG hζ ↦ by
    rw [upperGhostCount_eq_of_exploreHist (exploreHist_eq_of_restrict le_rfl hG hζ) le_rfl])
    (lam / n)
  have hsub : {ω : ExploreSample P n | 4 ≤ upperGhostCount P {x} ω t M₀} ⊆
      {ω | (n : ℝ) ^ (3 : ℝ) ≤ Real.exp (θ * (upperGhostCount P {x} ω t M₀ : ℝ))} :=
    fun ω hω ↦ (show (n : ℝ) ^ (3 : ℝ) = Real.exp (θ * 4) from by
      rw [Real.rpow_def_of_pos hn_pos]; congr 1; dsimp only [θ]; ring).trans_le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hω) hθ))
  dsimp only; rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
  exact (le_div_iff₀' (Real.rpow_pos_of_pos hn_pos 3)).mpr
    ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans
      ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint
        ((n : ℝ) ^ (3 : ℝ))).trans (hmgf.trans (Real.exp_le_exp.mpr hrate))))

/-! ### 3. Step 2: Growth Rates, `O(n^{-3})` Singleton Tail, and `o(n / log n)` Active Gap -/

/-- Active frontier nonemptiness at step `r` (`0 < |A_r|`) is equivalent to `r < upperStopTime`. -/
theorem upperActive_card_pos_iff_lt_upperStopTime (P : GraphModelParams) {n : ℕ}
    (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n)) (r : ℕ) :
    0 < (upperActive G A₀ r).card ↔ r < upperStopTime G A₀ := by
  rw [Finset.card_pos, lt_upperStopTime_iff]

/-- Uniform `O(n^{-3})` upper and lower exponential drift bounds at `t = ⌊β * log n⌋₊`. -/
theorem exists_beta_upper_growth_rates (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {lam : ℝ} (hlam : 0 < lam) (hsup : 1 < P.perronRoot * lam) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε₀ Y₀ c₂ c₄ β : ℝ, 0 < ε₀ ∧ 1 < Y₀ ∧ 0 < c₂ ∧ 0 < c₄ ∧ 0 < β ∧
      c₂ * β ≥ 4 ∧ c₄ * β ≥ 4 ∧ β ≥ 4 ∧ ε₀ * β ≥ 2 * γ ∧
      ∀ᶠ n : ℕ in atTop, ∀ A₀ : Finset (P.Vertex n),
        (exploreMeasure P (lam / n) n).real
            {ω | uDotS P A₀ ω ⌊β * Real.log n⌋₊ - uDotS P A₀ ω 0 ≤
              ε₀ * (⌊β * Real.log n⌋₊ : ℝ)} ≤ (n : ℝ) ^ (-(3 : ℝ)) ∧
          (exploreMeasure P (lam / n) n).real
            {ω | Y₀ * (⌊β * Real.log n⌋₊ : ℝ) ≤ uDotS P A₀ ω ⌊β * Real.log n⌋₊ -
              uDotS P A₀ ω 0 + upperITerm P A₀ ω ⌊β * Real.log n⌋₊} ≤
            (n : ℝ) ^ (-(3 : ℝ)) := by
  have huMin : 0 < P.uMin := P.uMin_pos hconn
  have hμlam : 0 < P.perronRoot * lam := zero_lt_one.trans hsup
  let r : ℝ := (1 / (P.perronRoot * lam) + 1) / 2
  have h1lt : 1 / (P.perronRoot * lam) < 1 := (div_lt_one hμlam).mpr hsup
  obtain ⟨θ₁, hθ₁_neg, d₂, hd₂_pos, hd₂_le⟩ := exists_neg_theta_mgf_le (by
    have := (div_lt_iff₀ hμlam).mp (by dsimp only [r]; linarith : 1 / (P.perronRoot * lam) < r)
    linarith : 1 < r * lam * P.perronRoot)
  let c₂ : ℝ := P.uMin * d₂ / 2; have hc₂_pos : 0 < c₂ := by positivity
  let ε₀ : ℝ := c₂ / (-θ₁); have hε₀_pos : 0 < ε₀ := div_pos hc₂_pos (neg_pos.mpr hθ₁_neg)
  let Y₀ : ℝ := max 2 (lam * P.perronRoot * (Real.exp 1 - 1) + 1); let c₄ : ℝ := 1
  let β : ℝ := max (4 / c₂) (max 4 ((2 * γ) / ε₀))
  have hc₂β : c₂ * β ≥ 4 := (div_le_iff₀' hc₂_pos).mp (le_max_left _ _)
  have hβ4 : β ≥ 4 := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨ε₀, Y₀, c₂, c₄, β, hε₀_pos, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    hc₂_pos, zero_lt_one, (div_pos (mul_pos two_pos hγ) hε₀_pos).trans_le
      ((le_max_right _ _).trans (le_max_right _ _)), hc₂β, by simpa [c₄] using hβ4, hβ4,
    (div_le_iff₀' hε₀_pos).mp ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (max (Real.exp c₂) (Real.exp c₄)))),
    eventually_lowerCutoff_ge P (δ := 0) (r := r) (by dsimp only [r]; linarith : r < 1 - 0),
    eventually_mul_c_div_nat_le_one P lam] with n hn hcut hc A₀
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hnp : (n : ℝ) * (lam / (n : ℝ)) = lam := mul_div_cancel₀ lam hn_pos.ne'
  have hp : 0 ≤ lam / (n : ℝ) := div_nonneg hlam.le hn_pos.le
  have htype : ∀ l : Fin P.m, r * (P.a l * (n : ℝ)) ≤ (P.typeCard n l : ℝ) := fun l ↦ by
    simpa [lowerCutoff_def] using hcut l
  let t : ℕ := ⌊β * Real.log n⌋₊
  have ht_ge : β * Real.log n - 1 ≤ (t : ℝ) := by
    dsimp only [t]; linarith [Nat.lt_floor_add_one (β * Real.log n)]
  have hceil : max (Real.exp c₂) (Real.exp c₄) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hpow_le : ∀ {c : ℝ}, 0 < c → c * β ≥ 4 → Real.exp c ≤ (n : ℝ) →
      Real.exp (-c * (t : ℝ)) ≤ (n : ℝ) ^ (-(3 : ℝ)) := fun {c} hc_pos hcβ hexpc ↦ by
    have hexp_n : Real.exp (-(c * β) * Real.log n) ≤ (n : ℝ) ^ (-(4 : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right hcβ hlog_nn]
    exact ((Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonpos_left ht_ge (neg_nonpos.mpr hc_pos.le)] :
        -c * (t : ℝ) ≤ c + -(c * β) * Real.log n)).trans_eq (Real.exp_add _ _)).trans
      ((mul_le_mul hexpc hexp_n (Real.exp_pos _).le hn_pos.le).trans_eq
        (by nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; norm_num))
  refine ⟨?_, ?_⟩
  · let C₁ : ℝ := Real.exp (-P.uMin * d₂)
    have hC₁ : ∀ k : Fin P.m, Real.exp (P.perronVec k * (-θ₁ +
        r * (n : ℝ) * (lam / (n : ℝ)) * P.perronRoot * (Real.exp θ₁ - 1))) ≤ C₁ := fun k ↦ by
      rw [Real.exp_le_exp, mul_assoc r, hnp]
      exact (mul_le_mul_of_nonneg_left hd₂_le (P.perronVec_nonneg k)).trans
        (by nlinarith [P.uMin_le_perronVec k, hd₂_pos])
    have hcomb : Real.exp (-θ₁ * (ε₀ * (t : ℝ))) * C₁ ^ t = Real.exp (-c₂ * (t : ℝ)) := by
      dsimp only [C₁, ε₀, c₂]; rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; field_simp [hθ₁_neg.ne, (neg_pos.mpr hθ₁_neg).ne']; ring
    exact (prob_uDotS_sub_init_le_le P A₀ hp hc htype hθ₁_neg.le (Real.exp_pos _).le hC₁ t
      (ε₀ * (t : ℝ))).trans (hcomb.symm ▸ hpow_le hc₂_pos hc₂β ((le_max_left _ _).trans hceil))
  · let C₂ : ℝ := Real.exp (lam * P.perronRoot * (Real.exp 1 - 1))
    have hC₂ : ∀ k : Fin P.m, Real.exp (P.perronVec k *
        ((n : ℝ) * (lam / (n : ℝ)) * P.perronRoot * (Real.exp 1 - 1))) ≤ C₂ := fun k ↦ by
      rw [Real.exp_le_exp, hnp]
      exact (mul_le_mul_of_nonneg_right (P.perronVec_le_one k) (mul_nonneg
        (mul_nonneg hlam.le P.perronRoot_nonneg)
        (sub_nonneg.mpr (Real.one_le_exp zero_le_one)))).trans_eq (one_mul _)
    have hcomb : Real.exp (-1 * (Y₀ * (t : ℝ))) * C₂ ^ t ≤ Real.exp (-c₄ * (t : ℝ)) := by
      dsimp only [C₂, c₄]; rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [show lam * P.perronRoot * (Real.exp 1 - 1) + 1 ≤ Y₀ from le_max_right _ _]
    exact (prob_uDotS_add_upperITerm_ge_le P A₀ hp zero_le_one (Real.exp_pos _).le hC₂ t
      (Y₀ * (t : ℝ))).trans (hcomb.trans (hpow_le zero_lt_one (by simpa [c₄] using hβ4)
      ((le_max_right _ _).trans hceil)))

/-- Quantitative Step 2 singleton tail bound (`O(n^{-3})`) for explicit `(ε₀, Y₀, β)` rates. -/
theorem step2_singleton_prob_le_of_rates (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {lam γ ε₀ Y₀ β : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hY₀ : 0 ≤ Y₀)
    (hβ : 0 < β) (hεβ : ε₀ * β ≥ 2 * γ)
    (hlo : ∀ᶠ n : ℕ in atTop, ∀ x : P.Vertex n,
      (exploreMeasure P (lam / n) n).real
        {ω | uDotS P {x} ω ⌊β * Real.log n⌋₊ - uDotS P {x} ω 0 ≤
          ε₀ * (⌊β * Real.log n⌋₊ : ℝ)} ≤ (n : ℝ) ^ (-(3 : ℝ)))
    (hhi : ∀ᶠ n : ℕ in atTop, ∀ x : P.Vertex n,
      (exploreMeasure P (lam / n) n).real
        {ω | Y₀ * (⌊β * Real.log n⌋₊ : ℝ) ≤ uDotS P {x} ω ⌊β * Real.log n⌋₊ -
          uDotS P {x} ω 0 + upperITerm P {x} ω ⌊β * Real.log n⌋₊} ≤ (n : ℝ) ^ (-(3 : ℝ))) :
    ∀ᶠ n : ℕ in atTop, ∀ x : P.Vertex n,
      (exploreMeasure P (lam / n) n).real
          {ω | ⌊β * Real.log n⌋₊ < upperStopTime ω.1 {x} ∧
            ((upperActive ω.1 {x} ⌊β * Real.log n⌋₊).card : ℝ) < γ * Real.log n} ≤
        (2 + Real.exp 1) * (n : ℝ) ^ (-(3 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop ((3 + ε₀) / γ)),
    hlo, hhi, prob_upperGhostCount_ge_four_le P hconn hlam hβ.le hY₀]
    with n hn hlog_ge hlo_n hhi_n hgh_n x
  let t : ℕ := ⌊β * Real.log n⌋₊; let M₀ : ℝ := 1 + Y₀ * (t : ℝ)
  let E₁ : Set (ExploreSample P n) := {ω | uDotS P {x} ω t - uDotS P {x} ω 0 ≤ ε₀ * (t : ℝ)}
  let E₂ : Set (ExploreSample P n) :=
    {ω | Y₀ * (t : ℝ) ≤ uDotS P {x} ω t - uDotS P {x} ω 0 + upperITerm P {x} ω t}
  let E₃ : Set (ExploreSample P n) := {ω | 4 ≤ upperGhostCount P {x} ω t M₀}
  have hsub : {ω : ExploreSample P n | t < upperStopTime ω.1 {x} ∧
        ((upperActive ω.1 {x} t).card : ℝ) < γ * Real.log n} ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro ω ⟨ht_stop, hA_lt⟩; by_contra hnot
    have h1 : ε₀ * (t : ℝ) < uDotS P {x} ω t - uDotS P {x} ω 0 :=
      not_le.mp fun h ↦ hnot (Or.inl (Or.inl h))
    have h2 : uDotS P {x} ω t - uDotS P {x} ω 0 + upperITerm P {x} ω t < Y₀ * (t : ℝ) :=
      not_le.mp fun h ↦ hnot (Or.inl (Or.inr h))
    have h3 : (upperGhostCount P {x} ω t M₀ : ℝ) ≤ 3 := by
      exact_mod_cast Nat.lt_succ_iff.mp (not_le.mp fun h ↦ hnot (Or.inr h))
    have h0_le1 : uDotS P {x} ω 0 ≤ 1 := by
      rw [uDotS_def, upperWalk_def, uDotVec_init_eq]
      exact (uDotVec_le_card P _).trans_eq (by simp)
    have hdisc : uDotS P {x} ω t - ∑ l : Fin P.m, P.perronVec l *
        ((upperActive ω.1 {x} t ∩ P.typeSet n l).card : ℝ) ≤ 3 :=
      (uDotS_sub_uDot_upperActive_le_upperGhostCount P {x} ω ht_stop.le h2).2.trans
        ((Nat.cast_le.mpr (upperGhostCount_mono P {x} ω t
          (by dsimp only [M₀]; linarith))).trans h3)
    have hγlog : 3 + ε₀ ≤ γ * Real.log n := (div_le_iff₀' hγ).mp (Set.mem_Ici.mp hlog_ge)
    linarith [uDotS_init_nonneg P {x} ω, (uDotVec_le_card P (upperActive ω.1 {x} t)).trans_lt hA_lt,
      two_mul_sub_lt_mul_floor hε₀ (Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)) hεβ]
  exact (measureReal_mono hsub).trans (((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add (hlo_n x) (hhi_n x)) (hgh_n x)).trans_eq (by ring)))

/-- Step 2 (`MultiGraph.tex:753-755`) quantitative singleton bound: for `P.perronRoot * lam > 1`
and `γ > 0`, there exists `β > 0` such that eventually in `n` and uniformly over `x : P.Vertex n`,
`P(⌊β log n⌋ < upperStopTime {x} ∧ |A_{⌊β log n⌋}| < γ log n) ≤ (2 + e) n^{-3}`. -/
theorem step2_singleton_prob_le (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {lam : ℝ} (hlam : 0 < lam) (hsup : 1 < P.perronRoot * lam) {γ : ℝ} (hγ : 0 < γ) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ n : ℕ in atTop, ∀ x : P.Vertex n,
      (exploreMeasure P (lam / n) n).real
          {ω | ⌊β * Real.log n⌋₊ < upperStopTime ω.1 {x} ∧
            ((upperActive ω.1 {x} ⌊β * Real.log n⌋₊).card : ℝ) < γ * Real.log n} ≤
        (2 + Real.exp 1) * (n : ℝ) ^ (-(3 : ℝ)) := by
  obtain ⟨ε₀, Y₀, _, _, β, hε₀, _, _, _, hβ, _, _, _, hεβ, hev⟩ :=
    exists_beta_upper_growth_rates P hconn hlam hsup hγ
  exact ⟨β, hβ, step2_singleton_prob_le_of_rates P hconn hlam.le hγ hε₀ (by linarith) hβ hεβ
    (hev.mono fun n hn x ↦ (hn {x}).1) (hev.mono fun n hn x ↦ (hn {x}).2)⟩

/-- Step 2 (`MultiGraph.tex:753-755`) for general initial sets `A_fn n` with
`|A_fn n| = o(n / log n)` at an explicit `(ε₀, Y₀, β)` schedule. -/
theorem step2_upper_active_gap_of_rates (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {lam γ ε₀ Y₀ β : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hY₀ : 0 ≤ Y₀)
    (hβ : 0 < β) (hεβ : ε₀ * β ≥ 2 * γ) (A_fn : ∀ n, Finset (P.Vertex n))
    (hA : Tendsto (fun n : ℕ ↦ ((A_fn n).card : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0))
    (hlo : ∀ᶠ n : ℕ in atTop,
      (exploreMeasure P (lam / n) n).real
        {ω | uDotS P (A_fn n) ω ⌊β * Real.log n⌋₊ - uDotS P (A_fn n) ω 0 ≤
          ε₀ * (⌊β * Real.log n⌋₊ : ℝ)} ≤ (n : ℝ) ^ (-(3 : ℝ)))
    (hhi : ∀ᶠ n : ℕ in atTop,
      (exploreMeasure P (lam / n) n).real
        {ω | Y₀ * (⌊β * Real.log n⌋₊ : ℝ) ≤ uDotS P (A_fn n) ω ⌊β * Real.log n⌋₊ -
          uDotS P (A_fn n) ω 0 + upperITerm P (A_fn n) ω ⌊β * Real.log n⌋₊} ≤
        (n : ℝ) ^ (-(3 : ℝ))) :
    Tendsto (fun n : ℕ ↦ (exploreMeasure P (lam / n) n).real
      {ω | 0 < (upperActive ω.1 (A_fn n) ⌊β * Real.log n⌋₊).card ∧
        ((upperActive ω.1 (A_fn n) ⌊β * Real.log n⌋₊).card : ℝ) < γ * Real.log n})
      atTop (𝓝 0) := by
  have huMin : 0 < P.uMin := P.uMin_pos hconn
  let K₁ : ℝ := β * (maxC P * lam) / P.uMin; let K₂ : ℝ := β ^ 2 * Y₀ * (maxC P * lam) / P.uMin
  have hrpow3 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp tendsto_natCast_atTop_atTop
  have hU_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(3 : ℝ)) + (n : ℝ) ^ (-(3 : ℝ)) +
      (K₁ * (((A_fn n).card : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) +
        K₂ * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hrpow3.add hrpow3).add ((tendsto_const_nhds.mul hA).add
      (tendsto_const_nhds.mul ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        tendsto_natCast_atTop_atTop)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2, (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (ε₀ / γ)),
    hlo, hhi] with n hn hlog_ge hlo_n hhi_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  let t : ℕ := ⌊β * Real.log n⌋₊
  let F₁ : Set (ExploreSample P n) := {ω | uDotS P (A_fn n) ω t - uDotS P (A_fn n) ω 0 ≤ ε₀ * t}
  let F₂ : Set (ExploreSample P n) :=
    {ω | Y₀ * (t : ℝ) ≤ uDotS P (A_fn n) ω t - uDotS P (A_fn n) ω 0 + upperITerm P (A_fn n) ω t}
  let F₃ : Set (ExploreSample P n) :=
    {ω | uDotS P (A_fn n) ω t - uDotS P (A_fn n) ω 0 + upperITerm P (A_fn n) ω t < Y₀ * (t : ℝ) ∧
      hasUpperGhostBirth P (A_fn n) ω t}
  have hsub : {ω : ExploreSample P n | 0 < (upperActive ω.1 (A_fn n) t).card ∧
        ((upperActive ω.1 (A_fn n) t).card : ℝ) < γ * Real.log n} ⊆ F₁ ∪ F₂ ∪ F₃ := by
    intro ω ⟨hA_pos, hA_lt⟩; by_contra hnot
    have h1 : ε₀ * (t : ℝ) < uDotS P (A_fn n) ω t - uDotS P (A_fn n) ω 0 :=
      not_le.mp fun h ↦ hnot (Or.inl (Or.inl h))
    have h2 : uDotS P (A_fn n) ω t - uDotS P (A_fn n) ω 0 + upperITerm P (A_fn n) ω t <
        Y₀ * (t : ℝ) := not_le.mp fun h ↦ hnot (Or.inl (Or.inr h))
    have hno : ¬ hasUpperGhostBirth P (A_fn n) ω t := fun hg ↦ hnot (Or.inr ⟨h2, hg⟩)
    have hudot_le : uDotS P (A_fn n) ω t < γ * Real.log n := by
      rw [uDotS_def, uDotVec_def]; simp_rw [upperWalk_eq_upperActive_of_not_hasUpperGhostBirth
        (A_fn n) ω hno (le_min le_rfl ((upperActive_card_pos_iff_lt_upperStopTime P ω.1
        (A_fn n) t).mp hA_pos).le), Int.cast_natCast]
      exact (uDotVec_le_card P _).trans_lt hA_lt
    have hγlog : ε₀ ≤ γ * Real.log n := (div_le_iff₀' hγ).mp (Set.mem_Ici.mp hlog_ge)
    linarith [uDotS_init_nonneg P (A_fn n) ω, two_mul_sub_lt_mul_floor hε₀ hlog_pos.le hεβ]
  let qMax : ℝ := maxC P * lam / n
  have hq0 : 0 ≤ qMax := (clampedProb_coe_nonneg _).trans
    (clampedProb_mul_div_le P hlam hn_pos ⟨0, P.hm⟩ ⟨0, P.hm⟩)
  have hM0 : 0 ≤ (∑ l : Fin P.m, P.perronVec l * (((A_fn n) ∩ P.typeSet n l).card : ℝ)) +
      Y₀ * (t : ℝ) := add_nonneg (Finset.sum_nonneg fun l _ ↦
    mul_nonneg (P.perronVec_nonneg l) (Nat.cast_nonneg _)) (by positivity)
  have ht_le : (t : ℝ) ≤ β * Real.log n := Nat.floor_le (mul_nonneg hβ.le hlog_pos.le)
  have hF3_le : (exploreMeasure P (lam / n) n).real F₃ ≤
      K₁ * (((A_fn n).card : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) +
        K₂ * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) :=
    (prob_not_uDotS_add_upperITerm_and_hasUpperGhostBirth_le P hconn (A_fn n)
      (clampedProb_mul_div_le P hlam hn_pos) hq0 t hM0).trans
      ((mul_le_mul (mul_le_mul ht_le (div_le_div_of_nonneg_right (add_le_add
        (uDotVec_le_card P (A_fn n)) (mul_le_mul_of_nonneg_left ht_le hY₀)) huMin.le)
        (div_nonneg hM0 huMin.le) (mul_nonneg hβ.le hlog_pos.le)) le_rfl hq0
        (by positivity)).trans_eq
        (by dsimp only [K₁, K₂, qMax]; field_simp [hn_pos.ne', hlog_pos.ne', huMin.ne']))
  exact (measureReal_mono hsub).trans (((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hlo_n hhi_n) hF3_le))

/-- **Step 2 (`MultiGraph.tex:753-755`)**: in the supercritical regime `P.perronRoot * lam > 1`,
for any `γ > 0` there exists `β > 0` such that for every sequence `A_fn n` with
`|A_fn n| = o(n / log n)`, `P(0 < |A_{⌊β log n⌋}| < γ log n) → 0`. -/
theorem step2_upper_active_gap (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {lam : ℝ} (hlam : 0 < lam) (hsup : 1 < P.perronRoot * lam) {γ : ℝ} (hγ : 0 < γ) :
    ∃ β : ℝ, 0 < β ∧ ∀ (A_fn : ∀ n, Finset (P.Vertex n)),
      Tendsto (fun n : ℕ ↦ ((A_fn n).card : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0) →
      Tendsto (fun n : ℕ ↦ (exploreMeasure P (lam / n) n).real
        {ω | 0 < (upperActive ω.1 (A_fn n) ⌊β * Real.log n⌋₊).card ∧
          ((upperActive ω.1 (A_fn n) ⌊β * Real.log n⌋₊).card : ℝ) < γ * Real.log n})
        atTop (𝓝 0) := by
  obtain ⟨ε₀, Y₀, _, _, β, hε₀, _, _, _, hβ, _, _, _, hεβ, hev⟩ :=
    exists_beta_upper_growth_rates P hconn hlam hsup hγ
  exact ⟨β, hβ, fun A_fn hA ↦
    step2_upper_active_gap_of_rates P hconn hlam.le hγ hε₀ (by linarith) hβ hεβ A_fn hA
      (hev.mono fun n hn ↦ (hn (A_fn n)).1) (hev.mono fun n hn ↦ (hn (A_fn n)).2)⟩

end Papers.arxiv_2411_02898
