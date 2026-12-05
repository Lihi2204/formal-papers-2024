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

public import Papers.arxiv_2411_02898.SupercriticalBridge

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Supercritical Phase Transition: Step 3 (Large Clusters Intersect)

Formalizes Step 3 of `MultiGraph.tex` (`arXiv:2411.02898`,
Section 3.2): in the supercritical regime `P.perronRoot * lam > 1`, there exists `β₀ > 0` such
that for every `β ≥ β₀`, with high probability every pair of vertices whose connected components
have size at least `β * log n` lie in the same connected component, and equivalently the second
largest component size is at most `β * log n`.

## Main declarations

* `canContinueLowerStateExcl`, `maskExcl`, `excludedLowerAdapter`, `upperExclAdapter`
* `step3_large_clusters_intersect_of_ge`, `step3_large_clusters_intersect`
* `step3_secondLargestComponentSize_le_of_ge`, `step3_secondLargestComponentSize_le`
* `step3_sampleTwoTypeParams`

## Source correspondence

Corresponds to `MultiGraph.tex` Section 3.2, Step 3.
-/

public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal NNReal Topology

/-! ### 0. Conditioning, Perron–Walk, and Adapter Utilities -/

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
    (Nat.cast_nonneg _)).trans_eq
      (by simp_rw [one_mul]; exact_mod_cast sum_card_inter_typeSet P S)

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

private lemma eventually_mul_c_div_nat_le_one (P : GraphModelParams) (lam : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ k l : Fin P.m, P.c k l * (lam / (n : ℝ)) ≤ 1 := by
  filter_upwards [eventually_ge_atTop (Nat.ceil (maxC P * |lam|) + 1)] with n hn k l
  rw [← mul_div_assoc, div_le_one (Nat.cast_pos.mpr (by omega))]
  exact ((mul_le_mul_of_nonneg_left (le_abs_self lam) (P.hc_nonneg k l)).trans
    (mul_le_mul_of_nonneg_right (c_le_maxC P k l) (abs_nonneg lam))).trans
    ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (maxC P * |lam|) ≤ n)))

private lemma measureReal_measure_eq_exploreMeasure (P : GraphModelParams) (lam : ℝ) (n : ℕ)
    (E : Set (SimpleGraph (P.Vertex n))) :
    (P.measure (fun m ↦ lam / m) n).real E =
      (exploreMeasure P (lam / n) n).real {ω | ω.1 ∈ E} := by
  have hm := exploreMeasure_map_fst P (lam / n) n
  rw [show P.measure (fun m ↦ lam / m) n = P.measure (fun _ ↦ lam / n) n from by
    simp [P.measure_def]]
  rw [← hm, measureReal_def, Measure.map_apply measurable_fst (Set.toFinite E).measurableSet]
  rfl

private lemma measureReal_fiber_inter_le_of_ext {V : Type*} [Fintype V] {α : Type*}
    (q : Sym2 V → unitInterval) (proj : SimpleGraph V → α) (E : α → Finset (Sym2 V))
    (hE : ∀ G₀, ∀ e ∈ E (proj G₀), ¬ e.IsDiag) (P_cell : α → Prop)
    (hproj_ext : ∀ G₀, P_cell (proj G₀) → ∀ G₁ G₂ : SimpleGraph V,
      (∀ e ∉ E (proj G₀), e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → proj G₁ = proj G₀ →
      proj G₂ = proj G₀)
    (Bad : α → Set (SimpleGraph V))
    (hBad_ext : ∀ G₀, P_cell (proj G₀) → ∀ G₁ G₂ : SimpleGraph V,
      (∀ e ∈ E (proj G₀), e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) →
      (G₁ ∈ Bad (proj G₀) ↔ G₂ ∈ Bad (proj G₀)))
    {eps : ℝ} (heps : 0 ≤ eps)
    (hBad_le : ∀ G₀, P_cell (proj G₀) →
      (SimpleGraph.inhomogeneousRandomMeasure V q).real (Bad (proj G₀)) ≤ eps) :
    (SimpleGraph.inhomogeneousRandomMeasure V q).real
      {G : SimpleGraph V | P_cell (proj G) ∧ G ∈ Bad (proj G)} ≤ eps := by
  classical
  let μ := SimpleGraph.inhomogeneousRandomMeasure V q
  let cells : Finset α := (Finset.univ.image proj).filter P_cell
  have hsub : {G : SimpleGraph V | P_cell (proj G) ∧ G ∈ Bad (proj G)} ⊆
      ⋃ a ∈ cells, ({G : SimpleGraph V | proj G = a} ∩ Bad a) := fun G ⟨hPG, hBG⟩ ↦
    Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hPG⟩)
      ⟨rfl, hBG⟩
  have hdisj : (cells : Set α).PairwiseDisjoint fun a ↦ {G : SimpleGraph V | proj G = a} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hsum1 : ∑ a ∈ cells, μ.real {G : SimpleGraph V | proj G = a} ≤ 1 := by
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet)]
    exact measureReal_le_one
  calc μ.real {G : SimpleGraph V | P_cell (proj G) ∧ G ∈ Bad (proj G)}
      ≤ μ.real (⋃ a ∈ cells, ({G : SimpleGraph V | proj G = a} ∩ Bad a)) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ a ∈ cells, μ.real ({G : SimpleGraph V | proj G = a} ∩ Bad a) :=
        measureReal_biUnion_finset_le cells _
    _ ≤ ∑ a ∈ cells, μ.real {G : SimpleGraph V | proj G = a} * eps := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        obtain ⟨him, hPa⟩ := Finset.mem_filter.mp ha
        obtain ⟨G₀, -, rfl⟩ := Finset.mem_image.mp him
        have heq : ∀ G₁ G₂ : SimpleGraph V,
            (∀ e ∉ E (proj G₀), e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) →
            (proj G₁ = proj G₀ ↔ proj G₂ = proj G₀) := fun G₁ G₂ hext ↦
          ⟨hproj_ext G₀ hPa G₁ G₂ hext, hproj_ext G₀ hPa G₂ G₁ fun e he ↦ (hext e he).symm⟩
        rw [measureReal_inter_eq_mul_of_disjoint_edges q (E (proj G₀)) (hE G₀)
          (fun G₁ G₂ hext ↦ by simp [heq G₁ G₂ hext]) (hBad_ext G₀ hPa)]
        exact mul_le_mul_of_nonneg_left (hBad_le G₀ hPa) measureReal_nonneg
    _ = (∑ a ∈ cells, μ.real {G : SimpleGraph V | proj G = a}) * eps :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ eps := by simpa using mul_le_mul_of_nonneg_right hsum1 heps

private lemma ad_adj_iff_mem_active_succ {P : GraphModelParams} {n : ℕ}
    {cond : UpperState P n → Bool} {mask : Finset (P.Vertex n) → Finset (P.Vertex n)}
    {A₀ : Finset (P.Vertex n)} (ad : ExploreAdapter P n cond mask A₀)
    (H : SimpleGraph (P.Vertex n)) {s : ℕ} (hH : s < ad.stopTime H) {y : P.Vertex n}
    (hyH : y ∈ mask (exploreTraj cond mask H A₀ s).U) :
    H.Adj ((exploreTraj cond mask H A₀ s).A.min' (ad_nonempty ad hH)) y ↔
      y ∈ (exploreTraj cond mask H A₀ (s + 1)).A := by
  classical
  change _ ↔ y ∈ (exploreStep cond mask H (exploreTraj cond mask H A₀ s)).A
  rw [exploreStep_of_cond H ((ad.lt_stop_iff H s).mp hH), Finset.mem_union, Finset.mem_filter]
  have hyA := Finset.disjoint_right.mp (ad.disj_AU H s) (ad.mask_sub _ hyH)
  exact ⟨fun ha ↦ Or.inr ⟨hyH, ha⟩,
    (·.elim (fun h1 ↦ False.elim (hyA (Finset.mem_of_mem_erase h1))) (·.2))⟩

private lemma exploreHist_eq_stepVars_ad {P : GraphModelParams} {n : ℕ}
    {cond : UpperState P n → Bool} {mask : Finset (P.Vertex n) → Finset (P.Vertex n)}
    {A₀ : Finset (P.Vertex n)} (ad : ExploreAdapter P n cond mask A₀) {t : ℕ}
    {ω₁ ω₂ : ExploreSample P n}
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

/-! ### 1. Excluded Lower Exploration Adapter and `O(n^{-3})` Growth Bounds -/

/-- Continuation predicate for the lower exploration process excluding a fixed vertex set `K`. -/
@[expose] noncomputable def canContinueLowerStateExcl (P : GraphModelParams) (n : ℕ) (δ : ℝ)
    (K : Finset (P.Vertex n)) (st : UpperState P n) : Bool :=
  @decide (st.A.Nonempty ∧
    ∀ k : Fin P.m, lowerCutoff P n δ k ≤ ((st.U \ K) ∩ P.typeSet n k).card)
    (Classical.propDecidable _)

/-- Definitional unfolding of `canContinueLowerStateExcl`. -/
theorem canContinueLowerStateExcl_def (P : GraphModelParams) (n : ℕ) (δ : ℝ)
    (K : Finset (P.Vertex n)) (st : UpperState P n) :
    canContinueLowerStateExcl P n δ K st =
      @decide (st.A.Nonempty ∧
        ∀ k : Fin P.m, lowerCutoff P n δ k ≤ ((st.U \ K) ∩ P.typeSet n k).card)
        (Classical.propDecidable _) := rfl

/-- Characterization of `canContinueLowerStateExcl P n δ K st = true`. -/
@[simp] theorem canContinueLowerStateExcl_eq_true_iff (P : GraphModelParams) (n : ℕ) (δ : ℝ)
    (K : Finset (P.Vertex n)) (st : UpperState P n) :
    canContinueLowerStateExcl P n δ K st = true ↔ st.A.Nonempty ∧
      ∀ k : Fin P.m, lowerCutoff P n δ k ≤ ((st.U \ K) ∩ P.typeSet n k).card := by
  rw [canContinueLowerStateExcl_def, @decide_eq_true_eq _ (Classical.propDecidable _)]

/-- Retained unexplored candidate subset for the excluded lower exploration process. -/
@[expose] noncomputable def maskExcl (P : GraphModelParams) (n : ℕ) (δ : ℝ)
    (K U : Finset (P.Vertex n)) : Finset (P.Vertex n) :=
  lowerSubsetDelta P n δ (U \ K)

/-- Definitional unfolding of `maskExcl`. -/
theorem maskExcl_def (P : GraphModelParams) (n : ℕ) (δ : ℝ)
    (K U : Finset (P.Vertex n)) :
    maskExcl P n δ K U = lowerSubsetDelta P n δ (U \ K) := rfl

private lemma maskExcl_subset_sdiff (P : GraphModelParams) (n : ℕ) (δ : ℝ)
    (K U : Finset (P.Vertex n)) : maskExcl P n δ K U ⊆ U \ K :=
  lowerSubsetDelta_subset δ (U \ K)

private lemma maskExcl_subset (P : GraphModelParams) (n : ℕ) (δ : ℝ)
    (K U : Finset (P.Vertex n)) : maskExcl P n δ K U ⊆ U :=
  (maskExcl_subset_sdiff P n δ K U).trans Finset.sdiff_subset

private noncomputable def exclChosenType (P : GraphModelParams) (n : ℕ) (δ : ℝ)
    (K A₀ : Finset (P.Vertex n)) (G : SimpleGraph (P.Vertex n)) (t : ℕ) : Fin P.m :=
  let st := exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) G A₀ t
  let vOpt : Option (P.Vertex n) :=
    if hc : canContinueLowerStateExcl P n δ K st = true then
      some (st.A.min' ((canContinueLowerStateExcl_eq_true_iff P n δ K st).mp hc).1)
    else if hAU : (st.A ∪ st.U).Nonempty then some ((st.A ∪ st.U).min' hAU) else none
  vOpt.elim ⟨0, P.hm⟩ GraphModelParams.Vertex.type

/-- Reusable `ExploreAdapter` for the lower exploration process avoiding `K` from `A₀`. -/
noncomputable def excludedLowerAdapter (P : GraphModelParams) (n : ℕ) (δ : ℝ)
    (K A₀ : Finset (P.Vertex n)) :
    ExploreAdapter P n (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) A₀ where
  stopTime G := exploreStopTime (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) G A₀
  chosenType G t := exclChosenType P n δ K A₀ G t
  stepVars ω t y :=
    let st := exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) ω.1 A₀ t
    if h : t < exploreStopTime (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) ω.1 A₀ ∧
        y ∈ maskExcl P n δ K st.U then
      @decide (ω.1.Adj (st.A.min'
        ((lt_exploreStopTime_iff (maskExcl_subset P n δ K) ω.1 A₀ t).mp h.1).2) y)
        (Classical.propDecidable _)
    else ω.2 t (exclChosenType P n δ K A₀ ω.1 t) y
  disj_RA G t := (partitionInv_exploreTraj (maskExcl_subset P n δ K) G A₀ t).disj_RA
  disj_RU G t := (partitionInv_exploreTraj (maskExcl_subset P n δ K) G A₀ t).disj_RU
  disj_AU G t := (partitionInv_exploreTraj (maskExcl_subset P n δ K) G A₀ t).disj_AU
  removed_mono G := exploreTraj_removed_mono _ _ G A₀
  mask_sub := maskExcl_subset P n δ K
  lt_stop_iff G t := lt_exploreStopTime_iff (maskExcl_subset P n δ K) G A₀ t
  chosenType_lt G t ht := by
    have hc := ((lt_exploreStopTime_iff (maskExcl_subset P n δ K) G A₀ t).mp ht).1
    dsimp only [exclChosenType]; simp only [hc, ↓reduceDIte]; rfl
  chosenType_eq _ _ _ h := by dsimp only [exclChosenType]; simp_rw [h]
  stepVars_lt G ζ t ht y := by
    dsimp only
    by_cases hy : y ∈ maskExcl P n δ K
        (exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) G A₀ t).U
    · simp only [ht, hy, and_self, ↓reduceDIte, ↓reduceIte]
    · simp only [hy, and_false, ↓reduceDIte, ↓reduceIte]
  stepVars_ge G ζ t ht y := by
    dsimp only
    simp only [ht.not_gt, false_and, ↓reduceDIte]

private noncomputable def exclTargetSet (P : GraphModelParams) {n : ℕ} (δ : ℝ)
    (K A₀ : Finset (P.Vertex n)) (G : SimpleGraph (P.Vertex n)) (t : ℕ) :
    Finset (P.Vertex n) :=
  if t < (excludedLowerAdapter P n δ K A₀).stopTime G then
    maskExcl P n δ K
      (exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) G A₀ t).U
  else Finset.univ.biUnion fun l ↦ takeSmallest (P.typeSet n l) (lowerCutoff P n δ l)

private lemma exclTargetSet_eq_of_exploreHist (P : GraphModelParams) {n : ℕ} (δ : ℝ)
    (K A₀ : Finset (P.Vertex n)) (t : ℕ) (ω₁ ω₂ : ExploreSample P n)
    (h : exploreHist (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) A₀ t ω₁ =
      exploreHist (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) A₀ t ω₂) :
    exclTargetSet P δ K A₀ ω₁.1 t = exclTargetSet P δ K A₀ ω₂.1 t := by
  let ad := excludedLowerAdapter P n δ K A₀
  have htr : exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) ω₁.1 A₀ t =
      exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) ω₂.1 A₀ t :=
    congrFun (congrArg Prod.fst h) (Fin.last t)
  have hlt : t < ad.stopTime ω₁.1 ↔ t < ad.stopTime ω₂.1 := by
    rw [ad.lt_stop_iff, ad.lt_stop_iff, htr]
  dsimp only [exclTargetSet]; split_ifs with h1 h2 h2
  · rw [htr]
  · exact False.elim (h2 (hlt.mp h1))
  · exact False.elim (h1 (hlt.mpr h2))
  · rfl

private lemma card_exclTargetSet_inter_typeSet (P : GraphModelParams) {n : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (K A₀ : Finset (P.Vertex n)) (G : SimpleGraph (P.Vertex n)) (t : ℕ)
    (l : Fin P.m) :
    (exclTargetSet P δ K A₀ G t ∩ P.typeSet n l).card = lowerCutoff P n δ l := by
  let ad := excludedLowerAdapter P n δ K A₀
  by_cases ht : t < ad.stopTime G
  · have hc : canContinueLowerStateExcl P n δ K
        (exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) G A₀ t) = true :=
      ((ad.lt_stop_iff G t).mp ht).1
    have hle := ((canContinueLowerStateExcl_eq_true_iff P n δ K _).mp hc).2 l
    rw [exclTargetSet]; split_ifs with hlt
    · rw [maskExcl_def, lowerSubsetDelta_inter_typeSet]; exact card_lowerSubsetDeltaType hle
    · exact False.elim (hlt ht)
  · rw [exclTargetSet]; split_ifs with hlt
    · exact False.elim (ht hlt)
    · rw [show (Finset.univ.biUnion fun k ↦
          takeSmallest (P.typeSet n k) (lowerCutoff P n δ k)) ∩ P.typeSet n l =
          takeSmallest (P.typeSet n l) (lowerCutoff P n δ l) by
        ext y; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
          P.mem_typeSet_iff]
        exact ⟨fun ⟨⟨k, hyk⟩, hyl⟩ ↦ ((P.mem_typeSet_iff n k y).mp
          (takeSmallest_subset _ _ hyk) ▸ hyl) ▸ hyk, fun hy ↦ ⟨⟨l, hy⟩,
            (P.mem_typeSet_iff n l y).mp (takeSmallest_subset _ _ hy)⟩⟩,
        card_takeSmallest, P.card_typeSet, min_eq_left (lowerCutoff_le_typeCard P n hδ l)]

private noncomputable def exclOffspring (P : GraphModelParams) {n : ℕ} (δ : ℝ)
    (K A₀ : Finset (P.Vertex n)) (ω : ExploreSample P n) (t : ℕ) (l : Fin P.m) : ℤ :=
  ∑ y ∈ exclTargetSet P δ K A₀ ω.1 t ∩ P.typeSet n l,
    if (excludedLowerAdapter P n δ K A₀).stepVars ω t y then 1 else 0

private noncomputable def exclWalk (P : GraphModelParams) {n : ℕ} (δ : ℝ)
    (K A₀ : Finset (P.Vertex n)) (ω : ExploreSample P n) : ℕ → Fin P.m → ℤ :=
  walkFromOffspring A₀ (fun s ↦ (excludedLowerAdapter P n δ K A₀).chosenType ω.1 s)
    (exclOffspring P δ K A₀ ω)

private lemma exclWalk_eq_of_exploreHist (P : GraphModelParams) {n : ℕ} (δ : ℝ)
    (K A₀ : Finset (P.Vertex n)) {t : ℕ} {ω₁ ω₂ : ExploreSample P n}
    (h : exploreHist (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) A₀ t ω₁ =
      exploreHist (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) A₀ t ω₂) :
    ∀ i ≤ t, exclWalk P δ K A₀ ω₁ i = exclWalk P δ K A₀ ω₂ i := by
  let ad := excludedLowerAdapter P n δ K A₀
  intro i hi; induction i with
  | zero => ext l; simp [exclWalk]
  | succ i ih =>
    have hit : i < t := hi
    have htr : exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) ω₁.1 A₀ i =
        exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) ω₂.1 A₀ i :=
      congrFun (congrArg Prod.fst h) ⟨i, Nat.lt_trans hit (Nat.lt_succ_self t)⟩
    have hv := exploreHist_eq_stepVars_ad ad h hit
    have hT : exclTargetSet P δ K A₀ ω₁.1 i = exclTargetSet P δ K A₀ ω₂.1 i := by
      have hlt : i < ad.stopTime ω₁.1 ↔ i < ad.stopTime ω₂.1 := by
        rw [ad.lt_stop_iff, ad.lt_stop_iff, htr]
      dsimp only [exclTargetSet]; split_ifs with h1 h2 h2
      · rw [htr]
      · exact False.elim (h2 (hlt.mp h1))
      · exact False.elim (h1 (hlt.mpr h2))
      · rfl
    have hoff : exclOffspring P δ K A₀ ω₁ i = exclOffspring P δ K A₀ ω₂ i := by
      ext l; rw [exclOffspring, exclOffspring, hT]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hvy : ad.stepVars ω₁ i y = ad.stepVars ω₂ i y := congrFun hv y
      rw [show (excludedLowerAdapter P n δ K A₀).stepVars = ad.stepVars from rfl, hvy]
    ext l; have ihl := congrFun (ih hit.le) l
    simp only [exclWalk, walkFromOffspring_succ] at ihl ⊢
    rw [ihl, congrFun hoff l, ad.chosenType_eq ω₁.1 ω₂.1 i htr]

private lemma exclActive_card_eq_exclWalk (P : GraphModelParams) {n : ℕ} (δ : ℝ)
    (K A₀ : Finset (P.Vertex n)) (ω : ExploreSample P n) :
    ∀ {t : ℕ}, t ≤ (excludedLowerAdapter P n δ K A₀).stopTime ω.1 → ∀ l : Fin P.m,
      (((exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K)
        ω.1 A₀ t).A ∩ P.typeSet n l).card : ℤ) = exclWalk P δ K A₀ ω t l := by
  classical
  let ad := excludedLowerAdapter P n δ K A₀
  intro t ht l
  refine exploreTraj_active_eq_walk (maskExcl_subset P n δ K) ω.1 A₀
    (fun s ↦ ad.chosenType ω.1 s) (exclOffspring P δ K A₀ ω) le_rfl
    (fun s hs ↦ ad.chosenType_lt ω.1 s hs) (fun s l hs ↦ ?_) ht l
  have hs' : s < ad.stopTime ω.1 := hs
  rw [exclOffspring, exclTargetSet]; split_ifs with hlt
  · rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyM : y ∈ maskExcl P n δ K
        (exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) ω.1 A₀ s).U :=
      (Finset.mem_inter.mp hy).1
    have hvar : ad.stepVars ω s y =
        @decide (ω.1.Adj ((exploreTraj (canContinueLowerStateExcl P n δ K)
          (maskExcl P n δ K) ω.1 A₀ s).A.min' ((ad.lt_stop_iff ω.1 s).mp hs').2) y)
          (Classical.propDecidable _) := by
      have hst := ad.stepVars_lt ω.1 ω.2 s hs' y
      change ad.stepVars ω s y = _ at hst
      rw [hst]; simp only [hyM, ↓reduceIte]
    rw [show (excludedLowerAdapter P n δ K A₀).stepVars = ad.stepVars from rfl, hvar]
    by_cases hadj : ω.1.Adj ((exploreTraj (canContinueLowerStateExcl P n δ K)
        (maskExcl P n δ K) ω.1 A₀ s).A.min' ((ad.lt_stop_iff ω.1 s).mp hs').2) y <;>
      simp [hadj]
  · exact False.elim (hlt hs')

private lemma excludedLower_good_prob (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsup : 1 < P.perronRoot * lam * (1 - δ)) :
    ∃ γ > 0, ∃ c_lo > 0, ∃ Y_low > 0, ∃ c_excl_cut > 0,
      ∀ᶠ n : ℕ in atTop, ∀ (K A₀ : Finset (P.Vertex n)),
        Disjoint K A₀ →
        γ * Real.log n ≤ (A₀.card : ℝ) →
        (K.card : ℝ) + ((A₀.card : ℝ) + Y_low * (⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊ : ℝ)) / P.uMin ≤
          c_excl_cut * n →
        (P.measure (fun m ↦ lam / m) n).real
          {G : SimpleGraph (P.Vertex n) |
            ¬ (⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊ ≤ (excludedLowerAdapter P n δ K A₀).stopTime G ∧
              c_lo * (n : ℝ) ^ (2 / 3 : ℝ) ≤
                ((exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) G A₀
                  ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊).A.card : ℝ) ∧
              (((exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) G A₀
                  ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊).R ∪
                (exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) G A₀
                  ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊).A).card : ℝ) ≤
                ((A₀.card : ℝ) + Y_low * (⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊ : ℝ)) / P.uMin)} ≤
          3 * (n : ℝ) ^ (-(3 : ℝ)) := by
  let aMin : ℝ := Finset.univ.inf' P.univ_nonempty P.a
  have haMin : 0 < aMin := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' P.univ_nonempty P.a
    rw [show aMin = P.a k from hk]; exact P.ha k
  let c_excl_cut : ℝ := (3 / 4 : ℝ) * δ * aMin
  have hμlam : 0 < P.perronRoot * lam :=
    pos_of_mul_pos_left (zero_lt_one.trans hsup) (sub_pos.mpr hδ1).le
  let r_low : ℝ := (1 / (P.perronRoot * lam) + (1 - δ)) / 2
  have h1_lt : 1 / (P.perronRoot * lam) < 1 - δ := by
    rw [div_lt_iff₀ hμlam, mul_comm]; exact hsup
  have hr_lt : r_low < 1 - δ := by dsimp only [r_low]; linarith only [h1_lt]
  have hr_gt : 1 / (P.perronRoot * lam) < r_low := by dsimp only [r_low]; linarith only [h1_lt]
  obtain ⟨θ₀, hθ₀_neg, d₀, hd₀_pos, hd₀_le⟩ := exists_neg_theta_mgf_le (by
    rw [mul_assoc, mul_comm lam]
    exact (div_lt_iff₀ hμlam).mp hr_gt : 1 < r_low * lam * P.perronRoot)
  have huMin : 0 < P.uMin := P.uMin_pos hconn
  let γ : ℝ := 3 / (P.uMin * (-θ₀))
  let c_low : ℝ := P.uMin * d₀ / 2
  let ε_low : ℝ := c_low / (-θ₀)
  let c_lo : ℝ := ε_low / 2
  let Y_low : ℝ := max 2 (lam * P.perronRoot * (Real.exp 1 - 1) + 1)
  have hγ : 0 < γ := div_pos (by norm_num) (mul_pos huMin (neg_pos.mpr hθ₀_neg))
  have hc_low : 0 < c_low := by positivity
  have hε_low : 0 < ε_low := div_pos hc_low (neg_pos.mpr hθ₀_neg)
  refine ⟨γ, hγ, c_lo, half_pos hε_low, Y_low,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), c_excl_cut, by positivity, ?_⟩
  have hrpow23 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, eventually_lowerCutoff_ge P hr_lt,
    eventually_mul_c_div_nat_le_one P lam,
    eventually_all.mpr fun l : Fin P.m ↦
      (P.tendsto_typeCard_div_nat l).eventually (Ioi_mem_nhds (by linarith only [P.ha l] :
        (3 / 4 : ℝ) * P.a l < P.a l)),
    hrpow23.eventually (eventually_ge_atTop (2 : ℝ)),
    hlog_div.eventually (Iic_mem_nhds (by positivity :
      (0 : ℝ) < min (c_low / 2) (1 / 2) / 3))]
    with n hn2 hcut hc_le1 htype hn23 hlog_rpow K A₀ hdisj hA₀_ge hK_cap
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnp : (n : ℝ) * (lam / (n : ℝ)) = lam := mul_div_cancel₀ lam hnr.ne'
  have hp0 : 0 ≤ lam / (n : ℝ) := div_nonneg hlam.le hnr.le
  let t₂ : ℕ := ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
  have ht₂_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (t₂ : ℝ) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Set.mem_Ici.mp hn23
    have hfl : (n : ℝ) ^ (2 / 3 : ℝ) < (t₂ : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h2, hfl]
  have h3log_le : 3 * Real.log (n : ℝ) ≤ min (c_low / 2) (1 / 2) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hle := (div_le_iff₀ (Real.rpow_pos_of_pos hnr _)).mp (Set.mem_Iic.mp hlog_rpow)
    linarith only [hle]
  have hc_low_t₂ : 3 * Real.log (n : ℝ) ≤ c_low * (t₂ : ℝ) :=
    h3log_le.trans ((mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg hnr.le _)).trans (by
        calc (c_low / 2) * (n : ℝ) ^ (2 / 3 : ℝ) =
              c_low * ((1 / 2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) := by ring
          _ ≤ c_low * (t₂ : ℝ) := mul_le_mul_of_nonneg_left ht₂_ge hc_low.le))
  have h1_t₂ : 3 * Real.log (n : ℝ) ≤ (t₂ : ℝ) :=
    h3log_le.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.rpow_nonneg hnr.le _)).trans ht₂_ge)
  have htype_ge : ∀ l : Fin P.m, (3 / 4 : ℝ) * aMin * (n : ℝ) ≤ (P.typeCard n l : ℝ) := fun l ↦ by
    have h1 : (3 / 4 : ℝ) * aMin * n ≤ (3 / 4 : ℝ) * P.a l * n := by
      gcongr; exact Finset.inf'_le P.a (Finset.mem_univ l)
    have h2 : (3 / 4 : ℝ) * P.a l * n ≤ (P.typeCard n l : ℝ) / n * n :=
      mul_le_mul_of_nonneg_right (Set.mem_Ioi.mp (htype l)).le hnr.le
    rw [div_mul_cancel₀ _ hnr.ne'] at h2; exact h1.trans h2
  let ad := excludedLowerAdapter P n δ K A₀
  let W := exclWalk P δ K A₀
  let S := fun ω : ExploreSample P n ↦ exclTargetSet P δ K A₀ ω.1
  have hW_sm : ∀ {t} {ω₁ ω₂},
      exploreHist (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) A₀ t ω₁ =
        exploreHist (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) A₀ t ω₂ →
      ∀ i ≤ t, W ω₁ i = W ω₂ i := fun h i hi ↦ exclWalk_eq_of_exploreHist P δ K A₀ h i hi
  have hS_sm : ∀ s ω₁ ω₂,
      exploreHist (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) A₀ s ω₁ =
        exploreHist (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) A₀ s ω₂ →
      S ω₁ s = S ω₂ s := fun s ω₁ ω₂ h ↦ exclTargetSet_eq_of_exploreHist P δ K A₀ s ω₁ ω₂ h
  have hS_card : ∀ ω s l, r_low * (P.a l * (n : ℝ)) ≤ ((S ω s ∩ P.typeSet n l).card : ℝ) :=
    fun ω s l ↦ by
      rw [show S ω s = exclTargetSet P δ K A₀ ω.1 s from rfl,
        card_exclTargetSet_inter_typeSet P hδ0.le K A₀ ω.1 s l]
      exact hcut l
  have hW_step : ∀ ω s l, W ω (s + 1) l = W ω s l +
      ((S ω s ∩ P.typeSet n l).sum fun y ↦ if ad.stepVars ω s y then (1 : ℤ) else 0) -
      if l = ad.chosenType ω.1 s then (1 : ℤ) else 0 := fun ω s l ↦ rfl
  let E_hit : Set (ExploreSample P n) := {ω | ∃ s : ℕ, W ω s = 0}
  let E_lo : Set (ExploreSample P n) :=
    {ω | uDotVec P (W ω t₂) - uDotVec P (W ω 0) ≤ ε_low * (t₂ : ℝ)}
  let E_hi : Set (ExploreSample P n) :=
    {ω | Y_low * (t₂ : ℝ) ≤
      uDotVec P (W ω t₂) - uDotVec P (W ω 0) + stepITerm P (fun i ↦ ad.chosenType ω.1 i) t₂}
  have hP_hit : (exploreMeasure P (lam / n) n).real E_hit ≤ (n : ℝ) ^ (-(3 : ℝ)) := by
    have hC0 : ∀ k : Fin P.m, Real.exp (P.perronVec k * (-θ₀ +
        r_low * (n : ℝ) * (lam / (n : ℝ)) * P.perronRoot * (Real.exp θ₀ - 1))) ≤ 1 := fun k ↦ by
      rw [Real.exp_le_one_iff, mul_assoc r_low, hnp]
      exact mul_nonpos_of_nonneg_of_nonpos (P.perronVec_nonneg k)
        (hd₀_le.trans (neg_nonpos.mpr hd₀_pos.le))
    refine (prob_adWalk_hitZero_unstopped_le ad hp0 hc_le1 hθ₀_neg.le W (fun _ _ ↦ rfl)
      hW_sm S hS_sm hS_card hW_step hC0).trans ?_
    have hdot : γ * P.uMin * Real.log (n : ℝ) ≤
        ∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ) :=
      (by ring : γ * P.uMin * Real.log (n : ℝ) = P.uMin * (γ * Real.log (n : ℝ))) ▸
        (mul_le_mul_of_nonneg_left hA₀_ge huMin.le).trans (uMin_mul_card_le_uDotVec P A₀)
    rw [Real.rpow_def_of_pos hnr, Real.exp_le_exp]
    exact (mul_le_mul_of_nonpos_left hdot hθ₀_neg.le).trans_eq (by
      dsimp only [γ]; field_simp [huMin.ne', hθ₀_neg.ne])
  have hP_lo : (exploreMeasure P (lam / n) n).real E_lo ≤ (n : ℝ) ^ (-(3 : ℝ)) := by
    let C₁ : ℝ := Real.exp (-P.uMin * d₀)
    have hC₁ : ∀ k : Fin P.m, Real.exp (P.perronVec k * (-θ₀ +
        r_low * (n : ℝ) * (lam / (n : ℝ)) * P.perronRoot * (Real.exp θ₀ - 1))) ≤ C₁ := fun k ↦ by
      rw [Real.exp_le_exp, mul_assoc r_low, hnp]
      calc P.perronVec k * (-θ₀ + r_low * lam * P.perronRoot * (Real.exp θ₀ - 1))
          ≤ P.perronVec k * (-d₀) := mul_le_mul_of_nonneg_left hd₀_le (P.perronVec_nonneg k)
        _ ≤ -(P.uMin * d₀) := by
          linarith only [mul_le_mul_of_nonneg_right (P.uMin_le_perronVec k) hd₀_pos.le]
        _ = -P.uMin * d₀ := by ring
    refine (prob_adWalk_sub_init_le_le ad hp0 hc_le1 hθ₀_neg.le (Real.exp_pos _).le W
      hW_sm S hS_sm hS_card hW_step hC₁ t₂ (ε_low * (t₂ : ℝ))).trans ?_
    have hcomb : Real.exp (-θ₀ * (ε_low * (t₂ : ℝ))) * C₁ ^ t₂ =
        Real.exp (-c_low * (t₂ : ℝ)) := by
      dsimp only [C₁, ε_low, c_low]; rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; field_simp [hθ₀_neg.ne, (neg_pos.mpr hθ₀_neg).ne']; ring
    rw [hcomb, Real.rpow_def_of_pos hnr, Real.exp_le_exp]; linarith only [hc_low_t₂]
  have hP_hi : (exploreMeasure P (lam / n) n).real E_hi ≤ (n : ℝ) ^ (-(3 : ℝ)) := by
    let C₂ : ℝ := Real.exp (lam * P.perronRoot * (Real.exp 1 - 1))
    have hC₂ : ∀ k : Fin P.m, Real.exp (P.perronVec k *
        ((n : ℝ) * (lam / (n : ℝ)) * P.perronRoot * (Real.exp 1 - 1))) ≤ C₂ := fun k ↦ by
      rw [Real.exp_le_exp, hnp]
      exact (mul_le_mul_of_nonneg_right (P.perronVec_le_one k) (mul_nonneg
        (mul_nonneg hlam.le P.perronRoot_nonneg)
        (sub_nonneg.mpr (Real.one_le_exp zero_le_one)))).trans_eq (one_mul _)
    refine (prob_adWalk_add_ITerm_ge_le ad hp0 zero_le_one (Real.exp_pos _).le W hW_sm S hS_sm
      hW_step hC₂ t₂ (Y_low * (t₂ : ℝ))).trans ?_
    have hcomb : Real.exp (-1 * (Y_low * (t₂ : ℝ))) * C₂ ^ t₂ ≤ Real.exp (-(t₂ : ℝ)) := by
      dsimp only [C₂]; rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have hY : lam * P.perronRoot * (Real.exp 1 - 1) + 1 ≤ Y_low := le_max_right _ _
      calc -1 * (Y_low * (t₂ : ℝ)) + (t₂ : ℝ) * (lam * P.perronRoot * (Real.exp 1 - 1))
          = (lam * P.perronRoot * (Real.exp 1 - 1) - Y_low) * (t₂ : ℝ) := by ring
        _ ≤ -(t₂ : ℝ) := by
          nlinarith only [hY, (Nat.cast_nonneg t₂ : (0 : ℝ) ≤ t₂)]
    refine hcomb.trans ?_
    rw [Real.rpow_def_of_pos hnr, Real.exp_le_exp]; linarith only [h1_t₂]
  let BadG : Set (SimpleGraph (P.Vertex n)) :=
    {G | ¬ (t₂ ≤ ad.stopTime G ∧
      c_lo * (n : ℝ) ^ (2 / 3 : ℝ) ≤
        ((exploreTraj (canContinueLowerStateExcl P n δ K)
          (maskExcl P n δ K) G A₀ t₂).A.card : ℝ) ∧
      (((exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) G A₀ t₂).R ∪
        (exploreTraj (canContinueLowerStateExcl P n δ K)
          (maskExcl P n δ K) G A₀ t₂).A).card : ℝ) ≤
        ((A₀.card : ℝ) + Y_low * (t₂ : ℝ)) / P.uMin)}
  have hsub : {ω : ExploreSample P n | ω.1 ∈ BadG} ⊆ E_hit ∪ E_lo ∪ E_hi := by
    intro ω hω; by_contra hnot
    have hnoHit : ∀ s : ℕ, W ω s ≠ 0 := fun s hs ↦ hnot (Or.inl (Or.inl ⟨s, hs⟩))
    have hnoLo : ε_low * (t₂ : ℝ) < uDotVec P (W ω t₂) - uDotVec P (W ω 0) :=
      not_le.mp fun h ↦ hnot (Or.inl (Or.inr h))
    have hnoHi : uDotVec P (W ω t₂) - uDotVec P (W ω 0) +
        stepITerm P (fun i ↦ ad.chosenType ω.1 i) t₂ < Y_low * (t₂ : ℝ) :=
      not_le.mp fun h ↦ hnot (Or.inr h)
    have h0_le : uDotVec P (W ω 0) ≤ (A₀.card : ℝ) := by
      rw [show W ω 0 = fun l ↦ ((A₀ ∩ P.typeSet n l).card : ℤ) from rfl, uDotVec_def]
      exact_mod_cast uDotVec_le_card P A₀
    have h0_nn : 0 ≤ uDotVec P (W ω 0) := by
      rw [show W ω 0 = fun l ↦ ((A₀ ∩ P.typeSet n l).card : ℤ) from rfl, uDotVec_def]
      exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (P.perronVec_nonneg l) (Nat.cast_nonneg _)
    have hmono : Monotone
        (fun s ↦ uDotVec P (W ω s) + stepITerm P (fun i ↦ ad.chosenType ω.1 i) s) :=
      uDotVec_walk_add_stepITerm_mono A₀ _ _ fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hR_sum : ∀ {s}, s ≤ ad.stopTime ω.1 →
        ∑ k : Fin P.m, P.perronVec k *
          (((exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K)
            ω.1 A₀ s).R ∩ P.typeSet n k).card : ℝ) =
        stepITerm P (fun i ↦ ad.chosenType ω.1 i) s := fun hs ↦
      removed_inter_typeSet_sum (maskExcl_subset P n δ K) ω.1 A₀
        (fun i ↦ ad.chosenType ω.1 i) (fun i hi ↦ ad.chosenType_lt ω.1 i hi) hs
    have hA_sum : ∀ {s}, s ≤ ad.stopTime ω.1 →
        ∑ k : Fin P.m, P.perronVec k *
          (((exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K)
            ω.1 A₀ s).A ∩ P.typeSet n k).card : ℝ) = uDotVec P (W ω s) := fun hs ↦ by
      rw [uDotVec_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; exact_mod_cast exclActive_card_eq_exclWalk P δ K A₀ ω hs k
    have hstop : t₂ ≤ ad.stopTime ω.1 := by
      by_contra hlt; rw [not_le] at hlt
      let τ := ad.stopTime ω.1
      let stτ := exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) ω.1 A₀ τ
      have hAne : stτ.A.Nonempty := by
        by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
        apply hnoHit τ; ext l
        have h1 := exclActive_card_eq_exclWalk P δ K A₀ ω le_rfl l
        change ((stτ.A ∩ P.typeSet n l).card : ℤ) = W ω τ l at h1
        rw [hne, Finset.empty_inter, Finset.card_empty, Nat.cast_zero] at h1; exact h1.symm
      have hU_ge : ∀ l : Fin P.m, lowerCutoff P n δ l ≤ ((stτ.U \ K) ∩ P.typeSet n l).card := by
        intro l
        have hpartInv := partitionInv_exploreTraj (cond := canContinueLowerStateExcl P n δ K)
          (maskExcl_subset P n δ K) ω.1 A₀ τ
        have htermR : P.uMin * ((stτ.R ∩ P.typeSet n l).card : ℝ) ≤
            stepITerm P (fun i ↦ ad.chosenType ω.1 i) τ := by
          rw [← hR_sum le_rfl]
          exact (mul_le_mul_of_nonneg_right (P.uMin_le_perronVec l) (Nat.cast_nonneg _)).trans
            (Finset.single_le_sum
              (f := fun k ↦ P.perronVec k * ((stτ.R ∩ P.typeSet n k).card : ℝ))
              (fun k _ ↦ mul_nonneg (P.perronVec_nonneg k) (Nat.cast_nonneg _))
              (Finset.mem_univ l))
        have htermA : P.uMin * ((stτ.A ∩ P.typeSet n l).card : ℝ) ≤ uDotVec P (W ω τ) := by
          rw [← hA_sum le_rfl]
          exact (mul_le_mul_of_nonneg_right (P.uMin_le_perronVec l) (Nat.cast_nonneg _)).trans
            (Finset.single_le_sum
              (f := fun k ↦ P.perronVec k * ((stτ.A ∩ P.typeSet n k).card : ℝ))
              (fun k _ ↦ mul_nonneg (P.perronVec_nonneg k) (Nat.cast_nonneg _))
              (Finset.mem_univ l))
        have hRA_div : ((stτ.R ∩ P.typeSet n l).card : ℝ) +
            ((stτ.A ∩ P.typeSet n l).card : ℝ) ≤ ((A₀.card : ℝ) + Y_low * (t₂ : ℝ)) / P.uMin :=
          (le_div_iff₀' huMin).mpr (by linarith only [htermR, htermA, hmono hlt.le, hnoHi, h0_le])
        have hpart_type : (stτ.R ∩ P.typeSet n l).card + (stτ.A ∩ P.typeSet n l).card +
            (stτ.U ∩ P.typeSet n l).card = P.typeCard n l := by
          rw [← P.card_typeSet n l, ← Finset.card_union_of_disjoint
            (hpartInv.disj_RA.mono Finset.inter_subset_left Finset.inter_subset_left),
            ← Finset.card_union_of_disjoint ((Finset.disjoint_union_left.mpr
              ⟨hpartInv.disj_RU, hpartInv.disj_AU⟩).mono
                (fun _ h ↦ by simp only [Finset.mem_inter, Finset.mem_union] at h ⊢; tauto)
                Finset.inter_subset_left)]
          congr 1; ext y
          have hy : y ∈ stτ.R ∪ stτ.A ∪ stτ.U := hpartInv.union_univ ▸ Finset.mem_univ y
          simp only [Finset.mem_inter, Finset.mem_union] at hy ⊢; tauto
        have hsdiff_le : (stτ.U ∩ P.typeSet n l).card ≤
            ((stτ.U \ K) ∩ P.typeSet n l).card + K.card :=
          (Finset.card_le_card fun y hy ↦ by
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hy ⊢
            by_cases hyK : y ∈ K <;> tauto).trans (Finset.card_union_le _ _)
        have hpartR : ((stτ.R ∩ P.typeSet n l).card : ℝ) + ((stτ.A ∩ P.typeSet n l).card : ℝ) +
            ((stτ.U ∩ P.typeSet n l).card : ℝ) = (P.typeCard n l : ℝ) := by
          exact_mod_cast hpart_type
        have hsdiffR : ((stτ.U ∩ P.typeSet n l).card : ℝ) ≤
            (((stτ.U \ K) ∩ P.typeSet n l).card : ℝ) + (K.card : ℝ) := by exact_mod_cast hsdiff_le
        have hcut_le : (lowerCutoff P n δ l : ℝ) ≤ (1 - δ) * (P.typeCard n l : ℝ) :=
          Nat.floor_le (mul_nonneg (sub_nonneg.mpr hδ1.le) (Nat.cast_nonneg _))
        have hδtype : c_excl_cut * (n : ℝ) ≤ δ * (P.typeCard n l : ℝ) :=
          (by dsimp only [c_excl_cut]; ring :
            c_excl_cut * n = δ * ((3 / 4 : ℝ) * aMin * n)).trans_le
            (mul_le_mul_of_nonneg_left (htype_ge l) hδ0.le)
        exact_mod_cast show (lowerCutoff P n δ l : ℝ) ≤ (((stτ.U \ K) ∩ P.typeSet n l).card : ℝ)
          by linarith only [hRA_div, hpartR, hsdiffR, hcut_le, hδtype, hK_cap]
      exact lt_irrefl τ ((ad.lt_stop_iff ω.1 τ).mpr
        ⟨(canContinueLowerStateExcl_eq_true_iff P n δ K stτ).mpr ⟨hAne, hU_ge⟩, hAne⟩)
    let st₂ := exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) ω.1 A₀ t₂
    have hA_lo : c_lo * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (st₂.A.card : ℝ) := by
      have hle_u : uDotVec P (W ω t₂) ≤ (st₂.A.card : ℝ) :=
        (hA_sum hstop) ▸ uDotVec_le_card P st₂.A
      have hcl : c_lo * (n : ℝ) ^ (2 / 3 : ℝ) ≤ ε_low * (t₂ : ℝ) :=
        (by dsimp only [c_lo]; ring :
          c_lo * (n : ℝ) ^ (2 / 3 : ℝ) = ε_low * ((1 / 2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ))).trans_le
          (mul_le_mul_of_nonneg_left ht₂_ge hε_low.le)
      linarith only [hcl, hnoLo, h0_nn, hle_u]
    have hRA_hi : ((st₂.R ∪ st₂.A).card : ℝ) ≤ ((A₀.card : ℝ) + Y_low * (t₂ : ℝ)) / P.uMin := by
      have hRA_card : ((st₂.R ∪ st₂.A).card : ℝ) ≤ (st₂.R.card : ℝ) + (st₂.A.card : ℝ) := by
        exact_mod_cast Finset.card_union_le st₂.R st₂.A
      have huR : P.uMin * (st₂.R.card : ℝ) ≤ stepITerm P (fun i ↦ ad.chosenType ω.1 i) t₂ :=
        (hR_sum hstop) ▸ uMin_mul_card_le_uDotVec P st₂.R
      have huA : P.uMin * (st₂.A.card : ℝ) ≤ uDotVec P (W ω t₂) :=
        (hA_sum hstop) ▸ uMin_mul_card_le_uDotVec P st₂.A
      refine (le_div_iff₀' huMin).mpr ?_
      have huRA : P.uMin * ((st₂.R ∪ st₂.A).card : ℝ) ≤
          P.uMin * (st₂.R.card : ℝ) + P.uMin * (st₂.A.card : ℝ) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left hRA_card huMin.le
      linarith only [huRA, huR, huA, hnoHi, h0_le]
    exact hω ⟨hstop, hA_lo, hRA_hi⟩
  rw [measureReal_measure_eq_exploreMeasure]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add hP_hit hP_lo) hP_hi).trans_eq (by ring)))

/-! ### 2. Stage-1 Excluded Upper Exploration and Singleton Good Event -/

private noncomputable def upperExclChosenType (P : GraphModelParams) (n : ℕ)
    (K A₀ : Finset (P.Vertex n)) (G : SimpleGraph (P.Vertex n)) (t : ℕ) : Fin P.m :=
  let st := exploreTraj upperCond (fun U ↦ U \ K) G A₀ t
  let vOpt : Option (P.Vertex n) :=
    if hA : st.A.Nonempty then some (st.A.min' hA)
    else if hAU : (st.A ∪ st.U).Nonempty then some ((st.A ∪ st.U).min' hAU) else none
  vOpt.elim ⟨0, P.hm⟩ GraphModelParams.Vertex.type

/-- Reusable `ExploreAdapter` for the upper exploration process avoiding a fixed set `K`. -/
noncomputable def upperExclAdapter (P : GraphModelParams) (n : ℕ)
    (K A₀ : Finset (P.Vertex n)) :
    ExploreAdapter P n upperCond (fun U ↦ U \ K) A₀ where
  stopTime G := exploreStopTime upperCond (fun U ↦ U \ K) G A₀
  chosenType G t := upperExclChosenType P n K A₀ G t
  stepVars ω t y :=
    let st := exploreTraj upperCond (fun U ↦ U \ K) ω.1 A₀ t
    if h : t < exploreStopTime upperCond (fun U ↦ U \ K) ω.1 A₀ ∧ y ∈ st.U \ K then
      @decide (ω.1.Adj (st.A.min'
        ((lt_exploreStopTime_iff (fun _ _ h ↦ (Finset.mem_sdiff.mp h).1) ω.1 A₀ t).mp h.1).2) y)
        (Classical.propDecidable _)
    else ω.2 t (upperExclChosenType P n K A₀ ω.1 t) y
  disj_RA G t :=
    (partitionInv_exploreTraj (fun _ _ h ↦ (Finset.mem_sdiff.mp h).1) G A₀ t).disj_RA
  disj_RU G t :=
    (partitionInv_exploreTraj (fun _ _ h ↦ (Finset.mem_sdiff.mp h).1) G A₀ t).disj_RU
  disj_AU G t :=
    (partitionInv_exploreTraj (fun _ _ h ↦ (Finset.mem_sdiff.mp h).1) G A₀ t).disj_AU
  removed_mono G := exploreTraj_removed_mono _ _ G A₀
  mask_sub _ _ h := (Finset.mem_sdiff.mp h).1
  lt_stop_iff G t := lt_exploreStopTime_iff (fun _ _ h ↦ (Finset.mem_sdiff.mp h).1) G A₀ t
  chosenType_lt G t ht := by
    have hA := ((lt_exploreStopTime_iff (fun _ _ h ↦ (Finset.mem_sdiff.mp h).1) G A₀ t).mp ht).2
    dsimp only [upperExclChosenType]; simp only [hA, ↓reduceDIte]; rfl
  chosenType_eq _ _ _ h := by dsimp only [upperExclChosenType]; simp_rw [h]
  stepVars_lt G ζ t ht y := by
    dsimp only
    by_cases hy : y ∈ (exploreTraj upperCond (fun U ↦ U \ K) G A₀ t).U \ K
    · simp only [ht, hy, and_self, ↓reduceDIte, ↓reduceIte]
    · simp only [hy, and_false, ↓reduceDIte, ↓reduceIte]
  stepVars_ge G ζ t ht y := by
    dsimp only
    simp only [ht.not_gt, false_and, ↓reduceDIte]

private lemma upperExploreExcl_eq_upperExplore (P : GraphModelParams) {n : ℕ}
    (G : SimpleGraph (P.Vertex n)) (K : Finset (P.Vertex n)) {x y : P.Vertex n}
    (hxy : ¬ G.Reachable x y) (hKx : ∀ z ∈ K, G.Reachable x z) :
    ∀ t : ℕ, exploreTraj upperCond (fun U ↦ U \ K) G {y} t = upperExplore G {y} t
  | 0 => rfl
  | t + 1 => by
    classical
    have ih := upperExploreExcl_eq_upperExplore P G K hxy hKx t
    change exploreStep upperCond (fun U ↦ U \ K) G
        (exploreTraj upperCond (fun U ↦ U \ K) G {y} t) =
      exploreStep upperCond id G (upperExplore G {y} t)
    rw [ih]
    set st := upperExplore G {y} t
    by_cases h : upperCond st = true ∧ st.A.Nonempty
    · rw [exploreStep_of_cond G h, exploreStep_of_cond G h]
      set v := st.A.min' h.2
      have hv_reach : G.Reachable y v := by
        obtain ⟨z, hz, hzv⟩ := exploreTraj_reachable upperCond id G {y} t v
          (Finset.mem_union_right _ (Finset.min'_mem _ h.2))
        rw [Finset.mem_singleton] at hz; exact hz ▸ hzv
      have hflt : (st.U \ K).filter (fun w ↦ G.Adj v w) = st.U.filter (fun w ↦ G.Adj v w) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_sdiff]
        refine ⟨fun ⟨⟨hwU, _⟩, hadj⟩ ↦ ⟨hwU, hadj⟩, fun ⟨hwU, hadj⟩ ↦ ?_⟩
        exact ⟨⟨hwU, fun hwK ↦
          hxy ((hKx w hwK).trans (hv_reach.trans hadj.reachable).symm)⟩, hadj⟩
      dsimp only [id_eq]; rw [hflt]
    · rw [exploreStep_of_not_cond G h, exploreStep_of_not_cond G h]

private lemma prob_upperExplore_singleton_good₁ (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam γ : ℝ} (hlam : 0 < lam)
    (hsup : 1 < P.perronRoot * lam) (hγ : 0 < γ) :
    ∃ Y₀ > 1, ∃ β₀ ≥ 4, 0 < β₀ ∧ ∀ᶠ n : ℕ in atTop, ∀ x : P.Vertex n,
      (P.measure (fun m ↦ lam / m) n).real
        {G : SimpleGraph (P.Vertex n) |
          ⌊β₀ * Real.log n⌋₊ < componentSize G x ∧
          ¬ (γ * Real.log n ≤ ((upperActive G {x} ⌊β₀ * Real.log n⌋₊).card : ℝ) ∧
            ((upperActive G {x} ⌊β₀ * Real.log n⌋₊).card : ℝ) ≤
              (1 + Y₀ * (⌊β₀ * Real.log n⌋₊ : ℝ)) / P.uMin)} ≤
        (3 + Real.exp 1) * (n : ℝ) ^ (-(3 : ℝ)) := by
  obtain ⟨ε₀, Y₀, _, _, β₀, hε₀, hY₀, _, _, hβ₀, _, _, hβ4, hεβ, hev⟩ :=
    exists_beta_upper_growth_rates P hconn hlam hsup hγ
  have hstep2 := step2_singleton_prob_le_of_rates P hconn hlam.le hγ hε₀ (by linarith) hβ₀ hεβ
    (hev.mono fun n hn x ↦ (hn {x}).1) (hev.mono fun n hn x ↦ (hn {x}).2)
  have huMin : 0 < P.uMin := P.uMin_pos hconn
  refine ⟨Y₀, hY₀, β₀, hβ4, hβ₀, ?_⟩
  filter_upwards [hev, hstep2] with n hrates hst2 x
  let r₀ : ℕ := ⌊β₀ * Real.log n⌋₊
  let E₁ : Set (ExploreSample P n) := {ω | r₀ < upperStopTime ω.1 {x} ∧
    ((upperActive ω.1 {x} r₀).card : ℝ) < γ * Real.log n}
  let E₂ : Set (ExploreSample P n) := {ω | Y₀ * (r₀ : ℝ) ≤
    uDotS P {x} ω r₀ - uDotS P {x} ω 0 + upperITerm P {x} ω r₀}
  have hsub : {ω : ExploreSample P n | r₀ < componentSize ω.1 x ∧
      ¬ (γ * Real.log n ≤ ((upperActive ω.1 {x} r₀).card : ℝ) ∧
        ((upperActive ω.1 {x} r₀).card : ℝ) ≤ (1 + Y₀ * (r₀ : ℝ)) / P.uMin)} ⊆ E₁ ∪ E₂ := by
    rintro ω ⟨hcomp, hnot⟩
    have hr_lt : r₀ < upperStopTime ω.1 {x} := by
      rwa [upperStopTime_singleton_eq_componentSize]
    by_cases hlo : ((upperActive ω.1 {x} r₀).card : ℝ) < γ * Real.log n
    · exact Or.inl ⟨hr_lt, hlo⟩
    · refine Or.inr ?_
      have hhi : (1 + Y₀ * (r₀ : ℝ)) / P.uMin < ((upperActive ω.1 {x} r₀).card : ℝ) :=
        not_le.mp fun hle ↦ hnot ⟨not_lt.mp hlo, hle⟩
      have h0_le1 : uDotS P {x} ω 0 ≤ 1 := by
        rw [uDotS_def, upperWalk_def, uDotVec_init_eq]
        exact (uDotVec_le_card P _).trans_eq (by simp)
      have hI0 : 0 ≤ upperITerm P {x} ω r₀ := by
        rw [upperITerm_def, stepITerm_def]
        exact Finset.sum_nonneg fun _ _ ↦ P.perronVec_nonneg _
      have huA : P.uMin * ((upperActive ω.1 {x} r₀).card : ℝ) ≤ uDotS P {x} ω r₀ := by
        refine (uMin_mul_card_le_uDotVec P _).trans ?_
        rw [uDotS_def, uDotVec_def]
        exact Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
          (by exact_mod_cast upperActive_card_le_upperWalk {x} ω hr_lt.le l)
          (P.perronVec_nonneg l)
      have h1Y : 1 + Y₀ * (r₀ : ℝ) < P.uMin * ((upperActive ω.1 {x} r₀).card : ℝ) :=
        (div_lt_iff₀' huMin).mp hhi
      dsimp only [E₂, Set.mem_ofPred_eq]; linarith
  rw [measureReal_measure_eq_exploreMeasure]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hst2 x) (hrates {x}).2).trans_eq (by ring)))

/-! ### 3. Pairwise Two-Stage Coupling (`O(n^{-3})` per pair) -/

private lemma walkOfAgree {V : Type*} [Fintype V] [DecidableEq V] {G₁ G₂ : SimpleGraph V}
    {B : Finset V} (h : ∀ e ∈ freePairs V B, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) :
    ∀ {u v : V} (w : G₁.Walk u v), (∀ z ∈ w.support, z ∉ B) →
      ∃ w' : G₂.Walk u v, ∀ z ∈ w'.support, z ∉ B := by
  intro u v w hw
  induction w with
  | nil => exact ⟨.nil, hw⟩
  | @cons a b c hab w ih =>
    have ha : a ∉ B := hw a (by simp)
    have hw' : ∀ z ∈ w.support, z ∉ B := fun z hz ↦ hw z (by simp [hz])
    have hb : b ∉ B := hw' b w.start_mem_support
    have he : s(a, b) ∈ freePairs V B := by
      rw [mem_freePairs_iff]; refine ⟨Sym2.mk_isDiag_iff.not.mpr hab.ne, fun z hzB hz ↦ ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> contradiction
    obtain ⟨w', hw''⟩ := ih hw'
    have hab₂ : G₂.Adj a b := (h s(a, b) he).mp hab
    exact ⟨.cons hab₂ w', fun z hz ↦ by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz <;> [exact ha; exact hw'' z hz]⟩

private lemma le_stopTime_iff_of_trajPrefix_eq {P : GraphModelParams} {n : ℕ}
    {cond : UpperState P n → Bool} {mask : Finset (P.Vertex n) → Finset (P.Vertex n)}
    {A₀ : Finset (P.Vertex n)} (ad : ExploreAdapter P n cond mask A₀)
    {G₁ G₂ : SimpleGraph (P.Vertex n)} {t : ℕ}
    (h : ∀ s : Fin (t + 1),
      exploreTraj cond mask G₁ A₀ s.1 = exploreTraj cond mask G₂ A₀ s.1) :
    t ≤ ad.stopTime G₁ ↔ t ≤ ad.stopTime G₂ := by
  have hlt : ∀ {H₁ H₂ : SimpleGraph (P.Vertex n)},
      (∀ s : Fin (t + 1),
        exploreTraj cond mask H₁ A₀ s.1 = exploreTraj cond mask H₂ A₀ s.1) →
      t ≤ ad.stopTime H₁ → t ≤ ad.stopTime H₂ := by
    intro H₁ H₂ heq h1
    by_contra h2
    have hlt2 : ad.stopTime H₂ < t := not_le.mp h2
    let τ := ad.stopTime H₂
    have hτ1 : τ < ad.stopTime H₁ := hlt2.trans_le h1
    have hcond1 := (ad.lt_stop_iff H₁ τ).mp hτ1
    rw [heq ⟨τ, Nat.lt_succ_of_lt hlt2⟩, ← ad.lt_stop_iff H₂ τ] at hcond1
    exact lt_irrefl τ hcond1
  exact ⟨hlt h, hlt fun s ↦ (h s).symm⟩

private lemma trajPrefix_eq_of_freePairs {P : GraphModelParams} {n : ℕ}
    {cond : UpperState P n → Bool} {mask : Finset (P.Vertex n) → Finset (P.Vertex n)}
    {A₀ : Finset (P.Vertex n)} (ad : ExploreAdapter P n cond mask A₀)
    {B : Finset (P.Vertex n)} {G₀ G₁ G₂ : SimpleGraph (P.Vertex n)} {t : ℕ}
    (hext : ∀ e ∉ freePairs (P.Vertex n) B, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)
    (hsub : (exploreTraj cond mask G₀ A₀ t).R ⊆ B)
    (h1 : ∀ s : Fin (t + 1),
      exploreTraj cond mask G₁ A₀ s.1 = exploreTraj cond mask G₀ A₀ s.1) :
    ∀ s : Fin (t + 1), exploreTraj cond mask G₂ A₀ s.1 = exploreTraj cond mask G₀ A₀ s.1 := by
  have h1' := (trajPrefixAd_eq_iff ad G₀ G₁ t).mp h1
  refine (trajPrefixAd_eq_iff ad G₀ G₂ t).mpr fun e he ↦ ?_
  refine (hext e fun heF ↦ ?_).symm.trans (h1' e he)
  obtain ⟨u, huR, hue⟩ := exists_mem_removed_of_mem_revealedPairsAd ad G₀ t he
  exact (mem_freePairs_iff.mp heF).2 u (hsub huR) hue

private lemma exclLowerTraj_eq_of_agree_freePairs (P : GraphModelParams) {n : ℕ} (δ : ℝ)
    {K A₀ : Finset (P.Vertex n)} (hdisj : Disjoint K A₀) {G₁ G₂ : SimpleGraph (P.Vertex n)}
    (hext : ∀ e ∈ freePairs (P.Vertex n) K, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) (t₂ : ℕ) :
    (t₂ ≤ (excludedLowerAdapter P n δ K A₀).stopTime G₁ ↔
      t₂ ≤ (excludedLowerAdapter P n δ K A₀).stopTime G₂) ∧
    exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) G₁ A₀ t₂ =
      exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) G₂ A₀ t₂ := by
  let ad := excludedLowerAdapter P n δ K A₀
  have heq : ∀ s : Fin (t₂ + 1),
      exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) G₂ A₀ s.1 =
      exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) G₁ A₀ s.1 :=
    (trajPrefixAd_eq_iff ad G₁ G₂ t₂).mpr fun e he ↦
      (hext e (revealedPairsAd_subset_freePairs ad hdisj
        (maskExcl_subset_sdiff P n δ K) G₁ t₂ he)).symm
  have hlast : exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) G₁ A₀ t₂ =
      exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) G₂ A₀ t₂ := by
    simpa using (heq (Fin.last t₂)).symm
  exact ⟨(le_stopTime_iff_of_trajPrefix_eq ad heq).symm, hlast⟩

private lemma exclUpper_disjoint_of_not_mem (P : GraphModelParams) {n : ℕ}
    (K : Finset (P.Vertex n)) {y : P.Vertex n} (hyK : y ∉ K)
    (G : SimpleGraph (P.Vertex n)) (r₀ : ℕ) :
    let st := exploreTraj upperCond (fun U ↦ U \ K) G {y} r₀
    Disjoint K (st.R ∪ st.A) ∧ Disjoint st.R st.A ∧ Disjoint (K ∪ st.R) st.A := by
  intro st
  have hK1 : Disjoint K (st.R ∪ st.A) :=
    exploreTraj_disjoint_of_mask_sdiff (Finset.disjoint_singleton_right.mpr hyK)
      (fun _ _ h ↦ h) G r₀
  have hRA : Disjoint st.R st.A :=
    (partitionInv_exploreTraj (cond := upperCond)
      (fun _ _ h ↦ (Finset.mem_sdiff.mp h).1) G {y} r₀).disj_RA
  exact ⟨hK1, hRA, Finset.disjoint_union_left.mpr
    ⟨hK1.mono_right Finset.subset_union_right, hRA⟩⟩

private lemma step3_pair_not_reachable_le (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {lam : ℝ} (hlam : 0 < lam) (hsup : 1 < P.perronRoot * lam) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ᶠ n : ℕ in atTop, ∀ x y : P.Vertex n,
      (P.measure (fun m ↦ lam / m) n).real
        {G : SimpleGraph (P.Vertex n) | ¬ G.Reachable x y ∧
          ⌊β₀ * Real.log n⌋₊ < componentSize G x ∧ ⌊β₀ * Real.log n⌋₊ < componentSize G y} ≤
        (13 + 2 * Real.exp 1) * (n : ℝ) ^ (-(3 : ℝ)) := by
  classical
  have hμlam : 0 < P.perronRoot * lam := zero_lt_one.trans hsup
  let δ : ℝ := (1 - 1 / (P.perronRoot * lam)) / 2
  have h1lt : 1 / (P.perronRoot * lam) < 1 := (div_lt_one hμlam).mpr hsup
  have h1nn : 0 < 1 / (P.perronRoot * lam) := one_div_pos.mpr hμlam
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith only [h1lt]
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith only [h1nn, h1lt]
  have hsupδ : 1 < P.perronRoot * lam * (1 - δ) := by
    have h1 : (P.perronRoot * lam) * (1 / (P.perronRoot * lam)) = 1 :=
      mul_one_div_cancel hμlam.ne'
    dsimp only [δ]; nlinarith [hsup, h1]
  obtain ⟨γ, hγ, c_lo, hc_lo, Y_low, hY_low, c_excl_cut, hc_excl_cut, hlow⟩ :=
    excludedLower_good_prob P hconn hlam hδ0 hδ1 hsupδ
  obtain ⟨Y₀, hY₀, β₀, hβ4, hβ₀, hup⟩ :=
    prob_upperExplore_singleton_good₁ P hconn hlam hsup hγ
  obtain ⟨c_bridge_excl, hc_bridge_excl, hbridge⟩ :=
    prob_not_reachable_between_sets_le_rpow P hconn hlam hsup hc_lo
  have huMin : 0 < P.uMin := P.uMin_pos hconn
  let c_cap : ℝ := min c_excl_cut c_bridge_excl
  have hc_cap : 0 < c_cap := lt_min hc_excl_cut hc_bridge_excl
  let Bfn : ℕ → ℝ := fun n ↦
    2 * (β₀ * Real.log n) + 2 * (((1 + Y₀ * (β₀ * Real.log n)) / P.uMin +
      Y_low * (n : ℝ) ^ (2 / 3 : ℝ)) / P.uMin)
  have hB_lim : Tendsto (fun n : ℕ ↦ Bfn n / (n : ℝ)) atTop (𝓝 0) := by
    have hlog_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.rpow_one] using
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop
    have hrpow_n : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Function.comp_apply, show (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) = (n : ℝ) ^ (2 / 3 - 1 : ℝ)
        by rw [Real.rpow_sub hnr, Real.rpow_one]]; congr 1; norm_num
    have hrew : (fun n : ℕ ↦ Bfn n / (n : ℝ)) = fun n : ℕ ↦
        (2 * β₀ + 2 * Y₀ * β₀ / P.uMin ^ 2) * (Real.log n / n) +
        (2 / P.uMin ^ 2) * (1 / n) + (2 * Y_low / P.uMin) * ((n : ℝ) ^ (2 / 3 : ℝ) / n) := by
      ext n; dsimp only [Bfn]; ring
    rw [hrew]
    simpa using ((tendsto_const_nhds.mul hlog_n).add
      (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat)).add
      (tendsto_const_nhds.mul hrpow_n)
  refine ⟨β₀, hβ₀, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hlow, hup, hbridge,
    hB_lim.eventually (Iic_mem_nhds hc_cap)] with n hn2 hlow_n hup_n hbr_n hB_le x y
  by_cases hxy_eq : x = y
  · subst hxy_eq
    have hemp : {G : SimpleGraph (P.Vertex n) | ¬ G.Reachable x x ∧
        ⌊β₀ * Real.log n⌋₊ < componentSize G x ∧ ⌊β₀ * Real.log n⌋₊ < componentSize G x} = ∅ := by
      ext G; simp
    rw [hemp, measureReal_empty]; positivity
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  let r₀ : ℕ := ⌊β₀ * Real.log n⌋₊
  let t₂ : ℕ := ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
  let A₁_bd : ℝ := (1 + Y₀ * (r₀ : ℝ)) / P.uMin
  let B₂_bd : ℝ := (A₁_bd + Y_low * (t₂ : ℝ)) / P.uMin
  have hr₀_le : (r₀ : ℝ) ≤ β₀ * Real.log n := Nat.floor_le (mul_nonneg hβ₀.le hlog0)
  have ht₂_le : (t₂ : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Nat.floor_le (Real.rpow_nonneg hnr.le _)
  have hcap_tot : 2 * (r₀ : ℝ) + 2 * B₂_bd ≤ c_cap * n := by
    have hB2 : B₂_bd ≤ ((1 + Y₀ * (β₀ * Real.log n)) / P.uMin + Y_low * (n : ℝ) ^ (2 / 3 : ℝ)) /
        P.uMin := by dsimp only [B₂_bd, A₁_bd]; gcongr
    have hB_le' : Bfn n ≤ c_cap * n := (div_le_iff₀ hnr).mp (Set.mem_Iic.mp hB_le)
    dsimp only [Bfn] at hB_le'; linarith only [hr₀_le, hB2, hB_le']
  have hB2_nn : 0 ≤ B₂_bd := by dsimp only [B₂_bd, A₁_bd]; positivity
  have hcap_x : (r₀ : ℝ) + B₂_bd ≤ c_excl_cut * n :=
    (by linarith only [(Nat.cast_nonneg r₀ : (0 : ℝ) ≤ r₀), hB2_nn] :
      (r₀ : ℝ) + B₂_bd ≤ 2 * (r₀ : ℝ) + 2 * B₂_bd).trans
      (hcap_tot.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnr.le))
  have hcap_y : (2 * (r₀ : ℝ) + B₂_bd) + B₂_bd ≤ c_excl_cut * n :=
    (by ring : (2 * (r₀ : ℝ) + B₂_bd) + B₂_bd = 2 * (r₀ : ℝ) + 2 * B₂_bd).trans_le
      (hcap_tot.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnr.le))
  have hcap_br : 2 * (r₀ : ℝ) + 2 * B₂_bd ≤ c_bridge_excl * n :=
    hcap_tot.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hnr.le)
  let Good₁ : P.Vertex n → SimpleGraph (P.Vertex n) → Prop := fun z G ↦
    γ * Real.log n ≤ ((upperActive G {z} r₀).card : ℝ) ∧
      ((upperActive G {z} r₀).card : ℝ) ≤ A₁_bd
  let Good₂ : ∀ (K A₀ : Finset (P.Vertex n)), SimpleGraph (P.Vertex n) → Prop := fun K A₀ G ↦
    t₂ ≤ (excludedLowerAdapter P n δ K A₀).stopTime G ∧
      c_lo * (n : ℝ) ^ (2 / 3 : ℝ) ≤
        ((exploreTraj (canContinueLowerStateExcl P n δ K)
          (maskExcl P n δ K) G A₀ t₂).A.card : ℝ) ∧
      (((exploreTraj (canContinueLowerStateExcl P n δ K) (maskExcl P n δ K) G A₀ t₂).R ∪
        (exploreTraj (canContinueLowerStateExcl P n δ K)
          (maskExcl P n δ K) G A₀ t₂).A).card : ℝ) ≤
        ((A₀.card : ℝ) + Y_low * (t₂ : ℝ)) / P.uMin
  let traj₁x : SimpleGraph (P.Vertex n) → Fin (r₀ + 1) → UpperState P n :=
    fun G s ↦ upperExplore G {x} s.1
  let R₁x : SimpleGraph (P.Vertex n) → Finset (P.Vertex n) := fun G ↦ (traj₁x G (Fin.last r₀)).R
  let A₁x : SimpleGraph (P.Vertex n) → Finset (P.Vertex n) := fun G ↦ (traj₁x G (Fin.last r₀)).A
  let traj₂x : SimpleGraph (P.Vertex n) → Fin (t₂ + 1) → UpperState P n := fun G s ↦
    exploreTraj (canContinueLowerStateExcl P n δ (R₁x G)) (maskExcl P n δ (R₁x G)) G (A₁x G) s.1
  let R₂x : SimpleGraph (P.Vertex n) → Finset (P.Vertex n) := fun G ↦ (traj₂x G (Fin.last t₂)).R
  let S_x : SimpleGraph (P.Vertex n) → Finset (P.Vertex n) := fun G ↦ (traj₂x G (Fin.last t₂)).A
  let K_x : SimpleGraph (P.Vertex n) → Finset (P.Vertex n) := fun G ↦ R₁x G ∪ R₂x G ∪ S_x G
  let traj₁y : SimpleGraph (P.Vertex n) → Fin (r₀ + 1) → UpperState P n := fun G s ↦
    exploreTraj upperCond (fun U ↦ U \ K_x G) G {y} s.1
  let R₁y : SimpleGraph (P.Vertex n) → Finset (P.Vertex n) := fun G ↦ (traj₁y G (Fin.last r₀)).R
  let A₁y : SimpleGraph (P.Vertex n) → Finset (P.Vertex n) := fun G ↦ (traj₁y G (Fin.last r₀)).A
  let traj₂y : SimpleGraph (P.Vertex n) → Fin (t₂ + 1) → UpperState P n := fun G s ↦
    exploreTraj (canContinueLowerStateExcl P n δ (K_x G ∪ R₁y G))
      (maskExcl P n δ (K_x G ∪ R₁y G)) G (A₁y G) s.1
  let R₂y : SimpleGraph (P.Vertex n) → Finset (P.Vertex n) := fun G ↦ (traj₂y G (Fin.last t₂)).R
  let S_y : SimpleGraph (P.Vertex n) → Finset (P.Vertex n) := fun G ↦ (traj₂y G (Fin.last t₂)).A
  let B_excl : SimpleGraph (P.Vertex n) → Finset (P.Vertex n) :=
    fun G ↦ R₁x G ∪ R₂x G ∪ R₁y G ∪ R₂y G
  let Bad₁x : Set (SimpleGraph (P.Vertex n)) := {G | r₀ < componentSize G x ∧ ¬ Good₁ x G}
  let Bad₁y : Set (SimpleGraph (P.Vertex n)) := {G | r₀ < componentSize G y ∧ ¬ Good₁ y G}
  let Bad₂x : Set (SimpleGraph (P.Vertex n)) := {G | Good₁ x G ∧ ¬ Good₂ (R₁x G) (A₁x G) G}
  let GoodX : SimpleGraph (P.Vertex n) → Prop := fun G ↦ Good₁ x G ∧ Good₂ (R₁x G) (A₁x G) G
  let Good₁y_excl : SimpleGraph (P.Vertex n) → Prop :=
    fun G ↦ γ * Real.log n ≤ ((A₁y G).card : ℝ) ∧ ((A₁y G).card : ℝ) ≤ A₁_bd
  let Bad₂y : Set (SimpleGraph (P.Vertex n)) :=
    {G | (GoodX G ∧ y ∉ K_x G ∧ Good₁y_excl G) ∧ ¬ Good₂ (K_x G ∪ R₁y G) (A₁y G) G}
  let Bad₃ : Set (SimpleGraph (P.Vertex n)) :=
    {G | (GoodX G ∧ y ∉ K_x G ∧ Good₁y_excl G ∧ Good₂ (K_x G ∪ R₁y G) (A₁y G) G) ∧
      ¬ ∃ u ∈ S_x G, ∃ v ∈ S_y G, ∃ w : G.Walk u v, ∀ z ∈ w.support, z ∉ B_excl G}
  have hB2_of : ∀ {A : Finset (P.Vertex n)}, (A.card : ℝ) ≤ A₁_bd →
      ((A.card : ℝ) + Y_low * (t₂ : ℝ)) / P.uMin ≤ B₂_bd := fun h ↦
    div_le_div_of_nonneg_right (add_le_add h le_rfl) huMin.le
  have hR1x_bd : ∀ G, ((R₁x G).card : ℝ) ≤ (r₀ : ℝ) := fun G ↦ by
    exact_mod_cast (card_upperRemoved G {x} r₀).symm ▸ min_le_left r₀ (upperStopTime G {x})
  have hR1y_bd : ∀ G, ((R₁y G).card : ℝ) ≤ (r₀ : ℝ) := fun G ↦ by
    exact_mod_cast (exploreTraj_card_removed (cond := upperCond)
      (fun _ _ h ↦ (Finset.mem_sdiff.mp h).1) G {y} r₀).trans_le (min_le_left _ _)
  have h12y_ext : ∀ {B : Finset (P.Vertex n)} {G₀ G₁ G₂ : SimpleGraph (P.Vertex n)},
      R₁x G₀ ∪ R₂x G₀ ∪ R₁y G₀ ⊆ B →
      (∀ e ∉ freePairs (P.Vertex n) B, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) →
      (traj₁x G₁, traj₂x G₁, traj₁y G₁) = (traj₁x G₀, traj₂x G₀, traj₁y G₀) →
      (traj₁x G₂, traj₂x G₂, traj₁y G₂) = (traj₁x G₀, traj₂x G₀, traj₁y G₀) := by
    intro B G₀ G₁ G₂ hsubB hext hG₁
    have h1x : traj₁x G₁ = traj₁x G₀ := congrArg Prod.fst hG₁
    have h2x : traj₂x G₁ = traj₂x G₀ := congrArg (fun q ↦ q.2.1) hG₁
    have h1y : traj₁y G₁ = traj₁y G₀ := congrArg (fun q ↦ q.2.2) hG₁
    have h2_1x : traj₁x G₂ = traj₁x G₀ := funext (trajPrefix_eq_of_freePairs (upperAdapter {x})
      hext ((Finset.subset_union_left.trans Finset.subset_union_left).trans hsubB)
      (fun s ↦ congrFun h1x s))
    have hR1x1 : R₁x G₁ = R₁x G₀ := congrArg (fun f ↦ (f (Fin.last r₀)).R) h1x
    have hA1x1 : A₁x G₁ = A₁x G₀ := congrArg (fun f ↦ (f (Fin.last r₀)).A) h1x
    have hR1x2 : R₁x G₂ = R₁x G₀ := congrArg (fun f ↦ (f (Fin.last r₀)).R) h2_1x
    have hA1x2 : A₁x G₂ = A₁x G₀ := congrArg (fun f ↦ (f (Fin.last r₀)).A) h2_1x
    have h2_2x : traj₂x G₂ = traj₂x G₀ := by
      have h1' : ∀ s : Fin (t₂ + 1), exploreTraj (canContinueLowerStateExcl P n δ (R₁x G₀))
          (maskExcl P n δ (R₁x G₀)) G₁ (A₁x G₀) s.1 = traj₂x G₀ s := fun s ↦ by
        have hs := congrFun h2x s; dsimp only [traj₂x] at hs ⊢; rwa [hR1x1, hA1x1] at hs
      have h2 := trajPrefix_eq_of_freePairs (excludedLowerAdapter P n δ (R₁x G₀) (A₁x G₀)) hext
        ((Finset.subset_union_right.trans Finset.subset_union_left).trans hsubB) h1'
      funext s; dsimp only [traj₂x]; rw [hR1x2, hA1x2]; exact h2 s
    have hKx1 : K_x G₁ = K_x G₀ := by dsimp only [K_x, R₁x, R₂x, S_x]; rw [h1x, h2x]
    have hKx2 : K_x G₂ = K_x G₀ := by dsimp only [K_x, R₁x, R₂x, S_x]; rw [h2_1x, h2_2x]
    have h2_1y : traj₁y G₂ = traj₁y G₀ := by
      have h1' : ∀ s : Fin (r₀ + 1),
          exploreTraj upperCond (fun U ↦ U \ K_x G₀) G₁ {y} s.1 = traj₁y G₀ s := fun s ↦ by
        have hs := congrFun h1y s; dsimp only [traj₁y] at hs ⊢; rwa [hKx1] at hs
      have h2 := trajPrefix_eq_of_freePairs (upperExclAdapter P n (K_x G₀) {y}) hext
        (Finset.subset_union_right.trans hsubB) h1'
      funext s; dsimp only [traj₁y]; rw [hKx2]; exact h2 s
    exact Prod.ext h2_1x (Prod.ext h2_2x h2_1y)
  have hP_bad2x : (P.measure (fun m ↦ lam / m) n).real Bad₂x ≤ 3 * (n : ℝ) ^ (-(3 : ℝ)) := by
    rw [P.measure_def]
    let E₁ : (Fin (r₀ + 1) → UpperState P n) → Finset (Sym2 (P.Vertex n)) :=
      fun t₁ ↦ freePairs (P.Vertex n) (t₁ (Fin.last r₀)).R
    let P_cell₁ : (Fin (r₀ + 1) → UpperState P n) → Prop := fun t₁ ↦
      γ * Real.log n ≤ ((t₁ (Fin.last r₀)).A.card : ℝ) ∧ ((t₁ (Fin.last r₀)).A.card : ℝ) ≤ A₁_bd
    let Bad_cell₁ : (Fin (r₀ + 1) → UpperState P n) → Set (SimpleGraph (P.Vertex n)) := fun t₁ ↦
      {G | ¬ Good₂ (t₁ (Fin.last r₀)).R (t₁ (Fin.last r₀)).A G}
    refine measureReal_fiber_inter_le_of_ext (P.edgeProb (lam / n) n) traj₁x E₁
      (fun G₀ e he ↦ freePairs_nonDiag _ e he) P_cell₁
      (fun G₀ _ G₁ G₂ hext hG₁ ↦ funext (trajPrefix_eq_of_freePairs (upperAdapter {x}) hext
        Finset.Subset.rfl (fun s ↦ congrFun hG₁ s)))
      Bad_cell₁ (fun G₀ _ G₁ G₂ hext ↦ by
        have hdisj : Disjoint (R₁x G₀) (A₁x G₀) := upperState_disjoint_RA G₀ {x} r₀
        obtain ⟨hle, hst⟩ := exclLowerTraj_eq_of_agree_freePairs P δ hdisj hext t₂
        change ¬ Good₂ (R₁x G₀) (A₁x G₀) G₁ ↔ ¬ Good₂ (R₁x G₀) (A₁x G₀) G₂
        dsimp only [Good₂]; rw [hle, hst])
      (by positivity) fun G₀ hP₀ ↦ by
        rw [← P.measure_def (fun m ↦ lam / m) n]
        exact hlow_n (R₁x G₀) (A₁x G₀) (upperState_disjoint_RA G₀ {x} r₀) hP₀.1
          (by linarith only [hR1x_bd G₀, hB2_of hP₀.2, hcap_x])
  have hP_bad2y : (P.measure (fun m ↦ lam / m) n).real Bad₂y ≤ 3 * (n : ℝ) ^ (-(3 : ℝ)) := by
    let P₂ := (Fin (r₀ + 1) → UpperState P n) × (Fin (t₂ + 1) → UpperState P n) ×
      (Fin (r₀ + 1) → UpperState P n)
    let proj₂ : SimpleGraph (P.Vertex n) → P₂ := fun G ↦ (traj₁x G, traj₂x G, traj₁y G)
    let K_x_of : P₂ → Finset (P.Vertex n) :=
      fun p ↦ (p.1 (Fin.last r₀)).R ∪ (p.2.1 (Fin.last t₂)).R ∪ (p.2.1 (Fin.last t₂)).A
    let R₁y_of : P₂ → Finset (P.Vertex n) := fun p ↦ (p.2.2 (Fin.last r₀)).R
    let A₁y_of : P₂ → Finset (P.Vertex n) := fun p ↦ (p.2.2 (Fin.last r₀)).A
    let E₂ : P₂ → Finset (Sym2 (P.Vertex n)) :=
      fun p ↦ freePairs (P.Vertex n) (K_x_of p ∪ R₁y_of p)
    let P_cell₂ : P₂ → Prop := fun p ↦
      (((p.2.1 (Fin.last t₂)).R ∪ (p.2.1 (Fin.last t₂)).A).card : ℝ) ≤ B₂_bd ∧
      y ∉ K_x_of p ∧ γ * Real.log n ≤ ((A₁y_of p).card : ℝ) ∧ ((A₁y_of p).card : ℝ) ≤ A₁_bd
    let Bad_cell₂ : P₂ → Set (SimpleGraph (P.Vertex n)) :=
      fun p ↦ {G | ¬ Good₂ (K_x_of p ∪ R₁y_of p) (A₁y_of p) G}
    have hsub₂ : Bad₂y ⊆ {G : SimpleGraph (P.Vertex n) |
        P_cell₂ (proj₂ G) ∧ G ∈ Bad_cell₂ (proj₂ G)} := by
      rintro G ⟨⟨⟨hG1x, hG2x⟩, hyK, hG1y⟩, hnotG2y⟩
      exact ⟨⟨hG2x.2.2.trans (hB2_of hG1x.2), hyK, hG1y.1, hG1y.2⟩, hnotG2y⟩
    refine (measureReal_mono hsub₂ (measure_ne_top _ _)).trans ?_
    rw [P.measure_def]
    refine measureReal_fiber_inter_le_of_ext (P.edgeProb (lam / n) n) proj₂ E₂
      (fun G₀ e he ↦ freePairs_nonDiag _ e he) P_cell₂
      (fun G₀ _ G₁ G₂ hext hG₁ ↦ h12y_ext (fun z hz ↦ by
        dsimp only [proj₂, K_x_of, R₁y_of, K_x, R₁x, R₂x, R₁y]
        simp only [Finset.mem_union] at hz ⊢; tauto) hext hG₁)
      Bad_cell₂ (fun G₀ hP₀ G₁ G₂ hext ↦ by
        obtain ⟨_, _, hdisj_2y⟩ := exclUpper_disjoint_of_not_mem P (K_x G₀) hP₀.2.1 G₀ r₀
        have hdisj_2y' : Disjoint (K_x G₀ ∪ R₁y G₀) (A₁y G₀) := hdisj_2y
        obtain ⟨hle, hst⟩ := exclLowerTraj_eq_of_agree_freePairs P δ hdisj_2y' hext t₂
        change ¬ Good₂ (K_x G₀ ∪ R₁y G₀) (A₁y G₀) G₁ ↔ ¬ Good₂ (K_x G₀ ∪ R₁y G₀) (A₁y G₀) G₂
        dsimp only [Good₂]; rw [hle, hst])
      (by positivity) fun G₀ hP₀ ↦ by
        rw [← P.measure_def (fun m ↦ lam / m) n]
        obtain ⟨_, _, hdisj_2y⟩ := exclUpper_disjoint_of_not_mem P (K_x G₀) hP₀.2.1 G₀ r₀
        have hKx_card : ((K_x G₀).card : ℝ) ≤
            ((R₁x G₀).card : ℝ) + ((R₂x G₀ ∪ S_x G₀).card : ℝ) := by
          rw [show K_x G₀ = R₁x G₀ ∪ (R₂x G₀ ∪ S_x G₀) from Finset.union_assoc _ _ _]
          exact_mod_cast Finset.card_union_le _ _
        have hK_tot : ((K_x G₀ ∪ R₁y G₀).card : ℝ) ≤ ((K_x G₀).card : ℝ) + ((R₁y G₀).card : ℝ) :=
          by exact_mod_cast Finset.card_union_le _ _
        exact hlow_n (K_x G₀ ∪ R₁y G₀) (A₁y G₀) hdisj_2y hP₀.2.2.1
          (by linarith only [hP₀.1, hR1x_bd G₀, hR1y_bd G₀, hKx_card, hK_tot, hB2_of hP₀.2.2.2,
            hcap_y])
  have hP_bad3 : (P.measure (fun m ↦ lam / m) n).real Bad₃ ≤ (n : ℝ) ^ (-(3 : ℝ)) := by
    let P₃ := (Fin (r₀ + 1) → UpperState P n) × (Fin (t₂ + 1) → UpperState P n) ×
      (Fin (r₀ + 1) → UpperState P n) × (Fin (t₂ + 1) → UpperState P n)
    let proj₃ : SimpleGraph (P.Vertex n) → P₃ := fun G ↦ (traj₁x G, traj₂x G, traj₁y G, traj₂y G)
    let R₁x_of : P₃ → Finset (P.Vertex n) := fun p ↦ (p.1 (Fin.last r₀)).R
    let R₂x_of : P₃ → Finset (P.Vertex n) := fun p ↦ (p.2.1 (Fin.last t₂)).R
    let S_x_of : P₃ → Finset (P.Vertex n) := fun p ↦ (p.2.1 (Fin.last t₂)).A
    let K_x_of : P₃ → Finset (P.Vertex n) := fun p ↦ R₁x_of p ∪ R₂x_of p ∪ S_x_of p
    let R₁y_of : P₃ → Finset (P.Vertex n) := fun p ↦ (p.2.2.1 (Fin.last r₀)).R
    let R₂y_of : P₃ → Finset (P.Vertex n) := fun p ↦ (p.2.2.2 (Fin.last t₂)).R
    let S_y_of : P₃ → Finset (P.Vertex n) := fun p ↦ (p.2.2.2 (Fin.last t₂)).A
    let B_excl_of : P₃ → Finset (P.Vertex n) :=
      fun p ↦ R₁x_of p ∪ R₂x_of p ∪ R₁y_of p ∪ R₂y_of p
    let E₃ : P₃ → Finset (Sym2 (P.Vertex n)) := fun p ↦ freePairs (P.Vertex n) (B_excl_of p)
    let P_cell₃ : P₃ → Prop := fun p ↦
      ((R₂x_of p ∪ S_x_of p).card : ℝ) ≤ B₂_bd ∧
      c_lo * (n : ℝ) ^ (2 / 3 : ℝ) ≤ ((S_x_of p).card : ℝ) ∧ y ∉ K_x_of p ∧
      ((R₂y_of p ∪ S_y_of p).card : ℝ) ≤ B₂_bd ∧
      c_lo * (n : ℝ) ^ (2 / 3 : ℝ) ≤ ((S_y_of p).card : ℝ)
    let Bad_cell₃ : P₃ → Set (SimpleGraph (P.Vertex n)) := fun p ↦
      {G | ¬ ∃ u ∈ S_x_of p, ∃ v ∈ S_y_of p, ∃ w : G.Walk u v, ∀ z ∈ w.support, z ∉ B_excl_of p}
    have hsub₃ : Bad₃ ⊆ {G : SimpleGraph (P.Vertex n) |
        P_cell₃ (proj₃ G) ∧ G ∈ Bad_cell₃ (proj₃ G)} := by
      rintro G ⟨⟨⟨hG1x, hG2x⟩, hyK, hG1y, hG2y⟩, hnotBr⟩
      exact ⟨⟨hG2x.2.2.trans (hB2_of hG1x.2), hG2x.2.1, hyK,
        hG2y.2.2.trans (hB2_of hG1y.2), hG2y.2.1⟩, hnotBr⟩
    refine (measureReal_mono hsub₃ (measure_ne_top _ _)).trans ?_
    rw [P.measure_def]
    refine measureReal_fiber_inter_le_of_ext (P.edgeProb (lam / n) n) proj₃ E₃
      (fun G₀ e he ↦ freePairs_nonDiag _ e he) P_cell₃
      (fun G₀ _ G₁ G₂ hext hG₁ ↦ by
        dsimp only [proj₃] at hG₁
        have h1x : traj₁x G₁ = traj₁x G₀ := congrArg Prod.fst hG₁
        have h2x : traj₂x G₁ = traj₂x G₀ := congrArg (fun q ↦ q.2.1) hG₁
        have h1y : traj₁y G₁ = traj₁y G₀ := congrArg (fun q ↦ q.2.2.1) hG₁
        have h2y : traj₂y G₁ = traj₂y G₀ := congrArg (fun q ↦ q.2.2.2) hG₁
        have h12y := h12y_ext (fun z hz ↦ by
          dsimp only [proj₃, B_excl_of, R₁x_of, R₂x_of, R₁y_of, R₁x, R₂x, R₁y]
          simp only [Finset.mem_union] at hz ⊢; tauto) hext (Prod.ext h1x (Prod.ext h2x h1y))
        have h2_1x : traj₁x G₂ = traj₁x G₀ := congrArg Prod.fst h12y
        have h2_2x : traj₂x G₂ = traj₂x G₀ := congrArg (fun q ↦ q.2.1) h12y
        have h2_1y : traj₁y G₂ = traj₁y G₀ := congrArg (fun q ↦ q.2.2) h12y
        have hKx1 : K_x G₁ = K_x G₀ := by dsimp only [K_x, R₁x, R₂x, S_x]; rw [h1x, h2x]
        have hKx2 : K_x G₂ = K_x G₀ := by dsimp only [K_x, R₁x, R₂x, S_x]; rw [h2_1x, h2_2x]
        have hR1y1 : R₁y G₁ = R₁y G₀ := congrArg (fun f ↦ (f (Fin.last r₀)).R) h1y
        have hA1y1 : A₁y G₁ = A₁y G₀ := congrArg (fun f ↦ (f (Fin.last r₀)).A) h1y
        have hR1y2 : R₁y G₂ = R₁y G₀ := congrArg (fun f ↦ (f (Fin.last r₀)).R) h2_1y
        have hA1y2 : A₁y G₂ = A₁y G₀ := congrArg (fun f ↦ (f (Fin.last r₀)).A) h2_1y
        have h2_2y : traj₂y G₂ = traj₂y G₀ := by
          have h1' : ∀ s : Fin (t₂ + 1),
              exploreTraj (canContinueLowerStateExcl P n δ (K_x G₀ ∪ R₁y G₀))
                (maskExcl P n δ (K_x G₀ ∪ R₁y G₀)) G₁ (A₁y G₀) s.1 = traj₂y G₀ s := fun s ↦ by
            have hs := congrFun h2y s; dsimp only [traj₂y] at hs ⊢
            rwa [hKx1, hR1y1, hA1y1] at hs
          have h2 := trajPrefix_eq_of_freePairs
            (excludedLowerAdapter P n δ (K_x G₀ ∪ R₁y G₀) (A₁y G₀)) hext
            (fun z hz ↦ by
              dsimp only [proj₃, B_excl_of, R₂y_of, R₂y] at hz ⊢
              simp only [Finset.mem_union] at hz ⊢; exact Or.inr hz) h1'
          funext s; dsimp only [traj₂y]; rw [hKx2, hR1y2, hA1y2]; exact h2 s
        exact Prod.ext h2_1x (Prod.ext h2_2x (Prod.ext h2_1y h2_2y)))
      Bad_cell₃ (fun G₀ _ G₁ G₂ hext ↦ by
        dsimp only [Bad_cell₃, Set.mem_ofPred_eq]
        exact not_congr ⟨fun ⟨u, hu, v, hv, w, hw⟩ ↦
            let ⟨w', hw'⟩ := walkOfAgree hext w hw; ⟨u, hu, v, hv, w', hw'⟩,
          fun ⟨u, hu, v, hv, w, hw⟩ ↦
            let ⟨w', hw'⟩ := walkOfAgree (fun e he ↦ (hext e he).symm) w hw
            ⟨u, hu, v, hv, w', hw'⟩⟩)
      (by positivity) fun G₀ hP₀ ↦ by
        rw [← P.measure_def (fun m ↦ lam / m) n]
        obtain ⟨hdisj_K1, _, hdisj_2y_init⟩ :=
          exclUpper_disjoint_of_not_mem P (K_x G₀) hP₀.2.2.1 G₀ r₀
        have hdisj_K2y : Disjoint (K_x G₀ ∪ R₁y G₀) (R₂y G₀ ∪ S_y G₀) :=
          exploreTraj_disjoint_of_mask_sdiff hdisj_2y_init
            (maskExcl_subset_sdiff P n δ (K_x G₀ ∪ R₁y G₀)) G₀ t₂
        have hdisj_1x_2x : Disjoint (R₁x G₀) (R₂x G₀ ∪ S_x G₀) :=
          exploreTraj_disjoint_of_mask_sdiff (upperState_disjoint_RA G₀ {x} r₀)
            (maskExcl_subset_sdiff P n δ (R₁x G₀)) G₀ t₂
        have hdisj_R2xSx : Disjoint (R₂x G₀) (S_x G₀) :=
          (partitionInv_exploreTraj (cond := canContinueLowerStateExcl P n δ (R₁x G₀))
            (maskExcl_subset P n δ (R₁x G₀)) G₀ (A₁x G₀) t₂).disj_RA
        have hdisj_R2ySy : Disjoint (R₂y G₀) (S_y G₀) :=
          (partitionInv_exploreTraj (cond := canContinueLowerStateExcl P n δ (K_x G₀ ∪ R₁y G₀))
            (maskExcl_subset P n δ (K_x G₀ ∪ R₁y G₀)) G₀ (A₁y G₀) t₂).disj_RA
        have hdisj_SxSy : Disjoint (S_x G₀) (S_y G₀) :=
          hdisj_K2y.mono (Finset.subset_union_right.trans Finset.subset_union_left)
            Finset.subset_union_right
        have hdisj_BSx : Disjoint (B_excl G₀) (S_x G₀) :=
          Finset.disjoint_left.mpr fun v hvB hvS ↦ by
          dsimp only [B_excl] at hvB; simp only [Finset.mem_union] at hvB
          rcases hvB with ((hv | hv) | hv) | hv
          · exact Finset.disjoint_left.mp hdisj_1x_2x hv (Finset.mem_union_right _ hvS)
          · exact Finset.disjoint_left.mp hdisj_R2xSx hv hvS
          · exact Finset.disjoint_left.mp hdisj_K1
              (Finset.mem_union_right _ hvS) (Finset.mem_union_left _ hv)
          · exact Finset.disjoint_left.mp hdisj_K2y
              (Finset.mem_union_left _ (Finset.mem_union_right _ hvS))
              (Finset.mem_union_left _ hv)
        have hdisj_BSy : Disjoint (B_excl G₀) (S_y G₀) :=
          Finset.disjoint_left.mpr fun v hvB hvS ↦ by
          dsimp only [B_excl] at hvB; simp only [Finset.mem_union] at hvB
          rcases hvB with ((hv | hv) | hv) | hv
          · exact Finset.disjoint_left.mp hdisj_K2y
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv)))
              (Finset.mem_union_right _ hvS)
          · exact Finset.disjoint_left.mp hdisj_K2y
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv)))
              (Finset.mem_union_right _ hvS)
          · exact Finset.disjoint_left.mp hdisj_K2y (Finset.mem_union_right _ hv)
              (Finset.mem_union_right _ hvS)
          · exact Finset.disjoint_left.mp hdisj_R2ySy hv hvS
        have hB_card : ((B_excl G₀ ∪ S_x G₀ ∪ S_y G₀).card : ℝ) ≤
            ((R₁x G₀).card : ℝ) + ((R₂x G₀ ∪ S_x G₀).card : ℝ) +
            ((R₁y G₀).card : ℝ) + ((R₂y G₀ ∪ S_y G₀).card : ℝ) := by
          have h1 : (B_excl G₀ ∪ S_x G₀ ∪ S_y G₀).card ≤ (R₁x G₀).card + (R₂x G₀ ∪ S_x G₀).card +
              ((R₁y G₀).card + (R₂y G₀ ∪ S_y G₀).card) :=
            (Finset.card_le_card fun v hv ↦ by
              dsimp only [B_excl] at hv; simp only [Finset.mem_union] at hv ⊢; tauto).trans
              ((Finset.card_union_le _ _).trans
                (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
          exact (Nat.cast_le.mpr h1).trans_eq (by push_cast; ring)
        exact hbr_n (B_excl G₀) (S_x G₀) (S_y G₀) hdisj_SxSy hdisj_BSx hdisj_BSy
          (by linarith only [hB_card, hR1x_bd G₀, hR1y_bd G₀, hP₀.1, hP₀.2.2.2.1, hcap_br])
          hP₀.2.1 hP₀.2.2.2.2
  have hsub_tot : {G : SimpleGraph (P.Vertex n) | ¬ G.Reachable x y ∧
      r₀ < componentSize G x ∧ r₀ < componentSize G y} ⊆
      Bad₁x ∪ Bad₁y ∪ Bad₂x ∪ Bad₂y ∪ Bad₃ := by
    intro G ⟨hxy, hcx, hcy⟩; by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨⟨⟨h1x, h1y⟩, h2x⟩, h2y⟩, h3⟩
    have hG1x : Good₁ x G := by_contra fun hn ↦ h1x ⟨hcx, hn⟩
    have hG2x : Good₂ (R₁x G) (A₁x G) G := by_contra fun hn ↦ h2x ⟨hG1x, hn⟩
    have hGx : GoodX G := ⟨hG1x, hG2x⟩
    have hKx_reach : ∀ z ∈ K_x G, G.Reachable x z := fun z hz ↦ by
      rw [show K_x G = R₁x G ∪ (R₂x G ∪ S_x G) from Finset.union_assoc _ _ _] at hz
      rcases Finset.mem_union.mp hz with hz1 | hz2S
      · obtain ⟨a, ha, hax⟩ := exploreTraj_reachable upperCond id G {x} r₀ z
          (Finset.mem_union_left _ hz1)
        exact (Finset.mem_singleton.mp ha) ▸ hax
      · obtain ⟨a, ha, haz⟩ := exploreTraj_reachable (canContinueLowerStateExcl P n δ (R₁x G))
          (maskExcl P n δ (R₁x G)) G (A₁x G) t₂ z hz2S
        obtain ⟨a₀, ha₀, hxa⟩ := exploreTraj_reachable upperCond id G {x} r₀ a
          (Finset.mem_union_right _ ha)
        exact ((Finset.mem_singleton.mp ha₀) ▸ hxa).trans haz
    have hyK : y ∉ K_x G := fun hy ↦ hxy (hKx_reach y hy)
    have hA1y_eq : A₁y G = upperActive G {y} r₀ :=
      congrArg UpperState.A (upperExploreExcl_eq_upperExplore P G (K_x G) hxy hKx_reach r₀)
    have hG1y : Good₁ y G := by_contra fun hn ↦ h1y ⟨hcy, hn⟩
    have hG1y_excl : Good₁y_excl G := by dsimp only [Good₁y_excl]; rwa [hA1y_eq]
    have hG2y : Good₂ (K_x G ∪ R₁y G) (A₁y G) G :=
      by_contra fun hn ↦ h2y ⟨⟨hGx, hyK, hG1y_excl⟩, hn⟩
    obtain ⟨u, hu, v, hv, w, -⟩ := by_contra fun hn ↦ h3 ⟨⟨hGx, hyK, hG1y_excl, hG2y⟩, hn⟩
    have hxu : G.Reachable x u := hKx_reach u (Finset.mem_union_right _ hu)
    have hyv : G.Reachable y v := by
      obtain ⟨a, ha, hav⟩ := exploreTraj_reachable
        (canContinueLowerStateExcl P n δ (K_x G ∪ R₁y G)) (maskExcl P n δ (K_x G ∪ R₁y G)) G
        (A₁y G) t₂ v (Finset.mem_union_right _ hv)
      rw [hA1y_eq] at ha
      obtain ⟨a₀, ha₀, hya⟩ := exploreTraj_reachable upperCond id G {y} r₀ a
        (Finset.mem_union_right _ ha)
      exact ((Finset.mem_singleton.mp ha₀) ▸ hya).trans hav
    exact hxy (hxu.trans (w.reachable.trans hyv.symm))
  have hsum_le : (P.measure (fun m ↦ lam / m) n).real
      (Bad₁x ∪ Bad₁y ∪ Bad₂x ∪ Bad₂y ∪ Bad₃) ≤
      (13 + 2 * Real.exp 1) * (n : ℝ) ^ (-(3 : ℝ)) := by
    refine ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add
        ((measureReal_union_le _ _).trans (add_le_add (hup_n x) (hup_n y))) hP_bad2x))
        hP_bad2y)) hP_bad3)).trans_eq (by ring)
  exact (measureReal_mono hsub_tot (measure_ne_top _ _)).trans hsum_le

/-! ### 4. Step 3 Headlines: Large Clusters Intersect and Second Largest Component Size -/

/-- **Step 3 (`MultiGraph.tex:808-840`)**, monotonicity-ready form: in the supercritical regime
`1 < P.perronRoot * lam`, there exists `β₀ > 0` such that for any `β ≥ β₀`, w.h.p. every pair
of vertices whose connected components have size at least `β * Real.log n` lie in the same
connected component. -/
theorem step3_large_clusters_intersect_of_ge (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam : ℝ} (hlam : 0 < lam) (hsup : 1 < P.perronRoot * lam) :
    ∃ β₀ > 0, ∀ β ≥ β₀, Whp (P.measure (fun m ↦ lam / m)) fun n ↦
      {G : SimpleGraph (P.Vertex n) | ∀ x y : P.Vertex n,
        β * Real.log n ≤ (componentSize G x : ℝ) →
        β * Real.log n ≤ (componentSize G y : ℝ) → G.Reachable x y} := by
  obtain ⟨β₁, hβ₁, hev_pair⟩ := step3_pair_not_reachable_le P hconn hlam hsup
  refine ⟨β₁ + 1, by positivity, fun β hβ ↦ ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦
      ((P.totalVerts n : ℝ) ^ 2) * ((13 + 2 * Real.exp 1) * (n : ℝ) ^ (-(3 : ℝ))))
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦
        (13 + 2 * Real.exp 1) * ((P.totalVerts n : ℝ) / n) ^ 2 * (1 / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := 13 + 2 * Real.exp 1)).mul
        (P.tendsto_totalVerts_div_nat.pow 2)).mul tendsto_one_div_atTop_nhds_zero_nat
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.rpow_neg (Nat.cast_nonneg n)]; norm_num; ring
  refine Whp.of_compl_le (fun _ ↦ (Set.toFinite _).measurableSet) ?_ hlim
  filter_upwards [eventually_ge_atTop 2, hev_pair] with n hn2 hpair
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlt_of : ∀ (G : SimpleGraph (P.Vertex n)) (z : P.Vertex n),
      β * Real.log n ≤ (componentSize G z : ℝ) → ⌊β₁ * Real.log n⌋₊ < componentSize G z :=
    fun G z hz ↦ Nat.cast_lt.mp <|
      calc (⌊β₁ * Real.log n⌋₊ : ℝ) ≤ β₁ * Real.log n :=
            Nat.floor_le (mul_nonneg hβ₁.le hlog_pos.le)
        _ < (β₁ + 1) * Real.log n := by linarith only [hlog_pos]
        _ ≤ β * Real.log n := mul_le_mul_of_nonneg_right hβ hlog_pos.le
        _ ≤ (componentSize G z : ℝ) := hz
  have hsub : ({G : SimpleGraph (P.Vertex n) | ∀ x y : P.Vertex n,
        β * Real.log n ≤ (componentSize G x : ℝ) →
        β * Real.log n ≤ (componentSize G y : ℝ) → G.Reachable x y})ᶜ ⊆
      ⋃ p ∈ (Finset.univ : Finset (P.Vertex n × P.Vertex n)),
        {G : SimpleGraph (P.Vertex n) | ¬ G.Reachable p.1 p.2 ∧
          ⌊β₁ * Real.log n⌋₊ < componentSize G p.1 ∧
          ⌊β₁ * Real.log n⌋₊ < componentSize G p.2} := by
    intro G hG
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hG; push Not at hG
    obtain ⟨x, y, hcx, hcy, hxy⟩ := hG
    exact Set.mem_biUnion (Finset.mem_univ (x, y)) ⟨hxy, hlt_of G x hcx, hlt_of G y hcy⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le Finset.univ _).trans
      ((Finset.sum_le_sum fun p _ ↦ hpair p.1 p.2).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, P.card_vertex, nsmul_eq_mul]
  push_cast; ring

/-- **Step 3 (`MultiGraph.tex:808-840`)**: in the supercritical regime `1 < P.perronRoot * lam`,
there exists `β > 0` such that w.h.p. all connected components of size at least `β * Real.log n`
coincide. -/
theorem step3_large_clusters_intersect (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam : ℝ} (hlam : 0 < lam) (hsup : 1 < P.perronRoot * lam) :
    ∃ β > 0, Whp (P.measure (fun m ↦ lam / m)) fun n ↦
      {G : SimpleGraph (P.Vertex n) | ∀ x y : P.Vertex n,
        β * Real.log n ≤ (componentSize G x : ℝ) →
        β * Real.log n ≤ (componentSize G y : ℝ) → G.Reachable x y} :=
  let ⟨β₀, hβ₀, hge⟩ := step3_large_clusters_intersect_of_ge P hconn hlam hsup
  ⟨β₀, hβ₀, hge β₀ le_rfl⟩

/-- **Step 3 (`MultiGraph.tex:808-840`)**, monotonicity-ready form for the second largest
component: there exists `β₀ > 0` such that for all `β ≥ β₀`, w.h.p.
`secondLargestComponentSize G ≤ β * Real.log n`. -/
theorem step3_secondLargestComponentSize_le_of_ge (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam : ℝ} (hlam : 0 < lam) (hsup : 1 < P.perronRoot * lam) :
    ∃ β₀ > 0, ∀ β ≥ β₀, Whp (P.measure (fun m ↦ lam / m)) fun n ↦
      {G : SimpleGraph (P.Vertex n) | (secondLargestComponentSize G : ℝ) ≤ β * Real.log n} := by
  obtain ⟨β₀, hβ₀, hinter⟩ := step3_large_clusters_intersect_of_ge P hconn hlam hsup
  refine ⟨β₀, hβ₀, fun β hβ ↦ (hinter β hβ).mono ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn1 G hG
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀ hβ
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hsec_le : secondLargestComponentSize G ≤ ⌊β * Real.log n⌋₊ := by
    rw [secondLargestComponentSize_def]
    refine csSup_le' ?_
    rintro m ⟨C₁, C₂, hne, h1, rfl⟩
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨x, hx⟩ := C₁.nonempty_supp; obtain ⟨y, hy⟩ := C₂.nonempty_supp
    have hmk1 : G.connectedComponentMk x = C₁ :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ x).mp hx
    have hmk2 : G.connectedComponentMk y = C₂ :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C₂ y).mp hy
    have hmy : C₂.supp.ncard = componentSize G y := by rw [componentSize_def, hmk2]
    have hmx : C₁.supp.ncard = componentSize G x := by rw [componentSize_def, hmk1]
    have hcy : β * Real.log n ≤ (componentSize G y : ℝ) :=
      hmy ▸ (Nat.lt_floor_add_one (β * Real.log n)).le.trans (by exact_mod_cast hlt)
    have hcx : β * Real.log n ≤ (componentSize G x : ℝ) :=
      hcy.trans (Nat.cast_le.mpr
        ((componentSize_le_largestComponentSize G y).trans (h1.symm.trans hmx).le))
    exact hne (hmk1 ▸ hmk2 ▸ SimpleGraph.ConnectedComponent.eq.mpr (hG x y hcx hcy))
  exact (Nat.cast_le.mpr hsec_le).trans (Nat.floor_le (mul_nonneg hβ_pos.le hlog0))

/-- **Step 3 (`MultiGraph.tex:808-840`)**: in the supercritical regime `1 < P.perronRoot * lam`,
there exists `β > 0` such that w.h.p. `secondLargestComponentSize G ≤ β * Real.log n`. -/
theorem step3_secondLargestComponentSize_le (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam : ℝ} (hlam : 0 < lam) (hsup : 1 < P.perronRoot * lam) :
    ∃ β > 0, Whp (P.measure (fun m ↦ lam / m)) fun n ↦
      {G : SimpleGraph (P.Vertex n) | (secondLargestComponentSize G : ℝ) ≤ β * Real.log n} :=
  let ⟨β₀, hβ₀, hge⟩ := step3_secondLargestComponentSize_le_of_ge P hconn hlam hsup
  ⟨β₀, hβ₀, hge β₀ le_rfl⟩

/-- Non-vacuity witness for Step 3 on `sampleTwoTypeParams` at
`lam = 2 / sampleTwoTypeParams.perronRoot`. -/
theorem step3_sampleTwoTypeParams :
    ∃ β > 0, Whp (sampleTwoTypeParams.measure
      (fun m ↦ (2 / sampleTwoTypeParams.perronRoot) / m)) fun n ↦
      {G : SimpleGraph (sampleTwoTypeParams.Vertex n) |
        (secondLargestComponentSize G : ℝ) ≤ β * Real.log n} := by
  have hpos := perronRoot_pos_sampleTwoTypeParams
  have hsup : 1 < sampleTwoTypeParams.perronRoot * (2 / sampleTwoTypeParams.perronRoot) := by
    rw [mul_div_cancel₀ _ hpos.ne']; norm_num
  exact step3_secondLargestComponentSize_le sampleTwoTypeParams
    isConnectedCollapsed_sampleTwoTypeParams (div_pos zero_lt_two hpos) hsup

end Papers.arxiv_2411_02898
