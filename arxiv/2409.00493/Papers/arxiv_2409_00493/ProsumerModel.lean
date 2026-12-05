module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Amir Noori, Babak Tavassoli, and Alireza
Fereidunian, "Evaluation of Prosumer Networks for Peak Load Management in Iran: A Distributed
Contextual Stochastic Optimization Approach", arXiv:2409.00493 (v1),
https://arxiv.org/abs/2409.00493. Original paper copyright (c) 2024 Amir Noori, Babak Tavassoli,
Alireza Fereidunian, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2409_00493.Defs

/-!
# Convexity, Compactness, Conservation, and Benchmark Witness for the Prosumer Network

Structural theorems for Section II of Amir Noori, Babak Tavassoli, and Alireza Fereidunian,
*Evaluation of Prosumer Networks for Peak Load Management in Iran: A Distributed Contextual
Stochastic Optimization Approach* (`arXiv:2409.00493v1`): convexity and compactness of local and
community-coupled feasible sets, convexity and continuity of operational costs, Weierstrass
existence of global minimizers, community P2P and net-grid power conservation, and a concrete
non-degenerate benchmark witness instantiated from Table I.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2409_00493`:

* **Convexity & topology**: `convex_localFeasibleSet`, `convex_coupledFeasibleSet`,
  `convexOn_prosumerTotalCost`, `continuous_prosumerTotalCost`, `isClosed_localFeasibleSet`,
  `isCompact_localFeasibleSet`, `exists_isMinOn_prosumerTotalCost`, `isClosed_coupledFeasibleSet`,
  `isCompact_coupledFeasibleSet`.
* **Community conservation & attainment**: `sum_totalP2PTrade_eq_zero`,
  `CommunityNetwork.sum_totalP2PTrade_eq_zero`, `sum_gridTrade_eq_netCommunityDemand`,
  `convexOn_communityTotalCost`, `exists_isMinOn_communityTotalCost`.
* **Table I benchmark witness**: `tableOneCommunity`, `tableOneSchedule`, `tableOnePriceScenario`,
  `tableOneCommunity_isWellPosed`, `tableOneSchedule_mem_coupledFeasibleSet`,
  `exists_isMinOn_tableOne_local`, `exists_isMinOn_tableOne_community`.

## Source correspondence

Anchored to `MyManuscript25.tex` (`arXiv:2409.00493v1`):

* Section II:
  `convex_localFeasibleSet`, `convex_coupledFeasibleSet`, `convexOn_prosumerTotalCost`,
  `isClosed_localFeasibleSet`, `isCompact_localFeasibleSet`, `exists_isMinOn_prosumerTotalCost`,
  `isClosed_coupledFeasibleSet`, `isCompact_coupledFeasibleSet`, `sum_totalP2PTrade_eq_zero`,
  `sum_gridTrade_eq_netCommunityDemand`, `convexOn_communityTotalCost`,
  `exists_isMinOn_communityTotalCost`.
* Table I: `tableOneCommunity`, `tableOneSchedule`, `tableOnePriceScenario`,
  `tableOneCommunity_isWellPosed`, `tableOneSchedule_mem_coupledFeasibleSet`,
  `exists_isMinOn_tableOne_local`, `exists_isMinOn_tableOne_community`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_00493

noncomputable section ConvexityAndTopology

variable {N : Type*} {T : ℕ}

private lemma sq_convex_comb {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    rw [← one_mul (a * x ^ 2 + b * y ^ 2), ← hab]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

private lemma affine_in_interval {l u x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : l ≤ x ∧ x ≤ u) (hy : l ≤ y ∧ y ≤ u) :
    l ≤ a * x + b * y ∧ a * x + b * y ≤ u :=
  ⟨by rw [← one_mul l, ← hab, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb),
   by rw [← one_mul u, ← hab, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)⟩

/-- Convexity of the local feasible set `localFeasibleSet P` in `ProsumerSchedule N T`. -/
theorem convex_localFeasibleSet (P : ProsumerParams N T) : Convex ℝ (localFeasibleSet P) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_localFeasibleSet_iff, isProsumerFeasible_iff] at hz₁ hz₂ ⊢
  rcases hz₁ with ⟨hbal₁, ⟨hsoc₁, hpb₁⟩, ⟨hse₁, hps₁⟩, harb₁, hda₁, hrt₁, hnon₁⟩
  rcases hz₂ with ⟨hbal₂, ⟨hsoc₂, hpb₂⟩, ⟨hse₂, hps₂⟩, harb₂, hda₂, hrt₂, hnon₂⟩
  refine ⟨?_, ⟨?_, fun t ↦ affine_in_interval ha hb hab (hpb₁ t) (hpb₂ t)⟩,
    ⟨?_, fun t ↦ affine_in_interval ha hb hab (hps₁ t) (hps₂ t)⟩, ?_,
    fun t ↦ affine_in_interval ha hb hab (hda₁ t) (hda₂ t),
    fun t ↦ affine_in_interval ha hb hab (hrt₁ t) (hrt₂ t),
    fun m hm ↦ by ext t; simp [hnon₁ m hm, hnon₂ m hm]⟩
  · intro t
    simp only [ProsumerSchedule.add_dayAheadGrid, ProsumerSchedule.smul_dayAheadGrid,
      ProsumerSchedule.add_realTimeGrid, ProsumerSchedule.smul_realTimeGrid,
      ProsumerSchedule.add_bessPower, ProsumerSchedule.smul_bessPower,
      ProsumerSchedule.add_shiftPower, ProsumerSchedule.smul_shiftPower, totalP2PTrade_add,
      totalP2PTrade_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * z₁.dayAheadGrid t + b * z₂.dayAheadGrid t +
          (a * z₁.realTimeGrid t + b * z₂.realTimeGrid t) + P.pvGen t +
          (a * totalP2PTrade P.neighbors z₁ t + b * totalP2PTrade P.neighbors z₂ t)
        = a * (z₁.dayAheadGrid t + z₁.realTimeGrid t + P.pvGen t +
            totalP2PTrade P.neighbors z₁ t) +
          b * (z₂.dayAheadGrid t + z₂.realTimeGrid t + P.pvGen t +
            totalP2PTrade P.neighbors z₂ t) := by nth_rw 1 [← one_mul (P.pvGen t)]; rw [← hab]; ring
      _ = (a + b) * P.mustRunLoad t + (a * z₁.bessPower t + b * z₂.bessPower t) +
          (a * z₁.shiftPower t + b * z₂.shiftPower t) := by rw [hbal₁ t, hbal₂ t]; ring
      _ = P.mustRunLoad t + (a * z₁.bessPower t + b * z₂.bessPower t) +
          (a * z₁.shiftPower t + b * z₂.shiftPower t) := by rw [hab, one_mul]
  · intro t
    rw [ProsumerSchedule.add_bessPower, ProsumerSchedule.smul_bessPower,
      ProsumerSchedule.smul_bessPower, bessSoC_affine P hab]
    exact affine_in_interval ha hb hab (hsoc₁ t) (hsoc₂ t)
  · calc ∑ t : Fin T, (a * z₁.shiftPower t + b * z₂.shiftPower t) * P.timeStep
        = a * (∑ t : Fin T, z₁.shiftPower t * P.timeStep) +
          b * (∑ t : Fin T, z₂.shiftPower t * P.timeStep) := by
          simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = P.totalShiftEnergy := by rw [hse₁, hse₂, ← add_mul, hab, one_mul]
  · intro m hm t
    refine ⟨?_, ?_⟩
    · rw [← one_mul (-P.pvGen t), ← hab, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (harb₁ m hm t).1 ha)
        (mul_le_mul_of_nonneg_left (harb₂ m hm t).1 hb)
    · calc a * z₁.p2pTrade m t + b * z₂.p2pTrade m t
          ≤ a * (z₁.bessPower t + z₁.shiftPower t) + b * (z₂.bessPower t + z₂.shiftPower t) :=
            add_le_add (mul_le_mul_of_nonneg_left (harb₁ m hm t).2 ha)
              (mul_le_mul_of_nonneg_left (harb₂ m hm t).2 hb)
        _ = (a * z₁.bessPower t + b * z₂.bessPower t) +
            (a * z₁.shiftPower t + b * z₂.shiftPower t) := by ring

/-- Convexity of the coupled community feasible set `coupledFeasibleSet P`. -/
theorem convex_coupledFeasibleSet (P : N → ProsumerParams N T) :
    Convex ℝ (coupledFeasibleSet P) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_coupledFeasibleSet_iff] at hz₁ hz₂ ⊢
  refine ⟨fun n ↦ convex_localFeasibleSet (P n) (hz₁.1 n) (hz₂.1 n) ha hb hab, fun n m hm t ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, ProsumerSchedule.add_p2pTrade,
    ProsumerSchedule.smul_p2pTrade, smul_eq_mul]
  calc a * (z₁ n).p2pTrade m t + b * (z₂ n).p2pTrade m t +
        (a * (z₁ m).p2pTrade n t + b * (z₂ m).p2pTrade n t)
      = a * ((z₁ n).p2pTrade m t + (z₁ m).p2pTrade n t) +
        b * ((z₂ n).p2pTrade m t + (z₂ m).p2pTrade n t) := by ring
    _ = 0 := by rw [hz₁.2 n m hm t, hz₂.2 n m hm t, mul_zero, mul_zero, add_zero]

private lemma convexOn_weighted_sum_sq {w : ℝ} (hw : 0 ≤ w) (g : Fin T → (Fin T → ℝ) → ℝ)
    (hg : ∀ t {a b : ℝ}, a + b = 1 → ∀ x y, g t (a • x + b • y) = a * g t x + b * g t y) :
    ConvexOn ℝ Set.univ (fun x : Fin T → ℝ ↦ w * ∑ t : Fin T, (g t x) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  calc w * ∑ t : Fin T, (g t (a • x + b • y)) ^ 2
      ≤ w * ∑ t : Fin T, (a * (g t x) ^ 2 + b * (g t y) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ by
          rw [hg t hab]; exact sq_convex_comb ha hb hab) hw
    _ = a * (w * ∑ t : Fin T, (g t x) ^ 2) + b * (w * ∑ t : Fin T, (g t y) ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Convexity of the total prosumer cost `prosumerTotalCost P Y` on `Set.univ` when
`0 ≤ P.bessWeight` and `0 ≤ P.shiftWeight`. -/
theorem convexOn_prosumerTotalCost {P : ProsumerParams N T} (hb_wt : 0 ≤ P.bessWeight)
    (hs_wt : 0 ≤ P.shiftWeight) (Y : PriceScenario N T) :
    ConvexOn ℝ Set.univ (prosumerTotalCost P Y) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have htr : energyTradingCost P.neighbors Y (a • z₁ + b • z₂) =
      a * energyTradingCost P.neighbors Y z₁ + b * energyTradingCost P.neighbors Y z₂ := by
    rw [energyTradingCost_add, energyTradingCost_smul, energyTradingCost_smul]
  have hbess := (convexOn_weighted_sum_sq hb_wt (fun t x ↦ x t) (fun _ _ _ _ _ _ ↦ by simp)).2
    trivial trivial ha hb hab (x := z₁.bessPower) (y := z₂.bessPower)
  have hs := (convexOn_weighted_sum_sq hs_wt (fun t x ↦ shiftState P x t.succ)
    (fun t _ _ h x y ↦ shiftState_affine P h x y t.succ)).2
    trivial trivial ha hb hab (x := z₁.shiftPower) (y := z₂.shiftPower)
  simp only [smul_eq_mul, ← bessDegradationCost_eq_sum, ← shiftDiscomfortCost_eq_sum] at hbess hs ⊢
  simp only [prosumerTotalCost_def, ProsumerSchedule.add_bessPower,
    ProsumerSchedule.smul_bessPower, ProsumerSchedule.add_shiftPower,
    ProsumerSchedule.smul_shiftPower, htr]
  linarith

/-- Continuity of `prosumerTotalCost P Y` on `ProsumerSchedule N T`. -/
@[fun_prop] theorem continuous_prosumerTotalCost (P : ProsumerParams N T) (Y : PriceScenario N T) :
    Continuous (prosumerTotalCost P Y) := by
  have htr : Continuous (fun z ↦ energyTradingCost P.neighbors Y z) := by
    simp only [energyTradingCost_eq_sum]
    exact ((continuous_finset_sum _ fun _ _ ↦ by fun_prop).add
      (continuous_finset_sum _ fun _ _ ↦ by fun_prop)).add
      (continuous_finset_sum P.neighbors fun _ _ ↦ continuous_finset_sum _ fun _ _ ↦ by fun_prop)
  have hb : Continuous (fun z : ProsumerSchedule N T ↦ bessDegradationCost P z.bessPower) := by
    simp only [bessDegradationCost_eq_sum]
    exact continuous_const.mul (continuous_finset_sum _ fun _ _ ↦ by fun_prop)
  have hs : Continuous (fun z : ProsumerSchedule N T ↦ shiftDiscomfortCost P z.shiftPower) := by
    simp only [shiftDiscomfortCost_eq_sum]
    exact continuous_const.mul (continuous_finset_sum _ fun _ _ ↦ by fun_prop)
  change Continuous (fun z ↦ prosumerTotalCost P Y z)
  simp only [prosumerTotalCost_def]
  exact (htr.add hb).add hs

private lemma isClosed_Icc_fun {X : Type*} [TopologicalSpace X] {l f u : X → ℝ} (hl : Continuous l)
    (hf : Continuous f) (hu : Continuous u) : IsClosed {x | l x ≤ f x ∧ f x ≤ u x} :=
  (isClosed_le hl hf).inter (isClosed_le hf hu)
private lemma isClosed_Icc_const {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    (l u : ℝ) : IsClosed {x | l ≤ f x ∧ f x ≤ u} :=
  isClosed_Icc_fun continuous_const hf continuous_const

/-- Closedness of the local feasible set `localFeasibleSet P` in `ProsumerSchedule N T`. -/
theorem isClosed_localFeasibleSet (P : ProsumerParams N T) : IsClosed (localFeasibleSet P) := by
  have hc_bal : IsClosed {z : ProsumerSchedule N T | IsPowerBalanced P z} := by
    simpa only [isPowerBalanced_iff, Set.ofPred_forall] using
      isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop)
  have hc_bess : IsClosed {z : ProsumerSchedule N T | IsBessFeasible P z.bessPower} := by
    simpa only [isBessFeasible_iff, Set.ofPred_and, Set.ofPred_forall] using
      (isClosed_iInter fun _ ↦ isClosed_Icc_const (by fun_prop) _ _).inter
        (isClosed_iInter fun _ ↦ isClosed_Icc_const (by fun_prop) _ _)
  have hc_shift : IsClosed {z : ProsumerSchedule N T | IsShiftFeasible P z.shiftPower} := by
    simpa only [isShiftFeasible_iff, Set.ofPred_and, Set.ofPred_forall] using
      (isClosed_eq (continuous_finset_sum _ fun _ _ ↦ by fun_prop) continuous_const).inter
        (isClosed_iInter fun _ ↦ isClosed_Icc_const (by fun_prop) _ _)
  have hc_arb : IsClosed {z : ProsumerSchedule N T | IsNoArbitrage P z} := by
    simpa only [isNoArbitrage_iff, Set.ofPred_forall] using isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_Icc_fun continuous_const (by fun_prop) (by fun_prop)
  have hc_grid : IsClosed {z : ProsumerSchedule N T | IsGridBounded P z} := by
    simpa only [isGridBounded_iff, Set.ofPred_and, Set.ofPred_forall] using
      (isClosed_iInter fun _ ↦ isClosed_Icc_const (by fun_prop) _ _).inter
        ((isClosed_iInter fun _ ↦ isClosed_Icc_const (by fun_prop) _ _).inter
          (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
            isClosed_eq (by fun_prop) continuous_const))
  have hset : localFeasibleSet P =
      {z | IsPowerBalanced P z} ∩ ({z | IsBessFeasible P z.bessPower} ∩
        ({z | IsShiftFeasible P z.shiftPower} ∩ ({z | IsNoArbitrage P z} ∩
          {z | IsGridBounded P z}))) := by
    ext z; simp [mem_localFeasibleSet_iff, isProsumerFeasible_iff]
  rw [hset]
  exact hc_bal.inter (hc_bess.inter (hc_shift.inter (hc_arb.inter hc_grid)))

/-- Compactness of the local feasible set `localFeasibleSet P` in `ProsumerSchedule N T`. -/
theorem isCompact_localFeasibleSet (P : ProsumerParams N T) : IsCompact (localFeasibleSet P) := by
  classical
  let boxP2P : Set (N → Fin T → ℝ) := Set.pi Set.univ fun m ↦ Set.pi Set.univ fun t ↦
    if m ∈ P.neighbors then Set.Icc (-P.pvGen t) (P.maxBessPower + P.maxShiftPower) else Set.Icc 0 0
  have hKprod : IsCompact ((Set.pi Set.univ fun _ : Fin T ↦ Set.Icc 0 P.maxBessPower) ×ˢ
      (Set.pi Set.univ fun _ : Fin T ↦ Set.Icc (-P.maxShiftPower) P.maxShiftPower) ×ˢ
      (Set.pi Set.univ fun t : Fin T ↦ Set.Icc (P.minDayAheadGrid t) (P.maxDayAheadGrid t)) ×ˢ
      (Set.pi Set.univ fun t : Fin T ↦ Set.Icc (P.minRealTimeGrid t) (P.maxRealTimeGrid t)) ×ˢ
      boxP2P) := by
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
          ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
            (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ ?_))))
    split_ifs <;> exact isCompact_Icc
  refine ((ProsumerSchedule.homeomorphProd N T).isCompact_preimage.mpr hKprod).of_isClosed_subset
    (isClosed_localFeasibleSet P) fun z hz ↦ ?_
  rw [mem_localFeasibleSet_iff, isProsumerFeasible_iff] at hz
  rcases hz with ⟨_, ⟨_, hpb⟩, ⟨_, hps⟩, harb, hda, hrt, hnon⟩
  refine ⟨fun t _ ↦ Set.mem_Icc.mpr (hpb t), fun t _ ↦ Set.mem_Icc.mpr (hps t),
    fun t _ ↦ Set.mem_Icc.mpr (hda t), fun t _ ↦ Set.mem_Icc.mpr (hrt t), fun m _ t _ ↦ ?_⟩
  by_cases hm : m ∈ P.neighbors
  · simp only [hm, ↓reduceIte]
    exact Set.mem_Icc.mpr ⟨(harb m hm t).1, (harb m hm t).2.trans (add_le_add (hpb t).2 (hps t).2)⟩
  · simp [hm, hnon m hm]

/-- Existence of a global cost-minimizing prosumer schedule in `localFeasibleSet P` whenever the
feasible set is nonempty. -/
theorem exists_isMinOn_prosumerTotalCost (P : ProsumerParams N T) (Y : PriceScenario N T)
    (hne : (localFeasibleSet P).Nonempty) :
    ∃ zStar ∈ localFeasibleSet P, IsMinOn (prosumerTotalCost P Y) (localFeasibleSet P) zStar :=
  (isCompact_localFeasibleSet P).exists_isMinOn hne (continuous_prosumerTotalCost P Y).continuousOn

/-- Closedness of the coupled community feasible set `coupledFeasibleSet P`. -/
theorem isClosed_coupledFeasibleSet (P : N → ProsumerParams N T) :
    IsClosed (coupledFeasibleSet P) := by
  have hset : coupledFeasibleSet P =
      {z | ∀ n : N, z n ∈ localFeasibleSet (P n)} ∩ {z | IsReciprocalTrade P z} := by
    ext z; simp [mem_coupledFeasibleSet_iff]
  rw [hset]
  refine IsClosed.inter ?_ ?_
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun n ↦ (isClosed_localFeasibleSet (P n)).preimage (continuous_apply n)
  · simpa only [isReciprocalTrade_iff, Set.ofPred_forall] using isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const

/-- Compactness of the coupled community feasible set `coupledFeasibleSet P`. -/
theorem isCompact_coupledFeasibleSet (P : N → ProsumerParams N T) :
    IsCompact (coupledFeasibleSet P) :=
  (isCompact_univ_pi fun n ↦ isCompact_localFeasibleSet (P n)).of_isClosed_subset
    (isClosed_coupledFeasibleSet P) fun _ hz n _ ↦ hz.1 n

end ConvexityAndTopology

noncomputable section CommunityConservationAndOpt

variable {N : Type*} [Fintype N] {T : ℕ}

/-- Community P2P power conservation: under a symmetric neighbor relation and bilateral trade
reciprocity, the sum of total P2P trades across all prosumers vanishes at every period `t`. -/
theorem sum_totalP2PTrade_eq_zero {P : N → ProsumerParams N T}
    (hsym : ∀ n m : N, m ∈ (P n).neighbors ↔ n ∈ (P m).neighbors)
    {z : N → ProsumerSchedule N T} (hrec : IsReciprocalTrade P z) (t : Fin T) :
    ∑ n : N, totalP2PTrade (P n).neighbors (z n) t = 0 := by
  classical
  have hind : ∀ n : N, totalP2PTrade (P n).neighbors (z n) t =
      ∑ m : N, if m ∈ (P n).neighbors then (z n).p2pTrade m t else 0 := fun n ↦ by
    rw [totalP2PTrade_def, ← Finset.sum_filter]; congr 1; ext m; simp
  simp_rw [hind]
  have hdouble :
      (∑ n : N, ∑ m : N, if m ∈ (P n).neighbors then (z n).p2pTrade m t else 0) +
        (∑ n : N, ∑ m : N, if m ∈ (P n).neighbors then (z n).p2pTrade m t else 0) = 0 := by
    nth_rw 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmn : m ∈ (P n).neighbors
    · simp [hmn, (hsym n m).mp hmn, hrec n m hmn t]
    · have hnm : n ∉ (P m).neighbors := fun h ↦ hmn ((hsym n m).mpr h); simp [hmn, hnm]
  linarith

/-- Specialization of community P2P power conservation to a `CommunityNetwork`. -/
theorem CommunityNetwork.sum_totalP2PTrade_eq_zero (C : CommunityNetwork N T)
    {z : N → ProsumerSchedule N T} (hrec : IsReciprocalTrade C.params z) (t : Fin T) :
    ∑ n : N, totalP2PTrade (C.params n).neighbors (z n) t = 0 :=
  Papers.arxiv_2409_00493.sum_totalP2PTrade_eq_zero C.symm_neighbors hrec t

/-- Aggregate community grid import equals net community load plus BESS and SL power. -/
theorem sum_gridTrade_eq_netCommunityDemand {P : N → ProsumerParams N T}
    (hsym : ∀ n m : N, m ∈ (P n).neighbors ↔ n ∈ (P m).neighbors)
    {z : N → ProsumerSchedule N T} (hbal : ∀ n : N, IsPowerBalanced (P n) (z n))
    (hrec : IsReciprocalTrade P z) (t : Fin T) :
    ∑ n : N, ((z n).dayAheadGrid t + (z n).realTimeGrid t) =
      ∑ n : N, ((P n).mustRunLoad t + (z n).bessPower t + (z n).shiftPower t - (P n).pvGen t) := by
  have hnode : ∀ n : N, (z n).dayAheadGrid t + (z n).realTimeGrid t =
      ((P n).mustRunLoad t + (z n).bessPower t + (z n).shiftPower t - (P n).pvGen t) -
        totalP2PTrade (P n).neighbors (z n) t := fun n ↦ by linarith [hbal n t]
  simp_rw [hnode, Finset.sum_sub_distrib, sum_totalP2PTrade_eq_zero hsym hrec t, sub_zero]

/-- Convexity of the aggregate community cost `communityTotalCost P Y` on `Set.univ`. -/
theorem convexOn_communityTotalCost {P : N → ProsumerParams N T}
    (hb_wt : ∀ n : N, 0 ≤ (P n).bessWeight) (hs_wt : ∀ n : N, 0 ≤ (P n).shiftWeight)
    (Y : N → PriceScenario N T) : ConvexOn ℝ Set.univ (communityTotalCost P Y) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [communityTotalCost_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ ↦
    (convexOn_prosumerTotalCost (hb_wt n) (hs_wt n) (Y n)).2 trivial trivial ha hb hab

/-- Existence of a global social-cost minimizer in `coupledFeasibleSet P` when nonempty. -/
theorem exists_isMinOn_communityTotalCost (P : N → ProsumerParams N T)
    (Y : N → PriceScenario N T) (hne : (coupledFeasibleSet P).Nonempty) :
    ∃ zStar ∈ coupledFeasibleSet P,
      IsMinOn (communityTotalCost P Y) (coupledFeasibleSet P) zStar := by
  have hcont : Continuous (fun z ↦ communityTotalCost P Y z) := by
    simp only [communityTotalCost_def]
    exact continuous_finset_sum _ fun _ _ ↦ by fun_prop
  exact (isCompact_coupledFeasibleSet P).exists_isMinOn hne hcont.continuousOn
end CommunityConservationAndOpt

noncomputable section BenchmarkWitness
/-- Concrete two-prosumer (`Fin 2`), two-period (`T = 2`) community network instantiated with
typical battery, shiftable-load, and cost parameters (`η = 9/10`, `minSoC = 10`, `maxSoC = 200`,
`initSoC = 50`, `maxBessPower = 20`, `maxShiftPower = 20`, `α^b = 1/10`, `α^s = 1/10`, `Δt = 1`). -/
def tableOneCommunity : CommunityNetwork (Fin 2) 2 where
  params n := if n = 0 then
    { neighbors := {1}, pvGen := ![12, 0], mustRunLoad := ![4, 8], desiredShiftLoad := ![4, 8],
      totalShiftEnergy := 12, timeStep := 1, bessWeight := 1 / 10, shiftWeight := 1 / 10,
      bessEff := 9 / 10, initSoC := 50, minSoC := 10, maxSoC := 200, maxBessPower := 20,
      initShiftState := 0, maxShiftPower := 20, minDayAheadGrid := fun _ ↦ -50,
      maxDayAheadGrid := fun _ ↦ 50, minRealTimeGrid := fun _ ↦ -50, maxRealTimeGrid := fun _ ↦ 50 }
  else
    { neighbors := {0}, pvGen := ![2, 0], mustRunLoad := ![10, 6], desiredShiftLoad := ![5, 5],
      totalShiftEnergy := 10, timeStep := 1, bessWeight := 1 / 10, shiftWeight := 1 / 10,
      bessEff := 9 / 10, initSoC := 50, minSoC := 10, maxSoC := 200, maxBessPower := 20,
      initShiftState := 0, maxShiftPower := 20, minDayAheadGrid := fun _ ↦ -50,
      maxDayAheadGrid := fun _ ↦ 50, minRealTimeGrid := fun _ ↦ -50, maxRealTimeGrid := fun _ ↦ 50 }
  symm_neighbors := by decide
  loopless_neighbors := by decide

/-- Concrete two-prosumer schedule with active battery charging, load shifting, and P2P trade. -/
def tableOneSchedule (n : Fin 2) : ProsumerSchedule (Fin 2) 2 :=
  if n = 0 then
    { bessPower := ![5, 0], shiftPower := ![8, 4], dayAheadGrid := ![6, 10],
      realTimeGrid := ![2, 2], p2pTrade := fun m ↦ if m = 1 then ![-3, 0] else ![0, 0] }
  else
    { bessPower := ![2, 0], shiftPower := ![6, 4], dayAheadGrid := ![12, 9],
      realTimeGrid := ![1, 1], p2pTrade := fun m ↦ if m = 0 then ![3, 0] else ![0, 0] }

/-- Concrete two-period off-peak/peak grid and bilateral P2P price scenario. -/
def tableOnePriceScenario : PriceScenario (Fin 2) 2 :=
  { dayAheadPrice := ![3 / 2, 5], realTimePrice := ![2, 6], p2pPrice := fun _ ↦ ![6, 6] }

/-- Both prosumers in `tableOneCommunity` satisfy `ProsumerParams.IsWellPosed`. -/
theorem tableOneCommunity_isWellPosed (n : Fin 2) :
    (tableOneCommunity.params n).IsWellPosed := by
  fin_cases n <;>
    · simp only [tableOneCommunity, ProsumerParams.isWellPosed_iff, Fin.isValue, Fin.forall_fin_two]
      norm_num

/-- Joint feasibility and non-degeneracy of `tableOneSchedule` on `tableOneCommunity`. -/
theorem tableOneSchedule_mem_coupledFeasibleSet :
    tableOneSchedule ∈ coupledFeasibleSet tableOneCommunity.params ∧
      (∀ n : Fin 2,
        IsP2PCapacityBounded 5 (tableOneCommunity.params n).neighbors (tableOneSchedule n)) ∧
      (tableOneSchedule 0).p2pTrade 1 0 = -3 ∧
      0 < (tableOneSchedule 0).bessPower 0 ∧
      (tableOneSchedule 0).shiftPower ≠ (tableOneCommunity.params 0).desiredShiftLoad := by
  refine ⟨⟨?_, ?_⟩, ?_, by simp [tableOneSchedule], by simp [tableOneSchedule], ?_⟩
  · intro n
    have hbess (P : ProsumerParams (Fin 2) 2) (pB : Fin 2 → ℝ) :
        (∀ t : Fin 2, P.minSoC ≤ bessSoC P pB t.succ ∧ bessSoC P pB t.succ ≤ P.maxSoC) ↔
          (P.minSoC ≤ P.initSoC + P.bessEff * pB 0 ∧ P.initSoC + P.bessEff * pB 0 ≤ P.maxSoC) ∧
            (P.minSoC ≤ P.initSoC + P.bessEff * pB 0 + P.bessEff * pB 1 ∧
              P.initSoC + P.bessEff * pB 0 + P.bessEff * pB 1 ≤ P.maxSoC) := by
      rw [Fin.forall_fin_two, bessSoC_castSucc_succ, bessSoC_castSucc_succ]
      have h0 : (0 : Fin 2).castSucc = 0 := rfl
      have h1 : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
      rw [h0, h1, bessSoC_castSucc_succ, h0, bessSoC_zero]
    fin_cases n <;>
      · simp only [mem_localFeasibleSet_iff, isProsumerFeasible_iff, isPowerBalanced_iff,
          isBessFeasible_iff, hbess, isShiftFeasible_iff, isNoArbitrage_iff, isGridBounded_iff,
          totalP2PTrade_def, tableOneCommunity, tableOneSchedule, Fin.isValue, Fin.forall_fin_two,
          Fin.sum_univ_two, funext_iff]
        norm_num
  · intro n m hm t; fin_cases n <;> fin_cases m <;> fin_cases t <;>
      simp_all [tableOneCommunity, tableOneSchedule]
  · intro n m hm t; fin_cases n <;> fin_cases m <;> fin_cases t <;>
      simp_all [tableOneCommunity, tableOneSchedule] <;> norm_num
  · intro h; simpa [tableOneSchedule, tableOneCommunity] using congr_fun h 0

/-- Every prosumer in `tableOneCommunity` admits a global cost minimizer in `localFeasibleSet`. -/
theorem exists_isMinOn_tableOne_local (n : Fin 2) :
    ∃ zStar ∈ localFeasibleSet (tableOneCommunity.params n),
      IsMinOn (prosumerTotalCost (tableOneCommunity.params n) tableOnePriceScenario)
        (localFeasibleSet (tableOneCommunity.params n)) zStar :=
  exists_isMinOn_prosumerTotalCost (tableOneCommunity.params n) tableOnePriceScenario
    ⟨tableOneSchedule n, tableOneSchedule_mem_coupledFeasibleSet.1.1 n⟩

/-- `coupledFeasibleSet tableOneCommunity.params` admits a global social-cost minimizer. -/
theorem exists_isMinOn_tableOne_community :
    ∃ zStar ∈ coupledFeasibleSet tableOneCommunity.params,
      IsMinOn (communityTotalCost tableOneCommunity.params (fun _ ↦ tableOnePriceScenario))
        (coupledFeasibleSet tableOneCommunity.params) zStar :=
  exists_isMinOn_communityTotalCost tableOneCommunity.params (fun _ ↦ tableOnePriceScenario)
    ⟨tableOneSchedule, tableOneSchedule_mem_coupledFeasibleSet.1⟩
end BenchmarkWitness

end Papers.arxiv_2409_00493
