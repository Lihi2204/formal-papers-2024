module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Kutner, Iain A. Stewart,
   "Reconfigurable routing in data center networks", arXiv:2401.13359,
   https://arxiv.org/abs/2401.13359, DOI: https://doi.org/10.1016/j.tcs.2025.115154. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13359.Defs
public import Papers.arxiv_2401_13359.TheoremSevenNonUniformDefs
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.List.GetD

/-!
# Non-Degenerate Witnesses for Restricted RRP Problem Classes

This module constructs explicit non-degenerate (`numNodes ≥ 2`, nonempty `staticLinks`,
nonempty `demands`, positive `μ` and `κ`, nonempty configuration `N`) yes-instances witnessing
joint non-vacuity of every restricted RRP problem class defined in `Defs.lean` and
`TheoremSevenNonUniformDefs.lean`:
`RRPSigmaZeroDeltaOne`, `RRPSigmaZeroDeltaOneNonUniform`, `RRPSigmaZeroOneSwitch`, `RRPClique`,
`RRP2Switched`, `RRP3Switched`, and `RRPHypercube`.

## Main results

* `Papers.arxiv_2401_13359.witness_RRPSigmaZeroDeltaOne`: non-degenerate witness in
  `RRPSigmaZeroDeltaOne`.
* `Papers.arxiv_2401_13359.witness_RRPSigmaZeroDeltaOneNonUniform`: non-degenerate witness in
  `RRPSigmaZeroDeltaOneNonUniform`.
* `Papers.arxiv_2401_13359.witness_RRPSigmaZeroOneSwitch`: non-degenerate witness in
  `RRPSigmaZeroOneSwitch`.
* `Papers.arxiv_2401_13359.witness_RRPClique`: non-degenerate 3-node clique witness in
  `RRPClique σ`.
* `Papers.arxiv_2401_13359.witness_RRP2Switched`: non-degenerate witness in
  `RRP2Switched completeGraphFamily 0 1 10`.
* `Papers.arxiv_2401_13359.witness_RRP3Switched`: non-degenerate witness in
  `RRP3Switched completeGraphFamily 0 10`.
* `Papers.arxiv_2401_13359.witness_RRPHypercube`: non-degenerate `Q_1` witness in
  `RRPHypercube (1 / 2)`.
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity

/-- Helper: build a valid non-degenerate 1-switch instance on `singleSwitchHybrid G deg`
with a single demand `(0, 1, 1)` routed along a single dynamic link `(0, 1)`. -/
private theorem witness_singleSwitch_aux (G : Graph) (deg : ℕ) (hdeg : 1 ≤ deg)
    (hG : 2 ≤ G.vertices.length)
    (_he : ∀ e ∈ G.edges, e.1 < G.vertices.length ∧ e.2 < G.vertices.length ∧ e.1 ≠ e.2)
    (μ : ℚ) (hμ0 : 0 ≤ μ) (κ : ℚ) (hκ : μ ≤ κ) :
    let net := singleSwitchHybrid G deg
    (⟨net, μ, [⟨0, 1, 1⟩], κ⟩ : RRPInstance) ∈ RRP (deg : WithTop ℕ) 0 1 ⊤ := by
  intro net
  -- Switch links of `net`: node `v` has ports `deg * v + j` (`j < deg`), so `0` owns port `0`
  -- and `1` owns port `deg`!
  have hsw_eq : net.switchLinks =
      (List.range (deg * G.vertices.length)).map fun i => (i / deg, 0) := by
    have haux : ∀ m, (List.range m).flatMap (fun v => (List.range deg).map fun _ => (v, 0)) =
        (List.range (deg * m)).map fun i => (i / deg, 0) := by
      intro m; induction m with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, ih, show deg * (k + 1) = deg * k + deg by ring,
            List.range_add, List.map_append, List.map_map]
        congr 1
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have h1 : (List.range deg).map (fun _ => (k, 0)) =
              (List.range deg).map (fun x => ((x + deg * k) / deg, 0)) := by
            refine List.map_congr_left fun x hx => ?_
            rw [List.mem_range] at hx
            have : (x + deg * k) / deg = k := by
              rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, zero_add]
            simp [this]
          simpa [Function.comp_def, Nat.add_comm] using h1
    exact haux G.vertices.length
  have h0_lt : 0 < net.switchLinks.length := by
    rw [hsw_eq, List.length_map, List.length_range]; nlinarith
  have hd_lt : deg < net.switchLinks.length := by
    rw [hsw_eq, List.length_map, List.length_range]; nlinarith
  have hg0 : net.switchLinks.getD 0 (0, 0) = (0, 0) := by
    rw [List.getD_eq_getElem _ _ h0_lt]
    simp [hsw_eq]
  have hgd : net.switchLinks.getD deg (0, 0) = (1, 0) := by
    rw [List.getD_eq_getElem _ _ hd_lt]
    simp [hsw_eq, Nat.div_self (by omega : 0 < deg)]
  have hwf_net : net.IsWellFormed := by
    simp only [net, singleSwitchHybrid_eq, HybridNetwork.isWellFormed_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he'
      obtain ⟨e', he'', rfl⟩ := List.mem_map.mp ((List.eraseDupsBy_sublist _).subset he')
      have hp := of_decide_eq_true (List.mem_filter.mp he'').2
      dsimp only
      rcases min_choice e'.1 e'.2 with h1 | h1 <;> rcases max_choice e'.1 e'.2 with h2 | h2 <;>
        rw [h1, h2] <;> exact ⟨by omega, by omega, by omega, by norm_num⟩
    · have hnd := List.nodup_eraseDupsBy_eq
        ((G.edges.filter fun e => decide (e.1 < G.vertices.length ∧ e.2 < G.vertices.length ∧
          e.1 ≠ e.2)).map fun e => (⟨min e.1 e.2, max e.1 e.2, 1⟩ : StaticLink))
      refine hnd.map_on fun e1 he1 e2 he2 hkey => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ((List.eraseDupsBy_sublist _).subset he1)
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ((List.eraseDupsBy_sublist _).subset he2)
      have h1 := Prod.mk.inj hkey
      simp only [StaticLink.mk.injEq]
      exact ⟨by simpa [min_eq_left min_le_max] using h1.1,
             by simpa [max_eq_right min_le_max] using h1.2, trivial⟩
    · intro p hp
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
      obtain ⟨v, hv, _, _, rfl⟩ := hp
      exact ⟨hv, Nat.zero_lt_one⟩
    · intro s hs
      have hs0 : s = 0 := by omega
      subst hs0; simp only [HybridNetwork.switchPortDegree_eq]
      have hall : (((List.range G.vertices.length).flatMap fun v =>
          (List.range deg).map fun _ => (v, 0)).filter fun p => p.2 == 0) =
          (List.range G.vertices.length).flatMap fun v => (List.range deg).map fun _ => (v, 0) :=
        List.filter_eq_self.mpr fun p hp => by
          simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
          obtain ⟨_, _, _, _, rfl⟩ := hp; simp
      rw [hall, List.length_flatMap]
      have hm : ((List.range G.vertices.length).map fun v =>
          ((List.range deg).map fun _ => (v, 0)).length) =
            List.replicate G.vertices.length deg := by
        simp [List.map_const']
      rw [hm, List.sum_replicate, smul_eq_mul]; nlinarith
  have hext : ∀ v < net.numNodes, net.extPortDegree v = deg := by
    intro v hv
    simp only [net, singleSwitchHybrid_eq, HybridNetwork.extPortDegree_eq]
    simp only [List.filter_flatMap, List.length_flatMap]
    have hmap : ((List.range G.vertices.length).map fun u =>
        (((List.range deg).map fun _ => (u, 0)).filter fun p => p.1 == v).length) =
        (List.range G.vertices.length).map fun u => if u = v then deg else 0 := by
      refine List.map_congr_left fun u _ => ?_
      by_cases huv : u = v
      · subst huv; rw [List.filter_eq_self.mpr (by simp)]; simp
      · rw [List.filter_eq_nil_iff.mpr (by simp [huv])]; simp [huv]
    simp only [net, singleSwitchHybrid_eq] at hv
    rw [hmap, ← sum_range_eq_list_sum]
    simp [Finset.sum_ite_eq', Finset.mem_range.mpr hv]
  refine ⟨⟨hwf_net, hμ0, le_trans hμ0 hκ, fun v hv => by rw [hext v hv],
    fun d hd => by
      simp only [List.mem_singleton] at hd; subst hd
      simp only [net, singleSwitchHybrid_eq]
      exact ⟨by omega, by omega, by omega, zero_lt_one⟩,
    by simp⟩,
    {(0, deg)},
    ⟨fun p hp => by
      rw [Finset.mem_singleton] at hp; subst hp
      exact ⟨by omega, hd_lt, by rw [hg0, hgd]⟩,
     fun p1 h1 p2 h2 hne => by
      rw [Finset.mem_singleton] at h1 h2
      exact absurd (h1.trans h2.symm) hne⟩,
    fun _ _ => [⟨1, true⟩],
    fun d hd => by
      simp only [List.mem_singleton] at hd; subst hd
      exact ⟨⟨⟨(0, deg), Finset.mem_singleton_self _, Or.inl ⟨by rw [hg0], by rw [hgd]⟩⟩, rfl⟩,
        ⟨by simp, by simp [FlowPath.dynamicCount_eq], le_top⟩⟩,
    by simp [totalWorkloadCost_eq, hκ]⟩

/-- Non-degenerate witness in `RRPSigmaZeroDeltaOne` (3-node clique `K_3`, 1 switch,
`μ = 1/2`, `κ = 1`). -/
theorem witness_RRPSigmaZeroDeltaOne :
    (⟨singleSwitchHybrid (completeGraphFamily.graphs 2) 1, 1 / 2, [⟨0, 1, 1⟩], 1⟩ : RRPInstance) ∈
      RRPSigmaZeroDeltaOne := by
  have h := witness_singleSwitch_aux (completeGraphFamily.graphs 2) 1 (by omega)
    (by simp [completeGraphFamily_graphs]) (completeGraphFamily.edges_valid 2) (1 / 2)
      (by norm_num) 1 (by norm_num)
  have hwf_top : (⟨singleSwitchHybrid (completeGraphFamily.graphs 2) 1, 1 / 2, [⟨0, 1, 1⟩], 1⟩ :
      RRPInstance).IsWellFormed ⊤ :=
    ⟨h.1.1, h.1.2.1, h.1.2.2.1, fun _ _ => le_top, h.1.2.2.2.2.1, h.1.2.2.2.2.2⟩
  exact ⟨⟨hwf_top, h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.choose,
    fun d hd => by
      have h1 := h.2.choose_spec.2.choose_spec.1 d hd
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2⟩,
    h.2.choose_spec.2.choose_spec.2⟩, rfl⟩

/-- Non-degenerate witness in `RRPSigmaZeroOneSwitch` (3-node clique `K_3`, 1 switch,
`μ = 1/2`, `κ = 1`). -/
theorem witness_RRPSigmaZeroOneSwitch :
    (⟨singleSwitchHybrid (completeGraphFamily.graphs 2) 1, 1 / 2, [⟨0, 1, 1⟩], 1⟩ : RRPInstance) ∈
      RRPSigmaZeroOneSwitch := by
  have h := witness_singleSwitch_aux (completeGraphFamily.graphs 2) 1 (by omega)
    (by simp [completeGraphFamily_graphs]) (completeGraphFamily.edges_valid 2) (1 / 2)
      (by norm_num) 1 (by norm_num)
  exact ⟨⟨h.1, h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.choose,
    fun d hd => by
      have h1 := h.2.choose_spec.2.choose_spec.1 d hd
      exact ⟨h1.1, h1.2.1, le_top, le_top⟩,
    h.2.choose_spec.2.choose_spec.2⟩, rfl⟩

/-- Non-degenerate 3-node complete-graph witness in `RRPClique σ` (`K_3`, equal static weights `1`,
1 switch, `μ = 1/2`, `κ = 1`) for every segregation parameter `σ : WithTop ℕ`. -/
theorem witness_RRPClique (σ : WithTop ℕ) :
    (⟨singleSwitchHybrid (completeGraphFamily.graphs 2) 1, 1 / 2, [⟨0, 1, 1⟩], 1⟩ : RRPInstance) ∈
      RRPClique σ := by
  have h := witness_singleSwitch_aux (completeGraphFamily.graphs 2) 1 (by omega)
    (by simp [completeGraphFamily_graphs]) (completeGraphFamily.edges_valid 2) (1 / 2)
      (by norm_num) 1 (by norm_num)
  refine ⟨⟨h.1, h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.choose,
    fun d hd => ⟨(h.2.choose_spec.2.choose_spec.1 d hd).1,
      le_trans (h.2.choose_spec.2.choose_spec.1 d hd).2.1 bot_le, le_top, le_top⟩,
    h.2.choose_spec.2.choose_spec.2⟩, rfl, fun v hv => ?_, 1, zero_le_one, fun a ha b hb hab => ?_⟩
  · -- `extPortDegree v = 1`
    simp only [singleSwitchHybrid_eq, completeGraphFamily_graphs,
      List.length_range] at hv
    simp only [singleSwitchHybrid_eq, HybridNetwork.extPortDegree_eq]
    simp only [completeGraphFamily_graphs, List.length_range,
      List.filter_flatMap, List.length_flatMap,
      List.range_one, List.map_cons, List.map_nil]
    have hmap : ((List.range 3).map fun u => ([(u, 0)].filter fun p => p.1 == v).length) =
        (List.range 3).map fun u => if u = v then 1 else 0 := by
      refine List.map_congr_left fun u _ => by by_cases huv : u = v <;> simp [huv]
    rw [hmap, ← sum_range_eq_list_sum]
    simp [Finset.sum_ite_eq', Finset.mem_range.mpr hv]
  · -- `HasStaticLink a b 1` for all `a ≠ b < 3`
    simp only [singleSwitchHybrid_eq, completeGraphFamily_graphs] at ha hb ⊢
    simp only [List.length_range] at ha hb
    simp only [HybridNetwork.hasStaticLink_iff]
    refine ⟨⟨min a b, max a b, 1⟩, ?_, ?_, rfl⟩
    · rw [List.mem_eraseDupsBy_eq]
      refine List.mem_map.mpr ⟨(min a b, max a b), List.mem_filter.mpr ⟨?_, by simp; omega⟩, ?_⟩
      · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
        exact ⟨min a b, by omega, max a b, ⟨by omega, by omega⟩, rfl⟩
      · simp
    · by_cases hle : a ≤ b
      · left; exact ⟨min_eq_left hle, max_eq_right hle⟩
      · right; exact ⟨min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)⟩

/-- Non-degenerate witness in `RRP2Switched completeGraphFamily 0 1 10`. -/
theorem witness_RRP2Switched :
    (⟨singleSwitchHybrid (completeGraphFamily.graphs 1) 2, 1 / 24, [⟨0, 1, 1⟩], 1⟩ : RRPInstance) ∈
      RRP2Switched completeGraphFamily 0 1 10 := by
  have h := witness_singleSwitch_aux (completeGraphFamily.graphs 1) 2 (by omega)
    (by simp [completeGraphFamily_graphs]) (completeGraphFamily.edges_valid 1) (1 / 24)
      (by norm_num) 1 (by norm_num)
  have hfirst : completeGraphFamily.firstGraphGe 2 = completeGraphFamily.graphs 1 := by
    simp only [PolyGraphFamily.firstGraphGe_eq]
    have : completeGraphFamily.firstIndexGe 2 = 1 := by
      have h1 : 2 ≤ completeGraphFamily.firstIndexGe 2 + 1 :=
        (completeGraphFamily.firstIndexGe_spec 2).1
      have h2 : ∀ j < completeGraphFamily.firstIndexGe 2, j + 1 < 2 :=
        (completeGraphFamily.firstIndexGe_spec 2).2
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · omega
      · have := h2 1 hgt; omega
    rw [this]
  refine ⟨⟨h.1, h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.choose,
    fun d hd => by have h1 :=
      h.2.choose_spec.2.choose_spec.1 d hd; exact ⟨h1.1, h1.2.1, le_top, le_top⟩,
    h.2.choose_spec.2.choose_spec.2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change singleSwitchHybrid (completeGraphFamily.graphs 1) 2 =
      singleSwitchHybrid (completeGraphFamily.firstGraphGe 2) 2
    rw [hfirst]
  · simp [singleSwitchHybrid_eq, completeGraphFamily_graphs]
  · intro d hd; simp only [List.mem_singleton] at hd; subst hd
    simp [singleSwitchHybrid_eq, completeGraphFamily_graphs]; norm_num
  · simp [singleSwitchHybrid_eq, completeGraphFamily_graphs]; norm_num
  · simp [singleSwitchHybrid_eq, completeGraphFamily_graphs]; norm_num
  · simp [singleSwitchHybrid_eq, completeGraphFamily_graphs]; norm_num

/-- Non-degenerate witness in `RRP3Switched completeGraphFamily 0 10`. -/
theorem witness_RRP3Switched :
    (⟨singleSwitchHybrid (completeGraphFamily.graphs 3) 3, 1 / 4, [⟨0, 1, 1⟩], 1⟩ : RRPInstance) ∈
      RRP3Switched completeGraphFamily 0 10 := by
  have h := witness_singleSwitch_aux (completeGraphFamily.graphs 3) 3 (by omega)
    (by simp [completeGraphFamily_graphs]) (completeGraphFamily.edges_valid 3) (1 / 4)
      (by norm_num) 1 (by norm_num)
  have hfirst : completeGraphFamily.firstGraphGe 4 = completeGraphFamily.graphs 3 := by
    simp only [PolyGraphFamily.firstGraphGe_eq]
    have : completeGraphFamily.firstIndexGe 4 = 3 := by
      have h1 : 4 ≤ completeGraphFamily.firstIndexGe 4 + 1 :=
        (completeGraphFamily.firstIndexGe_spec 4).1
      have h2 : ∀ j < completeGraphFamily.firstIndexGe 4, j + 1 < 4 :=
        (completeGraphFamily.firstIndexGe_spec 4).2
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · omega
      · have := h2 3 hgt; omega
    rw [this]
  have hclog4 : Nat.clog 2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.clog_pow _ _ (by omega)]
  refine ⟨⟨h.1, h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.choose,
    fun d hd => by have h1 :=
      h.2.choose_spec.2.choose_spec.1 d hd; exact ⟨h1.1, h1.2.1, le_top, le_top⟩,
    h.2.choose_spec.2.choose_spec.2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change singleSwitchHybrid (completeGraphFamily.graphs 3) 3 =
      singleSwitchHybrid (completeGraphFamily.firstGraphGe 4) 3
    rw [hfirst]
  · simp [singleSwitchHybrid_eq, completeGraphFamily_graphs]
  · intro d hd; simp only [List.mem_singleton] at hd; subst hd
    simp [singleSwitchHybrid_eq, completeGraphFamily_graphs]; norm_num
  · simp [singleSwitchHybrid_eq, completeGraphFamily_graphs,
    hclog4]; norm_num
  · simp [singleSwitchHybrid_eq, completeGraphFamily_graphs,
    hclog4]; norm_num
  · simp [singleSwitchHybrid_eq, completeGraphFamily_graphs]; norm_num

/-- Non-degenerate `Q_1` witness in `RRPHypercube (1 / 2)`. -/
theorem witness_RRPHypercube :
    (⟨singleSwitchHybrid (hypercubeGraph 1) 1, 1 / 2, [⟨0, 1, 1⟩], 1⟩ : RRPInstance) ∈
      RRPHypercube (1 / 2) := by
  have h := witness_singleSwitch_aux (hypercubeGraph 1) 1 (by omega)
    (by simp [hypercubeGraph_eq]) (hypercubeFamily.edges_valid 1) (1 / 2)
      (by norm_num) 1 (by norm_num)
  have hfirst : hypercubeFamily.firstGraphGe 2 = hypercubeGraph 1 := by
    simp only [PolyGraphFamily.firstGraphGe_eq]
    have : hypercubeFamily.firstIndexGe 2 = 1 := by
      have h1 : 2 ≤ 2 ^ hypercubeFamily.firstIndexGe 2 :=
        (hypercubeFamily.firstIndexGe_spec 2).1
      have h2 : ∀ j < hypercubeFamily.firstIndexGe 2, 2 ^ j < 2 :=
        (hypercubeFamily.firstIndexGe_spec 2).2
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : hypercubeFamily.firstIndexGe 2 = 0 := by omega
        rw [this] at h1; norm_num at h1
      · have := h2 1 hgt; norm_num at this
    rw [this]; rfl
  refine ⟨⟨h.1, h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.choose,
    fun d hd => by
      have h1 := h.2.choose_spec.2.choose_spec.1 d hd
      exact ⟨h1.1, le_trans h1.2.1 (by norm_num), le_top, le_top⟩,
    h.2.choose_spec.2.choose_spec.2⟩, ?_, rfl, ?_, ?_, ?_⟩
  · change singleSwitchHybrid (hypercubeGraph 1) 1 =
      singleSwitchHybrid (hypercubeFamily.firstGraphGe 2) 1
    rw [hfirst]
  · simp [singleSwitchHybrid_eq, hypercubeGraph_eq]
  · intro d hd; simp only [List.mem_singleton] at hd; subst hd
    simp [singleSwitchHybrid_eq, hypercubeGraph_eq]; norm_num
  · simp [singleSwitchHybrid_eq, hypercubeGraph_eq]; norm_num

/-- Non-degenerate non-uniform dynamic-link weight witness in `RRPSigmaZeroDeltaOneNonUniform`
(`K_3`, 1 switch, explicit weights `μ(0, 1) = 1/3`, `μ(1, 2) = 2/3`, default `1/2`, `κ = 1`). -/
theorem witness_RRPSigmaZeroDeltaOneNonUniform :
    (⟨singleSwitchHybrid (completeGraphFamily.graphs 2) 1,
      [⟨0, 1, 1 / 3⟩, ⟨1, 2, 2 / 3⟩], 1 / 2, [⟨0, 1, 1⟩], 1⟩ : RRPNonUniformInstance) ∈
      RRPSigmaZeroDeltaOneNonUniform := by
  have h := witness_singleSwitch_aux (completeGraphFamily.graphs 2) 1 (by omega)
    (by simp [completeGraphFamily_graphs]) (completeGraphFamily.edges_valid 2) (1 / 2)
      (by norm_num) 1 (by norm_num)
  have hsw : (singleSwitchHybrid (completeGraphFamily.graphs 2) 1).switchLinks =
      [(0, 0), (1, 0), (2, 0)] := by
    simp only [singleSwitchHybrid_eq, completeGraphFamily_graphs]; decide
  have hwf : (⟨singleSwitchHybrid (completeGraphFamily.graphs 2) 1,
      [⟨0, 1, 1 / 3⟩, ⟨1, 2, 2 / 3⟩], 1 / 2, [⟨0, 1, 1⟩], 1⟩ :
      RRPNonUniformInstance).IsWellFormed ⊤ := by
    refine ⟨h.1.1, ?_, by decide, by norm_num, by norm_num, fun _ _ => le_top,
      h.1.2.2.2.2.1, h.1.2.2.2.2.2⟩
    intro e he
    simp only [singleSwitchHybrid_eq, completeGraphFamily_graphs, List.length_range]
    rcases List.mem_cons.mp he with rfl | he1
    · norm_num
    · rcases List.mem_singleton.mp he1 with rfl; norm_num
  refine ⟨⟨hwf, {(0, 1)}, ⟨fun p hp => ?_, fun p1 h1 p2 h2 hne => ?_⟩,
    fun _ _ => [⟨1, true⟩], fun d hd => ?_, ?_⟩, rfl⟩
  · rw [Finset.mem_singleton] at hp; subst hp
    dsimp only; rw [hsw]; decide
  · rw [Finset.mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) hne
  · simp only [List.mem_singleton] at hd; subst hd
    refine ⟨⟨⟨(0, 1), Finset.mem_singleton_self _, Or.inl ?_⟩, rfl⟩,
      ⟨by simp, by simp [FlowPath.dynamicCount_eq], le_top⟩⟩
    dsimp only; rw [hsw]; decide
  · simp [totalWorkloadCostNonUniform_eq, RRPNonUniformInstance.dynWeight_eq]
    norm_num

end Papers.arxiv_2401_13359
