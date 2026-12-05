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

public import Papers.arxiv_2401_13359.TwoSwitchedDefs
import Mathlib.Data.List.GetD

/-!
# Forward Soundness of 2-Switched RRP Reduction (Theorem 9)

Lifts any valid `ThreeMinBisection` bisection `A` of `x.graph` to a valid dynamic-cycle routing
witness for `twoSwitchedReduction H x ∈ RRP2Switched H σ dμ Cμ`.

## Main results

* `Papers.arxiv_2401_13359.twoSwitched_forward`: forward soundness of `twoSwitchedReduction H`.
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

private abbrev tsFwdCyc (n L : ℕ) (AidxL BidxL : List ℕ) : List ℕ :=
  (List.range (L + 1)).map (fun j => twoSwitchedX n j) ++ AidxL ++
  (List.range (L + 1)).map (fun j => twoSwitchedY n (L - j)) ++ BidxL

/-- Helper constructing the Hamiltonian-like dynamic cycle `cyc` and witnessing configuration `N`
for the forward direction of Theorem 9. -/
private theorem twoSwitched_forward_cycle {H : PolyGraphFamily} {x : MinBisectionInstance}
    (hval : isValid3RegEven x.graph = true)
    {A : Finset ℕ} (hA_sub : ∀ v ∈ A, v ∈ x.graph.vertices)
    (hA_card : 2 * A.card = x.graph.distinctVertices.length) :
    let V := x.graph.distinctVertices
    let n := V.length
    let L := 3 * n * n
    let reqN := n + 6 * n * n + 2
    let GH := H.firstGraphGe reqN
    let G := singleSwitchHybrid GH 2
    let AidxL : List ℕ := (List.range n).filter fun u => decide (V.getD u 0 ∈ A)
    let BidxL : List ℕ := (List.range n).filter fun u => decide (V.getD u 0 ∉ A)
    let cyc : List ℕ := tsFwdCyc n L AidxL BidxL
    AidxL.length = n / 2 ∧ BidxL.length = n / 2 ∧
    cyc.length = n + 2 * L + 2 ∧ cyc.Nodup ∧
    ∃ N : Finset (ℕ × ℕ), G.IsConfiguration N ∧
      ∀ i < cyc.length, G.HasDynamicLink N (cyc.getD i 0) (cyc.getD ((i + 1) % cyc.length) 0) := by
  classical
  dsimp only
  set V := x.graph.distinctVertices
  set n := V.length
  set L := 3 * n * n
  set reqN := n + 6 * n * n + 2
  set GH := H.firstGraphGe reqN
  set nH := GH.vertices.length
  set G := singleSwitchHybrid GH 2
  have hn2 : 2 ≤ n := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, decide_eq_true_eq] at hval; exact hval.1.2
  have hnev : n % 2 = 0 := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, beq_iff_eq] at hval; exact hval.2
  have hnH_ge : reqN ≤ nH := by
    simp only [nH, GH, PolyGraphFamily.firstGraphGe_eq, H.vertices_eq, List.length_range]
    exact (H.firstIndexGe_spec reqN).1
  change 2 * A.card = n at hA_card
  let AidxL : List ℕ := (List.range n).filter fun u => decide (V.getD u 0 ∈ A)
  let BidxL : List ℕ := (List.range n).filter fun u => decide (V.getD u 0 ∉ A)
  have hlen_filter_add : ∀ {α : Type} (p : α → Bool) (l : List α),
      (l.filter p).length + (l.filter fun z => !p z).length = l.length := by
    intro α p l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p a <;> simp <;> omega
  have hA_len : AidxL.length = n / 2 := by
    have hbij : AidxL.toFinset.image (fun u => V.getD u 0) = A := by
      ext v; simp only [AidxL, Finset.mem_image, List.mem_toFinset, List.mem_filter,
        List.mem_range, decide_eq_true_eq]
      refine ⟨by rintro ⟨_, ⟨_, h⟩, rfl⟩; exact h, fun hv => ?_⟩
      obtain ⟨u, hu, rfl⟩ :=
        List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr (hA_sub v hv))
      have hu' : u < V.length := hu
      exact ⟨u, ⟨hu', by rw [List.getD_eq_getElem _ _ hu']; exact hv⟩,
        List.getD_eq_getElem _ _ hu'⟩
    have hinj : Set.InjOn (fun u => V.getD u 0) ↑AidxL.toFinset := fun u1 h1 u2 h2 heq => by
      dsimp only at heq
      have l1 : u1 < V.length :=
        List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp h1)).1
      have l2 : u2 < V.length :=
        List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp h2)).1
      rw [List.getD_eq_getElem _ _ l1, List.getD_eq_getElem _ _ l2] at heq
      exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (Graph.nodup_distinctVertices
        x.graph)) (a₁ := ⟨u1, l1⟩) (a₂ := ⟨u2, l2⟩) heq)
    have hcard_eq : AidxL.length = A.card := by
      have hndA : AidxL.Nodup := List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hndA,
        ← Finset.card_image_of_injOn hinj, hbij]
    omega
  have hB_len : BidxL.length = n / 2 := by
    have hsum := hlen_filter_add (fun u => decide (V.getD u 0 ∈ A)) (List.range n)
    simp only [List.length_range] at hsum
    change AidxL.length + _ = n at hsum
    have hBeq : BidxL.length =
        ((List.range n).filter fun u => !decide (V.getD u 0 ∈ A)).length :=
      congrArg List.length (List.filter_congr fun u _ => by simp [decide_not])
    omega
  let cyc : List ℕ :=
    (List.range (L + 1)).map (fun j => twoSwitchedX n j) ++ AidxL ++
    (List.range (L + 1)).map (fun j => twoSwitchedY n (L - j)) ++ BidxL
  have hcyc_len : cyc.length = n + 2 * L + 2 := by
    simp [cyc, hA_len, hB_len]; omega
  let cycEdges : List (ℕ × ℕ) :=
    (List.range cyc.length).map fun i => (cyc.getD i 0, cyc.getD ((i + 1) % cyc.length) 0)
  have hcyc_nd : cyc.Nodup := by
    have h1 : ((List.range (L + 1)).map fun j => twoSwitchedX n j).Nodup :=
      List.nodup_range.map fun _ _ h => by simp only [twoSwitchedX_eq] at h; omega
    have h2 : AidxL.Nodup := List.nodup_range.filter _
    have h3 : ((List.range (L + 1)).map fun j => twoSwitchedY n (L - j)).Nodup :=
      List.nodup_range.map_on fun a ha b hb h => by
        rw [List.mem_range] at ha hb
        simp only [twoSwitchedY_eq] at h; omega
    have h4 : BidxL.Nodup := List.nodup_range.filter _
    simp only [cyc]; rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨h1, h2, (fun a ha b hb h => by
      subst h; obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      have := List.mem_range.mp (List.mem_filter.mp hb).1
      simp only [twoSwitchedX_eq] at this; omega)⟩,
      h3, (fun a ha b hb h => by
        subst h; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb; rw [List.mem_range] at hj
        rcases List.mem_append.mp ha with ha1 | ha2
        · obtain ⟨j', hj', h'⟩ := List.mem_map.mp ha1
          rw [List.mem_range] at hj'
          simp only [twoSwitchedX_eq, twoSwitchedY_eq, L] at h' hj'; omega
        · have := List.mem_range.mp (List.mem_filter.mp ha2).1
          simp only [twoSwitchedY_eq] at this; omega)⟩,
      h4, (fun a ha b hb h => by
        subst h; have hbl := List.mem_range.mp (List.mem_filter.mp hb).1
        rcases List.mem_append.mp ha with ha1 | ha2
        · rcases List.mem_append.mp ha1 with ha11 | ha12
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha11; simp only [twoSwitchedX_eq] at hbl; omega
          · exact (of_decide_eq_true (List.mem_filter.mp hb).2)
              (of_decide_eq_true (List.mem_filter.mp ha12).2)
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha2
          rw [List.mem_range] at hj
          have h2L : 6 * n * n = 2 * L := by dsimp [L]; ring
          simp only [twoSwitchedY_eq, L] at hbl hj h2L ⊢; omega)⟩
  have hN_ex : ∃ N : Finset (ℕ × ℕ), G.IsConfiguration N ∧
    ∀ i < cyc.length, G.HasDynamicLink N (cyc.getD i 0) (cyc.getD ((i +
      1) % cyc.length) 0) := by
    have hlen3 : 3 ≤ cyc.length := by rw [hcyc_len]; dsimp [L]; nlinarith
    obtain ⟨N, hNc, hNd⟩ := singleSwitchHybrid_config_of_deg_le_two (G := GH) (n :=
      nH) rfl cycEdges
      (fun e he => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he; rw [List.mem_range] at hi
        have hlt_v : ∀ z ∈ cyc, z < nH := fun z hz => by
          have hreq : n + 2 * L + 2 ≤ nH := by
            have h2L : 6 * n * n = 2 * L := by dsimp [L]; ring
            dsimp only [reqN] at hnH_ge; omega
          simp only [cyc, AidxL, BidxL, List.mem_append, List.mem_map, List.mem_range,
            List.mem_filter] at hz
          rcases hz with ((⟨j, hj, rfl⟩ | ⟨hz, _⟩) | ⟨j, hj, rfl⟩) | ⟨hz, _⟩ <;>
            simp only [twoSwitchedX_eq, twoSwitchedY_eq, L] at * <;> omega
        refine ⟨hlt_v _ (ts_getD_mem_of_lt hi),
          hlt_v _ (ts_getD_mem_of_lt (Nat.mod_lt _ (by omega))), fun hc => ?_⟩
        rw [List.getD_eq_getElem _ _ hi,
          List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))] at hc
        have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hcyc_nd) (a₁ :=
          ⟨i, hi⟩) (a₂ := ⟨_, Nat.mod_lt _ (by omega)⟩) hc)
        dsimp only at this
        by_cases hl : i + 1 < cyc.length
        · rw [Nat.mod_eq_of_lt hl] at this; omega
        · rw [show i + 1 = cyc.length by omega, Nat.mod_self] at this; omega)
      (fun v hv => by
        by_cases hvm : v ∈ cyc
        · set r := cyc.idxOf v; have hr := List.idxOf_lt_length_of_mem hvm
          have hsub : (cycEdges.filter fun e => decide (e.1 = v ∨ e.2 = v)).length ≤ 2 := by
            have hndf : (cycEdges.filter fun e => decide (e.1 = v ∨ e.2 = v)).Nodup :=
              (List.nodup_range.map_on fun i1 h1 i2 h2 heq => by
                rw [List.mem_range] at h1 h2; have := (Prod.mk.inj heq).1
                rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
                exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hcyc_nd) (a₁ :=
                  ⟨i1, h1⟩) (a₂ := ⟨i2, h2⟩) this)).filter _
            rw [← List.toFinset_card_of_nodup hndf]
            calc (cycEdges.filter fun e => decide (e.1 = v ∨ e.2 = v)).toFinset.card
                ≤ ({(cyc.getD r 0, cyc.getD ((r + 1) % cyc.length) 0),
                    (cyc.getD ((r +
                      cyc.length - 1) % cyc.length) 0,
                        cyc.getD r 0)} : Finset (ℕ × ℕ)).card := by
                  refine Finset.card_le_card fun e he => ?_
                  rw [List.mem_toFinset, List.mem_filter] at he
                  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he.1; rw [List.mem_range] at hi
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  rcases of_decide_eq_true he.2 with h1 | h2
                  · left; have hi_r : i = r := by
                      dsimp only at h1; dsimp only [r]
                      rw [← h1, List.getD_eq_getElem _ _ hi]
                      exact (List.Nodup.idxOf_getElem hcyc_nd i hi).symm
                    subst hi_r; rfl
                  · right; have hmod_r : (i + 1) % cyc.length = r := by
                      dsimp only at h2; dsimp only [r]
                      rw [← h2, List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
                      exact (List.Nodup.idxOf_getElem hcyc_nd _ (Nat.mod_lt _ (by omega))).symm
                    have hi_eq : i = (r + cyc.length - 1) % cyc.length := by
                      rw [← hmod_r]
                      by_cases hl : i + 1 < cyc.length
                      · rw [Nat.mod_eq_of_lt hl,
                          show i + 1 + cyc.length - 1 = i + cyc.length by omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
                      · rw [show i + 1 = cyc.length by omega, Nat.mod_self, zero_add,
                          Nat.mod_eq_of_lt (by omega)]; omega
                    rw [hmod_r, hi_eq]
              _ ≤ 2 := Finset.card_le_two
          exact hsub
        · rw [List.filter_eq_nil_iff.mpr (by
            intro e he; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he; rw [List.mem_range] at hi
            simp only [decide_eq_true_eq, not_or]
            exact ⟨fun hc => hvm (hc ▸ ts_getD_mem_of_lt hi),
              fun hc => hvm (hc ▸ ts_getD_mem_of_lt (Nat.mod_lt _ (by omega)))⟩)]
          simp)
    exact ⟨N, hNc, fun i hi => hNd _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)⟩
  exact ⟨hA_len, hB_len, hcyc_len, hcyc_nd, hN_ex⟩

/-- Helper bounding the `E_α` and `E_β` workload costs along the dynamic cycle `cyc`. -/
private theorem twoSwitched_forward_alpha_beta_cost {x : MinBisectionInstance}
    {G : HybridNetwork} {A : Finset ℕ} {φ : ℕ → ℕ → List AugmentedStep}
    (hval : isValid3RegEven x.graph = true)
    (hA_len : ((List.range x.graph.distinctVertices.length).filter
      fun u => decide (x.graph.distinctVertices.getD u 0 ∈ A)).length =
      x.graph.distinctVertices.length / 2)
    (hB_len : ((List.range x.graph.distinctVertices.length).filter
      fun u => decide (x.graph.distinctVertices.getD u 0 ∉ A)).length =
      x.graph.distinctVertices.length / 2)
    (hcyc_len :
      let n := x.graph.distinctVertices.length
      let L := 3 * n * n
      let cyc : List ℕ :=
        (List.range (L + 1)).map (fun j => twoSwitchedX n j) ++
        (List.range n).filter (fun u => decide (x.graph.distinctVertices.getD u 0 ∈ A)) ++
        (List.range (L + 1)).map (fun j => twoSwitchedY n (L - j)) ++
        (List.range n).filter (fun u => decide (x.graph.distinctVertices.getD u 0 ∉ A))
      cyc.length = n + 2 * L + 2)
    (hcyc_nd :
      let n := x.graph.distinctVertices.length
      let L := 3 * n * n
      let cyc : List ℕ :=
        (List.range (L + 1)).map (fun j => twoSwitchedX n j) ++
        (List.range n).filter (fun u => decide (x.graph.distinctVertices.getD u 0 ∈ A)) ++
        (List.range (L + 1)).map (fun j => twoSwitchedY n (L - j)) ++
        (List.range n).filter (fun u => decide (x.graph.distinctVertices.getD u 0 ∉ A))
      cyc.Nodup)
    (hφ_spec :
      let n := x.graph.distinctVertices.length
      let L := 3 * n * n
      let cyc : List ℕ :=
        (List.range (L + 1)).map (fun j => twoSwitchedX n j) ++
        (List.range n).filter (fun u => decide (x.graph.distinctVertices.getD u 0 ∈ A)) ++
        (List.range (L + 1)).map (fun j => twoSwitchedY n (L - j)) ++
        (List.range n).filter (fun u => decide (x.graph.distinctVertices.getD u 0 ∉ A))
      ∀ a b, a ∈ cyc → b ∈ cyc →
        (∀ s ∈ φ a b, s.isDynamic = true) ∧
        (φ a b).length =
          min ((cyc.idxOf b + cyc.length - cyc.idxOf a) % cyc.length)
              ((cyc.idxOf a + cyc.length - cyc.idxOf b) % cyc.length)) :
    let n := x.graph.distinctVertices.length
    let μ : ℚ := 1 / (6 * (n : ℚ) ^ 2)
    ((twoSwitchedEAlpha n).map fun d =>
      d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum = 24 * (n : ℚ) ^ 6 ∧
    ((twoSwitchedEBeta n).map fun d =>
      d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum ≤
        3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2 := by
  classical
  dsimp only
  dsimp only at hcyc_len hcyc_nd hφ_spec
  set V := x.graph.distinctVertices
  set n := V.length
  set L := 3 * n * n
  set halfL := L / 2
  set μ : ℚ := 1 / (6 * (n : ℚ) ^ 2)
  have hn2 : 2 ≤ n := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, decide_eq_true_eq] at hval; exact hval.1.2
  have hnev : n % 2 = 0 := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, beq_iff_eq] at hval; exact hval.2
  have hL_ev : L = 2 * halfL := by
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    dsimp [L, halfL]; rw [hm, show 3 * (2 * m) * (2 * m) = 2 * (6 * m * m) by ring,
      Nat.mul_div_right _ (by omega)]
  let AidxL : List ℕ := (List.range n).filter fun u => decide (V.getD u 0 ∈ A)
  let BidxL : List ℕ := (List.range n).filter fun u => decide (V.getD u 0 ∉ A)
  let cyc : List ℕ := tsFwdCyc n L AidxL BidxL
  change AidxL.length = n / 2 at hA_len
  change BidxL.length = n / 2 at hB_len
  change cyc.length = n + 2 * L + 2 at hcyc_len
  change cyc.Nodup at hcyc_nd
  change ∀ a b, a ∈ cyc → b ∈ cyc →
    (∀ s ∈ φ a b, s.isDynamic = true) ∧
    (φ a b).length =
      min ((cyc.idxOf b + cyc.length - cyc.idxOf a) % cyc.length)
          ((cyc.idxOf a + cyc.length - cyc.idxOf b) % cyc.length) at hφ_spec
  have hidx_x : ∀ j ≤ L, cyc.idxOf (twoSwitchedX n j) = j := fun j hj => by
    have hlt : j < cyc.length := by rw [hcyc_len]; omega
    have hget : cyc[j]'hlt = twoSwitchedX n j := by
      have hlen1 : j < ((List.range (L + 1)).map fun j => twoSwitchedX n j).length := by
        simp; omega
      have hlen2 : j < (((List.range (L + 1)).map fun j => twoSwitchedX n j) ++ AidxL).length := by
        simp; omega
      have hlen3 : j < ((((List.range (L + 1)).map fun j => twoSwitchedX n j) ++ AidxL) ++
          (List.range (L + 1)).map fun j => twoSwitchedY n (L - j)).length := by
        simp; omega
      dsimp only [cyc]
      rw [List.getElem_append_left hlen3, List.getElem_append_left hlen2,
        List.getElem_append_left hlen1]
      simp
    rw [← hget]; exact List.Nodup.idxOf_getElem hcyc_nd j hlt
  have hidx_y : ∀ j ≤ L, cyc.idxOf (twoSwitchedY n j) = L + 1 + n / 2 + (L - j) :=
    fun j hj => by
    have hlt : L + 1 + n / 2 + (L - j) < cyc.length := by rw [hcyc_len]; omega
    have hget : cyc[L + 1 + n / 2 + (L - j)]'hlt = twoSwitchedY n j := by
      have hlen2 : (((List.range (L + 1)).map fun j => twoSwitchedX n j) ++ AidxL).length ≤
          L + 1 + n / 2 + (L - j) := by
        simp only [List.length_append, List.length_map, List.length_range, hA_len]; omega
      have hlen3 : L + 1 + n / 2 + (L - j) < ((((List.range (L + 1)).map fun j =>
          twoSwitchedX n j) ++ AidxL) ++
          (List.range (L + 1)).map fun j => twoSwitchedY n (L - j)).length := by
        simp only [List.length_append, List.length_map, List.length_range, hA_len]; omega
      dsimp only [cyc]
      rw [List.getElem_append_left hlen3, List.getElem_append_right hlen2]
      simp only [List.length_append, List.length_map, List.length_range, List.getElem_map,
        List.getElem_range, hA_len]
      congr 1; omega
    rw [← hget]; exact List.Nodup.idxOf_getElem hcyc_nd _ hlt
  have hidx_A : ∀ u ∈ AidxL, cyc.idxOf u = L + 1 + AidxL.idxOf u := fun u huA => by
    have hi := List.idxOf_lt_length_of_mem huA; rw [hA_len] at hi
    have hlt : L + 1 + AidxL.idxOf u < cyc.length := by rw [hcyc_len]; omega
    have hget : cyc[L + 1 + AidxL.idxOf u]'hlt = u := by
      have hlen1 : ((List.range (L + 1)).map fun j => twoSwitchedX n j).length ≤
          L + 1 + AidxL.idxOf u := by simp
      have hlen2 : L + 1 + AidxL.idxOf u <
          (((List.range (L + 1)).map fun j => twoSwitchedX n j) ++ AidxL).length := by
        simp only [List.length_append, List.length_map, List.length_range, hA_len]; omega
      have hlen3 : L + 1 + AidxL.idxOf u <
          ((((List.range (L + 1)).map fun j => twoSwitchedX n j) ++ AidxL) ++
            (List.range (L + 1)).map fun j => twoSwitchedY n (L - j)).length := by
        simp only [List.length_append, List.length_map, List.length_range, hA_len]; omega
      dsimp only [cyc]
      rw [List.getElem_append_left hlen3, List.getElem_append_left hlen2,
        List.getElem_append_right hlen1]
      simp only [List.length_map, List.length_range, show L + 1 + AidxL.idxOf u - (L + 1) =
        AidxL.idxOf u by omega, List.getElem_idxOf]
    have h := List.Nodup.idxOf_getElem hcyc_nd _ hlt; rwa [hget] at h
  have hidx_B : ∀ u ∈ BidxL, cyc.idxOf u = 2 * L + 2 + n / 2 + BidxL.idxOf u := fun u huB => by
    have hi := List.idxOf_lt_length_of_mem huB; rw [hB_len] at hi
    have hlt : 2 * L + 2 + n / 2 + BidxL.idxOf u < cyc.length := by rw [hcyc_len]; omega
    have hget : cyc[2 * L + 2 + n / 2 + BidxL.idxOf u]'hlt = u := by
      have hlen3 : ((((List.range (L + 1)).map fun j => twoSwitchedX n j) ++ AidxL) ++
          (List.range (L + 1)).map fun j => twoSwitchedY n (L - j)).length ≤
          2 * L + 2 + n / 2 + BidxL.idxOf u := by
        simp only [List.length_append, List.length_map, List.length_range, hA_len]; omega
      dsimp only [cyc]
      rw [List.getElem_append_right hlen3]
      simp only [List.length_append, List.length_map, List.length_range, hA_len,
        show 2 * L + 2 + n / 2 + BidxL.idxOf u - (L + 1 + n / 2 + (L + 1)) =
          BidxL.idxOf u by omega, List.getElem_idxOf]
    have h := List.Nodup.idxOf_getElem hcyc_nd _ hlt; rwa [hget] at h
  have hα_eq : ((twoSwitchedEAlpha n).map fun d =>
      d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum = 24 * (n : ℚ) ^ 6 := by
    have hlen1 : ∀ d ∈ twoSwitchedEAlpha n,
        d.amount * FlowPath.weight G μ d.u (φ d.u d.v) = 4 * (n : ℚ) ^ 4 := by
      intro d hd
      simp only [twoSwitchedEAlpha_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      have hx_m : ∀ j ≤ L, twoSwitchedX n j ∈ cyc := fun j hj => by
        simp only [cyc, List.mem_append]; left; left; left
        exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
      have hy_m : ∀ j ≤ L, twoSwitchedY n j ∈ cyc := fun j hj => by
        simp only [cyc, List.mem_append]; left; right
        exact List.mem_map.mpr ⟨L - j, List.mem_range.mpr (by omega),
          by simp [show L - (L - j) = j by omega]⟩
      have hc : d.u ∈ cyc ∧ d.v ∈ cyc := by
        obtain ⟨j, hj, rfl | rfl | rfl | rfl⟩ := hd
        · exact ⟨hx_m _ (by omega), hx_m _ (by omega)⟩
        · exact ⟨hy_m _ (by omega), hy_m _ (by omega)⟩
        · exact ⟨hx_m _ (by omega), hx_m _ (by omega)⟩
        · exact ⟨hy_m _ (by omega), hy_m _ (by omega)⟩
      have hspec := hφ_spec d.u d.v hc.1 hc.2
      rw [weight_allDynamic hspec.1, hspec.2]
      have hmin1 : min ((cyc.idxOf d.v + cyc.length - cyc.idxOf d.u) % cyc.length)
          ((cyc.idxOf d.u + cyc.length - cyc.idxOf d.v) % cyc.length) = 1 := by
        have hL_ge2 : 2 ≤ L := by dsimp [L]; nlinarith
        obtain ⟨j, hj, rfl | rfl | rfl | rfl⟩ := hd <;> dsimp only
        · rw [hidx_x _ (by omega), hidx_x _ (by omega), hcyc_len]
          rw [show halfL + j + 1 + (n + 2 * L + 2) - (halfL + j) = 1 + (n + 2 * L + 2) by omega,
            show halfL + j + (n + 2 * L + 2) - (halfL + j + 1) = n + 2 * L + 1 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [hidx_y _ (by omega), hidx_y _ (by omega), hcyc_len]
          rw [show L + 1 + n / 2 + (L - (halfL + j + 1)) + (n + 2 * L + 2) -
              (L + 1 + n / 2 + (L - (halfL + j))) = n + 2 * L + 1 by omega,
            show L + 1 + n / 2 + (L - (halfL + j)) + (n + 2 * L + 2) -
              (L + 1 + n / 2 + (L - (halfL + j + 1))) = 1 + (n + 2 * L + 2) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [hidx_x _ (by omega), hidx_x _ (by omega), hcyc_len]
          rw [show halfL - j - 1 + (n + 2 * L + 2) - (halfL - j) = n + 2 * L + 1 by omega,
            show halfL - j + (n + 2 * L + 2) - (halfL - j - 1) = 1 + (n + 2 * L + 2) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [hidx_y _ (by omega), hidx_y _ (by omega), hcyc_len]
          rw [show L + 1 + n / 2 + (L - (halfL - j - 1)) + (n + 2 * L + 2) -
              (L + 1 + n / 2 + (L - (halfL - j))) = 1 + (n + 2 * L + 2) by omega,
            show L + 1 + n / 2 + (L - (halfL - j)) + (n + 2 * L + 2) -
              (L + 1 + n / 2 + (L - (halfL - j - 1))) = n + 2 * L + 1 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      rw [hmin1]
      obtain ⟨j, hj, rfl | rfl | rfl | rfl⟩ := hd <;> (dsimp [μ]; field_simp; ring)
    rw [List.map_congr_left hlen1, List.map_const', List.sum_replicate, nsmul_eq_mul]
    have hαl : (twoSwitchedEAlpha n).length = 6 * n * n := by
      simp only [twoSwitchedEAlpha_eq, List.length_flatMap, List.length_cons, List.length_nil]
      rw [show (List.range (3 * n * n / 2)).map (fun _ => 4) =
        List.replicate (3 * n * n / 2) 4 by simp [List.map_const'],
        List.sum_replicate, smul_eq_mul]
      have h2L : 2 * (3 * n * n) = 6 * n * n := by ring
      dsimp only [L, halfL] at hL_ev; omega
    rw [hαl]; push_cast; ring
  have hβ_le : ((twoSwitchedEBeta n).map fun d =>
      d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum ≤
        3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2 := by
    have hpair_le : ∀ u < n,
        (6 * (n : ℚ) ^ 3) * FlowPath.weight G μ (twoSwitchedX n halfL)
          (φ (twoSwitchedX n halfL) u) +
        (6 * (n : ℚ) ^ 3) * FlowPath.weight G μ (twoSwitchedY n halfL)
          (φ (twoSwitchedY n halfL) u) ≤
        (n : ℚ) * ((L : ℚ) + (n : ℚ) / 2 + 1) := by
      intro u hu
      have hxm : twoSwitchedX n halfL ∈ cyc := by
        simp only [cyc, List.mem_append]; left; left; left; exact List.mem_map.mpr ⟨halfL,
          List.mem_range.mpr (by omega), rfl⟩
      have hym : twoSwitchedY n halfL ∈ cyc := by
        simp only [cyc, List.mem_append]; left; right; exact List.mem_map.mpr ⟨L -
          halfL, List.mem_range.mpr (by omega), by simp [show L - (L - halfL) = halfL by omega]⟩
      have hum : u ∈ cyc := by
        simp only [cyc, List.mem_append, AidxL, BidxL, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        by_cases h : V.getD u 0 ∈ A
        · exact Or.inl (Or.inl (Or.inr ⟨hu, h⟩))
        exact Or.inr ⟨hu, h⟩
      have hsx := hφ_spec (twoSwitchedX n halfL) u hxm hum
      have hsy := hφ_spec (twoSwitchedY n halfL) u hym hum
      rw [weight_allDynamic hsx.1, weight_allDynamic hsy.1, hsx.2, hsy.2]
      have hsum_len :
          min ((cyc.idxOf u + cyc.length - cyc.idxOf (twoSwitchedX n halfL)) % cyc.length)
          ((cyc.idxOf (twoSwitchedX n halfL) + cyc.length - cyc.idxOf u) % cyc.length) +
        min ((cyc.idxOf u + cyc.length - cyc.idxOf (twoSwitchedY n halfL)) % cyc.length)
          ((cyc.idxOf (twoSwitchedY n halfL) + cyc.length - cyc.idxOf u) % cyc.length) ≤
            L + n / 2 + 1 := by
        rw [hidx_x halfL (by omega), hidx_y halfL (by omega)]
        by_cases huA : u ∈ AidxL
        · have hi := List.idxOf_lt_length_of_mem huA; rw [hA_len] at hi
          rw [hidx_A u huA, hcyc_len]
          have h1 : (L + 1 + AidxL.idxOf u + (n + 2 * L + 2) - halfL) % (n + 2 * L + 2) =
              halfL + 1 + AidxL.idxOf u := by
            rw [show L + 1 + AidxL.idxOf u + (n + 2 * L + 2) - halfL =
              (halfL + 1 + AidxL.idxOf u) + (n + 2 * L + 2) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (L + 1 + n / 2 + (L - halfL) + (n + 2 * L + 2) - (L + 1 +
              AidxL.idxOf u)) % (n + 2 * L + 2) = halfL + n / 2 - AidxL.idxOf u := by
            rw [show L + 1 + n / 2 + (L - halfL) + (n + 2 * L + 2) - (L + 1 +
              AidxL.idxOf u) = (halfL + n / 2 - AidxL.idxOf u) + (n + 2 * L + 2) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have := Nat.min_le_left ((L + 1 + AidxL.idxOf u + (n + 2 * L +
            2) - halfL) % (n + 2 * L + 2)) ((halfL + (n + 2 * L + 2) - (L + 1 +
              AidxL.idxOf u)) % (n + 2 * L + 2))
          have := Nat.min_le_right ((L + 1 + AidxL.idxOf u + (n + 2 * L + 2) - (L + 1 +
            n / 2 + (L - halfL))) % (n + 2 * L + 2)) ((L + 1 + n / 2 + (L - halfL) + (n +
              2 * L + 2) - (L + 1 + AidxL.idxOf u)) % (n + 2 * L + 2))
          omega
        · have huB : u ∈ BidxL := by
            simp only [AidxL, BidxL, List.mem_filter, List.mem_range,
              decide_eq_true_eq] at huA ⊢
            exact ⟨hu, fun hc => huA ⟨hu, hc⟩⟩
          have hi := List.idxOf_lt_length_of_mem huB; rw [hB_len] at hi
          rw [hidx_B u huB, hcyc_len]
          have h1 : (halfL + (n + 2 * L + 2) - (2 * L + 2 + n / 2 + BidxL.idxOf u)) % (n +
              2 * L + 2) = halfL + n / 2 - BidxL.idxOf u := by
            rw [show halfL + (n + 2 * L + 2) - (2 * L + 2 + n / 2 + BidxL.idxOf u) =
              halfL + n / 2 - BidxL.idxOf u by omega, Nat.mod_eq_of_lt (by omega)]
          have h2 : (2 * L + 2 + n / 2 + BidxL.idxOf u + (n + 2 * L + 2) - (L + 1 +
              n / 2 + (L - halfL))) % (n + 2 * L + 2) = halfL + 1 + BidxL.idxOf u := by
            rw [show 2 * L + 2 + n / 2 + BidxL.idxOf u + (n + 2 * L + 2) - (L + 1 +
              n / 2 + (L - halfL)) = (halfL + 1 + BidxL.idxOf u) + (n + 2 * L + 2) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have := Nat.min_le_right ((2 * L + 2 + n / 2 + BidxL.idxOf u + (n + 2 * L +
            2) - halfL) % (n + 2 * L + 2)) ((halfL + (n + 2 * L + 2) - (2 * L + 2 +
              n / 2 + BidxL.idxOf u)) % (n + 2 * L + 2))
          have := Nat.min_le_left ((2 * L + 2 + n / 2 + BidxL.idxOf u + (n + 2 * L +
            2) - (L + 1 + n / 2 + (L - halfL))) % (n + 2 * L + 2)) ((L + 1 + n / 2 +
              (L - halfL) + (n + 2 * L + 2) - (2 * L + 2 + n / 2 + BidxL.idxOf u)) % (n +
                2 * L + 2))
          omega
      have hdiv2 : ((n / 2 : ℕ) : ℚ) = (n : ℚ) / 2 := by
        obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hnev
        rw [hm, Nat.mul_div_cancel_left _ (by omega)]; push_cast; ring
      have hsum_q := (Nat.cast_le (α := ℚ)).mpr hsum_len
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hsum_q
      have hmul : (6 * (n : ℚ) ^ 3) * μ = (n : ℚ) := by dsimp [μ]; field_simp
      have hn_nn : (0 : ℚ) ≤ (n : ℚ) := by positivity
      nlinarith
    have hsum_pair : ∀ (l : List ℕ) (g1 g2 : ℕ → ℚ),
        (l.flatMap fun u => [g1 u, g2 u]).sum = (l.map fun u => g1 u + g2 u).sum := by
      intro l g1 g2; induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.sum_cons,
          List.map_cons, ih]; ring
    simp only [twoSwitchedEBeta_eq, List.map_flatMap, List.map_cons, List.map_nil]
    rw [hsum_pair, ← sum_range_eq_list_sum]
    calc ∑ u ∈ Finset.range n, _
        ≤ ∑ _ ∈ Finset.range n, (n : ℚ) * ((L : ℚ) + (n : ℚ) / 2 + 1) :=
          Finset.sum_le_sum fun u hu => hpair_le u (Finset.mem_range.mp hu)
      _ = (n : ℚ) * ((n : ℚ) * ((L : ℚ) + (n : ℚ) / 2 + 1)) := by simp
      _ = 3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2 := by dsimp [L]; push_cast; ring
  exact ⟨hα_eq, hβ_le⟩

/-- Helper bounding the `E_1` workload cost along the dynamic cycle `cyc`. -/
private theorem twoSwitched_forward_E1_cost {x : MinBisectionInstance}
    {G : HybridNetwork} {A : Finset ℕ} {φ : ℕ → ℕ → List AugmentedStep}
    (hval : isValid3RegEven x.graph = true)
    (hE1_len : (twoSwitchedEOne x.graph).length = 3 * x.graph.distinctVertices.length / 2)
    (hA_cut : (x.graph.induced.interedges
      (A.subtype fun v => v ∈ x.graph.vertices)
      (A.subtype fun v => v ∈ x.graph.vertices)ᶜ).card ≤ x.bound)
    (hA_len : ((List.range x.graph.distinctVertices.length).filter
      fun u => decide (x.graph.distinctVertices.getD u 0 ∈ A)).length =
      x.graph.distinctVertices.length / 2)
    (hB_len : ((List.range x.graph.distinctVertices.length).filter
      fun u => decide (x.graph.distinctVertices.getD u 0 ∉ A)).length =
      x.graph.distinctVertices.length / 2)
    (hcyc_len :
      let n := x.graph.distinctVertices.length
      let L := 3 * n * n
      let cyc : List ℕ :=
        (List.range (L + 1)).map (fun j => twoSwitchedX n j) ++
        (List.range n).filter (fun u => decide (x.graph.distinctVertices.getD u 0 ∈ A)) ++
        (List.range (L + 1)).map (fun j => twoSwitchedY n (L - j)) ++
        (List.range n).filter (fun u => decide (x.graph.distinctVertices.getD u 0 ∉ A))
      cyc.length = n + 2 * L + 2)
    (hcyc_nd :
      let n := x.graph.distinctVertices.length
      let L := 3 * n * n
      let cyc : List ℕ :=
        (List.range (L + 1)).map (fun j => twoSwitchedX n j) ++
        (List.range n).filter (fun u => decide (x.graph.distinctVertices.getD u 0 ∈ A)) ++
        (List.range (L + 1)).map (fun j => twoSwitchedY n (L - j)) ++
        (List.range n).filter (fun u => decide (x.graph.distinctVertices.getD u 0 ∉ A))
      cyc.Nodup)
    (hφ_spec :
      let n := x.graph.distinctVertices.length
      let L := 3 * n * n
      let cyc : List ℕ :=
        (List.range (L + 1)).map (fun j => twoSwitchedX n j) ++
        (List.range n).filter (fun u => decide (x.graph.distinctVertices.getD u 0 ∈ A)) ++
        (List.range (L + 1)).map (fun j => twoSwitchedY n (L - j)) ++
        (List.range n).filter (fun u => decide (x.graph.distinctVertices.getD u 0 ∉ A))
      ∀ a b, a ∈ cyc → b ∈ cyc →
        (∀ s ∈ φ a b, s.isDynamic = true) ∧
        (φ a b).length =
          min ((cyc.idxOf b + cyc.length - cyc.idxOf a) % cyc.length)
              ((cyc.idxOf a + cyc.length - cyc.idxOf b) % cyc.length)) :
    let n := x.graph.distinctVertices.length
    let μ : ℚ := 1 / (6 * (n : ℚ) ^ 2)
    ((twoSwitchedEOne x.graph).map fun d =>
      d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum ≤
        (x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) +
          (x.bound : ℚ) / (3 * (n : ℚ) ^ 2) := by
  classical
  dsimp only
  dsimp only at hcyc_len hcyc_nd hφ_spec
  set V := x.graph.distinctVertices
  set n := V.length
  set L := 3 * n * n
  set μ : ℚ := 1 / (6 * (n : ℚ) ^ 2)
  have hn2 : 2 ≤ n := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, decide_eq_true_eq] at hval; exact hval.1.2
  have hnev : n % 2 = 0 := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, beq_iff_eq] at hval; exact hval.2
  let AidxL : List ℕ := (List.range n).filter fun u => decide (V.getD u 0 ∈ A)
  let BidxL : List ℕ := (List.range n).filter fun u => decide (V.getD u 0 ∉ A)
  let cyc : List ℕ := tsFwdCyc n L AidxL BidxL
  change AidxL.length = n / 2 at hA_len
  change BidxL.length = n / 2 at hB_len
  change cyc.length = n + 2 * L + 2 at hcyc_len
  change cyc.Nodup at hcyc_nd
  change ∀ a b, a ∈ cyc → b ∈ cyc →
    (∀ s ∈ φ a b, s.isDynamic = true) ∧
    (φ a b).length =
      min ((cyc.idxOf b + cyc.length - cyc.idxOf a) % cyc.length)
          ((cyc.idxOf a + cyc.length - cyc.idxOf b) % cyc.length) at hφ_spec
  have hlen_filter_add : ∀ {α : Type} (p : α → Bool) (l : List α),
      (l.filter p).length + (l.filter fun z => !p z).length = l.length := by
    intro α p l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p a <;> simp <;> omega
  have hidx_A : ∀ u ∈ AidxL, cyc.idxOf u = L + 1 + AidxL.idxOf u := fun u huA => by
    have hi := List.idxOf_lt_length_of_mem huA; rw [hA_len] at hi
    have hlt : L + 1 + AidxL.idxOf u < cyc.length := by rw [hcyc_len]; omega
    have hget : cyc[L + 1 + AidxL.idxOf u]'hlt = u := by
      have hlen1 : ((List.range (L + 1)).map fun j => twoSwitchedX n j).length ≤
          L + 1 + AidxL.idxOf u := by simp
      have hlen2 : L + 1 + AidxL.idxOf u <
          (((List.range (L + 1)).map fun j => twoSwitchedX n j) ++ AidxL).length := by
        simp only [List.length_append, List.length_map, List.length_range, hA_len]; omega
      have hlen3 : L + 1 + AidxL.idxOf u <
          ((((List.range (L + 1)).map fun j => twoSwitchedX n j) ++ AidxL) ++
            (List.range (L + 1)).map fun j => twoSwitchedY n (L - j)).length := by
        simp only [List.length_append, List.length_map, List.length_range, hA_len]; omega
      dsimp only [cyc]
      rw [List.getElem_append_left hlen3, List.getElem_append_left hlen2,
        List.getElem_append_right hlen1]
      simp only [List.length_map, List.length_range, show L + 1 + AidxL.idxOf u - (L + 1) =
        AidxL.idxOf u by omega, List.getElem_idxOf]
    have h := List.Nodup.idxOf_getElem hcyc_nd _ hlt; rwa [hget] at h
  have hidx_B : ∀ u ∈ BidxL, cyc.idxOf u = 2 * L + 2 + n / 2 + BidxL.idxOf u := fun u huB => by
    have hi := List.idxOf_lt_length_of_mem huB; rw [hB_len] at hi
    have hlt : 2 * L + 2 + n / 2 + BidxL.idxOf u < cyc.length := by rw [hcyc_len]; omega
    have hget : cyc[2 * L + 2 + n / 2 + BidxL.idxOf u]'hlt = u := by
      have hlen3 : ((((List.range (L + 1)).map fun j => twoSwitchedX n j) ++ AidxL) ++
          (List.range (L + 1)).map fun j => twoSwitchedY n (L - j)).length ≤
          2 * L + 2 + n / 2 + BidxL.idxOf u := by
        simp only [List.length_append, List.length_map, List.length_range, hA_len]; omega
      dsimp only [cyc]
      rw [List.getElem_append_right hlen3]
      simp only [List.length_append, List.length_map, List.length_range, hA_len,
        show 2 * L + 2 + n / 2 + BidxL.idxOf u - (L + 1 + n / 2 + (L + 1)) =
          BidxL.idxOf u by omega, List.getElem_idxOf]
    have h := List.Nodup.idxOf_getElem hcyc_nd _ hlt; rwa [hget] at h
  let isCross (d : Demand) : Bool := decide (d.u ∈ AidxL) != decide (d.v ∈ AidxL)
  have hsplit_sum : ∀ (Ls : List Demand) (f : Demand → ℚ) (p : Demand → Bool),
      (Ls.map f).sum =
        ((Ls.filter p).map f).sum + ((Ls.filter fun z => !p z).map f).sum := by
    intro Ls f p; induction Ls with | nil => simp | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases p a <;> simp [ih] <;> ring
  rw [hsplit_sum (twoSwitchedEOne x.graph) _ isCross]
  have hcr_each : ∀ d ∈ (twoSwitchedEOne x.graph).filter isCross,
      d.amount * FlowPath.weight G μ d.u (φ d.u d.v) ≤
        μ * ((n : ℚ) / 2 + (L : ℚ) + 1) := by
    intro d hd; obtain ⟨hdm, _⟩ := List.mem_filter.mp hd
    simp only [twoSwitchedEOne_eq, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range] at hdm
    obtain ⟨u, hu, v, ⟨hv, _⟩, rfl⟩ := hdm
    change u < n at hu; change v < n at hv
    have hum : u ∈ cyc := by
      simp only [cyc, List.mem_append, AidxL, BidxL, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      by_cases h : V.getD u 0 ∈ A
      · exact Or.inl (Or.inl (Or.inr ⟨hu, h⟩))
      exact Or.inr ⟨hu, h⟩
    have hvm : v ∈ cyc := by
      simp only [cyc, List.mem_append, AidxL, BidxL, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      by_cases h : V.getD v 0 ∈ A
      · exact Or.inl (Or.inl (Or.inr ⟨hv, h⟩))
      exact Or.inr ⟨hv, h⟩
    dsimp only; rw [one_mul]
    have hs := hφ_spec u v hum hvm
    rw [weight_allDynamic hs.1, hs.2]
    have hmin_half : min ((cyc.idxOf v + cyc.length - cyc.idxOf u) % cyc.length)
        ((cyc.idxOf u + cyc.length - cyc.idxOf v) % cyc.length) ≤ n / 2 + L + 1 := by
      have hiu := List.idxOf_lt_length_of_mem hum; have hiv := List.idxOf_lt_length_of_mem hvm
      by_cases heq : cyc.idxOf u = cyc.idxOf v
      · rw [heq]; simp
      have hsum_m : (cyc.idxOf v + cyc.length - cyc.idxOf u) % cyc.length +
          (cyc.idxOf u + cyc.length - cyc.idxOf v) % cyc.length = cyc.length := by
        rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
        · rw [show cyc.idxOf v + cyc.length - cyc.idxOf u =
            (cyc.idxOf v - cyc.idxOf u) + cyc.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show cyc.idxOf u + cyc.length - cyc.idxOf v =
            (cyc.idxOf u - cyc.idxOf v) + cyc.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hcyc_len] at hsum_m ⊢; omega
    have hdiv2 : ((n / 2 : ℕ) : ℚ) = (n : ℚ) / 2 := by
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hnev
      rw [hm, Nat.mul_div_cancel_left _ (by omega)]; push_cast; ring
    have hq := (Nat.cast_le (α := ℚ)).mpr hmin_half
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hq
    have hμ_nn : (0 : ℚ) ≤ μ := by positivity
    nlinarith
  have hncr_each : ∀ d ∈ (twoSwitchedEOne x.graph).filter (fun z => !isCross z),
      d.amount * FlowPath.weight G μ d.u (φ d.u d.v) ≤ μ * ((n : ℚ) / 2 - 1) := by
    intro d hd; obtain ⟨hdm, hncr⟩ := List.mem_filter.mp hd
    simp only [twoSwitchedEOne_eq, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range] at hdm
    obtain ⟨u, hu, v, ⟨hv, _⟩, rfl⟩ := hdm
    change u < n at hu; change v < n at hv
    have hum : u ∈ cyc := by
      simp only [cyc, List.mem_append, AidxL, BidxL, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      by_cases h : V.getD u 0 ∈ A
      · exact Or.inl (Or.inl (Or.inr ⟨hu, h⟩))
      exact Or.inr ⟨hu, h⟩
    have hvm : v ∈ cyc := by
      simp only [cyc, List.mem_append, AidxL, BidxL, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      by_cases h : V.getD v 0 ∈ A
      · exact Or.inl (Or.inl (Or.inr ⟨hv, h⟩))
      exact Or.inr ⟨hv, h⟩
    dsimp only; rw [one_mul]
    have hs := hφ_spec u v hum hvm
    rw [weight_allDynamic hs.1, hs.2]
    have hmin_same : min ((cyc.idxOf v + cyc.length - cyc.idxOf u) % cyc.length)
        ((cyc.idxOf u + cyc.length - cyc.idxOf v) % cyc.length) ≤ n / 2 - 1 := by
      have hsame : u ∈ AidxL ↔ v ∈ AidxL := by
        simp only [isCross, Bool.not_eq_true', bne_eq_false_iff_eq,
          decide_eq_decide] at hncr; exact hncr
      by_cases huA : u ∈ AidxL
      · have hvA : v ∈ AidxL := hsame.mp huA
        have li := List.idxOf_lt_length_of_mem huA; have lj := List.idxOf_lt_length_of_mem hvA
        rw [hA_len] at li lj
        rw [hidx_A u huA, hidx_A v hvA, hcyc_len]
        by_cases hle : AidxL.idxOf u ≤ AidxL.idxOf v
        · have : (L + 1 + AidxL.idxOf v + (n + 2 * L + 2) - (L + 1 +
            AidxL.idxOf u)) % (n + 2 * L + 2) = AidxL.idxOf v - AidxL.idxOf u := by
            rw [show L + 1 + AidxL.idxOf v + (n + 2 * L + 2) - (L + 1 + AidxL.idxOf u) =
              (AidxL.idxOf v - AidxL.idxOf u) + (n + 2 * L + 2) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have := Nat.min_le_left ((L + 1 + AidxL.idxOf v + (n + 2 * L + 2) - (L + 1 +
            AidxL.idxOf u)) % (n + 2 * L + 2)) ((L + 1 + AidxL.idxOf u + (n + 2 * L +
              2) - (L + 1 + AidxL.idxOf v)) % (n + 2 * L + 2)); omega
        · have : (L + 1 + AidxL.idxOf u + (n + 2 * L + 2) - (L + 1 +
            AidxL.idxOf v)) % (n + 2 * L + 2) = AidxL.idxOf u - AidxL.idxOf v := by
            rw [show L + 1 + AidxL.idxOf u + (n + 2 * L + 2) - (L + 1 + AidxL.idxOf v) =
              (AidxL.idxOf u - AidxL.idxOf v) + (n + 2 * L + 2) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have := Nat.min_le_right ((L + 1 + AidxL.idxOf v + (n + 2 * L + 2) - (L + 1 +
            AidxL.idxOf u)) % (n + 2 * L + 2)) ((L + 1 + AidxL.idxOf u + (n + 2 * L +
              2) - (L + 1 + AidxL.idxOf v)) % (n + 2 * L + 2)); omega
      · have huB : u ∈ BidxL := by
          simp only [AidxL, BidxL, List.mem_filter, List.mem_range,
            decide_eq_true_eq] at huA ⊢; exact ⟨hu, fun hc => huA ⟨hu, hc⟩⟩
        have hvB : v ∈ BidxL := by
          simp only [AidxL, BidxL, List.mem_filter, List.mem_range,
            decide_eq_true_eq] at hsame huA ⊢; exact ⟨hv, fun hc => huA (hsame.mpr ⟨hv, hc⟩)⟩
        have li := List.idxOf_lt_length_of_mem huB; have lj := List.idxOf_lt_length_of_mem hvB
        rw [hB_len] at li lj
        rw [hidx_B u huB, hidx_B v hvB, hcyc_len]
        by_cases hle : BidxL.idxOf u ≤ BidxL.idxOf v
        · have : (2 * L + 2 + n / 2 + BidxL.idxOf v + (n + 2 * L + 2) - (2 * L + 2 +
            n / 2 + BidxL.idxOf u)) % (n + 2 * L + 2) = BidxL.idxOf v - BidxL.idxOf u := by
            rw [show 2 * L + 2 + n / 2 + BidxL.idxOf v + (n + 2 * L + 2) - (2 * L + 2 +
              n / 2 + BidxL.idxOf u) = (BidxL.idxOf v - BidxL.idxOf u) + (n + 2 * L + 2) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have := Nat.min_le_left ((2 * L + 2 + n / 2 + BidxL.idxOf v + (n + 2 * L +
            2) - (2 * L + 2 + n / 2 + BidxL.idxOf u)) % (n + 2 * L + 2)) ((2 * L + 2 +
              n / 2 + BidxL.idxOf u + (n + 2 * L + 2) - (2 * L + 2 + n / 2 +
                BidxL.idxOf v)) % (n + 2 * L + 2)); omega
        · have : (2 * L + 2 + n / 2 + BidxL.idxOf u + (n + 2 * L + 2) - (2 * L + 2 +
            n / 2 + BidxL.idxOf v)) % (n + 2 * L + 2) = BidxL.idxOf u - BidxL.idxOf v := by
            rw [show 2 * L + 2 + n / 2 + BidxL.idxOf u + (n + 2 * L + 2) - (2 * L + 2 +
              n / 2 + BidxL.idxOf v) = (BidxL.idxOf u - BidxL.idxOf v) + (n + 2 * L + 2) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have := Nat.min_le_right ((2 * L + 2 + n / 2 + BidxL.idxOf v + (n + 2 * L +
            2) - (2 * L + 2 + n / 2 + BidxL.idxOf u)) % (n + 2 * L + 2)) ((2 * L + 2 +
              n / 2 + BidxL.idxOf u + (n + 2 * L + 2) - (2 * L + 2 + n / 2 +
                BidxL.idxOf v)) % (n + 2 * L + 2)); omega
    have hdiv2 : ((n / 2 : ℕ) : ℚ) = (n : ℚ) / 2 := by
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hnev
      rw [hm, Nat.mul_div_cancel_left _ (by omega)]; push_cast; ring
    have hsub1 : ((n / 2 - 1 : ℕ) : ℚ) = (n : ℚ) / 2 - 1 := by
      have : (n / 2 - 1) + 1 = n / 2 := by omega
      have h1 : ((n / 2 - 1 : ℕ) : ℚ) + 1 = ((n / 2 : ℕ) : ℚ) := by exact_mod_cast this
      linarith
    have hq := (Nat.cast_le (α := ℚ)).mpr hmin_same
    have hμ_nn : (0 : ℚ) ≤ μ := by positivity
    nlinarith
  have hc_le : ((twoSwitchedEOne x.graph).filter isCross).length ≤ x.bound := by
    refine le_trans ?_ hA_cut
    let crossL := (twoSwitchedEOne x.graph).filter isCross
    have hnd_cr : crossL.Nodup := by
      have hnd_e1 : (twoSwitchedEOne x.graph).Nodup := by
        simp only [twoSwitchedEOne_eq]; rw [List.nodup_flatMap]
        refine ⟨fun u _ => (List.nodup_range.filter _).map fun _ _ h => by cases h; rfl,
          List.nodup_range.pairwise_of_forall_ne fun u1 _ u2 _ hne d hd1 hd2 => ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd1; obtain ⟨_, _, h⟩ := List.mem_map.mp hd2
        exact hne (by cases h; rfl)
      exact hnd_e1.filter _
    rw [← List.toFinset_card_of_nodup hnd_cr]
    let g (d : Demand) : {v // v ∈ x.graph.vertices} × {v // v ∈ x.graph.vertices} :=
      if hu : d.u < n then
        if hv : d.v < n then
          let a : {v // v ∈ x.graph.vertices} :=
            ⟨V.getD d.u 0, Graph.mem_distinctVertices.mp (ts_getD_mem_of_lt hu)⟩
          let b : {v // v ∈ x.graph.vertices} :=
            ⟨V.getD d.v 0, Graph.mem_distinctVertices.mp (ts_getD_mem_of_lt hv)⟩
          if V.getD d.u 0 ∈ A then (a, b) else (b, a)
        else (⟨V.getD d.u 0, Graph.mem_distinctVertices.mp (ts_getD_mem_of_lt hu)⟩,
          ⟨V.getD d.u 0, Graph.mem_distinctVertices.mp (ts_getD_mem_of_lt hu)⟩)
      else
        (⟨V.getD 0 0, Graph.mem_distinctVertices.mp
          (ts_getD_mem_of_lt (show 0 < V.length by change 0 < n; omega))⟩,
         ⟨V.getD 0 0, Graph.mem_distinctVertices.mp
          (ts_getD_mem_of_lt (show 0 < V.length by change 0 < n; omega))⟩)
    refine Finset.card_le_card_of_injOn g (fun d hd => ?_) (fun d1 hd1 d2 hd2 hgeq => ?_)
    · rw [Finset.mem_coe, List.mem_toFinset] at hd
      obtain ⟨hdm, hcr⟩ := List.mem_filter.mp hd
      simp only [twoSwitchedEOne_eq, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at hdm
      obtain ⟨u, hu, v, ⟨hv, huv, hadj⟩, rfl⟩ := hdm
      change u < n at hu; change v < n at hv
      simp only [g, hu, hv, ↓reduceDIte]
      rw [Finset.mem_coe, SimpleGraph.mem_interedges_iff]
      by_cases huA : V.getD u 0 ∈ A
      · have hvA : V.getD v 0 ∉ A := fun hc => by
          simp only [isCross, AidxL, List.mem_filter, List.mem_range, decide_eq_true_eq,
            bne_iff_ne, ne_eq, decide_eq_decide] at hcr
          exact hcr (iff_of_true ⟨hu, huA⟩ ⟨hv, hc⟩)
        simp only [huA, ↓reduceIte]
        exact ⟨(Finset.mem_subtype (s := A)).mpr huA,
          Finset.mem_compl.mpr (by simpa [Finset.mem_subtype] using hvA), hadj⟩
      · have hvA : V.getD v 0 ∈ A := by
          by_contra hc
          simp only [isCross, AidxL, List.mem_filter, List.mem_range, decide_eq_true_eq,
            bne_iff_ne, ne_eq, decide_eq_decide] at hcr
          exact hcr (iff_of_false (fun h => huA h.2) (fun h => hc h.2))
        simp only [huA, ↓reduceIte]
        exact ⟨(Finset.mem_subtype (s := A)).mpr hvA,
          Finset.mem_compl.mpr (by simpa [Finset.mem_subtype] using huA), hadj.symm⟩
    · rw [Finset.mem_coe, List.mem_toFinset] at hd1 hd2
      obtain ⟨hdm1, _⟩ := List.mem_filter.mp hd1; obtain ⟨hdm2, _⟩ := List.mem_filter.mp hd2
      simp only [twoSwitchedEOne_eq, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hdm1 hdm2
      obtain ⟨u1, hu1, v1, ⟨hv1, huv1, _⟩, rfl⟩ := hdm1
      obtain ⟨u2, hu2, v2, ⟨hv2, huv2, _⟩, rfl⟩ := hdm2
      change u1 < n at hu1; change v1 < n at hv1
      change u2 < n at hu2; change v2 < n at hv2
      have hV_inj : ∀ i < n, ∀ j < n, V.getD i 0 = V.getD j 0 → i = j := fun i hi j hj heq =>
        congrArg Fin.val ((List.nodup_iff_injective_getElem.mp
          (Graph.nodup_distinctVertices x.graph))
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩)
          (by rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq; exact heq))
      simp only [g, hu1, hv1, hu2, hv2, ↓reduceDIte] at hgeq
      split_ifs at hgeq with h1 h2
      · obtain ⟨ha, hb⟩ := Prod.mk.inj hgeq
        have := hV_inj _ hu1 _ hu2 (congrArg Subtype.val ha)
        have := hV_inj _ hv1 _ hv2 (congrArg Subtype.val hb); subst_vars; rfl
      · obtain ⟨ha, hb⟩ := Prod.mk.inj hgeq
        have := hV_inj _ hu1 _ hv2 (congrArg Subtype.val ha)
        have := hV_inj _ hv1 _ hu2 (congrArg Subtype.val hb); omega
      · obtain ⟨ha, hb⟩ := Prod.mk.inj hgeq
        have := hV_inj _ hv1 _ hu2 (congrArg Subtype.val ha)
        have := hV_inj _ hu1 _ hv2 (congrArg Subtype.val hb); omega
      · obtain ⟨ha, hb⟩ := Prod.mk.inj hgeq
        have := hV_inj _ hv1 _ hv2 (congrArg Subtype.val ha)
        have := hV_inj _ hu1 _ hu2 (congrArg Subtype.val hb); subst_vars; rfl
  have hsum_ub : ∀ (Ls : List Demand) (f : Demand → ℚ) (c : ℚ), (∀ d ∈ Ls, f d ≤ c) →
      (Ls.map f).sum ≤ (Ls.length : ℚ) * c := by
    intro Ls f c h; induction Ls with | nil => simp | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have := h a List.mem_cons_self
      have := ih fun d hd => h d (List.mem_cons_of_mem _ hd); linarith
  have h1 := hsum_ub _ _ _ hcr_each
  have h2 := hsum_ub _ _ _ hncr_each
  have hlen_split := hlen_filter_add isCross (twoSwitchedEOne x.graph)
  rw [hE1_len] at hlen_split
  set c := ((twoSwitchedEOne x.graph).filter isCross).length
  have hc_q : (c : ℚ) ≤ (x.bound : ℚ) := by exact_mod_cast hc_le
  have hnc_q : (((twoSwitchedEOne x.graph).filter fun z => !isCross z).length : ℚ) =
      3 * (n : ℚ) / 2 - (c : ℚ) := by
    have hdiv2 : ((3 * n / 2 : ℕ) : ℚ) = 3 * (n : ℚ) / 2 := by
      have : 2 ∣ 3 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hnev) 3
      obtain ⟨m, hm⟩ := this
      rw [hm, Nat.mul_div_cancel_left _ (by omega)]
      have hmq : 3 * (n : ℚ) = 2 * (m : ℚ) := by exact_mod_cast hm
      linarith
    have hq : (c : ℚ) +
        (((twoSwitchedEOne x.graph).filter fun z => !isCross z).length : ℚ) =
          ((3 * n / 2 : ℕ) : ℚ) := by exact_mod_cast hlen_split
    linarith
  rw [hnc_q] at h2
  have hdiff : μ * ((n : ℚ) / 2 - 1) ≤ μ * ((n : ℚ) / 2 + (L : ℚ) + 1) := by
    have hμ_nn : (0 : ℚ) ≤ μ := by positivity
    have : (0 : ℚ) ≤ (L : ℚ) := by positivity
    nlinarith
  have hcalc : (3 * (n : ℚ) / 2 - (x.bound : ℚ)) * (μ * ((n : ℚ) / 2 - 1)) +
      (x.bound : ℚ) * (μ * ((n : ℚ) / 2 + (L : ℚ) + 1)) =
      (x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) +
        (x.bound : ℚ) / (3 * (n : ℚ) ^ 2) := by
    dsimp [μ, L]; push_cast; field_simp; ring
  nlinarith

/-- Forward soundness of `twoSwitchedReduction H` in the main case. -/
theorem twoSwitched_forward {H : PolyGraphFamily} {σ : WithTop ℕ} {dμ Cμ : ℕ}
    {x : MinBisectionInstance}
    (hval : isValid3RegEven x.graph = true)
    (hbig : ¬ (3 * x.graph.distinctVertices.length / 2 ≤ x.bound))
    (hE1_len : (twoSwitchedEOne x.graph).length = 3 * x.graph.distinctVertices.length / 2)
    (hμ_hi : (1 / (6 * (x.graph.distinctVertices.length : ℚ) ^ 2)) ^ dμ *
      ((H.firstGraphGe (x.graph.distinctVertices.length +
        6 * x.graph.distinctVertices.length * x.graph.distinctVertices.length +
          2)).vertices.length : ℚ)
        ≤ (Cμ : ℚ))
    (hx : x ∈ ThreeMinBisection) :
    twoSwitchedReduction H x ∈ RRP2Switched H σ dμ Cμ := by
  classical
  set V := x.graph.distinctVertices
  set n := V.length
  set L := 3 * n * n
  set halfL := L / 2
  set reqN := n + 6 * n * n + 2
  set GH := H.firstGraphGe reqN
  set nH := GH.vertices.length
  set G := singleSwitchHybrid GH 2
  set μ : ℚ := 1 / (6 * (n : ℚ) ^ 2)
  set κ : ℚ := 24 * (n : ℚ) ^ 6 + (3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2) +
    ((x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) + (x.bound : ℚ) / (3 * (n : ℚ) ^ 2))
  have hnot : (!isValid3RegEven x.graph) = false := by simp [hval]
  have hn2 : 2 ≤ n := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, decide_eq_true_eq] at hval; exact hval.1.2
  have hnev : n % 2 = 0 := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, beq_iff_eq] at hval; exact hval.2
  have hnot_emp : (x.graph.vertices.isEmpty && x.graph.edges.isEmpty) = false := by
    cases hv : x.graph.vertices with
    | nil =>
      have : x.graph.distinctVertices = [] := by unfold Graph.distinctVertices; rw [hv]; rfl
      simp [n, V, this] at hn2
    | cons _ _ => simp
  have hred_eq : twoSwitchedReduction H x =
      ⟨G, μ, twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph, κ⟩ := by
    have hbig' : ¬ 3 * x.graph.distinctVertices.length / 2 ≤ x.bound := hbig
    simp [twoSwitchedReduction_eq, hnot_emp, hnot, hbig', n, V, G, μ, κ, GH, reqN]
  have hnH_ge : reqN ≤ nH := by
    simp only [nH, GH, PolyGraphFamily.firstGraphGe_eq, H.vertices_eq, List.length_range]
    exact (H.firstIndexGe_spec reqN).1
  have hL_ev : L = 2 * halfL := by
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    dsimp [L, halfL]; rw [hm, show 3 * (2 * m) * (2 * m) = 2 * (6 * m * m) by ring,
      Nat.mul_div_right _ (by omega)]
  rcases hx with ⟨_, _, _, hx_mb⟩
  obtain ⟨A, hA_sub, hA_card, hA_cut⟩ := (MinBisection.mem_MinBisection_iff x).mp hx_mb
  rw [hred_eq]
  let AidxL : List ℕ := (List.range n).filter fun u => decide (V.getD u 0 ∈ A)
  let BidxL : List ℕ := (List.range n).filter fun u => decide (V.getD u 0 ∉ A)
  let cyc : List ℕ := tsFwdCyc n L AidxL BidxL
  obtain ⟨hA_len, hB_len, hcyc_len, hcyc_nd, N, hN_cfg, hN_cyc⟩ :=
    twoSwitched_forward_cycle (H := H) hval hA_sub hA_card
  change AidxL.length = n / 2 at hA_len
  change BidxL.length = n / 2 at hB_len
  change cyc.length = n + 2 * L + 2 at hcyc_len
  change cyc.Nodup at hcyc_nd
  -- Build flow-paths `φ u v` using `cycle_dynamic_walk cyc` and check total cost `≤ κ` +
  -- all 6 bullets of `RRP2Switched`!
  have hwalk_all : ∀ a b, a ∈ cyc → b ∈ cyc →
      ∃ p : List AugmentedStep, FlowPath.IsValid G N a b p ∧ (∀ s ∈ p, s.isDynamic = true) ∧
        FlowPath.alternations p = 0 ∧
        p.length = min ((cyc.idxOf b + cyc.length - cyc.idxOf a) % cyc.length)
                       ((cyc.idxOf a + cyc.length - cyc.idxOf b) % cyc.length) :=
                         fun a b ha hb => by
    have hia := List.idxOf_lt_length_of_mem ha; have hib := List.idxOf_lt_length_of_mem hb
    obtain ⟨p, hv, hd, halt, hlen⟩ :=
      cycle_dynamic_walk cyc (by rw [hcyc_len]; omega) hN_cyc hia hib
    rw [List.getD_eq_getElem _ _ hia, List.getElem_idxOf hia, List.getD_eq_getElem _ _ hib,
      List.getElem_idxOf hib] at hv
    exact ⟨p, hv, hd, halt, hlen⟩
  let φ (a b : ℕ) : List AugmentedStep :=
    if h : a ∈ cyc ∧ b ∈ cyc then Classical.choose (hwalk_all a b h.1 h.2) else []
  -- Verify `RRP2Switched` membership:
  -- (1) `RRP 2 σ ⊤ ⊤`: `IsWellFormed`, `N`, `φ`, cost `≤ κ`!
  -- (2) Quantitative bullets: `net_eq`, `|D| ≤ 2 nH`, `amt ≤ 24 nH^6`, `1/(6 nH^2) ≤ μ`,
  -- `μ^dμ * nH ≤ Cμ`, `κ ≤ 30 nH^6`!
  have hnet_eq : G = singleSwitchHybrid (H.firstGraphGe G.numNodes) 2 := by
    have hfirst : H.firstGraphGe nH = GH := by
      simp only [GH, PolyGraphFamily.firstGraphGe_eq]
      have hsz : nH = H.size (H.firstIndexGe reqN) := by
        simp [nH, GH, PolyGraphFamily.firstGraphGe_eq, H.vertices_eq]
      have h1 : H.firstIndexGe nH = H.firstIndexGe reqN := by
        have hle1 : H.firstIndexGe nH ≤ H.firstIndexGe reqN := by
          by_contra hlt; push Not at hlt; have := (H.firstIndexGe_spec nH).2 _ hlt; omega
        have hle2 : H.firstIndexGe reqN ≤ H.firstIndexGe nH := by
          by_contra hlt; push Not at hlt; have :=
            (H.firstIndexGe_spec reqN).2 _ hlt; have := (H.firstIndexGe_spec nH).1; omega
        omega
      rw [h1]
    exact congrArg (singleSwitchHybrid · 2) hfirst.symm
  have hD_len_le : (twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph).length ≤
    2 * nH := by
    simp only [List.length_append, hE1_len]
    have hαl : (twoSwitchedEAlpha n).length = 6 * n * n := by
      simp only [twoSwitchedEAlpha_eq, List.length_flatMap, List.length_cons, List.length_nil]
      rw [show (List.range (3 * n * n / 2)).map (fun _ => 4) =
        List.replicate (3 * n * n / 2) 4 by simp [List.map_const'],
        List.sum_replicate, smul_eq_mul]
      dsimp only [L, halfL] at hL_ev
      rw [show 6 * n * n = 2 * (3 * n * n) by ring]; omega
    have hβl : (twoSwitchedEBeta n).length = 2 * n := by
      simp only [twoSwitchedEBeta_eq, List.length_flatMap, List.length_cons, List.length_nil]
      rw [show (List.range n).map (fun _ => 2) =
        List.replicate n 2 by simp [List.map_const'],
        List.sum_replicate, smul_eq_mul, mul_comm]
    rw [hαl, hβl]
    have hreq : n + 6 * n * n + 2 ≤ nH := hnH_ge
    have hnn_ge : 2 * n ≤ 6 * n * n := by nlinarith
    omega
  have hκ_le : κ ≤ 30 * (nH : ℚ) ^ 6 := by
    have hn_le : (n : ℚ) ≤ (nH : ℚ) := by
      exact_mod_cast (show n ≤ nH by unfold reqN at hnH_ge; omega)
    have hn1 : (1 : ℚ) ≤ (nH : ℚ) := by
      exact_mod_cast (show 1 ≤ nH by unfold reqN at hnH_ge; omega)
    have hk_le : (x.bound : ℚ) ≤ 3 * (n : ℚ) / 2 := by
      have : 2 * x.bound ≤ 3 * n := by omega
      have hq : (2 : ℚ) * (x.bound : ℚ) ≤ 3 * (n : ℚ) := by exact_mod_cast this
      linarith
    have hn_ge2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
    have h1 : (x.bound : ℚ) / (3 * (n : ℚ) ^ 2) ≤ 1 / (2 * (n : ℚ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : 1 / (2 * (n : ℚ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h3 : (x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) +
      (x.bound : ℚ) / (3 * (n : ℚ) ^ 2) ≤ (n : ℚ) := by
      have : 0 < 1 / (4 * (n : ℚ)) := by positivity
      linarith
    have hpow : ∀ k ≤ 6, (n : ℚ) ^ k ≤ (nH : ℚ) ^ 6 := fun k hk =>
      le_trans (pow_le_pow_left₀ (by positivity) hn_le k) (pow_le_pow_right₀ hn1 hk)
    dsimp [κ]
    have hp1 := hpow 1 (by omega); have hp2 := hpow 2 (by omega)
    have hp3 := hpow 3 (by omega); have hp4 := hpow 4 (by omega)
    have hp6 := hpow 6 (by omega)
    linarith
  have hκ_nn : 0 ≤ κ := by
    have hn_ge2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
    have h1 : 1 / (4 * (n : ℚ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h2 : (0 : ℚ) ≤ (x.bound : ℚ) / 2 := by positivity
    have h3 : (0 : ℚ) ≤ (x.bound : ℚ) / (3 * (n : ℚ) ^ 2) := by positivity
    have h4 : (0 : ℚ) ≤ 24 * (n : ℚ) ^ 6 + (3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2) :=
      add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _))
        (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _))
          (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by norm_num)))
          (pow_nonneg (Nat.cast_nonneg _) _))
    change 0 ≤ 24 * (n : ℚ) ^ 6 + (3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2) +
      ((x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) + (x.bound : ℚ) / (3 * (n : ℚ) ^ 2))
    exact add_nonneg h4 (by linarith [h1, h2, h3])
  have hμ_lo : 1 / (6 * (nH : ℚ) ^ 2) ≤ μ := by
    dsimp [μ]
    have hn_le : (n : ℚ) ≤ (nH : ℚ) := by
      exact_mod_cast (show n ≤ nH by unfold reqN at hnH_ge; omega)
    have hnH_pos : (0 : ℚ) < (nH : ℚ) := by
      exact_mod_cast (show 0 < nH by dsimp [reqN] at hnH_ge; omega)
    rw [one_div_le_one_div (by positivity) (by positivity)]; nlinarith
  have h2L_eq : 6 * n * n = 2 * L := by dsimp [L]; ring
  have hreq_L : n + 2 * L + 2 ≤ nH := by dsimp [reqN] at hnH_ge; omega
  refine ⟨⟨⟨singleSwitchHybrid_wellFormed GH (by omega) 2 (by omega),
    by positivity, hκ_nn,
    fun v hv => le_of_eq (congrArg (Nat.cast (R := WithTop ℕ))
      (singleSwitchHybrid_extPortDegree GH 2 v hv)), ?_, ?_⟩,
    N, hN_cfg, φ, ?_, ?_⟩, hnet_eq, hD_len_le, ?_, hμ_lo, hμ_hi, hκ_le⟩
  · -- All demands valid
    intro d hd
    rcases List.mem_append.mp hd with h | h
    · rcases List.mem_append.mp h with hα | hβ
      · simp only [twoSwitchedEAlpha_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hα
        obtain ⟨j, hj, rfl | rfl | rfl | rfl⟩ := hα <;>
          exact ⟨by simp only [twoSwitchedX_eq, twoSwitchedY_eq, G, singleSwitchHybrid_eq,
            L] at *; omega,
                 by simp only [twoSwitchedX_eq, twoSwitchedY_eq, G, singleSwitchHybrid_eq,
                   L] at *; omega,
                 by simp only [twoSwitchedX_eq, twoSwitchedY_eq]; omega, by positivity⟩
      · simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hβ
        obtain ⟨u, hu, rfl | rfl⟩ := hβ <;>
          exact ⟨by simp only [twoSwitchedX_eq, twoSwitchedY_eq, G, singleSwitchHybrid_eq,
            L] at *; omega,
                 by simp only [G, singleSwitchHybrid_eq]; omega,
                 by simp only [twoSwitchedX_eq, twoSwitchedY_eq]; omega, by positivity⟩
    · simp only [twoSwitchedEOne_eq, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨u, hu, v, ⟨hv, huv, _⟩, rfl⟩ := h
      change u < n at hu; change v < n at hv
      exact ⟨by simp only [G, singleSwitchHybrid_eq]; omega,
             by simp only [G, singleSwitchHybrid_eq]; omega, by dsimp only; omega, zero_lt_one⟩
  · -- Demand pairs Nodup
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append]
    have hndα : ((twoSwitchedEAlpha n).map fun d => (d.u, d.v)).Nodup := by
      simp only [twoSwitchedEAlpha_eq, List.map_flatMap]
      rw [List.nodup_flatMap]
      refine ⟨fun j hj => ?_,
        List.nodup_range.pairwise_of_forall_ne fun j1 h1 j2 h2 hne p hp1 hp2 => ?_⟩
      · rw [List.mem_range] at hj
        simp [twoSwitchedX_eq, twoSwitchedY_eq]; omega
      · rw [List.mem_range] at h1 h2
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hp1 hp2
        rcases hp1 with rfl | rfl | rfl | rfl <;> rcases hp2 with h | h | h | h <;>
          have h1' := (Prod.mk.inj h).1 <;> have h2' := (Prod.mk.inj h).2 <;>
          simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1' h2' <;> omega
    have hndβ : ((twoSwitchedEBeta n).map fun d => (d.u, d.v)).Nodup := by
      simp only [twoSwitchedEBeta_eq, List.map_flatMap]
      rw [List.nodup_flatMap]
      refine ⟨fun u _ => by simp [twoSwitchedX_eq, twoSwitchedY_eq],
        List.nodup_range.pairwise_of_forall_ne fun u1 _ u2 _ hne p hp1 hp2 => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;>
        have h2' := (Prod.mk.inj h).2 <;> exact hne h2'
    have hnd1 : ((twoSwitchedEOne x.graph).map fun d => (d.u, d.v)).Nodup := by
      simp only [twoSwitchedEOne_eq, List.map_flatMap]
      rw [List.nodup_flatMap]
      refine ⟨fun u _ => ?_,
        List.nodup_range.pairwise_of_forall_ne fun u1 _ u2 _ hne p hp1 hp2 => ?_⟩
      · simp only [List.map_map]
        exact (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2
      · simp only [List.map_map] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1; obtain ⟨_, _, h⟩ := List.mem_map.mp hp2
        exact hne (Prod.mk.inj h).1.symm
    refine ⟨⟨hndα, hndβ, (fun a ha b hb heq => by
      subst heq; obtain ⟨d1, hd1, rfl⟩ := List.mem_map.mp ha; obtain ⟨d2, hd2, h⟩ :=
        List.mem_map.mp hb
      simp only [twoSwitchedEAlpha_eq, twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hd1 hd2
      obtain ⟨j, hj, rfl | rfl | rfl | rfl⟩ := hd1 <;> obtain ⟨u, hu, rfl | rfl⟩ := hd2 <;>
        have h2' := (Prod.mk.inj h).2 <;> simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h2' <;>
        omega)⟩,
      hnd1, (fun a ha b hb heq => by
        subst heq; obtain ⟨d2, hd2, h⟩ := List.mem_map.mp hb
        simp only [twoSwitchedEOne_eq, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range] at hd2
        obtain ⟨u, hu, v, ⟨hv, _⟩, rfl⟩ := hd2
        change u < n at hu; change v < n at hv
        rcases List.mem_append.mp ha with ha1 | ha2
        · obtain ⟨d1, hd1, h1⟩ := List.mem_map.mp ha1
          simp only [twoSwitchedEAlpha_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
            List.not_mem_nil, or_false] at hd1
          obtain ⟨j, hj, rfl | rfl | rfl | rfl⟩ := hd1 <;>
            have := (Prod.mk.inj (h1.trans h.symm)).1 <;>
            simp only [twoSwitchedX_eq, twoSwitchedY_eq] at this <;> omega
        · obtain ⟨d1, hd1, h1⟩ := List.mem_map.mp ha2
          simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
            List.not_mem_nil, or_false] at hd1
          obtain ⟨u', hu', rfl | rfl⟩ := hd1 <;>
            have := (Prod.mk.inj (h1.trans h.symm)).1 <;>
            simp only [twoSwitchedX_eq, twoSwitchedY_eq] at this <;> omega)⟩
  · -- Every demand in `E_α ∪ E_β ∪ E_1` has both endpoints in `cyc`,
    -- so `φ` is valid with `alternations = 0`!
    have hin_cyc : ∀ d ∈ twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph,
        d.u ∈ cyc ∧ d.v ∈ cyc := by
      intro d hd
      have hx_in : ∀ j ≤ L, twoSwitchedX n j ∈ cyc := fun j hj => by
        simp only [cyc, List.mem_append]; left; left; left; exact List.mem_map.mpr ⟨j,
          List.mem_range.mpr (by omega), rfl⟩
      have hy_in : ∀ j ≤ L, twoSwitchedY n j ∈ cyc := fun j hj => by
        simp only [cyc, List.mem_append]; left; right; exact List.mem_map.mpr ⟨L -
          j, List.mem_range.mpr (by omega), by simp [show L - (L - j) = j by omega]⟩
      have hv_in : ∀ u < n, u ∈ cyc := fun u hu => by
        simp only [cyc, List.mem_append, AidxL, BidxL, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        by_cases h : V.getD u 0 ∈ A
        · exact Or.inl (Or.inl (Or.inr ⟨hu, h⟩))
        exact Or.inr ⟨hu, h⟩
      rcases List.mem_append.mp hd with h | h
      · rcases List.mem_append.mp h with hα | hβ
        · simp only [twoSwitchedEAlpha_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hα
          obtain ⟨j, hj, rfl | rfl | rfl | rfl⟩ :=
            hα <;> exact ⟨by first | exact hx_in _ (by omega) | exact hy_in _ (by omega),
              by first | exact hx_in _ (by omega) | exact hy_in _ (by omega)⟩
        · simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hβ
          obtain ⟨u, hu, rfl | rfl⟩ :=
            hβ <;> exact ⟨by first | exact hx_in _ (by omega) | exact hy_in _ (by omega),
              hv_in u hu⟩
      · simp only [twoSwitchedEOne_eq, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range] at h
        obtain ⟨u, hu, v, ⟨hv, _⟩, rfl⟩ := h; exact ⟨hv_in u hu, hv_in v hv⟩
    intro d hd
    have hc := hin_cyc d hd
    simp only [φ, hc, and_self, ↓reduceDIte]
    have hspec := Classical.choose_spec (hwalk_all d.u d.v hc.1 hc.2)
    exact ⟨hspec.1, ⟨by simp [hspec.2.2.1], le_top, le_top⟩⟩
  · -- Total workload cost `≤ κ`!
    simp only [totalWorkloadCost_eq]
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
    have hφ_spec : ∀ a b, a ∈ cyc → b ∈ cyc →
        (∀ s ∈ φ a b, s.isDynamic = true) ∧
        (φ a b).length =
          min ((cyc.idxOf b + cyc.length - cyc.idxOf a) % cyc.length)
              ((cyc.idxOf a + cyc.length - cyc.idxOf b) % cyc.length) := by
      intro a b ha hb
      simp only [φ, ha, hb, and_self, ↓reduceDIte]
      have hs := Classical.choose_spec (hwalk_all a b ha hb)
      exact ⟨hs.2.1, hs.2.2.2⟩
    obtain ⟨hα_eq, hβ_le⟩ :=
      twoSwitched_forward_alpha_beta_cost (G := G) (A := A) (φ := φ)
        hval hA_len hB_len hcyc_len hcyc_nd hφ_spec
    have hE1_le :=
      twoSwitched_forward_E1_cost (G := G) (A := A) (φ := φ)
        hval hE1_len hA_cut hA_len hB_len hcyc_len hcyc_nd hφ_spec
    dsimp only [κ]; linarith
  · -- Demand amount bound `≤ 24 nH^6`
    intro d hd
    change d.amount ≤ 24 * (nH : ℚ) ^ 6
    have hn_le : (n : ℚ) ≤ (nH : ℚ) := by
      exact_mod_cast (show n ≤ nH by unfold reqN at hnH_ge; omega)
    have hn1 : (1 : ℚ) ≤ (nH : ℚ) := by
      exact_mod_cast (show 1 ≤ nH by unfold reqN at hnH_ge; omega)
    have hpow1 : (1 : ℚ) ≤ (nH : ℚ) ^ 6 := one_le_pow₀ hn1
    have hpow3 : (n : ℚ) ^ 3 ≤ (nH : ℚ) ^ 6 :=
      le_trans (pow_le_pow_left₀ (by positivity) hn_le 3) (pow_le_pow_right₀ hn1 (by omega))
    have hpow6 : (n : ℚ) ^ 6 ≤ (nH : ℚ) ^ 6 := pow_le_pow_left₀ (by positivity) hn_le 6
    rcases List.mem_append.mp hd with h | h
    · rcases List.mem_append.mp h with hα | hβ
      · simp only [twoSwitchedEAlpha_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hα
        obtain ⟨_, _, rfl | rfl | rfl | rfl⟩ := hα <;> dsimp only <;> linarith
      · simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hβ
        obtain ⟨_, _, rfl | rfl⟩ := hβ <;> dsimp only <;> linarith
    · simp only [twoSwitchedEOne_eq, List.mem_flatMap, List.mem_map] at h
      obtain ⟨_, _, _, _, rfl⟩ := h; dsimp only; linarith

end Papers.arxiv_2401_13359
