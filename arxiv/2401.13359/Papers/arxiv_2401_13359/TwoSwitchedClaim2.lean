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

public import Papers.arxiv_2401_13359.TwoSwitchedDist
import Mathlib.Data.List.GetD

/-!
# Proof of Claim 2 for 2-Switched RRP (Theorem 9)

Proves **Claim 2** (`clm:2switchedRRP2`): every `β`-demand flow-path is purely dynamic, and the
dynamic links form two vertex-disjoint paths `pA`, `pB` connecting `{x^+, x^-}` to `{y^+, y^-}`
whose internal vertices cover all of `V`.

## Main results

* `Papers.arxiv_2401_13359.claim_2switchedRRP2`: Claim 2 (`clm:2switchedRRP2`).
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

/-- Unfolds `twoSwitchedReduction H x` in the valid non-trivial case. -/
private theorem twoSwitched_reduction_eq {H : PolyGraphFamily} {x : MinBisectionInstance}
    (hvalid : isValid3RegEven x.graph = true)
    (hk : x.bound < 3 * x.graph.distinctVertices.length / 2) :
    let n := x.graph.distinctVertices.length
    twoSwitchedReduction H x =
      ⟨singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2,
       1 / (6 * (n : ℚ) ^ 2),
       twoSwitchedEAlpha n ++ twoSwitchedEBeta n ++ twoSwitchedEOne x.graph,
       24 * (n : ℚ) ^ 6 + (3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2) +
         ((x.bound : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) + (x.bound : ℚ) / (3 * (n : ℚ) ^ 2))⟩ := by
  dsimp only
  set n := x.graph.distinctVertices.length
  have hnot_bad : (!isValid3RegEven x.graph) = false := by simp [hvalid]
  have hnot_empty : x.graph.vertices.isEmpty = false := by
    have hn2 : 2 ≤ n := by
      simp only [isValid3RegEven_eq, Bool.and_eq_true,
        decide_eq_true_eq] at hvalid; exact hvalid.1.2
    cases hv : x.graph.vertices with
    | nil =>
      have : x.graph.distinctVertices = [] := by unfold Graph.distinctVertices; rw [hv]; rfl
      simp [n, this] at hn2
    | cons _ _ => rfl
  have hk_not : ¬ (3 * n / 2 ≤ x.bound) := by omega
  simp [twoSwitchedReduction_eq, hnot_empty, hnot_bad, hk_not, n]

private lemma ts_isValid3RegEven_dims {G : Graph} (hvalid : isValid3RegEven G = true) :
    let n := G.distinctVertices.length; let L := 3 * n * n
    2 ≤ n ∧ n % 2 = 0 ∧ L = 2 * (L / 2) ∧ 0 < L := by
  have hn2 : 2 ≤ G.distinctVertices.length := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, decide_eq_true_eq] at hvalid; exact hvalid.1.2
  have hnev : G.distinctVertices.length % 2 = 0 := by
    simp only [isValid3RegEven_eq, Bool.and_eq_true, beq_iff_eq] at hvalid; exact hvalid.2
  have hL_ev : 3 * G.distinctVertices.length * G.distinctVertices.length =
      2 * (3 * G.distinctVertices.length * G.distinctVertices.length / 2) := by
    obtain ⟨m, hm⟩ : ∃ m, G.distinctVertices.length = 2 * m :=
      ⟨G.distinctVertices.length / 2, by omega⟩
    rw [hm, show 3 * (2 * m) * (2 * m) = 2 * (6 * m * m) by ring, Nat.mul_div_right _ (by omega)]
  exact ⟨hn2, hnev, hL_ev, by nlinarith⟩

private lemma ts_pathFrom_zero {l : List ℕ} {s : ℕ} (hh : l.head? = some s) (h0 : 0 < l.length) :
    l[0]'h0 = s := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at hh; exact Option.some.inj hh

/-- Dead-end `y_0`-distance lower bound for `claim_2switchedRRP2`. -/
private theorem twoSwitched_dead_y_lb {H : PolyGraphFamily} {σ : WithTop ℕ}
    {x : MinBisectionInstance}
    (hvalid : isValid3RegEven x.graph = true)
    (hk : x.bound < 3 * x.graph.distinctVertices.length / 2)
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    (hN : (twoSwitchedReduction H x).network.IsConfiguration N)
    (hφ : ∀ d ∈ (twoSwitchedReduction H x).demands,
      FlowPath.IsValid (twoSwitchedReduction H x).network N d.u d.v (φ d.u d.v) ∧
      FlowPath.SatisfiesBounds σ ⊤ ⊤ (φ d.u d.v))
    (hcost : totalWorkloadCost (twoSwitchedReduction H x) φ ≤ (twoSwitchedReduction H x).kappa) :
    let n := x.graph.distinctVertices.length
    let L := 3 * n * n
    let halfL := L / 2
    let G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
    let nH := (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length
    let pathFrom := twoSwitchedPathFrom G N n nH
    ∀ sx' ∈ [twoSwitchedX n L, twoSwitchedX n 0],
      twoSwitchedY n L ∉ pathFrom sx' → twoSwitchedY n 0 ∉ pathFrom sx' →
      ∀ u < n, u ∈ pathFrom sx' → halfL + L ≤ (φ (twoSwitchedY n halfL) u).length := by
  dsimp only
  set n := x.graph.distinctVertices.length
  set L := 3 * n * n
  set halfL := L / 2
  have hred := twoSwitched_reduction_eq (H := H) hvalid hk; dsimp only at hred
  obtain ⟨_, hβ_all_dyn, hNrem_symm, _, hNrem_int, _, htrace_head,
    htrace_adj, hpath_nd, hpath_closed, _, _, hpath_same, _, _, _, hxx_not, hyy_not⟩ :=
    twoSwitched_trace_props hvalid hk hN hφ hcost
  rw [hred] at hφ
  set G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
  set nH := (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length
  let isChainEdge (a b : ℕ) : Prop := twoSwitchedIsChainEdge n a b
  let Nrem (a b : ℕ) : Prop := twoSwitchedNrem G N n a b
  let traceNrem : ℕ → ℕ → ℕ → List ℕ := twoSwitchedTraceNrem G N n nH
  let pathFrom (s : ℕ) : List ℕ := twoSwitchedPathFrom G N n nH s
  change ∀ f prev cur, (traceNrem f prev cur).head? = some cur at htrace_head
  change ∀ f prev cur i, i < (traceNrem f prev cur).length - 1 →
    Nrem ((traceNrem f prev cur).getD i 0) ((traceNrem f prev cur).getD (i + 1) 0) at htrace_adj
  change ∀ a b, Nrem a b → Nrem b a at hNrem_symm
  change ∀ a b, Nrem a b →
    ¬∃ j, 0 < j ∧ j < L ∧ (a = twoSwitchedX n j ∨ a = twoSwitchedY n j) at hNrem_int
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    (pathFrom s).Nodup at hpath_nd
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ a b, a ∈ pathFrom s → Nrem a b → b ∈ pathFrom s at hpath_closed
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    t ∈ pathFrom s → ∀ z, z ∈ pathFrom s ↔ z ∈ pathFrom t at hpath_same
  change twoSwitchedX n 0 ∉ pathFrom (twoSwitchedX n L) at hxx_not
  change twoSwitchedY n 0 ∉ pathFrom (twoSwitchedY n L) at hyy_not
  have hpath_zero : ∀ s, ∀ h0 : 0 < (pathFrom s).length, (pathFrom s)[0]'h0 = s :=
    fun s h0 => ts_pathFrom_zero (htrace_head nH s s) h0
  have hpath_adj : ∀ s i, i < (pathFrom s).length - 1 →
      Nrem ((pathFrom s).getD i 0) ((pathFrom s).getD (i + 1) 0) :=
    fun s i hi => htrace_adj nH s s i hi
  obtain ⟨hn2, hnev, hL_ev, hL_pos⟩ := ts_isValid3RegEven_dims hvalid
  change 2 ≤ n at hn2; change n % 2 = 0 at hnev
  change L = 2 * halfL at hL_ev; change 0 < L at hL_pos
  intro sx' hsx' hnyL hny0 u hu hu_in
  change u ∈ pathFrom sx' at hu_in
  -- 1-Lipschitz potential `Ψd`: `0` on `pathFrom sx'`, `L` across `x`-chain, `L + halfL` at `y_0`.
  have hmem : ⟨twoSwitchedY n halfL, u, 6 * (n : ℚ) ^ 3⟩ ∈ twoSwitchedEBeta n := by
    simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false]
    exact ⟨u, hu, Or.inr rfl⟩
  have hval := (hφ _ (List.mem_append_left _ (List.mem_append_right _ hmem))).1
  have hall := hβ_all_dyn _ hmem
  have hsx'_m : sx' ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
    twoSwitchedY n 0] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx' ⊢; tauto
  let Ψd (z : ℕ) : ℕ :=
    if z ∈ pathFrom sx' then 0
    else if ∃ j ≤ L, z = twoSwitchedX n j then
      let j := z - n
      if sx' = twoSwitchedX n L then L - j else j
    else if ∃ j ≤ L, z = twoSwitchedY n j then
      let j := z - (n + L + 1)
      L + min j (L - j)
    else L
  have hstep : ∀ a b, G.HasDynamicLink N a b → Ψd a ≤ Ψd b + 1 := by
    intro a b hab
    by_cases heq : a = b
    · rw [heq]; omega
    by_cases ha : a ∈ pathFrom sx'
    · simp [Ψd, ha]
    by_cases hax : ∃ j ≤ L, a = twoSwitchedX n j
    · obtain ⟨j, hj, rfl⟩ := hax
      simp only [Ψd, ha, ↓reduceIte, show ∃ j' ≤ L, twoSwitchedX n j =
        twoSwitchedX n j' from ⟨j, hj, rfl⟩,
        show twoSwitchedX n j - n = j by simp only [twoSwitchedX_eq]; omega]
      by_cases hb : b ∈ pathFrom sx'
      · have hch : isChainEdge (twoSwitchedX n j) b := by
          by_contra hnc; exact ha (hpath_closed sx' hsx'_m b _ hb (hNrem_symm _ _ ⟨hab, heq,
            hnc⟩))
        have hbs : b = sx' := by
          obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hb
          cases ib with
          | zero =>
            have h0s := hpath_zero sx' (by omega)
            exact hib_eq.symm.trans h0s
          | succ ib' =>
            exfalso
            have hadj := hpath_adj sx' ib' (by omega)
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hib,
              hib_eq] at hadj
            obtain ⟨j', hj', hc⟩ := hch
            rcases hc with ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩
            · by_cases hL : j' + 1 = L
              · have hne_s : sx' ≠ twoSwitchedX n L := fun h => by
                  rw [hL, ← h] at h2
                  have h0s := hpath_zero sx' (by omega)
                  have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (hpath_nd sx'
                    hsx'_m))
                    (a₁ := ⟨0, by omega⟩) (a₂ := ⟨ib' + 1, hib⟩)
                    (h0s.trans (hib_eq.trans h2).symm))
                  dsimp only at this; omega
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx'
                have hsx0 : sx' = twoSwitchedX n 0 := hsx'.resolve_left hne_s
                have hxL_in : twoSwitchedX n L ∈ pathFrom (twoSwitchedX n 0) := by
                  rw [← hsx0, ← hL, ← h2]; exact hb
                exact hxx_not ((hpath_same _ (by simp) _ (by simp) hxL_in _).mp
                  (List.mem_of_head? (htrace_head nH _ _)))
              · exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j' +
                1, by omega, by omega, Or.inl h2⟩
            · by_cases h0 : j' = 0
              · have hne_s : sx' ≠ twoSwitchedX n 0 := fun h => by
                  rw [h0, ← h] at h2
                  have h0s := hpath_zero sx' (by omega)
                  have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (hpath_nd sx'
                    hsx'_m))
                    (a₁ := ⟨0, by omega⟩) (a₂ := ⟨ib' + 1, hib⟩)
                    (h0s.trans (hib_eq.trans h2).symm))
                  dsimp only at this; omega
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx'
                have hsxL : sx' = twoSwitchedX n L := hsx'.resolve_right hne_s
                rw [hsxL, h2, h0] at hb; exact hxx_not hb
              · exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j', by omega, hj', Or.inl h2⟩
            · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
            · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
        obtain ⟨j', hj', hc⟩ := hch; rw [hbs] at hc
        simp only [hb, ↓reduceIte]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx'
        rcases hsx' with rfl | rfl <;> rcases hc with ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
          (split_ifs <;> simp only [twoSwitchedX_eq, twoSwitchedY_eq] at * <;>
            dsimp only [L] at * <;> first | exact absurd trivial ‹¬True› | omega)
      · simp only [hb, ↓reduceIte]
        by_cases hch : isChainEdge (twoSwitchedX n j) b
        · obtain ⟨j', hj', hc⟩ := hch
          rcases hc with ⟨h1, rfl⟩ | ⟨rfl, h1⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
          · have hjj : j = j' := by simp only [twoSwitchedX_eq] at h1; omega
            subst hjj
            simp only [show ∃ j'' ≤ L, twoSwitchedX n (j + 1) =
              twoSwitchedX n j'' from ⟨j + 1, by omega, rfl⟩,
              ↓reduceIte, show twoSwitchedX n (j + 1) - n =
                j + 1 by simp only [twoSwitchedX_eq]; omega]
            split_ifs <;> omega
          · have hjj : j = j' + 1 := by simp only [twoSwitchedX_eq] at h1; omega
            subst hjj
            simp only [show ∃ j'' ≤ L, twoSwitchedX n j' =
              twoSwitchedX n j'' from ⟨j', by omega, rfl⟩,
              ↓reduceIte, show twoSwitchedX n j' - n = j' by simp only [twoSwitchedX_eq]; omega]
            split_ifs <;> omega
          · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
          · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
        · have hj0L : j = 0 ∨ j = L := by
            by_contra h; push Not at h
            exact hNrem_int _ _ ⟨hab, heq, hch⟩ ⟨j, by omega, by omega, Or.inl rfl⟩
          have hΨa : (if sx' = twoSwitchedX n L then L - j else j) = L := by
            have hmem_s : sx' ∈ pathFrom sx' := List.mem_of_head? (htrace_head nH sx' sx')
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx'
            rcases hsx' with rfl | rfl <;> rcases hj0L with rfl | rfl
            · simp
            · exact absurd hmem_s ha
            · exact absurd hmem_s ha
            · simp [show twoSwitchedX n 0 ≠ twoSwitchedX n L by
                simp only [twoSwitchedX_eq]; omega]
          rw [hΨa]
          by_cases hbx : ∃ j' ≤ L, b = twoSwitchedX n j'
          · simp only [hbx, ↓reduceIte]
            obtain ⟨j', hj', rfl⟩ := hbx
            have hj'0L : j' = 0 ∨ j' = L := by
              by_contra h; push Not at h
              exact hNrem_int _ _ (hNrem_symm _ _ ⟨hab, heq, hch⟩)
                ⟨j', by omega, by omega, Or.inl rfl⟩
            have hmem_s : sx' ∈ pathFrom sx' := List.mem_of_head? (htrace_head nH sx' sx')
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx'
            rcases hsx' with rfl | rfl <;> rcases hj'0L with rfl | rfl
            · simp [twoSwitchedX_eq]
            · exact absurd hmem_s hb
            · exact absurd hmem_s hb
            · split_ifs <;> (simp only [twoSwitchedX_eq, L] at *; omega)
          · simp only [hbx, ↓reduceIte]; split_ifs <;> omega
    · by_cases hay : ∃ j ≤ L, a = twoSwitchedY n j
      · obtain ⟨j, hj, rfl⟩ := hay
        have hby_not : b ∉ pathFrom sx' := by
          intro hb
          have hch : isChainEdge (twoSwitchedY n j) b := by
            by_contra hnc; exact ha (hpath_closed sx' hsx'_m b _ hb (hNrem_symm _ _ ⟨hab, heq,
              hnc⟩))
          obtain ⟨j', hj', hc⟩ := hch
          rcases hc with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, rfl⟩ | ⟨rfl, h1⟩
          · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
          · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
          · by_cases hL : j' + 1 = L
            · rw [hL] at hb; exact hnyL hb
            · obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hb
              cases ib with
              | zero =>
                have h0s := hpath_zero sx' (by omega)
                rw [h0s] at hib_eq; simp only [List.mem_cons, List.not_mem_nil,
                  or_false] at hsx'
                rcases hsx' with rfl | rfl <;> simp only [twoSwitchedX_eq,
                  twoSwitchedY_eq] at hib_eq <;>
                  omega
              | succ ib' =>
                have hadj := hpath_adj sx' ib' (by omega)
                rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hib,
                  hib_eq] at hadj
                exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j' +
                  1, by omega, by omega, Or.inr rfl⟩
          · by_cases h0 : j' = 0
            · rw [h0] at hb; exact hny0 hb
            · obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hb
              cases ib with
              | zero =>
                have h0s := hpath_zero sx' (by omega)
                rw [h0s] at hib_eq; simp only [List.mem_cons, List.not_mem_nil,
                  or_false] at hsx'
                rcases hsx' with rfl | rfl <;> simp only [twoSwitchedX_eq,
                  twoSwitchedY_eq] at hib_eq <;>
                  omega
              | succ ib' =>
                have hadj := hpath_adj sx' ib' (by omega)
                rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hib,
                  hib_eq] at hadj
                exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j', by omega, by omega, Or.inr rfl⟩
        simp only [Ψd, ha, hax, hby_not, ↓reduceIte,
          show ∃ j' ≤ L, twoSwitchedY n j = twoSwitchedY n j' from ⟨j, hj, rfl⟩,
          show twoSwitchedY n j - (n + L + 1) = j by simp only [twoSwitchedY_eq]; omega]
        by_cases hch : isChainEdge (twoSwitchedY n j) b
        · obtain ⟨j', hj', hc⟩ := hch
          rcases hc with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, rfl⟩ | ⟨rfl, h1⟩
          · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
          · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
          · have hjj : j = j' := by simp only [twoSwitchedY_eq] at h1; omega
            subst hjj
            have hbx : ¬ ∃ j'' ≤ L, twoSwitchedY n (j + 1) = twoSwitchedX n j'' := by
              rintro ⟨_, _, h⟩; simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h; omega
            simp only [hbx, show ∃ j'' ≤ L, twoSwitchedY n (j + 1) =
              twoSwitchedY n j'' from ⟨j + 1, by omega, rfl⟩,
              ↓reduceIte, show twoSwitchedY n (j + 1) - (n + L + 1) =
                j + 1 by simp only [twoSwitchedY_eq]; omega]; omega
          · have hjj : j = j' + 1 := by simp only [twoSwitchedY_eq] at h1; omega
            subst hjj
            have hbx : ¬ ∃ j'' ≤ L, twoSwitchedY n j' = twoSwitchedX n j'' := by
              rintro ⟨_, _, h⟩; simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h; omega
            simp only [hbx, show ∃ j'' ≤ L, twoSwitchedY n j' =
              twoSwitchedY n j'' from ⟨j', by omega, rfl⟩,
              ↓reduceIte, show twoSwitchedY n j' - (n + L + 1) =
                j' by simp only [twoSwitchedY_eq]; omega]; omega
        · have hj0L : j = 0 ∨ j = L := by
            by_contra h; push Not at h; exact hNrem_int _ _ ⟨hab, heq, hch⟩ ⟨j, by omega,
              by omega, Or.inr rfl⟩
          have hL0 : L + min j (L - j) = L := by rcases hj0L with rfl | rfl <;> simp
          rw [hL0]
          by_cases hbx : ∃ j' ≤ L, b = twoSwitchedX n j'
          · simp only [hbx, ↓reduceIte]
            obtain ⟨j', hj', rfl⟩ := hbx
            have hj'0L : j' = 0 ∨ j' = L := by
              by_contra h; push Not at h
              exact hNrem_int _ _ (hNrem_symm _ _ ⟨hab, heq, hch⟩)
                ⟨j', by omega, by omega, Or.inl rfl⟩
            have hmem_s : sx' ∈ pathFrom sx' := List.mem_of_head? (htrace_head nH sx' sx')
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx'
            rcases hsx' with rfl | rfl <;> rcases hj'0L with rfl | rfl
            · simp [twoSwitchedX_eq]
            · exact absurd hmem_s hby_not
            · exact absurd hmem_s hby_not
            · split_ifs <;> (simp only [twoSwitchedX_eq, L] at *; omega)
          · simp only [hbx, ↓reduceIte]; split_ifs <;> omega
      · simp only [Ψd, ha, hax, hay, ↓reduceIte]
        have hnot_ch : ¬ isChainEdge a b := by
          rintro ⟨j, hj, ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
          · exact hax ⟨j, by omega, rfl⟩
          · exact hax ⟨j + 1, by omega, rfl⟩
          · exact hay ⟨j, by omega, rfl⟩
          · exact hay ⟨j + 1, by omega, rfl⟩
        have hb_not : b ∉ pathFrom sx' :=
          fun hb => ha (hpath_closed sx' hsx'_m b a hb (hNrem_symm _ _ ⟨hab, heq, hnot_ch⟩))
        simp only [hb_not, ↓reduceIte]
        by_cases hbx : ∃ j' ≤ L, b = twoSwitchedX n j'
        · simp only [hbx, ↓reduceIte]
          obtain ⟨j', hj', rfl⟩ := hbx
          have hj'0L : j' = 0 ∨ j' = L := by
            by_contra h; push Not at h
            exact hNrem_int _ _ (hNrem_symm _ _ ⟨hab, heq, hnot_ch⟩)
              ⟨j', by omega, by omega, Or.inl rfl⟩
          have hmem_s : sx' ∈ pathFrom sx' := List.mem_of_head? (htrace_head nH sx' sx')
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx'
          rcases hsx' with rfl | rfl <;> rcases hj'0L with rfl | rfl
          · simp [twoSwitchedX_eq]
          · exact absurd hmem_s hb_not
          · exact absurd hmem_s hb_not
          · split_ifs <;> (simp only [twoSwitchedX_eq, L] at *; omega)
        · simp only [hbx, ↓reduceIte]; split_ifs <;> omega
  have hwalk : ∀ cur (w : List AugmentedStep), FlowPath.IsValid G N cur u w →
      (∀ s ∈ w, s.isDynamic = true) → Ψd cur ≤ Ψd u + w.length := by
    intro cur w; induction w generalizing cur with
    | nil => intro hw _; simp only [FlowPath.isValid_nil] at hw; subst hw; simp
    | cons s rs ih =>
      intro hw hd; have hs := hd s List.mem_cons_self
      simp only [FlowPath.isValid_cons, hs, ↓reduceIte] at hw
      have := hstep cur s.next hw.1; have :=
        ih s.next hw.2 (fun z hz => hd z (List.mem_cons_of_mem _ hz))
      simp only [List.length_cons]; omega
  have hres := hwalk _ _ hval hall
  have hΨu : Ψd u = 0 := by simp [Ψd, hu_in]
  have hy0_not : twoSwitchedY n halfL ∉ pathFrom sx' := by
    intro hmem; obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem
    cases i with
    | zero =>
      have h0s := hpath_zero sx' (by omega)
      rw [h0s] at hi_eq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsx'
      rcases hsx' with rfl | rfl <;> simp only [twoSwitchedX_eq, twoSwitchedY_eq] at hi_eq <;> omega
    | succ i' =>
      have hadj := hpath_adj sx' i' (by omega)
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi, hi_eq] at hadj
      exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨halfL, by omega, by omega, Or.inr rfl⟩
  have hΨy0 : Ψd (twoSwitchedY n halfL) = L + halfL := by
    have hnx : ¬ ∃ j ≤ L, twoSwitchedY n halfL = twoSwitchedX n j := by
      rintro ⟨_, _, h⟩; simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h; omega
    simp [Ψd, hy0_not, hnx, show ∃ j ≤ L, twoSwitchedY n halfL =
      twoSwitchedY n j from ⟨halfL, by omega, rfl⟩,
      show twoSwitchedY n halfL - (n + L + 1) = halfL by simp only [twoSwitchedY_eq]; omega]; omega
  dsimp only at hres; rw [hΨu, hΨy0, zero_add] at hres; omega

/-- Dead-end `x_0`-distance lower bound for `claim_2switchedRRP2`. -/
private theorem twoSwitched_dead_x_lb {H : PolyGraphFamily} {σ : WithTop ℕ}
    {x : MinBisectionInstance}
    (hvalid : isValid3RegEven x.graph = true)
    (hk : x.bound < 3 * x.graph.distinctVertices.length / 2)
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    (hN : (twoSwitchedReduction H x).network.IsConfiguration N)
    (hφ : ∀ d ∈ (twoSwitchedReduction H x).demands,
      FlowPath.IsValid (twoSwitchedReduction H x).network N d.u d.v (φ d.u d.v) ∧
      FlowPath.SatisfiesBounds σ ⊤ ⊤ (φ d.u d.v))
    (hcost : totalWorkloadCost (twoSwitchedReduction H x) φ ≤ (twoSwitchedReduction H x).kappa) :
    let n := x.graph.distinctVertices.length
    let L := 3 * n * n
    let halfL := L / 2
    let G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
    let nH := (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length
    let pathFrom := twoSwitchedPathFrom G N n nH
    ∀ sy' ∈ [twoSwitchedY n L, twoSwitchedY n 0],
      twoSwitchedX n L ∉ pathFrom sy' → twoSwitchedX n 0 ∉ pathFrom sy' →
      ∀ u < n, u ∈ pathFrom sy' → halfL + L ≤ (φ (twoSwitchedX n halfL) u).length := by
  dsimp only
  set n := x.graph.distinctVertices.length
  set L := 3 * n * n
  set halfL := L / 2
  have hred := twoSwitched_reduction_eq (H := H) hvalid hk; dsimp only at hred
  obtain ⟨_, hβ_all_dyn, hNrem_symm, _, hNrem_int, _, htrace_head,
    htrace_adj, hpath_nd, hpath_closed, _, _, hpath_same, _, _, _, hxx_not, hyy_not⟩ :=
    twoSwitched_trace_props hvalid hk hN hφ hcost
  rw [hred] at hφ
  set G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
  set nH := (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length
  let isChainEdge (a b : ℕ) : Prop := twoSwitchedIsChainEdge n a b
  let Nrem (a b : ℕ) : Prop := twoSwitchedNrem G N n a b
  let traceNrem : ℕ → ℕ → ℕ → List ℕ := twoSwitchedTraceNrem G N n nH
  let pathFrom (s : ℕ) : List ℕ := twoSwitchedPathFrom G N n nH s
  change ∀ f prev cur, (traceNrem f prev cur).head? = some cur at htrace_head
  change ∀ f prev cur i, i < (traceNrem f prev cur).length - 1 →
    Nrem ((traceNrem f prev cur).getD i 0) ((traceNrem f prev cur).getD (i + 1) 0) at htrace_adj
  change ∀ a b, Nrem a b → Nrem b a at hNrem_symm
  change ∀ a b, Nrem a b →
    ¬∃ j, 0 < j ∧ j < L ∧ (a = twoSwitchedX n j ∨ a = twoSwitchedY n j) at hNrem_int
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    (pathFrom s).Nodup at hpath_nd
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ a b, a ∈ pathFrom s → Nrem a b → b ∈ pathFrom s at hpath_closed
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    t ∈ pathFrom s → ∀ z, z ∈ pathFrom s ↔ z ∈ pathFrom t at hpath_same
  change twoSwitchedX n 0 ∉ pathFrom (twoSwitchedX n L) at hxx_not
  change twoSwitchedY n 0 ∉ pathFrom (twoSwitchedY n L) at hyy_not
  have hpath_zero : ∀ s, ∀ h0 : 0 < (pathFrom s).length, (pathFrom s)[0]'h0 = s :=
    fun s h0 => ts_pathFrom_zero (htrace_head nH s s) h0
  have hpath_adj : ∀ s i, i < (pathFrom s).length - 1 →
      Nrem ((pathFrom s).getD i 0) ((pathFrom s).getD (i + 1) 0) :=
    fun s i hi => htrace_adj nH s s i hi
  obtain ⟨hn2, hnev, hL_ev, hL_pos⟩ := ts_isValid3RegEven_dims hvalid
  change 2 ≤ n at hn2; change n % 2 = 0 at hnev
  change L = 2 * halfL at hL_ev; change 0 < L at hL_pos
  intro sy' hsy' hnxL hnx0 u hu hu_in
  change u ∈ pathFrom sy' at hu_in
  have hmem : ⟨twoSwitchedX n halfL, u, 6 * (n : ℚ) ^ 3⟩ ∈ twoSwitchedEBeta n := by
    simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false]
    exact ⟨u, hu, Or.inl rfl⟩
  have hval := (hφ _ (List.mem_append_left _ (List.mem_append_right _ hmem))).1
  have hall := hβ_all_dyn _ hmem
  have hsy'_m : sy' ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
    twoSwitchedY n 0] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy' ⊢; tauto
  let Ψd (z : ℕ) : ℕ :=
    if z ∈ pathFrom sy' then 0
    else if ∃ j ≤ L, z = twoSwitchedY n j then
      let j := z - (n + L + 1)
      if sy' = twoSwitchedY n L then L - j else j
    else if ∃ j ≤ L, z = twoSwitchedX n j then
      let j := z - n
      L + min j (L - j)
    else L
  have hstep : ∀ a b, G.HasDynamicLink N a b → Ψd a ≤ Ψd b + 1 := by
    intro a b hab
    by_cases heq : a = b
    · rw [heq]; omega
    by_cases ha : a ∈ pathFrom sy'
    · simp [Ψd, ha]
    by_cases hay : ∃ j ≤ L, a = twoSwitchedY n j
    · obtain ⟨j, hj, rfl⟩ := hay
      simp only [Ψd, ha, ↓reduceIte, show ∃ j' ≤ L, twoSwitchedY n j =
        twoSwitchedY n j' from ⟨j, hj, rfl⟩,
        show twoSwitchedY n j - (n + L + 1) = j by simp only [twoSwitchedY_eq]; omega]
      by_cases hb : b ∈ pathFrom sy'
      · have hch : isChainEdge (twoSwitchedY n j) b := by
          by_contra hnc; exact ha (hpath_closed sy' hsy'_m b _ hb (hNrem_symm _ _ ⟨hab, heq,
            hnc⟩))
        have hbs : b = sy' := by
          obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hb
          cases ib with
          | zero =>
            have h0s := hpath_zero sy' (by omega)
            exact hib_eq.symm.trans h0s
          | succ ib' =>
            exfalso
            have hadj := hpath_adj sy' ib' (by omega)
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hib,
              hib_eq] at hadj
            obtain ⟨j', hj', hc⟩ := hch
            rcases hc with ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩
            · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
            · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
            · by_cases hL : j' + 1 = L
              · have hne_s : sy' ≠ twoSwitchedY n L := fun h => by
                  rw [hL, ← h] at h2
                  have h0s := hpath_zero sy' (by omega)
                  have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (hpath_nd sy'
                    hsy'_m))
                    (a₁ := ⟨0, by omega⟩) (a₂ := ⟨ib' + 1, hib⟩)
                    (h0s.trans (hib_eq.trans h2).symm))
                  dsimp only at this; omega
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy'
                have hsy0 : sy' = twoSwitchedY n 0 := hsy'.resolve_left hne_s
                have hyL_in : twoSwitchedY n L ∈ pathFrom (twoSwitchedY n 0) := by
                  rw [← hsy0, ← hL, ← h2]; exact hb
                exact hyy_not ((hpath_same _ (by simp) _ (by simp) hyL_in _).mp
                  (List.mem_of_head? (htrace_head nH _ _)))
              · exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j' +
                1, by omega, by omega, Or.inr h2⟩
            · by_cases h0 : j' = 0
              · have hne_s : sy' ≠ twoSwitchedY n 0 := fun h => by
                  rw [h0, ← h] at h2
                  have h0s := hpath_zero sy' (by omega)
                  have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (hpath_nd sy'
                    hsy'_m))
                    (a₁ := ⟨0, by omega⟩) (a₂ := ⟨ib' + 1, hib⟩)
                    (h0s.trans (hib_eq.trans h2).symm))
                  dsimp only at this; omega
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy'
                have hsyL : sy' = twoSwitchedY n L := hsy'.resolve_right hne_s
                rw [hsyL, h2, h0] at hb; exact hyy_not hb
              · exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j', by omega, hj', Or.inr h2⟩
        obtain ⟨j', hj', hc⟩ := hch; rw [hbs] at hc
        simp only [hb, ↓reduceIte]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy'
        rcases hsy' with rfl | rfl <;> rcases hc with ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
          (split_ifs <;> simp only [twoSwitchedX_eq, twoSwitchedY_eq] at * <;>
            dsimp only [L] at * <;> first | exact absurd trivial ‹¬True› | omega)
      · simp only [hb, ↓reduceIte]
        by_cases hch : isChainEdge (twoSwitchedY n j) b
        · obtain ⟨j', hj', hc⟩ := hch
          rcases hc with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, rfl⟩ | ⟨rfl, h1⟩
          · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
          · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
          · have hjj : j = j' := by simp only [twoSwitchedY_eq] at h1; omega
            subst hjj
            simp only [show ∃ j'' ≤ L, twoSwitchedY n (j + 1) =
              twoSwitchedY n j'' from ⟨j + 1, by omega, rfl⟩,
              ↓reduceIte, show twoSwitchedY n (j + 1) - (n + L + 1) =
                j + 1 by simp only [twoSwitchedY_eq]; omega]
            split_ifs <;> omega
          · have hjj : j = j' + 1 := by simp only [twoSwitchedY_eq] at h1; omega
            subst hjj
            simp only [show ∃ j'' ≤ L, twoSwitchedY n j' =
              twoSwitchedY n j'' from ⟨j', by omega, rfl⟩,
              ↓reduceIte, show twoSwitchedY n j' - (n + L + 1) =
                j' by simp only [twoSwitchedY_eq]; omega]
            split_ifs <;> omega
        · have hj0L : j = 0 ∨ j = L := by
            by_contra h; push Not at h
            exact hNrem_int _ _ ⟨hab, heq, hch⟩ ⟨j, by omega, by omega, Or.inr rfl⟩
          have hΨa : (if sy' = twoSwitchedY n L then L - j else j) = L := by
            have hmem_s : sy' ∈ pathFrom sy' := List.mem_of_head? (htrace_head nH sy' sy')
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy'
            rcases hsy' with rfl | rfl <;> rcases hj0L with rfl | rfl
            · simp
            · exact absurd hmem_s ha
            · exact absurd hmem_s ha
            · simp [show twoSwitchedY n 0 ≠ twoSwitchedY n L by
                simp only [twoSwitchedY_eq]; omega]
          rw [hΨa]
          by_cases hby : ∃ j' ≤ L, b = twoSwitchedY n j'
          · simp only [hby, ↓reduceIte]
            obtain ⟨j', hj', rfl⟩ := hby
            have hj'0L : j' = 0 ∨ j' = L := by
              by_contra h; push Not at h
              exact hNrem_int _ _ (hNrem_symm _ _ ⟨hab, heq, hch⟩)
                ⟨j', by omega, by omega, Or.inr rfl⟩
            have hmem_s : sy' ∈ pathFrom sy' := List.mem_of_head? (htrace_head nH sy' sy')
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy'
            rcases hsy' with rfl | rfl <;> rcases hj'0L with rfl | rfl
            · split_ifs <;> simp only [twoSwitchedY_eq] at * <;> dsimp only [L] at * <;>
                first | exact absurd trivial ‹¬True› | omega
            · exact absurd hmem_s hb
            · exact absurd hmem_s hb
            · split_ifs <;> simp only [twoSwitchedY_eq] at * <;> dsimp only [L] at * <;> omega
          · simp only [hby, ↓reduceIte]; split_ifs <;> omega
    · by_cases hax : ∃ j ≤ L, a = twoSwitchedX n j
      · obtain ⟨j, hj, rfl⟩ := hax
        have hbx_not : b ∉ pathFrom sy' := by
          intro hb
          have hch : isChainEdge (twoSwitchedX n j) b := by
            by_contra hnc; exact ha (hpath_closed sy' hsy'_m b _ hb (hNrem_symm _ _ ⟨hab, heq,
              hnc⟩))
          obtain ⟨j', hj', hc⟩ := hch
          rcases hc with ⟨h1, rfl⟩ | ⟨rfl, h1⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
          · by_cases hL : j' + 1 = L
            · rw [hL] at hb; exact hnxL hb
            · obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hb
              cases ib with
              | zero =>
                have h0s := hpath_zero sy' (by omega)
                rw [h0s] at hib_eq; simp only [List.mem_cons, List.not_mem_nil,
                  or_false] at hsy'
                rcases hsy' with rfl | rfl <;> simp only [twoSwitchedX_eq,
                  twoSwitchedY_eq] at hib_eq <;>
                  omega
              | succ ib' =>
                have hadj := hpath_adj sy' ib' (by omega)
                rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hib,
                  hib_eq] at hadj
                exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j' +
                  1, by omega, by omega, Or.inl rfl⟩
          · by_cases h0 : j' = 0
            · rw [h0] at hb; exact hnx0 hb
            · obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hb
              cases ib with
              | zero =>
                have h0s := hpath_zero sy' (by omega)
                rw [h0s] at hib_eq; simp only [List.mem_cons, List.not_mem_nil,
                  or_false] at hsy'
                rcases hsy' with rfl | rfl <;> simp only [twoSwitchedX_eq,
                  twoSwitchedY_eq] at hib_eq <;>
                  omega
              | succ ib' =>
                have hadj := hpath_adj sy' ib' (by omega)
                rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hib,
                  hib_eq] at hadj
                exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨j', by omega, by omega, Or.inl rfl⟩
          · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
          · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
        simp only [Ψd, ha, hay, hbx_not, ↓reduceIte,
          show ∃ j' ≤ L, twoSwitchedX n j = twoSwitchedX n j' from ⟨j, hj, rfl⟩,
          show twoSwitchedX n j - n = j by simp only [twoSwitchedX_eq]; omega]
        by_cases hch : isChainEdge (twoSwitchedX n j) b
        · obtain ⟨j', hj', hc⟩ := hch
          rcases hc with ⟨h1, rfl⟩ | ⟨rfl, h1⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
          · have hjj : j = j' := by simp only [twoSwitchedX_eq] at h1; omega
            subst hjj
            have hby : ¬ ∃ j'' ≤ L, twoSwitchedX n (j + 1) = twoSwitchedY n j'' := by
              rintro ⟨_, _, h⟩; simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h; omega
            simp only [hby, show ∃ j'' ≤ L, twoSwitchedX n (j + 1) =
              twoSwitchedX n j'' from ⟨j + 1, by omega, rfl⟩,
              ↓reduceIte, show twoSwitchedX n (j + 1) - n =
                j + 1 by simp only [twoSwitchedX_eq]; omega]; omega
          · have hjj : j = j' + 1 := by simp only [twoSwitchedX_eq] at h1; omega
            subst hjj
            have hby : ¬ ∃ j'' ≤ L, twoSwitchedX n j' = twoSwitchedY n j'' := by
              rintro ⟨_, _, h⟩; simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h; omega
            simp only [hby, show ∃ j'' ≤ L, twoSwitchedX n j' =
              twoSwitchedX n j'' from ⟨j', by omega, rfl⟩,
              ↓reduceIte, show twoSwitchedX n j' - n =
                j' by simp only [twoSwitchedX_eq]; omega]; omega
          · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
          · simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h1; omega
        · have hj0L : j = 0 ∨ j = L := by
            by_contra h; push Not at h
            exact hNrem_int _ _ ⟨hab, heq, hch⟩ ⟨j, by omega, by omega, Or.inl rfl⟩
          have hL0 : L + min j (L - j) = L := by rcases hj0L with rfl | rfl <;> simp
          rw [hL0]
          by_cases hby : ∃ j' ≤ L, b = twoSwitchedY n j'
          · simp only [hby, ↓reduceIte]
            obtain ⟨j', hj', rfl⟩ := hby
            have hj'0L : j' = 0 ∨ j' = L := by
              by_contra h; push Not at h
              exact hNrem_int _ _ (hNrem_symm _ _ ⟨hab, heq, hch⟩)
                ⟨j', by omega, by omega, Or.inr rfl⟩
            have hmem_s : sy' ∈ pathFrom sy' := List.mem_of_head? (htrace_head nH sy' sy')
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy'
            rcases hsy' with rfl | rfl <;> rcases hj'0L with rfl | rfl
            · split_ifs <;> simp only [twoSwitchedY_eq] at * <;> dsimp only [L] at * <;>
                first | exact absurd trivial ‹¬True› | omega
            · exact absurd hmem_s hbx_not
            · exact absurd hmem_s hbx_not
            · split_ifs <;> simp only [twoSwitchedY_eq] at * <;> dsimp only [L] at * <;> omega
          · simp only [hby, ↓reduceIte]; split_ifs <;> omega
      · simp only [Ψd, ha, hay, hax, ↓reduceIte]
        have hnot_ch : ¬ isChainEdge a b := by
          rintro ⟨j, hj, ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
          · exact hax ⟨j, by omega, rfl⟩
          · exact hax ⟨j + 1, by omega, rfl⟩
          · exact hay ⟨j, by omega, rfl⟩
          · exact hay ⟨j + 1, by omega, rfl⟩
        have hb_not : b ∉ pathFrom sy' :=
          fun hb => ha (hpath_closed sy' hsy'_m b a hb (hNrem_symm _ _ ⟨hab, heq, hnot_ch⟩))
        simp only [hb_not, ↓reduceIte]
        by_cases hby : ∃ j' ≤ L, b = twoSwitchedY n j'
        · simp only [hby, ↓reduceIte]
          obtain ⟨j', hj', rfl⟩ := hby
          have hj'0L : j' = 0 ∨ j' = L := by
            by_contra h; push Not at h
            exact hNrem_int _ _ (hNrem_symm _ _ ⟨hab, heq, hnot_ch⟩)
              ⟨j', by omega, by omega, Or.inr rfl⟩
          have hmem_s : sy' ∈ pathFrom sy' := List.mem_of_head? (htrace_head nH sy' sy')
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy'
          rcases hsy' with rfl | rfl <;> rcases hj'0L with rfl | rfl
          · split_ifs <;> simp only [twoSwitchedY_eq] at * <;> dsimp only [L] at * <;>
              first | exact absurd trivial ‹¬True› | omega
          · exact absurd hmem_s hb_not
          · exact absurd hmem_s hb_not
          · split_ifs <;> simp only [twoSwitchedY_eq] at * <;> dsimp only [L] at * <;> omega
        · simp only [hby, ↓reduceIte]; split_ifs <;> omega
  have hwalk : ∀ cur (w : List AugmentedStep), FlowPath.IsValid G N cur u w →
      (∀ s ∈ w, s.isDynamic = true) → Ψd cur ≤ Ψd u + w.length := by
    intro cur w; induction w generalizing cur with
    | nil => intro hw _; simp only [FlowPath.isValid_nil] at hw; subst hw; simp
    | cons s rs ih =>
      intro hw hd; have hs := hd s List.mem_cons_self
      simp only [FlowPath.isValid_cons, hs, ↓reduceIte] at hw
      have := hstep cur s.next hw.1; have :=
        ih s.next hw.2 (fun z hz => hd z (List.mem_cons_of_mem _ hz))
      simp only [List.length_cons]; omega
  have hres := hwalk _ _ hval hall
  have hΨu : Ψd u = 0 := by simp [Ψd, hu_in]
  have hx0_not : twoSwitchedX n halfL ∉ pathFrom sy' := by
    intro hmem; obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem
    cases i with
    | zero =>
      have h0s := hpath_zero sy' (by omega)
      rw [h0s] at hi_eq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy'
      rcases hsy' with rfl | rfl <;> simp only [twoSwitchedX_eq, twoSwitchedY_eq] at hi_eq <;> omega
    | succ i' =>
      have hadj := hpath_adj sy' i' (by omega)
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi, hi_eq] at hadj
      exact hNrem_int _ _ (hNrem_symm _ _ hadj) ⟨halfL, by omega, by omega, Or.inl rfl⟩
  have hΨx0 : Ψd (twoSwitchedX n halfL) = L + halfL := by
    have hny : ¬ ∃ j ≤ L, twoSwitchedX n halfL = twoSwitchedY n j := by
      rintro ⟨_, _, h⟩; simp only [twoSwitchedX_eq, twoSwitchedY_eq] at h; omega
    simp [Ψd, hx0_not, hny, show ∃ j ≤ L, twoSwitchedX n halfL =
      twoSwitchedX n j from ⟨halfL, by omega, rfl⟩,
      show twoSwitchedX n halfL - n = halfL by simp only [twoSwitchedX_eq]; omega]; omega
  dsimp only at hres; rw [hΨu, hΨx0, zero_add] at hres; omega

/-- Index-sum lower bound for `V1` along a dynamic `Nrem`-path. -/
private theorem twoSwitched_v1_idx_sum {n : ℕ} {pathFrom : ℕ → List ℕ}
    (hn2 : 2 ≤ n) (hpath_zero : ∀ s, ∀ h0 : 0 < (pathFrom s).length, (pathFrom s)[0]'h0 = s)
    {s : ℕ} (hs : s ∈ [twoSwitchedX n (3 * n * n), twoSwitchedX n 0,
      twoSwitchedY n (3 * n * n), twoSwitchedY n 0])
    (S : Finset ℕ) (hS : ∀ u ∈ S, u < n ∧ u ∈ pathFrom s) :
    S.card * (S.card + 1) / 2 ≤ ∑ u ∈ S, min ((pathFrom s).idxOf u) (3 * n * n) := by
  set L := 3 * n * n
  have hL_pos : 0 < L := by dsimp [L]; nlinarith
  have hpos : ∀ u ∈ S, 1 ≤ min ((pathFrom s).idxOf u) L := fun u hu => by
    have hlt := List.idxOf_lt_length_of_mem (hS u hu).2
    have h0 : 1 ≤ (pathFrom s).idxOf u := by
      by_contra h0; push Not at h0; have : (pathFrom s).idxOf u = 0 := by omega
      have hget := List.getElem_idxOf hlt
      have h0s := hpath_zero s (by omega)
      have h0_eq : (pathFrom s)[0]'(by omega) = u := by convert hget using 2; exact this.symm
      rw [h0s] at h0_eq; have hun := (hS u hu).1; rw [← h0_eq] at hun
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with h | h | h | h <;>
        (rw [h] at hun; simp only [twoSwitchedX_eq, twoSwitchedY_eq] at hun; omega)
    omega
  let S1 := S.filter fun u => (pathFrom s).idxOf u < L
  let S2 := S.filter fun u => ¬ (pathFrom s).idxOf u < L
  have hS1_sum : S1.card * (S1.card + 1) ≤ 2 * ∑ u ∈ S1, min ((pathFrom s).idxOf u) L := by
    have hinj : Set.InjOn (fun u => min ((pathFrom s).idxOf u) L) ↑S1 :=
      fun u1 hu1 u2 hu2 h => by
      have hu1' := Finset.mem_coe.mp hu1; have hu2' := Finset.mem_coe.mp hu2
      have h1 := (Finset.mem_filter.mp hu1').2; have h2 := (Finset.mem_filter.mp hu2').2
      dsimp only at h; rw [min_eq_left (le_of_lt h1), min_eq_left (le_of_lt h2)] at h
      exact (List.idxOf_inj (hS u1 (Finset.mem_filter.mp hu1').1).2).mp h
    have h2 : ∀ (m : ℕ) (U : Finset ℕ), U.card = m → (∀ x ∈ U, 1 ≤ x) →
      m * (m + 1) ≤ 2 * ∑ x ∈ U, x := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        intro U hU hgeU; have hneU : U.Nonempty := Finset.card_pos.mp (by omega)
        set M := U.max' hneU; have hM_mem := Finset.max'_mem U hneU
        have hM_ge : m + 1 ≤ M := by
          have := Finset.card_le_card (show U ⊆ Finset.Icc 1 M from fun x hx =>
            Finset.mem_Icc.mpr ⟨hgeU x hx, Finset.le_max' U x hx⟩)
          rw [Nat.card_Icc] at this; omega
        have := ihm (U.erase M)
          (by rw [Finset.card_erase_of_mem hM_mem, hU]; omega)
          (fun x hx => hgeU x (Finset.mem_of_mem_erase hx))
        have hsum_eq :=
          Finset.add_sum_erase U id hM_mem; dsimp only [id] at hsum_eq; nlinarith
    have hsum_img : ∑ u ∈ S1, min ((pathFrom s).idxOf u) L =
        ∑ x ∈ S1.image (fun u => min ((pathFrom s).idxOf u) L), x :=
      (Finset.sum_image (f := id) hinj).symm
    rw [hsum_img]
    have := h2 S1.card (S1.image fun u => min ((pathFrom s).idxOf u) L)
      (Finset.card_image_of_injOn hinj)
      (fun x hx => by obtain ⟨u, hu, rfl⟩ :=
        Finset.mem_image.mp hx; exact hpos u (Finset.mem_filter.mp hu).1)
    exact this
  have hS2_sum : S2.card * L ≤ ∑ u ∈ S2, min ((pathFrom s).idxOf u) L := by
    calc S2.card * L = ∑ _ ∈ S2, L := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ S2, min ((pathFrom s).idxOf u) L := Finset.sum_le_sum fun u hu => by
        have hge : L ≤ (pathFrom s).idxOf u := by have := (Finset.mem_filter.mp hu).2; omega
        rw [min_eq_right hge]
  have hcard_S : S1.card + S2.card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have hsum_S : ∑ u ∈ S1, min ((pathFrom s).idxOf u) L +
    ∑ u ∈ S2, min ((pathFrom s).idxOf u) L =
      ∑ u ∈ S, min ((pathFrom s).idxOf u) L := Finset.sum_filter_add_sum_filter_not _ _ _
  have hS_le_L : S.card ≤ L := by
    have : S.card ≤ n := by
      have := Finset.card_le_card (show S ⊆ Finset.range n from fun u hu =>
        Finset.mem_range.mpr (hS u hu).1)
      simpa using this
    dsimp [L]; nlinarith
  have h2S : S.card * (S.card + 1) ≤ 2 * ∑ u ∈ S, min ((pathFrom s).idxOf u) L := by
    by_cases hS2 : S2.card = 0
    · have : S1.card = S.card := by omega
      rw [this] at hS1_sum; omega
    · have hS2_pos : 1 ≤ S2.card := by omega
      have hmul_S : S2.card * S.card ≤ S2.card * L := Nat.mul_le_mul_left _ hS_le_L
      nlinarith
  omega

/-- Final rational-arithmetic contradiction in `twoSwitched_both_bridge`. -/
private theorem twoSwitched_bridge_contra {n k m_sum : ℕ} {α_sum β_sum e1_sum : ℚ}
    (hn2 : 2 ≤ n) (hnev : n % 2 = 0) (hk : k < 3 * n / 2)
    (hsum_all : n * (3 * n * n) + n * n / 2 + n + 2 ≤ m_sum)
    (hcost : α_sum + β_sum + e1_sum ≤
      24 * (n : ℚ) ^ 6 + (3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2) +
        ((k : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) + (k : ℚ) / (3 * (n : ℚ) ^ 2)))
    (hα : α_sum = 24 * (n : ℚ) ^ 6) (hβ : β_sum = (n : ℚ) * (m_sum : ℚ)) (he1 : 0 ≤ e1_sum) :
    False := by
  set L := 3 * n * n
  have hmul_q : 3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2 + 2 * (n : ℚ) ≤
      (n : ℚ) * (m_sum : ℚ) := by
    have hL_q : (L : ℚ) = 3 * (n : ℚ) ^ 2 := by dsimp [L]; push_cast; ring
    have hnn_q : ((n * n / 2 : ℕ) : ℚ) = (n : ℚ) ^ 2 / 2 := by
      have hev : 2 ∣ n * n := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hnev) n
      obtain ⟨m, hm⟩ := hev; rw [hm, Nat.mul_div_cancel_left _ (by omega)]
      have hmq : (n : ℚ) * (n : ℚ) = 2 * (m : ℚ) := by exact_mod_cast hm
      linarith
    have h1 : (n : ℚ) * ((n : ℚ) * (L : ℚ) + ((n * n / 2 : ℕ) : ℚ) + (n : ℚ) + 2) =
      3 * (n : ℚ) ^ 4 + (n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2 + 2 * (n : ℚ) := by
      rw [hnn_q, hL_q]; ring
    have h2 : (n : ℚ) * (L : ℚ) + ((n * n / 2 : ℕ) : ℚ) + (n : ℚ) + 2 ≤ (m_sum : ℚ) := by
      have hcast := (Nat.cast_le (α := ℚ)).mpr hsum_all
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
    have hnn : (0 : ℚ) ≤ (n : ℚ) := by positivity
    nlinarith
  have hk_le : (k : ℚ) ≤ 3 * (n : ℚ) / 2 := by
    have : 2 * k ≤ 3 * n := by omega
    have hq : (2 : ℚ) * (k : ℚ) ≤ 3 * (n : ℚ) := by exact_mod_cast this
    linarith
  have hn_ge2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
  have h1 : (k : ℚ) / (3 * (n : ℚ) ^ 2) ≤ 1 / (2 * (n : ℚ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h2 : 1 / (2 * (n : ℚ)) ≤ 1 / 4 := by
    rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
  have h3 : (k : ℚ) / 2 + 1 / 8 - 1 / (4 * (n : ℚ)) +
      (k : ℚ) / (3 * (n : ℚ) ^ 2) < 2 * (n : ℚ) := by
    have : 0 < 1 / (4 * (n : ℚ)) := by positivity
    linarith
  linarith

/-- Both `{x^+, x^-}` endpoints connect to `{y^+, y^-}` in `Nrem`. -/
private theorem twoSwitched_both_bridge {H : PolyGraphFamily} {σ : WithTop ℕ}
    {x : MinBisectionInstance}
    (hvalid : isValid3RegEven x.graph = true)
    (hk : x.bound < 3 * x.graph.distinctVertices.length / 2)
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    (hN : (twoSwitchedReduction H x).network.IsConfiguration N)
    (hφ : ∀ d ∈ (twoSwitchedReduction H x).demands,
      FlowPath.IsValid (twoSwitchedReduction H x).network N d.u d.v (φ d.u d.v) ∧
      FlowPath.SatisfiesBounds σ ⊤ ⊤ (φ d.u d.v))
    (hcost : totalWorkloadCost (twoSwitchedReduction H x) φ ≤ (twoSwitchedReduction H x).kappa) :
    let n := x.graph.distinctVertices.length
    let L := 3 * n * n
    let G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
    let nH := (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length
    let pathFrom := twoSwitchedPathFrom G N n nH
    (twoSwitchedY n L ∈ pathFrom (twoSwitchedX n L) ∧
      twoSwitchedY n 0 ∈ pathFrom (twoSwitchedX n 0)) ∨
    (twoSwitchedY n 0 ∈ pathFrom (twoSwitchedX n L) ∧
      twoSwitchedY n L ∈ pathFrom (twoSwitchedX n 0)) := by
  dsimp only
  set n := x.graph.distinctVertices.length
  set L := 3 * n * n
  set halfL := L / 2
  have hred := twoSwitched_reduction_eq (H := H) hvalid hk; dsimp only at hred
  obtain ⟨_, hβ_all_dyn, _, _, _, _, htrace_head, _, _, _, hV_in_paths, hxy_reach,
    hpath_same, hpath_disj, _, _, hxx_not, hyy_not⟩ :=
    twoSwitched_trace_props hvalid hk hN hφ hcost
  have hdist_x := twoSwitched_dist_x hvalid hk hN hφ hcost
  have hdist_y := twoSwitched_dist_y hvalid hk hN hφ hcost
  have hdead_y_lb := twoSwitched_dead_y_lb hvalid hk hN hφ hcost
  have hdead_x_lb := twoSwitched_dead_x_lb hvalid hk hN hφ hcost
  obtain ⟨_, hEα_cost⟩ := claim_2switchedRRP1 hvalid hk hφ hcost
  rw [hred] at hφ hcost hEα_cost
  set G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
  set μ : ℚ := 1 / (6 * (n : ℚ) ^ 2)
  set nH := (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length
  let traceNrem : ℕ → ℕ → ℕ → List ℕ := twoSwitchedTraceNrem G N n nH
  let pathFrom (s : ℕ) : List ℕ := twoSwitchedPathFrom G N n nH s
  change ∀ f prev cur, (traceNrem f prev cur).head? = some cur at htrace_head
  change ∀ u < n, u ∈ pathFrom (twoSwitchedX n L) ∨ u ∈ pathFrom (twoSwitchedX n 0) ∨
    u ∈ pathFrom (twoSwitchedY n L) ∨ u ∈ pathFrom (twoSwitchedY n 0) at hV_in_paths
  change twoSwitchedY n L ∈ pathFrom (twoSwitchedX n L) ∨
    twoSwitchedY n 0 ∈ pathFrom (twoSwitchedX n L) ∨
    twoSwitchedY n L ∈ pathFrom (twoSwitchedX n 0) ∨
    twoSwitchedY n 0 ∈ pathFrom (twoSwitchedX n 0) at hxy_reach
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    t ∈ pathFrom s → ∀ z, z ∈ pathFrom s ↔ z ∈ pathFrom t at hpath_same
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    t ∉ pathFrom s → ∀ z ∈ pathFrom s, z ∉ pathFrom t at hpath_disj
  change twoSwitchedX n 0 ∉ pathFrom (twoSwitchedX n L) at hxx_not
  change twoSwitchedY n 0 ∉ pathFrom (twoSwitchedY n L) at hyy_not
  change ∀ sx ∈ [twoSwitchedX n L, twoSwitchedX n 0], ∀ u < n,
    ∀ k, (pathFrom sx).getD k 0 = u → k < (pathFrom sx).length →
    halfL + min k L ≤ (φ (twoSwitchedX n halfL) u).length at hdist_x
  change ∀ sy ∈ [twoSwitchedY n L, twoSwitchedY n 0], ∀ u < n,
    ∀ k, (pathFrom sy).getD k 0 = u → k < (pathFrom sy).length →
    halfL + min k L ≤ (φ (twoSwitchedY n halfL) u).length at hdist_y
  change ∀ sx' ∈ [twoSwitchedX n L, twoSwitchedX n 0],
    twoSwitchedY n L ∉ pathFrom sx' → twoSwitchedY n 0 ∉ pathFrom sx' →
    ∀ u < n, u ∈ pathFrom sx' → halfL + L ≤ (φ (twoSwitchedY n halfL) u).length at hdead_y_lb
  change ∀ sy' ∈ [twoSwitchedY n L, twoSwitchedY n 0],
    twoSwitchedX n L ∉ pathFrom sy' → twoSwitchedX n 0 ∉ pathFrom sy' →
    ∀ u < n, u ∈ pathFrom sy' → halfL + L ≤ (φ (twoSwitchedX n halfL) u).length at hdead_x_lb
  have hpath_zero : ∀ s, ∀ h0 : 0 < (pathFrom s).length, (pathFrom s)[0]'h0 = s :=
    fun s h0 => ts_pathFrom_zero (htrace_head nH s s) h0
  obtain ⟨hn2, hnev, hL_ev, hL_pos⟩ := ts_isValid3RegEven_dims hvalid
  change 2 ≤ n at hn2; change n % 2 = 0 at hnev
  change L = 2 * halfL at hL_ev; change 0 < L at hL_pos
  by_contra hnot_both
  have hex_bridge : ∃ sx sx' sy sy',
      ((sx = twoSwitchedX n L ∧ sx' = twoSwitchedX n 0) ∨ (sx = twoSwitchedX n 0 ∧
        sx' = twoSwitchedX n L)) ∧
      ((sy = twoSwitchedY n L ∧ sy' = twoSwitchedY n 0) ∨ (sy = twoSwitchedY n 0 ∧
        sy' = twoSwitchedY n L)) ∧
      sy ∈ pathFrom sx ∧ twoSwitchedY n L ∉ pathFrom sx' ∧ twoSwitchedY n 0 ∉ pathFrom sx' ∧
      twoSwitchedX n L ∉ pathFrom sy' ∧ twoSwitchedX n 0 ∉ pathFrom sy' := by
    rcases hxy_reach with h | h | h | h
    · have h2 : twoSwitchedY n 0 ∉ pathFrom (twoSwitchedX n 0) :=
        fun hc => hnot_both (Or.inl ⟨h, hc⟩)
      have h3 : twoSwitchedY n L ∉ pathFrom (twoSwitchedX n 0) := fun hc =>
        hxx_not ((hpath_same _ (by simp) _ (by simp) h _).mpr
          ((hpath_same _ (by simp) _ (by simp) hc _).mp (List.mem_of_head? (htrace_head nH _ _))))
      have h4 : twoSwitchedX n L ∉ pathFrom (twoSwitchedY n 0) := fun hc => by
        have hyL := (hpath_same _ (by simp) _ (by simp) hc _).mpr h
        exact hyy_not ((hpath_same _ (by simp) _ (by simp) hyL _).mp
          (List.mem_of_head? (htrace_head nH _ _)))
      have h5 : twoSwitchedX n 0 ∉ pathFrom (twoSwitchedY n 0) := fun hc =>
        h2 ((hpath_same _ (by simp) _ (by simp) hc _).mp (List.mem_of_head? (htrace_head nH _ _)))
      exact ⟨twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0,
        Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, h, h3, h2, h4, h5⟩
    · have h2 : twoSwitchedY n L ∉ pathFrom (twoSwitchedX n 0) :=
        fun hc => hnot_both (Or.inr ⟨h, hc⟩)
      have h3 : twoSwitchedY n 0 ∉ pathFrom (twoSwitchedX n 0) := fun hc =>
        hxx_not ((hpath_same _ (by simp) _ (by simp) h _).mpr
          ((hpath_same _ (by simp) _ (by simp) hc _).mp (List.mem_of_head? (htrace_head nH _ _))))
      have h4 : twoSwitchedX n L ∉ pathFrom (twoSwitchedY n L) := fun hc =>
        hyy_not ((hpath_same _ (by simp) _ (by simp) hc _).mpr h)
      have h5 : twoSwitchedX n 0 ∉ pathFrom (twoSwitchedY n L) := fun hc =>
        h2 ((hpath_same _ (by simp) _ (by simp) hc _).mp (List.mem_of_head? (htrace_head nH _ _)))
      exact ⟨twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n 0, twoSwitchedY n L,
        Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, h, h2, h3, h4, h5⟩
    · have h2 : twoSwitchedY n 0 ∉ pathFrom (twoSwitchedX n L) :=
        fun hc => hnot_both (Or.inr ⟨hc, h⟩)
      have h3 : twoSwitchedY n L ∉ pathFrom (twoSwitchedX n L) := fun hc =>
        hxx_not ((hpath_same _ (by simp) _ (by simp) hc _).mpr
          ((hpath_same _ (by simp) _ (by simp) h _).mp (List.mem_of_head? (htrace_head nH _ _))))
      have h4 : twoSwitchedX n 0 ∉ pathFrom (twoSwitchedY n 0) := fun hc => by
        have hyL := (hpath_same _ (by simp) _ (by simp) hc _).mpr h
        exact hyy_not ((hpath_same _ (by simp) _ (by simp) hyL _).mp
          (List.mem_of_head? (htrace_head nH _ _)))
      have h5 : twoSwitchedX n L ∉ pathFrom (twoSwitchedY n 0) := fun hc =>
        h2 ((hpath_same _ (by simp) _ (by simp) hc _).mp (List.mem_of_head? (htrace_head nH _ _)))
      exact ⟨twoSwitchedX n 0, twoSwitchedX n L, twoSwitchedY n L, twoSwitchedY n 0,
        Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, h, h3, h2, h5, h4⟩
    · have h2 : twoSwitchedY n L ∉ pathFrom (twoSwitchedX n L) :=
        fun hc => hnot_both (Or.inl ⟨hc, h⟩)
      have h3 : twoSwitchedY n 0 ∉ pathFrom (twoSwitchedX n L) := fun hc =>
        hxx_not ((hpath_same _ (by simp) _ (by simp) hc _).mpr
          ((hpath_same _ (by simp) _ (by simp) h _).mp (List.mem_of_head? (htrace_head nH _ _))))
      have h4 : twoSwitchedX n 0 ∉ pathFrom (twoSwitchedY n L) := fun hc =>
        hyy_not ((hpath_same _ (by simp) _ (by simp) hc _).mpr h)
      have h5 : twoSwitchedX n L ∉ pathFrom (twoSwitchedY n L) := fun hc =>
        h2 ((hpath_same _ (by simp) _ (by simp) hc _).mp (List.mem_of_head? (htrace_head nH _ _)))
      exact ⟨twoSwitchedX n 0, twoSwitchedX n L, twoSwitchedY n 0, twoSwitchedY n L,
        Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, h, h2, h3, h5, h4⟩
  obtain ⟨sx, sx', sy, sy', hsx_c, hsy_c, hbr, hnx'L, hnx'0, hny'L, hny'0⟩ := hex_bridge
  let V1 := (Finset.range n).filter fun u => u ∈ pathFrom sx
  let V2 := (Finset.range n).filter fun u => u ∈ pathFrom sx'
  let V3 := (Finset.range n).filter fun u => u ∈ pathFrom sy'
  have hsx_m : sx ∈ [twoSwitchedX n L, twoSwitchedX n 0] := by
    rcases hsx_c with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hsx'_m : sx' ∈ [twoSwitchedX n L, twoSwitchedX n 0] := by
    rcases hsx_c with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hsy_m : sy ∈ [twoSwitchedY n L, twoSwitchedY n 0] := by
    rcases hsy_c with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hsy'_m : sy' ∈ [twoSwitchedY n L, twoSwitchedY n 0] := by
    rcases hsy_c with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hsx_m4 : sx ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
    twoSwitchedY n 0] := by rcases hsx_c with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hsx'_m4 : sx' ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
    twoSwitchedY n 0] := by rcases hsx_c with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hsy_m4 : sy ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
    twoSwitchedY n 0] := by rcases hsy_c with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hsy'_m4 : sy' ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
    twoSwitchedY n 0] := by rcases hsy_c with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hdisj12 : Disjoint V1 V2 := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    have hnot : sx' ∉ pathFrom sx := by
      rcases hsx_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxx_not
      · exact fun hc =>
          hxx_not ((hpath_same _ (by simp) _ (by simp) hc _).mp
            (List.mem_of_head? (htrace_head nH _ _)))
    exact hpath_disj sx hsx_m4 sx' hsx'_m4 hnot u (Finset.mem_filter.mp hu1).2
      (Finset.mem_filter.mp hu2).2
  have hdisj13 : Disjoint V1 V3 := by
    rw [Finset.disjoint_left]; intro u hu1 hu3
    have hnot : sy' ∉ pathFrom sx := by
      intro hc
      have hsx_in := (hpath_same sx hsx_m4 sy' hsy'_m4 hc sx).mp
        (List.mem_of_head? (htrace_head nH sx sx))
      rcases hsx_c with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hny'L hsx_in
      · exact hny'0 hsx_in
    exact hpath_disj sx hsx_m4 sy' hsy'_m4 hnot u (Finset.mem_filter.mp hu1).2
      (Finset.mem_filter.mp hu3).2
  have hdisj23 : Disjoint V2 V3 := by
    rw [Finset.disjoint_left]; intro u hu2 hu3
    have hnot : sy' ∉ pathFrom sx' := by
      rcases hsy_c with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hnx'0
      · exact hnx'L
    exact hpath_disj sx' hsx'_m4 sy' hsy'_m4 hnot u (Finset.mem_filter.mp hu2).2
      (Finset.mem_filter.mp hu3).2
  have hunion : V1 ∪ V2 ∪ V3 = Finset.range n := by
    ext u; simp only [V1, V2, V3, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h => by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h, fun hu => ?_⟩
    have := hV_in_paths u hu
    have hsame_br := hpath_same sx hsx_m4 sy hsy_m4 hbr u
    rcases hsx_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hsy_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases this with h | h | h | h <;>
        first
        | exact Or.inl (Or.inl ⟨hu, h⟩)
        | exact Or.inl (Or.inr ⟨hu, h⟩)
        | exact Or.inr ⟨hu, h⟩
        | exact Or.inl (Or.inl ⟨hu, hsame_br.mpr h⟩)
  have hcard_sum : V1.card + V2.card + V3.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj12,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        hunion, Finset.card_range]
  have hsum_V1 : V1.card * L + V1.card * (V1.card + 1) ≤
      ∑ u ∈ V1, ((φ (twoSwitchedX n halfL) u).length + (φ (twoSwitchedY n halfL) u).length) := by
    have h1' := twoSwitched_v1_idx_sum hn2 hpath_zero hsx_m4 V1 fun u hu =>
      ⟨Finset.mem_range.mp (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
    have h2' := twoSwitched_v1_idx_sum hn2 hpath_zero hsy_m4 V1 fun u hu =>
      ⟨Finset.mem_range.mp (Finset.mem_filter.mp hu).1,
        (hpath_same sx hsx_m4 sy hsy_m4 hbr u).mp (Finset.mem_filter.mp hu).2⟩
    change V1.card * (V1.card + 1) / 2 ≤ ∑ u ∈ V1, min ((pathFrom sx).idxOf u) L at h1'
    change V1.card * (V1.card + 1) / 2 ≤ ∑ u ∈ V1, min ((pathFrom sy).idxOf u) L at h2'
    have hx_tot : V1.card * halfL + V1.card * (V1.card + 1) / 2 ≤
      ∑ u ∈ V1, (φ (twoSwitchedX n halfL) u).length := by
      have hle := Finset.sum_le_sum fun u (hu : u ∈ V1) => by
        have hlt := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp hu).2
        have hget : (pathFrom sx).getD ((pathFrom sx).idxOf u) 0 = u := by
          rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
        exact hdist_x sx hsx_m u (Finset.mem_range.mp (Finset.mem_filter.mp hu).1) _ hget hlt
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hle; omega
    have hy_tot : V1.card * halfL + V1.card * (V1.card + 1) / 2 ≤
      ∑ u ∈ V1, (φ (twoSwitchedY n halfL) u).length := by
      have hle := Finset.sum_le_sum fun u (hu : u ∈ V1) => by
        have hum : u ∈ pathFrom sy :=
          (hpath_same sx hsx_m4 sy hsy_m4 hbr u).mp (Finset.mem_filter.mp hu).2
        have hlt := List.idxOf_lt_length_of_mem hum
        have hget : (pathFrom sy).getD ((pathFrom sy).idxOf u) 0 = u := by
          rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
        exact hdist_y sy hsy_m u (Finset.mem_range.mp (Finset.mem_filter.mp hu).1) _ hget hlt
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hle; omega
    rw [Finset.sum_add_distrib]
    have hmulL : V1.card * halfL + V1.card * halfL = V1.card * L := by rw [hL_ev]; ring
    obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self V1.card).two_dvd
    rw [ht, Nat.mul_div_cancel_left _ (by omega)] at hx_tot hy_tot; omega
  have hsum_V2 : V2.card * (2 * L + 1) ≤
      ∑ u ∈ V2, ((φ (twoSwitchedX n halfL) u).length + (φ (twoSwitchedY n halfL) u).length) := by
    calc V2.card * (2 * L + 1) = ∑ _ ∈ V2, (2 * L + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ V2, ((φ (twoSwitchedX n halfL) u).length + (φ (twoSwitchedY n halfL) u).length) :=
        Finset.sum_le_sum fun u hu => by
          have hu_lt := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
          have hu_m := (Finset.mem_filter.mp hu).2
          have hx1 : halfL + 1 ≤ (φ (twoSwitchedX n halfL) u).length := by
            have hlt := List.idxOf_lt_length_of_mem hu_m
            have hget : (pathFrom sx').getD ((pathFrom sx').idxOf u) 0 = u := by
              rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
            have hpos : 1 ≤ (pathFrom sx').idxOf u := by
              by_contra h0; push Not at h0; have : (pathFrom sx').idxOf u = 0 := by omega
              have hg := List.getElem_idxOf hlt; have h0s := hpath_zero sx' (by omega)
              have h0_eq : (pathFrom sx')[0]'(by omega) = u := by
                convert hg using 2; exact this.symm
              rw [h0s] at h0_eq; have hg := h0_eq; rcases hsx_c with ⟨_, rfl⟩ | ⟨_,
                rfl⟩ <;> simp only [twoSwitchedX_eq] at hg <;> omega
            have := hdist_x sx' hsx'_m u hu_lt _ hget hlt; omega
          have hy1 := hdead_y_lb sx' hsx'_m hnx'L hnx'0 u hu_lt hu_m
          omega
  have hsum_V3 : V3.card * (2 * L + 1) ≤
      ∑ u ∈ V3, ((φ (twoSwitchedX n halfL) u).length + (φ (twoSwitchedY n halfL) u).length) := by
    calc V3.card * (2 * L + 1) = ∑ _ ∈ V3, (2 * L + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ V3, ((φ (twoSwitchedX n halfL) u).length + (φ (twoSwitchedY n halfL) u).length) :=
        Finset.sum_le_sum fun u hu => by
          have hu_lt := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
          have hu_m := (Finset.mem_filter.mp hu).2
          have hy1 : halfL + 1 ≤ (φ (twoSwitchedY n halfL) u).length := by
            have hlt := List.idxOf_lt_length_of_mem hu_m
            have hget : (pathFrom sy').getD ((pathFrom sy').idxOf u) 0 = u := by
              rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
            have hpos : 1 ≤ (pathFrom sy').idxOf u := by
              by_contra h0; push Not at h0; have : (pathFrom sy').idxOf u = 0 := by omega
              have hg := List.getElem_idxOf hlt; have h0s := hpath_zero sy' (by omega)
              have h0_eq : (pathFrom sy')[0]'(by omega) = u := by
                convert hg using 2; exact this.symm
              rw [h0s] at h0_eq; have hg := h0_eq; rcases hsy_c with ⟨_, rfl⟩ | ⟨_,
                rfl⟩ <;> simp only [twoSwitchedY_eq] at hg <;> omega
            have := hdist_y sy' hsy'_m u hu_lt _ hget hlt; omega
          have hx1 := hdead_x_lb sy' hsy'_m hny'L hny'0 u hu_lt hu_m
          omega
  have hsum_all : n * L + n * n / 2 + n + 2 ≤
      ∑ u ∈ Finset.range n, ((φ (twoSwitchedX n halfL) u).length +
        (φ (twoSwitchedY n halfL) u).length) := by
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.sum_union hdisj12]
    by_cases hz : V2.card + V3.card = 0
    · have hV1 : V1.card = n := by omega
      rw [hV1] at hsum_V1
      have hdiv := Nat.mul_div_le (n * n) 2
      have : n * (n + 1) ≥ n * n / 2 + n + 2 := by nlinarith
      omega
    · have hpos : 1 ≤ V2.card + V3.card := by omega
      have h1 : V2.card * (2 * L + 1) + V3.card * (2 * L + 1) =
        (V2.card + V3.card) * (2 * L + 1) := by ring
      have h2 : (V2.card + V3.card) * (2 * L + 1) ≥ (V2.card + V3.card) * L + (L + 1) := by
        nlinarith
      have h3 : V1.card * L + (V2.card + V3.card) * L = n * L := by
        rw [← Nat.add_mul, ← add_assoc, hcard_sum]
      have hdiv := Nat.mul_div_le (n * n) 2
      have h4 : L + 1 ≥ n * n / 2 + n + 2 := by dsimp [L]; nlinarith
      omega
  have hβ_sum_eq : ((twoSwitchedEBeta n).map fun d =>
    d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum =
      (n : ℚ) * (∑ u ∈ Finset.range n, ((φ (twoSwitchedX n halfL) u).length +
        (φ (twoSwitchedY n halfL) u).length) : ℕ) := by
    have hsum_pair : ∀ (l : List ℕ) (g1 g2 : ℕ → ℚ),
        (l.flatMap fun u => [g1 u, g2 u]).sum = (l.map fun u => g1 u + g2 u).sum := by
      intro l g1 g2; induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.sum_cons,
          List.map_cons, ih]; ring
    simp only [twoSwitchedEBeta_eq, List.map_flatMap, List.map_cons, List.map_nil]
    rw [hsum_pair, ← sum_range_eq_list_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' := Finset.mem_range.mp hu
    have hm1 : ⟨twoSwitchedX n halfL, u, 6 * (n : ℚ) ^ 3⟩ ∈ twoSwitchedEBeta n := by
      simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨u, hu', Or.inl rfl⟩
    have hm2 : ⟨twoSwitchedY n halfL, u, 6 * (n : ℚ) ^ 3⟩ ∈ twoSwitchedEBeta n := by
      simp only [twoSwitchedEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨u, hu', Or.inr rfl⟩
    rw [weight_allDynamic (hβ_all_dyn _ hm1), weight_allDynamic (hβ_all_dyn _ hm2)]
    have hmul : (6 * (n : ℚ) ^ 3) * μ = (n : ℚ) := by dsimp [μ]; field_simp
    push_cast; linear_combination
      ((φ (twoSwitchedX n (3 * n * n / 2)) u).length : ℚ) * hmul +
      ((φ (twoSwitchedY n (3 * n * n / 2)) u).length : ℚ) * hmul
  have hE1_nn : 0 ≤
    ((twoSwitchedEOne x.graph).map fun d =>
      d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum := by
    refine List.sum_nonneg fun q hq => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
    have hval := (hφ d (List.mem_append_right _ hd)).1
    have hd1 : d.amount = 1 := by
      simp only [twoSwitchedEOne_eq, List.mem_flatMap, List.mem_map] at hd; obtain ⟨_, _, _, _,
        rfl⟩ := hd; rfl
    rw [hd1, one_mul]
    generalize φ d.u d.v = p at hval ⊢; generalize d.u = cur at hval ⊢
    induction p generalizing cur with
    | nil => simp
    | cons s rs ih =>
      cases hs : s.isDynamic <;> simp only [FlowPath.isValid_cons,
        FlowPath.weight_cons, hs,
        Bool.false_eq_true, ↓reduceIte] at hval ⊢
      · obtain ⟨⟨_, e, he, hab, rfl⟩, hr⟩ := hval
        have h1 : (G.staticLinkWeight? cur s.next).getD 0 = 1 := by
          simp only [HybridNetwork.staticLinkWeight?_eq]
          have hsome : (G.staticLinks.find? fun e =>
              (e.u == cur && e.v == s.next) || (e.u == s.next && e.v == cur)).isSome =
              true := List.find?_isSome.mpr ⟨e, he, by simp [hab]⟩
          obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
          have hst : e'.weight = 1 := by
            obtain ⟨_, _, rfl⟩ :=
              List.mem_map.mp (ts_mem_of_mem_eraseDupsBy (List.mem_of_find?_eq_some he')); rfl
          rw [he', Option.map_some, hst]; rfl
        rw [h1]; exact add_nonneg zero_le_one (ih s.next hr)
      · exact add_nonneg (by positivity) (ih s.next hval.2)
  simp only [totalWorkloadCost_eq] at hcost
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append] at hcost
  exact twoSwitched_bridge_contra hn2 hnev hk hsum_all hcost hEα_cost hβ_sum_eq hE1_nn

/-- **Claim 2** (`clm:2switchedRRP2`): Every `β`-demand flow-path consists purely of dynamic links,
and `N` contains two vertex-disjoint dynamic paths `p_A`, `p_B` connecting `{x^+, x^-}` to
`{y^+, y^-}` whose internal vertices cover all of `V` (forming a dynamic cycle covering `V ∪ V_c`
together with all chain-edges). -/
theorem claim_2switchedRRP2 {H : PolyGraphFamily} {σ : WithTop ℕ} {x : MinBisectionInstance}
    (hvalid : isValid3RegEven x.graph = true)
    (hk : x.bound < 3 * x.graph.distinctVertices.length / 2)
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    (hN : (twoSwitchedReduction H x).network.IsConfiguration N)
    (hφ : ∀ d ∈ (twoSwitchedReduction H x).demands,
      FlowPath.IsValid (twoSwitchedReduction H x).network N d.u d.v (φ d.u d.v) ∧
      FlowPath.SatisfiesBounds σ ⊤ ⊤ (φ d.u d.v))
    (hcost : totalWorkloadCost (twoSwitchedReduction H x) φ ≤ (twoSwitchedReduction H x).kappa) :
    (∀ d ∈ twoSwitchedEBeta x.graph.distinctVertices.length,
      ∀ s ∈ φ d.u d.v, s.isDynamic = true) ∧
    (∃ (pA pB : List ℕ),
      pA.Nodup ∧ pB.Nodup ∧
      (∀ u ∈ pA, u ∉ pB) ∧
      (∀ u < x.graph.distinctVertices.length, u ∈ pA ∨ u ∈ pB) ∧
      (∀ u ∈ pA, u < x.graph.distinctVertices.length ∨
        x.graph.distinctVertices.length + 6 * x.graph.distinctVertices.length ^ 2 + 2 ≤ u) ∧
      (∀ u ∈ pB, u < x.graph.distinctVertices.length ∨
        x.graph.distinctVertices.length + 6 * x.graph.distinctVertices.length ^ 2 + 2 ≤ u) ∧
      let n := x.graph.distinctVertices.length
      let L := 3 * n * n
      let G := (twoSwitchedReduction H x).network
      (∃ yEnd1 yEnd2,
        ((yEnd1 = twoSwitchedY n L ∧ yEnd2 = twoSwitchedY n 0) ∨
         (yEnd1 = twoSwitchedY n 0 ∧ yEnd2 = twoSwitchedY n L)) ∧
        (∀ i < (twoSwitchedX n L :: pA ++ [yEnd1]).length - 1,
          G.HasDynamicLink N ((twoSwitchedX n L :: pA ++ [yEnd1]).getD i 0)
            ((twoSwitchedX n L :: pA ++ [yEnd1]).getD (i + 1) 0)) ∧
        (∀ i < (twoSwitchedX n 0 :: pB ++ [yEnd2]).length - 1,
          G.HasDynamicLink N ((twoSwitchedX n 0 :: pB ++ [yEnd2]).getD i 0)
            ((twoSwitchedX n 0 :: pB ++ [yEnd2]).getD (i + 1) 0)))) := by
  set n := x.graph.distinctVertices.length
  set L := 3 * n * n
  have hred := twoSwitched_reduction_eq (H := H) hvalid hk; dsimp only at hred
  obtain ⟨_, hβ_all_dyn, _, _, _, _, htrace_head, htrace_adj, hpath_nd, _, hV_in_paths, _,
    hpath_same, hpath_disj, hpath_last, hpath_inner_VU, hxx_not, _⟩ :=
    twoSwitched_trace_props hvalid hk hN hφ hcost
  have hboth_bridge := twoSwitched_both_bridge hvalid hk hN hφ hcost
  set G := singleSwitchHybrid (H.firstGraphGe (n + 6 * n * n + 2)) 2
  set nH := (H.firstGraphGe (n + 6 * n * n + 2)).vertices.length
  let traceNrem : ℕ → ℕ → ℕ → List ℕ := twoSwitchedTraceNrem G N n nH
  let pathFrom (s : ℕ) : List ℕ := twoSwitchedPathFrom G N n nH s
  change ∀ f prev cur, (traceNrem f prev cur).head? = some cur at htrace_head
  change ∀ f prev cur i, i < (traceNrem f prev cur).length - 1 →
    twoSwitchedNrem G N n ((traceNrem f prev cur).getD i 0)
      ((traceNrem f prev cur).getD (i + 1) 0) at htrace_adj
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    (pathFrom s).Nodup at hpath_nd
  change ∀ u < n, u ∈ pathFrom (twoSwitchedX n L) ∨ u ∈ pathFrom (twoSwitchedX n 0) ∨
    u ∈ pathFrom (twoSwitchedY n L) ∨ u ∈ pathFrom (twoSwitchedY n 0) at hV_in_paths
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    t ∈ pathFrom s → ∀ z, z ∈ pathFrom s ↔ z ∈ pathFrom t at hpath_same
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    t ∉ pathFrom s → ∀ z ∈ pathFrom s, z ∉ pathFrom t at hpath_disj
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    s ≠ t → t ∈ pathFrom s → (pathFrom s).getLast? = some t at hpath_last
  change ∀ s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0],
    ∀ z ∈ pathFrom s,
      z ∉ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0] →
      z < n ∨ n + 6 * n * n + 2 ≤ z at hpath_inner_VU
  change twoSwitchedX n 0 ∉ pathFrom (twoSwitchedX n L) at hxx_not
  change (twoSwitchedY n L ∈ pathFrom (twoSwitchedX n L) ∧
      twoSwitchedY n 0 ∈ pathFrom (twoSwitchedX n 0)) ∨
    (twoSwitchedY n 0 ∈ pathFrom (twoSwitchedX n L) ∧
      twoSwitchedY n L ∈ pathFrom (twoSwitchedX n 0)) at hboth_bridge
  -- Extract `pA := (pathFrom x^+).tail.dropLast` and `pB := (pathFrom x^-).tail.dropLast`!
  have hpath_decomp : ∀ s t, s ∈ [twoSwitchedX n L, twoSwitchedX n 0] →
      t ∈ [twoSwitchedY n L, twoSwitchedY n 0] → t ∈ pathFrom s →
      s :: (pathFrom s).tail.dropLast ++ [t] = pathFrom s := by
    intro s t hs ht hts
    have hsm : s ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢; tauto
    have htm : t ∈ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L, twoSwitchedY n 0] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢; tauto
    have hne : s ≠ t := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
        simp only [twoSwitchedX_eq, twoSwitchedY_eq] <;> omega
    have hlast := hpath_last s hsm t htm hne hts
    have hhd := htrace_head nH s s; change (pathFrom s).head? = some s at hhd
    cases hpf : pathFrom s with
    | nil => rw [hpf] at hhd; cases hhd
    | cons a as =>
      rw [hpf] at hhd hlast; obtain ⟨rfl⟩ := Option.some.inj hhd
      cases as with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast; exact absurd hlast hne
      | cons b bs =>
        simp only [List.tail_cons, List.cons_append]
        rw [List.getLast?_cons_cons] at hlast
        have hne_bs : b :: bs ≠ [] := List.cons_ne_nil _ _
        have := List.dropLast_append_getLast hne_bs
        rw [List.getLast?_eq_some_getLast hne_bs] at hlast
        obtain ⟨rfl⟩ := Option.some.inj hlast
        exact congrArg (s :: ·) this
  rcases hboth_bridge with ⟨hyL, hy0⟩ | ⟨hy0, hyL⟩
  · -- `pathFrom x^+` ends at `y^+`, `pathFrom x^-` ends at `y^-`!
    let pA := (pathFrom (twoSwitchedX n L)).tail.dropLast
    let pB := (pathFrom (twoSwitchedX n 0)).tail.dropLast
    have hA_eq : twoSwitchedX n L :: pA ++ [twoSwitchedY n L] = pathFrom (twoSwitchedX n L) :=
      hpath_decomp _ _ (by simp) (by simp) hyL
    have hB_eq : twoSwitchedX n 0 :: pB ++ [twoSwitchedY n 0] = pathFrom (twoSwitchedX n 0) :=
      hpath_decomp _ _ (by simp) (by simp) hy0
    refine ⟨hβ_all_dyn, pA, pB, ?_, ?_, ?_, ?_, ?_, ?_, twoSwitchedY n L, twoSwitchedY n 0,
      Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · have hnd := hpath_nd (twoSwitchedX n L) (by simp)
      rw [← hA_eq, List.cons_append, List.nodup_cons,
      List.nodup_append] at hnd; exact hnd.2.1
    · have hnd := hpath_nd (twoSwitchedX n 0) (by simp)
      rw [← hB_eq, List.cons_append, List.nodup_cons,
      List.nodup_append] at hnd; exact hnd.2.1
    · intro u huA huB
      exact hpath_disj _ (by simp) _ (by simp) hxx_not u
        (hA_eq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ huA))
        (hB_eq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ huB))
    · intro u hu
      have hmem4 := hV_in_paths u hu
      have hsmA := hpath_same _ (by simp) _ (by simp) hyL u
      have hsmB := hpath_same _ (by simp) _ (by simp) hy0 u
      have hmem2 : u ∈ pathFrom (twoSwitchedX n L) ∨ u ∈ pathFrom (twoSwitchedX n 0) := by
        rcases hmem4 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inl (hsmA.mpr h)
        · exact Or.inr (hsmB.mpr h)
      rcases hmem2 with h | h
      · left; rw [← hA_eq, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_singleton] at h
        rcases h with h | h | h
        · simp only [twoSwitchedX_eq] at h; omega
        · exact h
        · simp only [twoSwitchedY_eq] at h; omega
      · right; rw [← hB_eq, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_singleton] at h
        rcases h with h | h | h
        · simp only [twoSwitchedX_eq] at h; omega
        · exact h
        · simp only [twoSwitchedY_eq] at h; omega
    · intro u hu
      have hnd := hpath_nd (twoSwitchedX n L) (by simp); rw [← hA_eq, List.cons_append] at hnd
      have hnot_ends : u ∉ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
        twoSwitchedY n 0] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨fun hc => (List.nodup_cons.mp hnd).1 (List.mem_append_left _ (hc ▸ hu)),
          fun hc =>
            hpath_disj _ (by simp) _ (by simp) hxx_not u (hA_eq ▸
              List.mem_cons_of_mem _ (List.mem_append_left _ hu)) (hc ▸
                List.mem_of_head? (htrace_head nH _ _)),
          fun hc =>
            (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2 u hu _ (List.mem_singleton_self
              _) hc,
          fun hc =>
            hpath_disj _ (by simp) _ (by simp) hxx_not u (hA_eq ▸
              List.mem_cons_of_mem _ (List.mem_append_left _ hu)) (hc ▸ hy0)⟩
      have := hpath_inner_VU (twoSwitchedX n L) (by simp) u (hA_eq ▸
        List.mem_cons_of_mem _ (List.mem_append_left _ hu)) hnot_ends
      simpa [sq, mul_assoc] using this
    · intro u hu
      have hnd := hpath_nd (twoSwitchedX n 0) (by simp); rw [← hB_eq, List.cons_append] at hnd
      have hnot_ends : u ∉ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
        twoSwitchedY n 0] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨fun hc =>
          hpath_disj _ (by simp) _ (by simp) hxx_not u (hc ▸
            List.mem_of_head? (htrace_head nH _ _)) (hB_eq ▸
              List.mem_cons_of_mem _ (List.mem_append_left _ hu)),
          fun hc => (List.nodup_cons.mp hnd).1 (List.mem_append_left _ (hc ▸ hu)),
          fun hc => hpath_disj _ (by simp) _ (by simp) hxx_not u (hc ▸ hyL)
            (hB_eq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hu)),
          fun hc =>
            (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2 u hu _ (List.mem_singleton_self
              _) hc⟩
      have := hpath_inner_VU (twoSwitchedX n 0) (by simp) u (hB_eq ▸
        List.mem_cons_of_mem _ (List.mem_append_left _ hu)) hnot_ends
      simpa [sq, mul_assoc] using this
    · intro i hi; rw [hA_eq] at hi ⊢; rw [hred]; dsimp only
      exact (htrace_adj nH (twoSwitchedX n L) (twoSwitchedX n L) i hi).1
    · intro i hi; rw [hB_eq] at hi ⊢; rw [hred]; dsimp only
      exact (htrace_adj nH (twoSwitchedX n 0) (twoSwitchedX n 0) i hi).1
  · -- Symmetric case: `pathFrom x^+` ends at `y^-`, `pathFrom x^-` ends at `y^+`!
    let pA := (pathFrom (twoSwitchedX n L)).tail.dropLast
    let pB := (pathFrom (twoSwitchedX n 0)).tail.dropLast
    have hA_eq : twoSwitchedX n L :: pA ++ [twoSwitchedY n 0] = pathFrom (twoSwitchedX n L) :=
      hpath_decomp _ _ (by simp) (by simp) hy0
    have hB_eq : twoSwitchedX n 0 :: pB ++ [twoSwitchedY n L] = pathFrom (twoSwitchedX n 0) :=
      hpath_decomp _ _ (by simp) (by simp) hyL
    refine ⟨hβ_all_dyn, pA, pB, ?_, ?_, ?_, ?_, ?_, ?_, twoSwitchedY n 0, twoSwitchedY n L,
      Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
    · have hnd := hpath_nd (twoSwitchedX n L) (by simp)
      rw [← hA_eq, List.cons_append, List.nodup_cons,
      List.nodup_append] at hnd; exact hnd.2.1
    · have hnd := hpath_nd (twoSwitchedX n 0) (by simp)
      rw [← hB_eq, List.cons_append, List.nodup_cons,
      List.nodup_append] at hnd; exact hnd.2.1
    · intro u huA huB
      exact hpath_disj _ (by simp) _ (by simp) hxx_not u
        (hA_eq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ huA))
        (hB_eq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ huB))
    · intro u hu
      have hmem4 := hV_in_paths u hu
      have hsmA := hpath_same _ (by simp) _ (by simp) hy0 u
      have hsmB := hpath_same _ (by simp) _ (by simp) hyL u
      have hmem2 : u ∈ pathFrom (twoSwitchedX n L) ∨ u ∈ pathFrom (twoSwitchedX n 0) := by
        rcases hmem4 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inr (hsmB.mpr h)
        · exact Or.inl (hsmA.mpr h)
      rcases hmem2 with h | h
      · left; rw [← hA_eq, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_singleton] at h
        rcases h with h | h | h
        · simp only [twoSwitchedX_eq] at h; omega
        · exact h
        · simp only [twoSwitchedY_eq] at h; omega
      · right; rw [← hB_eq, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_singleton] at h
        rcases h with h | h | h
        · simp only [twoSwitchedX_eq] at h; omega
        · exact h
        · simp only [twoSwitchedY_eq] at h; omega
    · intro u hu
      have hnd := hpath_nd (twoSwitchedX n L) (by simp); rw [← hA_eq, List.cons_append] at hnd
      have hnot_ends : u ∉ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
        twoSwitchedY n 0] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨fun hc => (List.nodup_cons.mp hnd).1 (List.mem_append_left _ (hc ▸ hu)),
          fun hc =>
            hpath_disj _ (by simp) _ (by simp) hxx_not u (hA_eq ▸
              List.mem_cons_of_mem _ (List.mem_append_left _ hu)) (hc ▸
                List.mem_of_head? (htrace_head nH _ _)),
          fun hc =>
            hpath_disj _ (by simp) _ (by simp) hxx_not u (hA_eq ▸
              List.mem_cons_of_mem _ (List.mem_append_left _ hu)) (hc ▸ hyL),
          fun hc =>
            (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2 u hu _ (List.mem_singleton_self
              _) hc⟩
      have := hpath_inner_VU (twoSwitchedX n L) (by simp) u (hA_eq ▸
        List.mem_cons_of_mem _ (List.mem_append_left _ hu)) hnot_ends
      simpa [sq, mul_assoc] using this
    · intro u hu
      have hnd := hpath_nd (twoSwitchedX n 0) (by simp); rw [← hB_eq, List.cons_append] at hnd
      have hnot_ends : u ∉ [twoSwitchedX n L, twoSwitchedX n 0, twoSwitchedY n L,
        twoSwitchedY n 0] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨fun hc =>
          hpath_disj _ (by simp) _ (by simp) hxx_not u (hc ▸
            List.mem_of_head? (htrace_head nH _ _)) (hB_eq ▸
              List.mem_cons_of_mem _ (List.mem_append_left _ hu)),
          fun hc => (List.nodup_cons.mp hnd).1 (List.mem_append_left _ (hc ▸ hu)),
          fun hc =>
            (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2 u hu _ (List.mem_singleton_self
              _) hc,
          fun hc => hpath_disj _ (by simp) _ (by simp) hxx_not u (hc ▸ hy0)
            (hB_eq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hu))⟩
      have := hpath_inner_VU (twoSwitchedX n 0) (by simp) u (hB_eq ▸
        List.mem_cons_of_mem _ (List.mem_append_left _ hu)) hnot_ends
      simpa [sq, mul_assoc] using this
    · intro i hi; rw [hA_eq] at hi ⊢; rw [hred]; dsimp only
      exact (htrace_adj nH (twoSwitchedX n L) (twoSwitchedX n L) i hi).1
    · intro i hi; rw [hB_eq] at hi ⊢; rw [hred]; dsimp only
      exact (htrace_adj nH (twoSwitchedX n 0) (twoSwitchedX n 0) i hi).1

end Papers.arxiv_2401_13359
