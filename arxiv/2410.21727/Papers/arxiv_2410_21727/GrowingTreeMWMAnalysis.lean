module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianle Jiang, Yuhao Zhang, "Edge Arrival
   Online Matching: The Power of Free Disposal on Acyclic Graphs", arXiv:2410.21727,
   https://arxiv.org/abs/2410.21727. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21727.GrowingTreeMWM

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online Maximum Weight Matching on Growing Trees: Charging Analysis & Theorem 4

Formalization of the charging proof and competitiveness analysis of Algorithm 5 (`alg:FracMWM`)
in Section 6.1 (`main.tex:943-1020`) of Jiang–Zhang (`arXiv:2410.21727`):

* Lemma `mwm_frac_lem1` (`main.tex:952`): `∑_{e ∈ M_F} w(e) ≥ ∑_{u ∈ U} w(u, h_u)`.
* Lemma `mwm_frac_1/2` (`main.tex:994`): Algorithm 5 is `1/2`-competitive (and tight on a
  single-edge tree, `main.tex:1004-1009`).
* **Theorem 4** (`thm:weightedalg`, `main.tex:1010`): there exists a `1/2`-competitive ordinal
  randomized algorithm for MWM on Growing Trees (via Lemma `lem:rounding1`).
* Section 6.1.1 (`main.tex:1011-1018`): the 1-bit-of-randomness ordinal implementation
  `growingTreeMWMOneBitAlg` is `1/2`-competitive.

## Main definitions

* `Papers.arxiv_2410_21727.GrowingTreeMWMState.IsNonLeaf`: non-leaf vertices in the rooted tree.
* `Papers.arxiv_2410_21727.heavyChildEdge`, `Papers.arxiv_2410_21727.heavyChildWeight`,
  `Papers.arxiv_2410_21727.IsHeavyEdge`: heaviest child edge `(u, h_u)` of each non-leaf `u`.

## Main results

* `Papers.arxiv_2410_21727.mwm_frac_lem1`: charging inequality for Algorithm 5.
* `Papers.arxiv_2410_21727.growingTreeMWMFracAlg_isCompetitive`: Lemma `mwm_frac_1/2`.
* `Papers.arxiv_2410_21727.growingTreeMWMFracAlg_tight_single_edge`: tightness of `1/2`.
* `Papers.arxiv_2410_21727.thm_weighted_growingTree_alg`: Theorem 4 (`thm:weightedalg`).
* `Papers.arxiv_2410_21727.thm_weighted_growingTree_oneBit`: Section 6.1.1 1-bit randomized
  ordinal `1/2`-competitive algorithm.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2410_21727

section WeightedGrowingTreeAnalysis

variable {V : Type*}

/-- Non-leaf vertices of `L` in the tree maintained by Algorithm 5. -/
def GrowingTreeMWMState.IsNonLeaf (st : GrowingTreeMWMState V) (u : V) : Prop :=
  ∃ c, st.parent c = some u

/-- Heavy child edge `(u, h_u)` of a non-leaf vertex `u` (`main.tex:945-949`), breaking weight
ties by earliest arrival in `L`. -/
noncomputable def heavyChildEdge [DecidableEq V] (L : List (Sym2 V × ℝ)) (u : V) :
    Option (Sym2 V × ℝ) := by
  classical
  exact maxWeightEntry
    (L.filter (fun p ↦ ∃ c, (growingTreeMWMRun L).parent c = some u ∧ p.1 = s(u, c)))

/-- Weight `w(u, h_u)` of the heavy child edge of `u` (or `0` if `u` is a leaf). -/
noncomputable def heavyChildWeight [DecidableEq V] (L : List (Sym2 V × ℝ)) (u : V) : ℝ :=
  match heavyChildEdge L u with
  | some p => p.2
  | none => 0

/-- Whether `e` is the heavy child edge of its parent `u`. -/
def IsHeavyEdge [DecidableEq V] (L : List (Sym2 V × ℝ)) (e : Sym2 V) : Prop :=
  ∃ u p, heavyChildEdge L u = some p ∧ p.1 = e

private theorem parent_monotone_take [DecidableEq V] {L : List (Sym2 V × ℝ)}
    (hL : IsWeightedGrowingTreeArrival L) :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → t₂ ≤ L.length →
      ∀ c p, (growingTreeMWMRun (L.take t₁)).parent c = some p →
        (growingTreeMWMRun (L.take t₂)).parent c = some p := by
  intro t₁ t₂ hle hlen c par hcp
  induction hle with
  | refl => exact hcp
  | @step k hk ih =>
    have htake : L.take (k + 1) = L.take k ++ [L[k]'(by omega)] :=
      List.take_succ_eq_append_getElem _
    have hLk1 : IsWeightedGrowingTreeArrival (L.take k ++ [L[k]'(by omega)]) :=
      htake ▸ hL.take (k + 1)
    obtain ⟨u, v, _, _, hv, _, hrun⟩ := growingTreeMWMRun_append_step hLk1
    have hinv_k := growingTreeMWMRun_inv (L.take k) (hL.take k)
    have hcv : c ≠ v := fun h ↦ by
      subst h; rw [hinv_k.parent_inactive c hv] at ih
      have := ih (by omega); simp at this
    have hpar_eq : (growingTreeMWMRun (L.take (k + 1))).parent c =
        if c = v then some u else (growingTreeMWMRun (L.take k)).parent c := by
      rw [htake, hrun, GrowingTreeMWMState.stepWith_parent]
    rw [hpar_eq, ite_eq_right hcv]
    exact ih (by omega)

private theorem halfMatched_disposed_never_returns [DecidableEq V] {L : List (Sym2 V × ℝ)}
    (hL : IsWeightedGrowingTreeArrival L) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (h2 : t₂ ≤ L.length)
    {e : Sym2 V} (he_arr : e ∈ arrivalEdges (L.take t₁))
    (he_not : e ∉ (growingTreeMWMRun (L.take t₁)).halfMatched) :
    e ∉ (growingTreeMWMRun (L.take t₂)).halfMatched := by
  induction ht with
  | refl => exact he_not
  | @step k hk ih =>
    have htake : L.take (k + 1) = L.take k ++ [L[k]'(by omega)] :=
      List.take_succ_eq_append_getElem _
    have hLk1 : IsWeightedGrowingTreeArrival (L.take k ++ [L[k]'(by omega)]) :=
      htake ▸ hL.take (k + 1)
    obtain ⟨u, v, heq, huv, hv, _, hrun⟩ := growingTreeMWMRun_append_step hLk1
    have hsub := (stepWith_preserves_mwm_inv heq huv hv
      (growingTreeMWMRun_inv (L.take k) (hL.take k))).2.1
    rw [htake, hrun]
    intro hm
    rcases Finset.mem_insert.mp (hsub hm) with rfl | hold
    · have hmem_k : (L[k]'(by omega)).1 ∈ arrivalEdges (L.take k) := by
        rw [arrivalEdges_eq_map] at he_arr ⊢
        exact ((List.take_prefix_take_left (l := L) hk).map Prod.fst).subset he_arr
      exact hv (mem_activeVerts_iff.mpr ⟨_, hmem_k, by rw [heq]; simp⟩)
    · exact ih (by omega) hold

private theorem heavyChildEdge_spec [DecidableEq V] {L : List (Sym2 V × ℝ)}
    (hL : IsWeightedGrowingTreeArrival L) {u : V} (hnl : (growingTreeMWMRun L).IsNonLeaf u) :
    ∃ c w, heavyChildEdge L u = some (s(u, c), w) ∧
      (growingTreeMWMRun L).parent c = some u ∧
      s(u, c) ∈ arrivalEdges L ∧
      w = edgeWeight L s(u, c) ∧
      (∀ c', (growingTreeMWMRun L).parent c' = some u → edgeWeight L s(u, c') ≤ w) ∧
      (∃ t, ∃ ht : t < L.length, L[t] = (s(u, c), w) ∧
        ∀ t' (ht' : t' < t), ∀ c', (growingTreeMWMRun L).parent c' = some u →
          (L[t']'(lt_trans ht' ht)).1 = s(u, c') → (L[t']'(lt_trans ht' ht)).2 < w) := by
  classical
  have hinv := growingTreeMWMRun_inv L hL
  obtain ⟨c₀, hc₀⟩ := hnl
  set filt := L.filter (fun p ↦ ∃ c, (growingTreeMWMRun L).parent c = some u ∧ p.1 = s(u, c))
  have hne : filt ≠ [] := by
    obtain ⟨⟨e₀, w₀⟩, hw₀, he₀⟩ :=
      List.mem_map.mp (arrivalEdges_eq_map L ▸ (hinv.parent_edge c₀ u hc₀).2)
    dsimp only at he₀; subst he₀
    intro hnil
    have hmem : (s(u, c₀), w₀) ∈ filt := List.mem_filter.mpr
      ⟨hw₀, decide_eq_true ⟨c₀, hc₀, rfl⟩⟩
    rw [hnil] at hmem; simp at hmem
  obtain ⟨p, hp⟩ := maxWeightEntry_some_of_ne_nil hne
  obtain ⟨i, hi, hpi, hle_all, hlt_prev⟩ := maxWeightEntry_spec hp
  have hp_mem : p ∈ filt := hpi ▸ List.getElem_mem hi
  have hpL : p ∈ L := (List.mem_filter.mp hp_mem).1
  obtain ⟨c, hcu, hp1⟩ := of_decide_eq_true (List.mem_filter.mp hp_mem).2
  have hp_pair : (s(u, c), p.2) ∈ L := by
    have : (s(u, c), p.2) = p := Prod.ext hp1.symm rfl
    exact this.symm ▸ hpL
  have hw_eq : p.2 = edgeWeight L s(u, c) :=
    (edgeWeight_eq_of_mem hL.growingTree.simple.nodup hp_pair).symm
  obtain ⟨t, ht, hLt⟩ := List.mem_iff_getElem.mp hpL
  refine ⟨c, p.2, by unfold heavyChildEdge; rw [hp, ← hp1], hcu,
    hp1 ▸ (hinv.parent_edge c u hcu).2, hw_eq, ?_, t, ht,
    Prod.ext (by rw [hLt, hp1]) (by rw [hLt]), ?_⟩
  · intro c' hc'
    obtain ⟨⟨e', w'⟩, hqL, hq1⟩ := List.mem_map.mp
      (arrivalEdges_eq_map L ▸ (hinv.parent_edge c' u hc').2)
    dsimp only at hq1; subst hq1
    have hq_filt : (s(u, c'), w') ∈ filt := List.mem_filter.mpr ⟨hqL, decide_eq_true ⟨c', hc', rfl⟩⟩
    obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.mp hq_filt
    have hqw : edgeWeight L s(u, c') = w' :=
      edgeWeight_eq_of_mem hL.growingTree.simple.nodup hqL
    rw [hqw]; have := hle_all j hj; rwa [hqj] at this
  · intro t' ht' c' hc' hLt'1
    have hLnd : L.Nodup :=
      List.Nodup.of_map Prod.fst (arrivalEdges_eq_map L ▸ hL.growingTree.simple.nodup)
    have hfilt_nd : filt.Nodup := hLnd.filter _
    have hbefore : ∀ (xs : List (Sym2 V × ℝ)) (P : Sym2 V × ℝ → Bool) (a b : Sym2 V × ℝ),
        xs.Nodup → (∃ i1 i2, ∃ (h1 : i1 < xs.length) (h2 : i2 < xs.length),
          i1 < i2 ∧ xs[i1] = a ∧ xs[i2] = b) →
        P a = true → P b = true →
        ∃ j1 j2, ∃ (hj1 : j1 < (xs.filter P).length) (hj2 : j2 < (xs.filter P).length),
          j1 < j2 ∧ (xs.filter P)[j1] = a ∧ (xs.filter P)[j2] = b := by
      intro xs P a b hnd
      induction xs with
      | nil => rintro ⟨_, _, h1, _⟩; simp at h1
      | cons x rest ih =>
        rintro ⟨i1, i2, h1, h2, hlt12, hx1, hx2⟩ hPa hPb
        rw [List.nodup_cons] at hnd
        cases i2 with
        | zero => omega
        | succ k2 =>
          cases i1 with
          | zero =>
            simp only [List.getElem_cons_zero] at hx1; subst hx1
            simp only [List.getElem_cons_succ] at hx2
            rw [List.filter_cons_of_pos hPa]
            have hb_mem : b ∈ rest.filter P :=
              List.mem_filter.mpr ⟨hx2 ▸ List.getElem_mem (by simp at h2; omega), hPb⟩
            obtain ⟨m, hm, hbm⟩ := List.mem_iff_getElem.mp hb_mem
            exact ⟨0, m + 1, by simp, by simp [hm], Nat.succ_pos m, rfl, by simpa using hbm⟩
          | succ k1 =>
            simp only [List.getElem_cons_succ] at hx1 hx2
            obtain ⟨j1, j2, hj1, hj2, hjlt, hja, hjb⟩ := ih hnd.2
              ⟨k1, k2, by simp at h1; omega, by simp at h2; omega, by omega, hx1, hx2⟩ hPa hPb
            by_cases hPx : P x = true
            · rw [List.filter_cons_of_pos hPx]
              exact ⟨j1 + 1, j2 + 1, by simp [hj1], by simp [hj2], by omega,
                by simpa using hja, by simpa using hjb⟩
            · rw [List.filter_cons_of_neg (by simp [hPx])]
              exact ⟨j1, j2, hj1, hj2, hjlt, hja, hjb⟩
    obtain ⟨j1, j2, hj1, hj2, hjlt, hja, hjb⟩ := hbefore L
      (fun q ↦ decide (∃ d, (growingTreeMWMRun L).parent d = some u ∧ q.1 = s(u, d)))
      (L[t']'(by omega)) p hLnd
      ⟨t', t, by omega, ht, ht', rfl, hLt⟩
      (decide_eq_true ⟨c', hc', hLt'1⟩)
      (decide_eq_true ⟨c, hcu, hp1⟩)
    have hj2_eq : j2 = i := by
      have huniq := hfilt_nd.getElem_inj_iff (i := j2) (j := i) (hi := hj2) (hj := hi)
      exact huniq.mp (hjb.trans hpi.symm)
    rw [← hja]; exact hlt_prev j1 (hj2_eq ▸ hjlt)

private theorem heavy_edge_max_child [DecidableEq V] {L : List (Sym2 V × ℝ)}
    (hL : IsWeightedGrowingTreeArrival L) {a b : V}
    (hba : (growingTreeMWMRun L).parent b = some a) (hheavy : IsHeavyEdge L s(a, b)) :
    ∀ c', (growingTreeMWMRun L).parent c' = some a →
      edgeWeight L s(a, c') ≤ edgeWeight L s(a, b) := by
  classical
  have hinv_L := growingTreeMWMRun_inv L hL
  obtain ⟨u, p, hhc, hp1⟩ := hheavy
  have hnl_u : (growingTreeMWMRun L).IsNonLeaf u := by
    obtain ⟨i, hi, hpi, _, _⟩ := maxWeightEntry_spec hhc
    have hfilt := List.mem_filter.mp (hpi ▸ List.getElem_mem hi)
    obtain ⟨c', hc'u, _⟩ := of_decide_eq_true hfilt.2
    exact ⟨c', hc'u⟩
  obtain ⟨c, w, hhc', hcu, _, hw_eq, hmax, _⟩ := heavyChildEdge_spec hL hnl_u
  rw [hhc] at hhc'; injection hhc' with hp_eq
  have hsym : s(a, b) = s(u, c) := hp1.symm.trans (congrArg Prod.fst hp_eq)
  have hua : u = a := by
    rcases Sym2.eq_iff.mp hsym with ⟨h, _⟩ | ⟨rfl, rfl⟩
    · exact h.symm
    · exact absurd hcu (hinv_L.parent_asymm b a hba)
  subst hua
  intro c' hc'
  have h1 := hmax c' hc'
  rw [hw_eq, ← hsym] at h1
  exact h1

private theorem heavy_edge_accepted_at_arrival [DecidableEq V] {L : List (Sym2 V × ℝ)}
    (hL : IsWeightedGrowingTreeArrival L) {u c : V} {w : ℝ} {t : ℕ} (ht : t < L.length)
    (hcu : (growingTreeMWMRun L).parent c = some u) (hLt : L[t] = (s(u, c), w))
    (hearlier : ∀ t' (ht' : t' < t), ∀ c', (growingTreeMWMRun L).parent c' = some u →
      (L[t']'(lt_trans ht' ht)).1 = s(u, c') → (L[t']'(lt_trans ht' ht)).2 < w) :
    s(u, c) ∈ (growingTreeMWMRun (L.take (t + 1))).halfMatched := by
  classical
  have htake : L.take (t + 1) = L.take t ++ [L[t]] := List.take_succ_eq_append_getElem ht
  have hLt1 : IsWeightedGrowingTreeArrival (L.take t ++ [L[t]]) := htake ▸ hL.take (t + 1)
  have hinv_t := growingTreeMWMRun_inv (L.take t) (hL.take t)
  have hinv_L := growingTreeMWMRun_inv L hL
  obtain ⟨u', v', heq', huv', hv', _, hrun⟩ := growingTreeMWMRun_append_step hLt1
  have hu_eq : u' = u := by
    have hpar_t1 : (growingTreeMWMRun (L.take (t + 1))).parent v' = some u' := by
      rw [htake, hrun, GrowingTreeMWMState.stepWith_parent]; simp
    have hpar_L : (growingTreeMWMRun L).parent v' = some u' := by
      simpa [List.take_length] using
        parent_monotone_take hL (Nat.succ_le_of_lt ht) le_rfl v' u' hpar_t1
    have hs : s(u', v') = s(u, c) := heq'.symm.trans (congrArg Prod.fst hLt)
    rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨rfl, rfl⟩
    · exact h
    · exfalso; exact hinv_L.parent_asymm v' u' hpar_L hcu
  subst hu_eq
  rw [htake, hrun]
  set S := (growingTreeMWMRun (L.take t)).halfMatched.filter (u' ∈ ·)
  by_cases hcard : S.card ≤ 1
  · rw [GrowingTreeMWMState.stepWith_halfMatched_le_one _ _ _ _ hcard]; simp [hLt]
  · have hfilt_ne : ((growingTreeMWMRun (L.take t)).entries.filter (fun q ↦ q.1 ∈ S)) ≠ [] := by
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have he₀_hm := (Finset.mem_filter.mp he₀).1
      have he₀_E : e₀ ∈ arrivalEdges (L.take t) := by
        rw [← hinv_t.m0_m1_union, Finset.mem_union] at he₀_hm
        rcases he₀_hm with h0 | h1
        · exact hinv_t.m0_match.mem_edges _ h0
        · exact hinv_t.m1_match.mem_edges _ h1
      obtain ⟨q₀, hq₀, hq₀1⟩ := List.mem_map.mp (arrivalEdges_eq_map _ ▸ he₀_E)
      intro hnil
      have hm : q₀ ∈ (growingTreeMWMRun (L.take t)).entries.filter (fun q ↦ q.1 ∈ S) :=
        List.mem_filter.mpr ⟨hinv_t.entries_eq.symm ▸ hq₀, decide_eq_true (hq₀1.symm ▸ he₀)⟩
      rw [hnil] at hm; simp at hm
    obtain ⟨q, hq⟩ := minWeightEntry_some_of_ne_nil hfilt_ne
    rw [GrowingTreeMWMState.stepWith_halfMatched_of_min _ _ _ _ hcard hq]
    have hex_child : ∃ e' ∈ S, ∃ c', (growingTreeMWMRun L).parent c' = some u' ∧
        e' = s(u', c') := by
      obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have horient : ∀ e ∈ S,
          (∃ c', (growingTreeMWMRun L).parent c' = some u' ∧ e = s(u', c')) ∨
          (∃ p', (growingTreeMWMRun L).parent u' = some p' ∧ e = s(p', u')) := by
        intro e heS
        have he_hm := (Finset.mem_filter.mp heS).1
        have hu_e := (Finset.mem_filter.mp heS).2
        have heE : e ∈ arrivalEdges (L.take t) := by
          rw [← hinv_t.m0_m1_union, Finset.mem_union] at he_hm
          rcases he_hm with h0 | h1
          · exact hinv_t.m0_match.mem_edges _ h0
          · exact hinv_t.m1_match.mem_edges _ h1
        have heEL : e ∈ arrivalEdges L := by
          rw [arrivalEdges_eq_map] at heE ⊢
          exact ((List.take_prefix t L).map Prod.fst).subset heE
        obtain ⟨par, ch, rfl, hpc⟩ := hinv_L.edge_oriented e heEL
        rcases Sym2.mem_iff.mp hu_e with rfl | rfl
        · exact Or.inl ⟨ch, hpc, rfl⟩
        · exact Or.inr ⟨par, hpc, rfl⟩
      rcases horient e₁ he₁ with h1 | ⟨p₁, hp1, rfl⟩
      · exact ⟨e₁, he₁, h1⟩
      · rcases horient e₂ he₂ with h2 | ⟨p₂, hp2, rfl⟩
        · exact ⟨e₂, he₂, h2⟩
        · rw [hp1] at hp2; injection hp2 with hp_eq; subst hp_eq; exact absurd rfl hne12
    obtain ⟨e', he'S, c', hc'u, rfl⟩ := hex_child
    have he'_hm := (Finset.mem_filter.mp he'S).1
    have he'E : s(u', c') ∈ arrivalEdges (L.take t) := by
      rw [← hinv_t.m0_m1_union, Finset.mem_union] at he'_hm
      rcases he'_hm with h0 | h1
      · exact hinv_t.m0_match.mem_edges _ h0
      · exact hinv_t.m1_match.mem_edges _ h1
    obtain ⟨q', hq'L, hq'1⟩ := List.mem_map.mp (arrivalEdges_eq_map _ ▸ he'E)
    obtain ⟨t', ht', hLt'⟩ := List.mem_iff_getElem.mp hq'L
    have ht'_lt : t' < t := by rw [List.length_take] at ht'; omega
    have hLt'_eq : L[t']'(by omega) = q' := by
      rw [← hLt']; exact (List.getElem_take (h := ht')).symm
    have hq'_lt : q'.2 < w := by
      rw [← hLt'_eq]
      exact hearlier t' ht'_lt c' hc'u (by rw [hLt'_eq]; exact hq'1)
    have hq_le : q.2 ≤ q'.2 :=
      (minWeightEntry_spec hq).2 q' (List.mem_filter.mpr
        ⟨hinv_t.entries_eq.symm ▸ hq'L, decide_eq_true (hq'1.symm ▸ he'S)⟩)
    have hlt : q.2 < L[t].2 := by rw [hLt]; linarith
    rw [ite_eq_left hlt]; simp [hLt]

/-- Inductive charging relation proving `mwm_frac_lem1`: `OnChargeChain L u t e` holds if edge `e`
is visited at prefix time `t` along the charging chain starting at the heavy child edge `(u, h_u)`.
Every non-initial step records the strictly heavier arriving edge `(a', x)` causing disposal,
which rules out Case 2 from a heavy edge. -/
private inductive OnChargeChain [DecidableEq V] (L : List (Sym2 V × ℝ)) (u : V) :
    ℕ → Sym2 V → Prop
  | start (c : V) (w : ℝ) (t : ℕ) (ht : t < L.length) :
      heavyChildEdge L u = some (s(u, c), w) →
      L[t] = (s(u, c), w) →
      s(u, c) ∈ (growingTreeMWMRun (L.take (t + 1))).halfMatched →
      OnChargeChain L u (t + 1) s(u, c)
  | step {t t' : ℕ} {a b a' b' : V} :
      t ≤ t' → t' < L.length →
      OnChargeChain L u t s(a, b) →
      (growingTreeMWMRun L).parent b = some a →
      s(a, b) ∈ (growingTreeMWMRun (L.take t')).halfMatched →
      s(a, b) ∉ (growingTreeMWMRun (L.take (t' + 1))).halfMatched →
      (a' = b ∨ a' = a) →
      (∃ x, (growingTreeMWMRun L).parent x = some a' ∧
        edgeWeight L s(a, b) < edgeWeight L s(a', x)) →
      (growingTreeMWMRun L).parent b' = some a' →
      ¬ IsHeavyEdge L s(a', b') →
      s(a', b') ∈ (growingTreeMWMRun (L.take (t' + 1))).halfMatched →
      edgeWeight L s(a, b) ≤ edgeWeight L s(a', b') →
      (∀ p', (growingTreeMWMRun L).parent a' = some p' →
        s(p', a') ∉ (growingTreeMWMRun (L.take (t' + 1))).halfMatched) →
      OnChargeChain L u (t' + 1) s(a', b')

private theorem parent_edge_arrived_before_child [DecidableEq V] {L : List (Sym2 V × ℝ)}
    (hL : IsWeightedGrowingTreeArrival L) {t : ℕ} (ht : t ≤ L.length) {a b p : V}
    (hpa : (growingTreeMWMRun L).parent a = some p)
    (hin_t : s(a, b) ∈ (growingTreeMWMRun (L.take t)).halfMatched) :
    s(p, a) ∈ arrivalEdges (L.take t) := by
  have hinv_L := growingTreeMWMRun_inv L hL
  by_contra hnot_arr
  obtain ⟨q0, hq0L, hq01⟩ :=
    List.mem_map.mp (arrivalEdges_eq_map L ▸ (hinv_L.parent_edge a p hpa).2)
  obtain ⟨k0, hk0, hLk0⟩ := List.mem_iff_getElem.mp hq0L
  have hk0_ge : t ≤ k0 := by
    by_contra hlt_k
    have : s(p, a) ∈ arrivalEdges (L.take t) := by
      rw [arrivalEdges_eq_map]
      have hlen_t : k0 < (L.take t).length := by rw [List.length_take]; omega
      exact List.mem_map.mpr ⟨(L.take t)[k0]'hlen_t, List.getElem_mem hlen_t, by
        rw [List.getElem_take, hLk0]; exact hq01⟩
    exact hnot_arr this
  have htk0 : L.take (k0 + 1) = L.take k0 ++ [L[k0]] := List.take_succ_eq_append_getElem hk0
  obtain ⟨u0, v0, heq0, _, hv0, _, hrun0⟩ :=
    growingTreeMWMRun_append_step (htk0 ▸ hL.take (k0 + 1))
  have hp_v0 : (growingTreeMWMRun L).parent v0 = some u0 := by
    have hp1 : (growingTreeMWMRun (L.take (k0 + 1))).parent v0 = some u0 := by
      rw [htk0, hrun0, GrowingTreeMWMState.stepWith_parent]; simp
    simpa [List.take_length] using parent_monotone_take hL (Nat.succ_le_of_lt hk0) le_rfl v0 u0 hp1
  have hsym : s(u0, v0) = s(p, a) := heq0.symm.trans (by rw [hLk0]; exact hq01)
  have hva_eq : v0 = a := by
    rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact absurd hp_v0 (hinv_L.parent_asymm u0 v0 hpa)
  have ha_act_t : a ∈ activeVerts (arrivalEdges (L.take t)) := by
    have hab_E : s(a, b) ∈ arrivalEdges (L.take t) := by
      have hinv_t := growingTreeMWMRun_inv (L.take t) (hL.take t)
      rw [← hinv_t.m0_m1_union, Finset.mem_union] at hin_t
      rcases hin_t with h0 | h1
      · exact hinv_t.m0_match.mem_edges _ h0
      · exact hinv_t.m1_match.mem_edges _ h1
    exact mem_activeVerts_iff.mpr ⟨s(a, b), hab_E, by simp⟩
  have ha_act_k0 : a ∈ activeVerts (arrivalEdges (L.take k0)) := by
    obtain ⟨e0, he0, hae0⟩ := mem_activeVerts_iff.mp ha_act_t
    have he0' : e0 ∈ arrivalEdges (L.take k0) := by
      rw [arrivalEdges_eq_map] at he0 ⊢
      exact ((List.take_prefix_take_left (l := L) hk0_ge).map Prod.fst).subset he0
    exact mem_activeVerts_iff.mpr ⟨e0, he0', hae0⟩
  exact hv0 (hva_eq ▸ ha_act_k0)

private theorem charge_step_exists [DecidableEq V] {L : List (Sym2 V × ℝ)}
    (hL : IsWeightedGrowingTreeArrival L) {u : V} {t : ℕ} {a b : V}
    (hchain : OnChargeChain L u t s(a, b))
    (hba : (growingTreeMWMRun L).parent b = some a)
    (ht_le : t ≤ L.length)
    (hin_t : s(a, b) ∈ (growingTreeMWMRun (L.take t)).halfMatched)
    (hnot_end : s(a, b) ∉ (growingTreeMWMRun L).halfMatched)
    (hpar_or_heavy : IsHeavyEdge L s(a, b) ∨
      ∀ p, (growingTreeMWMRun L).parent a = some p →
        s(p, a) ∉ (growingTreeMWMRun (L.take t)).halfMatched) :
    ∃ t' < L.length, ∃ a' b', t ≤ t' ∧ OnChargeChain L u (t' + 1) s(a', b') ∧
      (growingTreeMWMRun L).parent b' = some a' ∧
      s(a', b') ∈ (growingTreeMWMRun (L.take (t' + 1))).halfMatched ∧
      edgeWeight L s(a, b) ≤ edgeWeight L s(a', b') ∧
      (∀ p', (growingTreeMWMRun L).parent a' = some p' →
        s(p', a') ∉ (growingTreeMWMRun (L.take (t' + 1))).halfMatched) ∧
      ¬ IsHeavyEdge L s(a', b') := by
  classical
  have hex_disp : ∃ t' < L.length, t ≤ t' ∧
      s(a, b) ∈ (growingTreeMWMRun (L.take t')).halfMatched ∧
      s(a, b) ∉ (growingTreeMWMRun (L.take (t' + 1))).halfMatched := by
    suffices ∀ d (hd : t + d ≤ L.length),
        s(a, b) ∉ (growingTreeMWMRun (L.take (t + d))).halfMatched →
        ∃ t' < t + d, t ≤ t' ∧
          s(a, b) ∈ (growingTreeMWMRun (L.take t')).halfMatched ∧
          s(a, b) ∉ (growingTreeMWMRun (L.take (t' + 1))).halfMatched by
      have hL_eq : L.take (t + (L.length - t)) = L := by
        rw [Nat.add_sub_of_le ht_le, List.take_length]
      obtain ⟨t', ht1, ht2, h3, h4⟩ := this (L.length - t) (by omega) (by rwa [hL_eq])
      exact ⟨t', by omega, ht2, h3, h4⟩
    intro d
    induction d with
    | zero => intro _ hnot; exact absurd hin_t hnot
    | succ d ih =>
      intro hd hnot
      by_cases hm : s(a, b) ∈ (growingTreeMWMRun (L.take (t + d))).halfMatched
      · exact ⟨t + d, by omega, by omega, hm, hnot⟩
      · obtain ⟨t', h1, h2, h3, h4⟩ := ih (by omega) hm
        exact ⟨t', by omega, h2, h3, h4⟩
  obtain ⟨t', ht'_lt, ht_le_t', hin_t', hout_t'1⟩ := hex_disp
  have htake : L.take (t' + 1) = L.take t' ++ [L[t']] := List.take_succ_eq_append_getElem ht'_lt
  have hLt'1 : IsWeightedGrowingTreeArrival (L.take t' ++ [L[t']]) := htake ▸ hL.take (t' + 1)
  have hinv_t' := growingTreeMWMRun_inv (L.take t') (hL.take t')
  have hinv_L := growingTreeMWMRun_inv L hL
  obtain ⟨w, x, heq_wx, hwx, hx_new, _, hrun⟩ := growingTreeMWMRun_append_step hLt'1
  have hpar_x : (growingTreeMWMRun L).parent x = some w := by
    have hp1 : (growingTreeMWMRun (L.take (t' + 1))).parent x = some w := by
      rw [htake, hrun, GrowingTreeMWMState.stepWith_parent]; simp
    simpa [List.take_length] using parent_monotone_take hL (Nat.succ_le_of_lt ht'_lt) le_rfl x w hp1
  set S := (growingTreeMWMRun (L.take t')).halfMatched.filter (w ∈ ·)
  have hcard_gt1 : ¬ S.card ≤ 1 := by
    intro hle1
    rw [htake, hrun, GrowingTreeMWMState.stepWith_halfMatched_le_one _ _ _ _ hle1] at hout_t'1
    exact hout_t'1 (Finset.mem_insert_of_mem hin_t')
  have hmin_eq : ∃ q, minWeightEntry ((growingTreeMWMRun (L.take t')).entries.filter
      (fun r ↦ r.1 ∈ S)) = some q ∧ q.2 < L[t'].2 ∧ q.1 = s(a, b) := by
    cases hm : minWeightEntry ((growingTreeMWMRun (L.take t')).entries.filter
        (fun r ↦ r.1 ∈ S)) with
    | none =>
      rw [htake, hrun,
        GrowingTreeMWMState.stepWith_halfMatched_of_none _ _ _ _ hcard_gt1 hm] at hout_t'1
      exact absurd hin_t' hout_t'1
    | some q =>
      rw [htake, hrun,
        GrowingTreeMWMState.stepWith_halfMatched_of_min _ _ _ _ hcard_gt1 hm] at hout_t'1
      by_cases hlt : q.2 < L[t'].2
      · rw [ite_eq_left hlt] at hout_t'1
        have hq1 : q.1 = s(a, b) := by
          by_contra hne
          exact hout_t'1 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hin_t'⟩))
        exact ⟨q, rfl, hlt, hq1⟩
      · rw [ite_eq_right hlt] at hout_t'1; exact absurd hin_t' hout_t'1
  obtain ⟨q, hmin_q, hq_lt, hq1_eq⟩ := hmin_eq
  have hq_filt := (minWeightEntry_spec hmin_q).1
  have hab_S : s(a, b) ∈ S := hq1_eq ▸ of_decide_eq_true (List.mem_filter.mp hq_filt).2
  have hw_ab : w ∈ s(a, b) := (Finset.mem_filter.mp hab_S).2
  have hw_or : w = b ∨ w = a := by
    rcases Sym2.mem_iff.mp hw_ab with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hq_wt : q.2 = edgeWeight L s(a, b) := by
    have hqL : q ∈ L := (List.take_prefix t' L).subset
      (hinv_t'.entries_eq ▸ (List.mem_filter.mp hq_filt).1)
    exact (edgeWeight_eq_of_mem hL.growingTree.simple.nodup (hq1_eq ▸ hqL)).symm
  have hwx_lt : edgeWeight L s(a, b) < edgeWeight L s(w, x) := by
    have h1 : edgeWeight L s(w, x) = L[t'].2 :=
      edgeWeight_eq_of_mem hL.growingTree.simple.nodup (heq_wx ▸ List.getElem_mem ht'_lt)
    rw [h1, ← hq_wt]; exact hq_lt
  have hwx_wt : edgeWeight L s(a, b) ≤ edgeWeight L s(w, x) := le_of_lt hwx_lt
  -- If `w = a`, then `s(a, b)` cannot be heavy, so `hpar_gone` holds at `a`!
  have hpar_gone_if_a : w = a →
      ∀ p, (growingTreeMWMRun L).parent a = some p →
        s(p, a) ∉ (growingTreeMWMRun (L.take t)).halfMatched := by
    intro hwa
    rcases hpar_or_heavy with hheavy | hgone
    · exfalso
      have hmax := heavy_edge_max_child hL hba hheavy x (hwa ▸ hpar_x)
      rw [hwa] at hwx_lt; linarith
    · exact hgone
  have hwx_in : s(w, x) ∈ (growingTreeMWMRun (L.take (t' + 1))).halfMatched := by
    rw [htake, hrun, GrowingTreeMWMState.stepWith_halfMatched_of_min _ _ _ _ hcard_gt1 hmin_q,
      ite_eq_left hq_lt, heq_wx]; simp
  obtain ⟨e_other, he_other_S, hne_other⟩ : ∃ e_other ∈ S, e_other ≠ s(a, b) := by
    obtain ⟨e₁, h1, e₂, h2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    by_cases h1ab : e₁ = s(a, b)
    · exact ⟨e₂, h2, fun h ↦ hne (h1ab.trans h.symm)⟩
    · exact ⟨e₁, h1, h1ab⟩
  have he_other_in : e_other ∈ (growingTreeMWMRun (L.take (t' + 1))).halfMatched := by
    rw [htake, hrun, GrowingTreeMWMState.stepWith_halfMatched_of_min _ _ _ _ hcard_gt1 hmin_q,
      ite_eq_left hq_lt]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨hq1_eq.symm ▸ hne_other, (Finset.mem_filter.mp he_other_S).1⟩)
  have he_other_E : e_other ∈ arrivalEdges (L.take t') := by
    have hm := (Finset.mem_filter.mp he_other_S).1
    rw [← hinv_t'.m0_m1_union, Finset.mem_union] at hm
    rcases hm with h0 | h1
    · exact hinv_t'.m0_match.mem_edges _ h0
    · exact hinv_t'.m1_match.mem_edges _ h1
  have he_other_EL : e_other ∈ arrivalEdges L := by
    rw [arrivalEdges_eq_map] at he_other_E ⊢
    exact ((List.take_prefix t' L).map Prod.fst).subset he_other_E
  obtain ⟨y, hyw, he_other_eq⟩ : ∃ y, (growingTreeMWMRun L).parent y = some w ∧
      e_other = s(w, y) := by
    obtain ⟨par, ch, rfl, hpc⟩ := hinv_L.edge_oriented e_other he_other_EL
    rcases Sym2.mem_iff.mp (Finset.mem_filter.mp he_other_S).2 with rfl | rfl
    · exact ⟨ch, hpc, rfl⟩
    · exfalso
      rcases hw_or with rfl | rfl
      · rw [hba] at hpc; injection hpc with hEq; subst hEq; exact hne_other rfl
      · have hgone_t := hpar_gone_if_a rfl par hpc
        have hpar_in_t := parent_edge_arrived_before_child hL ht_le hpc hin_t
        exact halfMatched_disposed_never_returns hL ht_le_t' (le_of_lt ht'_lt) hpar_in_t hgone_t
          (Finset.mem_filter.mp he_other_S).1
  have hxy_ne : x ≠ y := fun h ↦
    hx_new (mem_activeVerts_iff.mpr ⟨e_other, he_other_E, by rw [he_other_eq, h]; simp⟩)
  have hwy_wt : edgeWeight L s(a, b) ≤ edgeWeight L s(w, y) := by
    obtain ⟨qy, hqy_t', hqy1⟩ := List.mem_map.mp (arrivalEdges_eq_map _ ▸ he_other_E)
    have hq_le_qy : q.2 ≤ qy.2 := (minWeightEntry_spec hmin_q).2 qy
      (List.mem_filter.mpr
        ⟨hinv_t'.entries_eq.symm ▸ hqy_t', decide_eq_true (hqy1.symm ▸ he_other_S)⟩)
    have hqyL : qy ∈ L := (List.take_prefix t' L).subset hqy_t'
    have hwy_eq : edgeWeight L s(w, y) = qy.2 :=
      edgeWeight_eq_of_mem hL.growingTree.simple.nodup ((hqy1.trans he_other_eq) ▸ hqyL)
    rw [hwy_eq, ← hq_wt]; exact hq_le_qy
  have hw_par_gone : ∀ p', (growingTreeMWMRun L).parent w = some p' →
      s(p', w) ∉ (growingTreeMWMRun (L.take (t' + 1))).halfMatched := by
    intro p' hpw
    rcases hw_or with rfl | rfl
    · rw [hba] at hpw; injection hpw with hEq; subst hEq; exact hout_t'1
    · have hgone_t := hpar_gone_if_a rfl p' hpw
      have hpar_in_t := parent_edge_arrived_before_child hL ht_le hpw hin_t
      exact halfMatched_disposed_never_returns hL (by omega) (Nat.succ_le_of_lt ht'_lt)
        hpar_in_t hgone_t
  have hnot_both_heavy : ¬ (IsHeavyEdge L s(w, x) ∧ IsHeavyEdge L s(w, y)) := by
    rintro ⟨⟨u₁, p₁, hp₁, he₁⟩, ⟨u₂, p₂, hp₂, he₂⟩⟩
    have huniq_par : ∀ u' p' z, (growingTreeMWMRun L).parent z = some w →
        heavyChildEdge L u' = some p' → p'.1 = s(w, z) → u' = w := by
      intro u' p' z hzw hhc hp1
      obtain ⟨_, hi, hpi, _, _⟩ := maxWeightEntry_spec hhc
      have hfilt := List.mem_filter.mp (hpi ▸ List.getElem_mem hi)
      obtain ⟨c', hc'u', hc'eq⟩ := of_decide_eq_true hfilt.2
      have hs : s(u', c') = s(w, z) := hc'eq.symm.trans hp1
      rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hzw (hinv_L.parent_asymm c' u' hc'u')
    have hu1 : u₁ = w := huniq_par u₁ p₁ x hpar_x hp₁ he₁
    have hu2 : u₂ = w := huniq_par u₂ p₂ y hyw hp₂ he₂
    rw [hu1] at hp₁; rw [hu2] at hp₂
    rw [hp₁] at hp₂; injection hp₂ with hp_eq
    have hs : s(w, x) = s(w, y) := he₁.symm.trans ((congrArg Prod.fst hp_eq).trans he₂)
    rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h1, _⟩
    · exact hxy_ne h
    · exact (hinv_L.parent_edge y w hyw).1 h1.symm
  by_cases hxh : IsHeavyEdge L s(w, x)
  · have hy_nh : ¬ IsHeavyEdge L s(w, y) := fun hyh ↦ hnot_both_heavy ⟨hxh, hyh⟩
    refine ⟨t', ht'_lt, w, y, ht_le_t',
      OnChargeChain.step ht_le_t' ht'_lt hchain hba hin_t' hout_t'1 hw_or
        ⟨x, hpar_x, hwx_lt⟩ hyw hy_nh (he_other_eq ▸ he_other_in) hwy_wt hw_par_gone,
      hyw, he_other_eq ▸ he_other_in, hwy_wt, hw_par_gone, hy_nh⟩
  · refine ⟨t', ht'_lt, w, x, ht_le_t',
      OnChargeChain.step ht_le_t' ht'_lt hchain hba hin_t' hout_t'1 hw_or
        ⟨x, hpar_x, hwx_lt⟩ hpar_x hxh hwx_in hwx_wt hw_par_gone,
      hpar_x, hwx_in, hwx_wt, hw_par_gone, hxh⟩

private theorem onChargeChain_nonheavy_has_parent [DecidableEq V] {L : List (Sym2 V × ℝ)}
    (hL : IsWeightedGrowingTreeArrival L) {u : V} {t : ℕ} {e : Sym2 V}
    (hc : OnChargeChain L u t e) :
    (IsHeavyEdge L e ∧ ∃ c, e = s(u, c) ∧ (growingTreeMWMRun L).parent c = some u) ∨
    (¬ IsHeavyEdge L e ∧ ∃ a b p, e = s(a, b) ∧
      (growingTreeMWMRun L).parent b = some a ∧
      (growingTreeMWMRun L).parent a = some p ∧
      ∃ t₀, OnChargeChain L u t₀ s(p, a)) := by
  classical
  have hinv_L := growingTreeMWMRun_inv L hL
  induction hc with
  | start c w t ht hhc _ _ =>
    left
    have hcu : (growingTreeMWMRun L).parent c = some u := by
      obtain ⟨_, hi, hpi, _, _⟩ := maxWeightEntry_spec hhc
      have hfilt := List.mem_filter.mp (hpi ▸ List.getElem_mem hi)
      obtain ⟨c', hc'u, hc'eq⟩ := of_decide_eq_true hfilt.2
      rcases Sym2.eq_iff.mp hc'eq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc'u
      · exact hc'u
    exact ⟨⟨u, (s(u, c), w), hhc, rfl⟩, c, rfl, hcu⟩
  | @step t t' a b a' b' _ _ hprev hba _ _ ha'_or hstrict hb'a' hnh' _ _ _ ih =>
    right
    rcases ha'_or with h1 | h1
    · subst h1; exact ⟨hnh', a', b', a, rfl, hb'a', hba, t, hprev⟩
    · subst h1
      rcases ih with ⟨hprev_heavy, _, _, _⟩ | ⟨_, a0, b0, p0, heq0, hb0a0, ha0p0, t0, hc0⟩
      · exfalso
        obtain ⟨x, hxa, hlt⟩ := hstrict
        have hmax := heavy_edge_max_child hL hba hprev_heavy x hxa
        linarith
      · have ha0 : a0 = a' := by
          rcases Sym2.eq_iff.mp heq0 with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact absurd hba (hinv_L.parent_asymm a' b hb0a0)
        subst ha0
        exact ⟨hnh', a0, b', p0, rfl, hb'a', ha0p0, t0, hc0⟩

/-- Disjointness of charging chains: no edge `e` can lie on the charging chains of two distinct
non-leaf vertices `u₁ ≠ u₂` (`main.tex:980-990`). -/
private theorem onChargeChain_unique [DecidableEq V] {L : List (Sym2 V × ℝ)}
    (hL : IsWeightedGrowingTreeArrival L) :
    ∀ d (e : Sym2 V) (u₁ u₂ : V) (t₁ t₂ : ℕ),
      (∀ a b, e = s(a, b) → (growingTreeMWMRun L).parent b = some a →
        (growingTreeMWMRun L).depth a = d) →
      OnChargeChain L u₁ t₁ e → OnChargeChain L u₂ t₂ e → u₁ = u₂ := by
  have hinv_L := growingTreeMWMRun_inv L hL
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro e u₁ u₂ t₁ t₂ hdep hc1 hc2
    rcases onChargeChain_nonheavy_has_parent hL hc1 with
      ⟨hh1, c₁, rfl, hc1u⟩ | ⟨hnh1, a₁, b₁, p₁, rfl, hb1a1, ha1p1, t01, hprev1⟩
    · rcases onChargeChain_nonheavy_has_parent hL hc2 with
        ⟨_, c₂, heq2, hc2u⟩ | ⟨hnh2, _⟩
      · rcases Sym2.eq_iff.mp heq2 with ⟨h, _⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact absurd hc2u (hinv_L.parent_asymm c₁ u₁ hc1u)
      · exact absurd hh1 hnh2
    · rcases onChargeChain_nonheavy_has_parent hL hc2 with
        ⟨hh2, _⟩ | ⟨_, a₂, b₂, p₂, heq2, hb2a2, ha2p2, t02, hprev2⟩
      · exact absurd hh2 hnh1
      · have ha_eq : a₁ = a₂ := by
          rcases Sym2.eq_iff.mp heq2 with ⟨h, _⟩ | ⟨rfl, rfl⟩
          · exact h
          · exact absurd hb2a2 (hinv_L.parent_asymm b₁ a₁ hb1a1)
        subst ha_eq
        rw [ha1p1] at ha2p2; injection ha2p2 with hp_eq; subst hp_eq
        have hd_a1 : (growingTreeMWMRun L).depth a₁ = d := hdep a₁ b₁ rfl hb1a1
        have hd_p1 : (growingTreeMWMRun L).depth p₁ < d := by
          have := hinv_L.parent_depth a₁ p₁ ha1p1; omega
        refine ih ((growingTreeMWMRun L).depth p₁) hd_p1 s(p₁, a₁) u₁ u₂ t01 t02 ?_ hprev1 hprev2
        intro a' b' heq' hb'a'
        rcases Sym2.eq_iff.mp heq' with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd hb'a' (hinv_L.parent_asymm a₁ p₁ ha1p1)

private theorem chargeTarget_exists [DecidableEq V] {L : List (Sym2 V × ℝ)}
    (hL : IsWeightedGrowingTreeArrival L) {u : V} (hnl : (growingTreeMWMRun L).IsNonLeaf u) :
    ∃ e ∈ (growingTreeMWMRun L).halfMatched,
      heavyChildWeight L u ≤ edgeWeight L e ∧ ∃ t, OnChargeChain L u t e := by
  obtain ⟨c, w, hhc, hcu, _, hw_eq, _, t₀, ht₀, hLt₀, hearlier⟩ := heavyChildEdge_spec hL hnl
  have hacc := heavy_edge_accepted_at_arrival hL ht₀ hcu hLt₀ hearlier
  have hstart : OnChargeChain L u (t₀ + 1) s(u, c) :=
    OnChargeChain.start c w t₀ ht₀ hhc hLt₀ hacc
  have hheavy0 : IsHeavyEdge L s(u, c) := ⟨u, (s(u, c), w), hhc, rfl⟩
  have hstep_all : ∀ k (t : ℕ) (a b : V),
      L.length - t = k → t ≤ L.length →
      OnChargeChain L u t s(a, b) →
      (growingTreeMWMRun L).parent b = some a →
      s(a, b) ∈ (growingTreeMWMRun (L.take t)).halfMatched →
      (IsHeavyEdge L s(a, b) ∨ ∀ p, (growingTreeMWMRun L).parent a = some p →
        s(p, a) ∉ (growingTreeMWMRun (L.take t)).halfMatched) →
      ∃ e ∈ (growingTreeMWMRun L).halfMatched,
        edgeWeight L s(a, b) ≤ edgeWeight L e ∧ ∃ t_end, OnChargeChain L u t_end e := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro t a b hk ht_le hch hba hin hpar
      by_cases hend : s(a, b) ∈ (growingTreeMWMRun L).halfMatched
      · exact ⟨s(a, b), hend, le_rfl, t, hch⟩
      · obtain ⟨t', ht'_lt, a', b', ht_le_t', hch', hb'a', hin', hwt', hpar', _⟩ :=
          charge_step_exists hL hch hba ht_le hin hend hpar
        have hlt_k : L.length - (t' + 1) < k := by omega
        obtain ⟨e, he_hm, he_wt, t_end, hch_end⟩ :=
          ih (L.length - (t' + 1)) hlt_k (t' + 1) a' b' rfl (Nat.succ_le_of_lt ht'_lt)
            hch' hb'a' hin' (Or.inr hpar')
        exact ⟨e, he_hm, hwt'.trans he_wt, t_end, hch_end⟩
  obtain ⟨e, he_hm, he_wt, t_end, hch_end⟩ :=
    hstep_all (L.length - (t₀ + 1)) (t₀ + 1) u c rfl (Nat.succ_le_of_lt ht₀)
      hstart hcu hacc (Or.inl hheavy0)
  have hhcw : heavyChildWeight L u = edgeWeight L s(u, c) := by
    unfold heavyChildWeight; rw [hhc]; exact hw_eq
  exact ⟨e, he_hm, hhcw ▸ he_wt, t_end, hch_end⟩

/-- **Lemma `mwm_frac_lem1`** (`main.tex:952`): the total weight of edges in `M_F` maintained by
Algorithm 5 is at least the sum of heavy child edge weights over all non-leaf vertices. -/
theorem mwm_frac_lem1 [DecidableEq V] {L : List (Sym2 V × ℝ)}
    (hL : IsWeightedGrowingTreeArrival L) :
    ∑ u ∈ (by
        classical
        exact (activeVertsFinset (arrivalEdges L)).filter
          (fun u ↦ (growingTreeMWMRun L).IsNonLeaf u)),
      heavyChildWeight L u ≤
      ∑ e ∈ (growingTreeMWMRun L).halfMatched, edgeWeight L e := by
  classical
  have hinv := growingTreeMWMRun_inv L hL
  set U := (activeVertsFinset (arrivalEdges L)).filter
    (fun u ↦ (growingTreeMWMRun L).IsNonLeaf u)
  have hch_all : ∀ u ∈ U, ∃ e ∈ (growingTreeMWMRun L).halfMatched,
      heavyChildWeight L u ≤ edgeWeight L e ∧ ∃ t, OnChargeChain L u t e := by
    intro u hu
    have hnl : (growingTreeMWMRun L).IsNonLeaf u := (Finset.mem_filter.mp hu).2
    exact chargeTarget_exists hL hnl
  let μ : V → Sym2 V := fun u ↦
    if h : u ∈ U then (hch_all u h).choose else (growingTreeMWMRun L).halfMatched.toList.headD
      (s(u, u))
  have hμ_mem : ∀ u ∈ U, μ u ∈ (growingTreeMWMRun L).halfMatched := fun u hu ↦ by
    dsimp only [μ]; rw [dite_eq_left hu]; exact (hch_all u hu).choose_spec.1
  have hμ_wt : ∀ u ∈ U, heavyChildWeight L u ≤ edgeWeight L (μ u) := fun u hu ↦ by
    dsimp only [μ]; rw [dite_eq_left hu]; exact (hch_all u hu).choose_spec.2.1
  have hμ_ch : ∀ u ∈ U, ∃ t, OnChargeChain L u t (μ u) := fun u hu ↦ by
    dsimp only [μ]; rw [dite_eq_left hu]; exact (hch_all u hu).choose_spec.2.2
  have hμ_inj : Set.InjOn μ (U : Set V) := by
    intro u₁ hu₁ u₂ hu₂ heq
    obtain ⟨t₁, hc1⟩ := hμ_ch u₁ hu₁
    obtain ⟨t₂, hc2⟩ := hμ_ch u₂ hu₂
    have heE : μ u₁ ∈ arrivalEdges L := by
      have hm := hμ_mem u₁ hu₁
      rw [← hinv.m0_m1_union, Finset.mem_union] at hm
      rcases hm with h0 | h1
      · exact hinv.m0_match.mem_edges _ h0
      · exact hinv.m1_match.mem_edges _ h1
    obtain ⟨par, ch, hpar_eq, hpc⟩ := hinv.edge_oriented (μ u₁) heE
    refine onChargeChain_unique hL ((growingTreeMWMRun L).depth par) (μ u₁) u₁ u₂ t₁ t₂ ?_
      hc1 (heq ▸ hc2)
    intro a b hab hba
    have hsym : s(a, b) = s(par, ch) := hab.symm.trans hpar_eq
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hpc (hinv.parent_asymm b a hba)
  have hwt_nonneg : ∀ e ∈ (growingTreeMWMRun L).halfMatched, 0 ≤ edgeWeight L e := by
    intro e he
    have heE : e ∈ arrivalEdges L := by
      rw [← hinv.m0_m1_union, Finset.mem_union] at he
      rcases he with h0 | h1
      · exact hinv.m0_match.mem_edges _ h0
      · exact hinv.m1_match.mem_edges _ h1
    obtain ⟨⟨e', w'⟩, hpL, hp1⟩ := List.mem_map.mp (arrivalEdges_eq_map L ▸ heE)
    dsimp only at hp1; subst hp1
    rw [edgeWeight_eq_of_mem hL.growingTree.simple.nodup hpL]
    exact hL.nonneg _ hpL
  calc ∑ u ∈ U, heavyChildWeight L u
      ≤ ∑ u ∈ U, edgeWeight L (μ u) := Finset.sum_le_sum hμ_wt
    _ = ∑ e ∈ U.image μ, edgeWeight L e := (Finset.sum_image hμ_inj).symm
    _ ≤ ∑ e ∈ (growingTreeMWMRun L).halfMatched, edgeWeight L e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hμ_mem)
          fun e he _ ↦ hwt_nonneg e he

/-- **Lemma `mwm_frac_1/2`** (`main.tex:994-1002`): Algorithm 5 (`growingTreeMWMFracAlg`) is
`1/2`-competitive for MWM on Growing Trees. -/
theorem growingTreeMWMFracAlg_isCompetitive [DecidableEq V] :
    (growingTreeMWMFracAlg (V := V)).IsCompetitive (1 / 2) := by
  classical
  rw [WeightedFracOnlineAlg.isCompetitive_iff]
  intro L hL M hM
  have hinv := growingTreeMWMRun_inv L hL
  set U := (activeVertsFinset (arrivalEdges L)).filter
    (fun u ↦ (growingTreeMWMRun L).IsNonLeaf u)
  let α : V → ℝ := fun u ↦ if (growingTreeMWMRun L).IsNonLeaf u then
    (1 / 2 : ℝ) * heavyChildWeight L u else 0
  have hhc_nonneg : ∀ u, 0 ≤ heavyChildWeight L u := by
    intro u; unfold heavyChildWeight
    cases hhc : heavyChildEdge L u with
    | none => exact le_rfl
    | some p =>
      obtain ⟨_, hi, hpi, _, _⟩ := maxWeightEntry_spec hhc
      have hpL : p ∈ L := (List.mem_filter.mp (hpi ▸ List.getElem_mem hi)).1
      exact hL.nonneg p hpL
  have hα_nonneg : ∀ v, 0 ≤ α v := fun v ↦ by
    dsimp only [α]; split_ifs
    · exact mul_nonneg (by norm_num) (hhc_nonneg v)
    · exact le_rfl
  have hfrac_eq : fracWeight L ((growingTreeMWMFracAlg (V := V)).frac L) =
      (1 / 2 : ℝ) * ∑ e ∈ (growingTreeMWMRun L).halfMatched, edgeWeight L e := by
    rw [fracWeight_eq_sum]
    have hsub : (growingTreeMWMRun L).halfMatched ⊆ (arrivalEdges L).toFinset := by
      intro e he
      rw [List.mem_toFinset]
      rw [← hinv.m0_m1_union, Finset.mem_union] at he
      rcases he with h0 | h1
      · exact hinv.m0_match.mem_edges _ h0
      · exact hinv.m1_match.mem_edges _ h1
    calc ∑ e ∈ (arrivalEdges L).toFinset, (growingTreeMWMFracAlg (V := V)).frac L e *
            edgeWeight L e
        = ∑ e ∈ (growingTreeMWMRun L).halfMatched,
            (growingTreeMWMFracAlg (V := V)).frac L e * edgeWeight L e := by
          symm
          refine Finset.sum_subset hsub fun e _ hnot ↦ ?_
          rw [growingTreeMWMFracAlg_frac, ite_eq_right hnot, zero_mul]
      _ = ∑ e ∈ (growingTreeMWMRun L).halfMatched, (1 / 2 : ℝ) * edgeWeight L e := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [growingTreeMWMFracAlg_frac, ite_eq_left he]
      _ = (1 / 2 : ℝ) * ∑ e ∈ (growingTreeMWMRun L).halfMatched, edgeWeight L e := by
          rw [Finset.mul_sum]
  have hrev : ∑ v ∈ activeVertsFinset (arrivalEdges L), α v ≤
      fracWeight L ((growingTreeMWMFracAlg (V := V)).frac L) := by
    have hsum_α : ∑ v ∈ activeVertsFinset (arrivalEdges L), α v =
        (1 / 2 : ℝ) * ∑ u ∈ U, heavyChildWeight L u := by
      rw [Finset.mul_sum]
      have hsub : U ⊆ activeVertsFinset (arrivalEdges L) := Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hnl : (growingTreeMWMRun L).IsNonLeaf u := (Finset.mem_filter.mp hu).2
        dsimp only [α]; rw [ite_eq_left hnl]
      · intro v hv hnot
        have hnnl : ¬ (growingTreeMWMRun L).IsNonLeaf v := fun hnl ↦
          hnot (Finset.mem_filter.mpr ⟨hv, hnl⟩)
        dsimp only [α]; rw [ite_eq_right hnnl]
    rw [hsum_α, hfrac_eq]
    have hlem := mwm_frac_lem1 hL
    linarith
  refine primalDual_weighted hL.growingTree.simple hM hα_nonneg hrev ?_
  intro e he u v heq
  obtain ⟨par, ch, hpar_eq, hpc⟩ := hinv.edge_oriented e he
  have hnl_par : (growingTreeMWMRun L).IsNonLeaf par := ⟨ch, hpc⟩
  obtain ⟨c, w, hhc, _, _, _, hmax, _⟩ := heavyChildEdge_spec hL hnl_par
  have hw_le : edgeWeight L e ≤ heavyChildWeight L par := by
    rw [hpar_eq]; unfold heavyChildWeight; rw [hhc]; exact hmax ch hpc
  have hα_par : (1 / 2 : ℝ) * edgeWeight L e ≤ α par := by
    dsimp only [α]; rw [ite_eq_left hnl_par]; linarith
  have hsym : s(u, v) = s(par, ch) := heq.symm.trans hpar_eq
  rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · linarith [hα_nonneg v]
  · linarith [hα_nonneg u]

/-- Tightness remark (`main.tex:1004-1009`): on a single-edge growing tree `[(s(u, v), w)]` with
`w > 0`, Algorithm 5 achieves fractional weight exactly `(1 / 2) * OPT`. -/
theorem growingTreeMWMFracAlg_tight_single_edge [DecidableEq V] {u v : V} (huv : u ≠ v)
    {w : ℝ} (hw : 0 ≤ w) :
    let L : List (Sym2 V × ℝ) := [(s(u, v), w)]
    IsWeightedGrowingTreeArrival L ∧
    IsEdgeMatching (arrivalEdges L) {s(u, v)} ∧
    fracWeight L ((growingTreeMWMFracAlg (V := V)).frac L) =
      (1 / 2 : ℝ) * matchingWeight L {s(u, v)} := by
  classical
  intro L
  have hEL : arrivalEdges L = [s(u, v)] := arrivalEdges_singleton (s(u, v), w)
  have hgt : IsGrowingTreeArrival (arrivalEdges L) := by
    rw [hEL]
    refine ⟨⟨by simp, fun e he ↦ ?_⟩, fun i hi hlen ↦ ?_⟩
    · rw [List.mem_singleton.mp he]; simpa [Sym2.mk_isDiag_iff] using huv
    · simp at hlen; omega
  have hL : IsWeightedGrowingTreeArrival L := ⟨hgt, fun p hp ↦ by
    simp only [L, List.mem_singleton] at hp; rw [hp]; exact hw⟩
  have hM : IsEdgeMatching (arrivalEdges L) {s(u, v)} :=
    ⟨fun e he ↦ by rw [hEL, Finset.mem_singleton.mp he]; simp,
     fun e he ↦ by simp [Finset.mem_singleton.mp he, Sym2.mk_isDiag_iff, huv],
     fun _ h1 _ h2 hne ↦ absurd ((Finset.mem_singleton.mp h1).trans
       (Finset.mem_singleton.mp h2).symm) hne⟩
  refine ⟨hL, hM, ?_⟩
  have hrun : (growingTreeMWMRun L).halfMatched = {s(u, v)} := by
    have hL_eq : L = [] ++ [(s(u, v), w)] := rfl
    obtain ⟨u', v', _, _, _, _, hr⟩ := growingTreeMWMRun_append_step (hL_eq ▸ hL)
    rw [hL_eq, hr, growingTreeMWMRun_nil, GrowingTreeMWMState.stepWith_halfMatched_le_one]
    · simp [GrowingTreeMWMState.empty_halfMatched]
    · simp [GrowingTreeMWMState.empty_halfMatched]
  have hwt : edgeWeight L s(u, v) = w :=
    edgeWeight_eq_of_mem hgt.simple.nodup (by simp [L])
  rw [fracWeight_eq_sum, matchingWeight_eq_sum, hEL]
  simp [growingTreeMWMFracAlg_frac, hrun, hwt]

/-- **Theorem 4** (`thm:weightedalg`, `main.tex:1010`): there exists a `1/2`-competitive ordinal
randomized online matching algorithm for MWM on Growing Trees. -/
theorem thm_weighted_growingTree_alg [DecidableEq V] :
    ∃ R : WeightedRandOnlineAlg V IsWeightedGrowingTreeArrival,
      R.IsCompetitive (1 / 2) ∧ R.IsOrdinal :=
  rounding_weightedGrowingTree (growingTreeMWMFracAlg (V := V))
    growingTreeMWMFracAlg_isCompetitive growingTreeMWMFracAlg_isOrdinal

/-- **Section 6.1.1** (`main.tex:1011-1018`): the 1-bit-of-randomness ordinal algorithm
`growingTreeMWMOneBitAlg` (uniform over the two deterministic matchings `m0` and `m1`) is
`1/2`-competitive and ordinal for MWM on Growing Trees. -/
theorem thm_weighted_growingTree_oneBit [DecidableEq V] :
    (growingTreeMWMOneBitAlg (V := V)).IsCompetitive (1 / 2) ∧
    (growingTreeMWMOneBitAlg (V := V)).IsOrdinal ∧
    (growingTreeMWMOneBitAlg (V := V)).support ⊆
      {growingTreeMWMDet0 (V := V), growingTreeMWMDet1 (V := V)} := by
  refine ⟨?_, growingTreeMWMOneBitAlg_isOrdinal, growingTreeMWMOneBitAlg_support⟩
  rw [WeightedDistDetOnlineAlg.isCompetitive_iff]
  intro L hL M hM
  rw [growingTreeMWMOneBitAlg_expectedWeight hL]
  exact (WeightedFracOnlineAlg.isCompetitive_iff.mp growingTreeMWMFracAlg_isCompetitive) L hL M hM

end WeightedGrowingTreeAnalysis

end Papers.arxiv_2410_21727

end
