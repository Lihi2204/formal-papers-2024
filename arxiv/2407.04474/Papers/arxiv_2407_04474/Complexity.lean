module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Kurt Mehlhorn, Nidhi
   Rathi, "Welfare-Optimal Serial Dictatorships have Polynomial Query Complexity",
   arXiv:2407.04474, https://arxiv.org/abs/2407.04474. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.RandomAssignment.Basic
public import CslibFrontier.GameTheory.RandomAssignment.RandomSerialDictatorship
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2407_04474.Algorithm
public import Papers.arxiv_2407_04474.Defs
public import Papers.arxiv_2407_04474.Invariants
public import Papers.arxiv_2407_04474.PoSD
public import Papers.arxiv_2407_04474.Progress

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Potential Function and Polynomial Query Complexity (Theorem 4.2)

This module proves the global potential-function decrease and polynomial query complexity bounds
of Caragiannis, Mehlhorn, and Rathi (`arXiv:2407.04474`):

* **Global additive potential**: `potential G st = (n^2 - |E*|) + weightPotential + ∑ i,
  agentRankPotential i`, bounded after Phase 2 by `n^2 * (n - 1)` and strictly decreasing by at
  least `1` on every non-terminating iteration of Algorithm 1.
* **Theorem 4.2** (`thm:matching-poly`, `main.tex:292-294, 570-582`): Algorithm 1 terminates
  with a welfare-optimal action sequence using at most `n^5` queries (in fact `≤ n^4` distinct
  queries for every `n : ℕ`, `≤ n^4` raw single-pass calls for `n ≥ 2`, and `≤ n^5` raw two-pass
  calls for `n ≥ 2`).
* **Section 3 specialization** (`main.tex:218, 265-280`): when incident edge weights are pairwise
  distinct, Case `(C4)` never occurs and Algorithm 1 uses at most `n^4` queries.
* **Theorem 4.3** (repaired existential form, `thm:matching-proxy`, `main.tex:299-311`).
-/

public section

namespace Papers.arxiv_2407_04474

open Cslib.GameTheory.RandomAssignment

/-! ### Global additive potential function -/

/-- The weight-slack potential term counting strictly better-ranked items with weight `< w'(i, j)`.
-/
@[expose] noncomputable def weightPotential {n : ℕ} (G : OSMInstance n) (px : ProxyState n) : ℕ :=
  by
  classical
  exact ∑ i : Fin n, ∑ j : Fin n,
    (Finset.univ.filter fun t : Fin n =>
      (G.profile i).symm t < (G.profile i).symm j ∧ G.weight i t < px.weight' i j).card

/-- Global natural-number potential function strictly decreasing on every non-terminating
iteration of Algorithm 1:
`Φ = (n^2 - |E*|) + weightPotential + ∑ i, agentRankPotential i`. -/
@[expose] noncomputable def potential {n : ℕ} (G : OSMInstance n) (st : AlgState n) : ℕ :=
  (n ^ 2 - st.proxy.knownEdges.card) + weightPotential G st.proxy +
    ∑ i : Fin n, agentRankPotential G st.proxy i

private lemma sq_sub_self_eq' (n : ℕ) : n ^ 2 - n = n * (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [sq, Nat.add_sub_cancel]
    have h : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

private lemma sum_sub_one_fin (n : ℕ) :
    (∑ k : Fin n, (k.val - 1)) = (n - 1) * (n - 2) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.add_sub_cancel]
    cases m with
    | zero => simp
    | succ k =>
      have hk1 : k + 1 - 1 = k := by omega
      have hk2 : k + 1 - 2 = k - 1 := by omega
      have hk3 : k + 1 + 1 - 2 = k := by omega
      rw [hk1, hk2, hk3]
      have hmul : (k + 1) * k = k * (k - 1) + 2 * k := by
        cases k with
        | zero => simp
        | succ r =>
          simp only [Nat.add_sub_cancel]
          ring
      omega

private lemma weightPotential_le {n : ℕ} {G : OSMInstance n} {st : AlgState n}
    (hinv : AlgInvariant G st) :
    weightPotential G st.proxy ≤ n * ((n - 1) * (n - 2) / 2) := by
  classical
  unfold weightPotential
  calc
    ∑ i : Fin n, ∑ j : Fin n,
        (Finset.univ.filter fun t : Fin n =>
          (G.profile i).symm t < (G.profile i).symm j ∧ G.weight i t < st.proxy.weight' i j).card
      ≤ ∑ i : Fin n, ∑ j : Fin n, (((G.profile i).symm j).val - 1) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have htop_not : queryItem G.profile (emptyQuery i) ∉
            Finset.univ.filter (fun t : Fin n =>
              (G.profile i).symm t < (G.profile i).symm j ∧
                G.weight i t < st.proxy.weight' i j) := by
          rw [Finset.mem_filter]
          rintro ⟨_, _, hlt⟩
          have hle := hinv.weight_le_top i j
          rw [queryValue_eq, emptyQuery_agent] at hle
          linarith
        have htop_rank : ((G.profile i).symm (queryItem G.profile (emptyQuery i))).val = 0 := by
          rw [queryItem_emptyQuery, Equiv.symm_apply_apply]
        have hsub : (Finset.univ.filter fun t : Fin n =>
            (G.profile i).symm t < (G.profile i).symm j ∧
              G.weight i t < st.proxy.weight' i j) ⊆
            Finset.univ.filter fun t : Fin n =>
              0 < ((G.profile i).symm t).val ∧
                ((G.profile i).symm t).val < ((G.profile i).symm j).val := by
          intro t ht
          rw [Finset.mem_filter] at ht ⊢
          refine ⟨Finset.mem_univ _, ?_, ht.2.1⟩
          by_contra h0
          have hv0 : ((G.profile i).symm t).val = 0 := by omega
          have heqt : t = queryItem G.profile (emptyQuery i) :=
            (G.profile i).symm.injective (Fin.ext (by omega))
          exact htop_not (heqt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2⟩)
        calc
          (Finset.univ.filter fun t : Fin n =>
              (G.profile i).symm t < (G.profile i).symm j ∧
                G.weight i t < st.proxy.weight' i j).card
            ≤ (Finset.univ.filter fun t : Fin n =>
                0 < ((G.profile i).symm t).val ∧
                  ((G.profile i).symm t).val < ((G.profile i).symm j).val).card :=
              Finset.card_le_card hsub
          _ = (((G.profile i).symm j).val - 1) := by
              have hbij :
                  (Finset.univ.filter fun t : Fin n =>
                    0 < ((G.profile i).symm t).val ∧
                      ((G.profile i).symm t).val < ((G.profile i).symm j).val).card =
                  (Finset.Ico 1 ((G.profile i).symm j).val).card := by
                refine Finset.card_nbij (fun t => ((G.profile i).symm t).val) ?_ ?_ ?_
                · intro t ht
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
                  exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨ht.1, ht.2⟩)
                · intro a _ b _ hab
                  exact (G.profile i).symm.injective (Fin.ext hab)
                · intro m hm
                  simp only [Finset.mem_coe, Finset.mem_Ico] at hm
                  have hmn : m < n := lt_trans hm.2 ((G.profile i).symm j).isLt
                  refine ⟨G.profile i ⟨m, hmn⟩, ?_, by simp⟩
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                    Equiv.symm_apply_apply]
                  omega
              rw [hbij, Nat.card_Ico]
    _ = ∑ _i : Fin n, ((n - 1) * (n - 2) / 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Equiv.sum_comp (G.profile i).symm (fun k : Fin n => k.val - 1), sum_sub_one_fin]
    _ = n * ((n - 1) * (n - 2) / 2) := by simp

private lemma knownEdges_card_ge_n {n : ℕ} {G : OSMInstance n} {st : AlgState n}
    (hinv : AlgInvariant G st) : n ≤ st.proxy.knownEdges.card := by
  have hsub : (Finset.univ.image fun i : Fin n => (i, queryItem G.profile (emptyQuery i))) ⊆
      st.proxy.knownEdges := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨i, _, rfl⟩ := he
    exact hinv.top_known i
  have hcard : (Finset.univ.image fun i : Fin n => (i, queryItem G.profile (emptyQuery i))).card =
      n := by
    rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1)]
    simp
  calc
    n = (Finset.univ.image fun i : Fin n => (i, queryItem G.profile (emptyQuery i))).card :=
      hcard.symm
    _ ≤ st.proxy.knownEdges.card := Finset.card_le_card hsub

/-- Initial potential bound after Phase 2: `potential G (phase2 G.queryOracle) ≤ n^2 * (n - 1)`. -/
lemma potential_phase2_le {n : ℕ} (G : OSMInstance n) :
    potential G (phase2 G.queryOracle) ≤ n ^ 2 * (n - 1) := by
  have hinv := (algInvariant_phase2 G).1
  unfold potential
  have h1 : n ^ 2 - (phase2 G.queryOracle).proxy.knownEdges.card ≤ n * (n - 1) := by
    have hge := knownEdges_card_ge_n hinv
    have hsq := sq_sub_self_eq' n
    omega
  have h2 : weightPotential G (phase2 G.queryOracle).proxy ≤ n * ((n - 1) * (n - 2) / 2) :=
    weightPotential_le hinv
  have h3 : (∑ i : Fin n, agentRankPotential G (phase2 G.queryOracle).proxy i) ≤
      n * (n * (n - 1) / 2) := by
    calc
      ∑ i : Fin n, agentRankPotential G (phase2 G.queryOracle).proxy i
        ≤ ∑ _i : Fin n, (n * (n - 1) / 2) :=
          Finset.sum_le_sum fun i _ => agentRankPotential_le_choose G _ i
      _ = n * (n * (n - 1) / 2) := by simp
  have halg : n * (n - 1) + n * ((n - 1) * (n - 2) / 2) + n * (n * (n - 1) / 2) =
      n ^ 2 * (n - 1) := by
    cases n with
    | zero => simp
    | succ m =>
      have hm2 : m + 1 - 2 = m - 1 := by omega
      simp only [Nat.add_sub_cancel, hm2]
      have heven1 : 2 ∣ m * (m - 1) := by
        cases m with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel]
          rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · exact ⟨(2 * r + 1) * r, by ring⟩
          · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
      have heven2 : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨(2 * r + 1) * r, by ring⟩
        · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
      obtain ⟨a, ha⟩ := heven1
      obtain ⟨b, hb⟩ := heven2
      have hdiv1 : m * (m - 1) / 2 = a := by omega
      have hdiv2 : (m + 1) * m / 2 = b := by omega
      rw [hdiv1, hdiv2]
      have hsum_ab : m + a + b = (m + 1) * m := by
        cases m with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel] at ha
          nlinarith
      calc
        (m + 1) * m + (m + 1) * a + (m + 1) * b = (m + 1) * (m + a + b) := by ring
        _ = (m + 1) * ((m + 1) * m) := by rw [hsum_ab]
        _ = (m + 1) ^ 2 * m := by ring
  omega

/-- Sharper initial potential bound when incident edge weights are pairwise distinct (Section 3). -/
lemma potential_phase2_le_of_distinct {n : ℕ} {G : OSMInstance n}
    (hdist : IsDistinctWeights G.weight) :
    potential G (phase2 G.queryOracle) ≤ n * (n - 1) + n * ((n - 1) * (n - 2) / 2) := by
  have hinv := (algInvariant_phase2 G).1
  unfold potential
  have h1 : n ^ 2 - (phase2 G.queryOracle).proxy.knownEdges.card ≤ n * (n - 1) := by
    have hge := knownEdges_card_ge_n hinv
    have hsq := sq_sub_self_eq' n
    omega
  have h2 := weightPotential_le hinv
  have h3 : (∑ i : Fin n, agentRankPotential G (phase2 G.queryOracle).proxy i) = 0 :=
    Finset.sum_eq_zero fun i _ => agentRankPotential_zero_of_distinct hdist _ i
  omega

private lemma weightPotential_le_of_le {n : ℕ} (G : OSMInstance n) {px₁ px₂ : ProxyState n}
    (hle : ∀ i j : Fin n, px₁.weight' i j ≤ px₂.weight' i j) :
    weightPotential G px₁ ≤ weightPotential G px₂ := by
  classical
  unfold weightPotential
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.card_le_card ?_
  intro t ht
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨Finset.mem_univ _, ht.2.1, lt_of_lt_of_le ht.2.2 (hle i j)⟩

/-- Every non-terminating iteration of `whileStep` strictly decreases `potential G st`. -/
theorem potential_whileStep_lt {n : ℕ} {G : OSMInstance n} {st : AlgState n}
    (hinv : AlgInvariant G st) (hd : st.done = false) (hnot : ¬ CondC1 G st) :
    potential G (whileStep G.queryOracle st) < potential G st := by
  classical
  let Mstar := maxMatchingIn st.proxy.weight' st.proxy.knownEdges
  let pair := mwpo st.proxy.weight' st.proxy.profile'
  let M' := pair.1
  let π := pair.2
  have hsw_sum : ∑ k : Fin n, (G.queryOracle (prefixQuery π k)).1 = socialWelfare G π := by
    have hcongr : ∑ k : Fin n, (G.queryOracle (prefixQuery π k)).1 =
        ∑ k : Fin n, queryValue G (prefixQuery π k) :=
      Finset.sum_congr rfl fun k _ => G.queryOracle_fst (prefixQuery π k)
    rw [hcongr]
    exact sum_queryValue_prefixQuery_eq_socialWelfare G π
  have hnotcond : ¬ ((∑ k : Fin n, (G.queryOracle (prefixQuery π k)).1) =
        matchingWeight st.proxy.weight' M' ∧
        matchingWeight st.proxy.weight' M' = matchingWeight st.proxy.weight' Mstar) := by
    rw [hsw_sum]; exact hnot
  obtain ⟨k, hk⟩ := firstDeviatingIndex_eq_some_of_not_condC1 hinv hnot
  let a := π k
  let v := queryValue G (prefixQuery π k)
  let t := queryItem G.profile (prefixQuery π k)
  let m := M' a
  have hqv : (G.queryOracle (prefixQuery π k)).1 = v := G.queryOracle_fst _
  have hqt : (G.queryOracle (prefixQuery π k)).2 = t := G.queryOracle_snd _
  have hvw : v = G.weight a t := by simp [v, a, t, queryValue_eq]
  have hmono_w := (whileStep_monotone hinv).1
  have hwp_le : weightPotential G (whileStep G.queryOracle st).proxy ≤
      weightPotential G st.proxy := weightPotential_le_of_le G hmono_w
  by_cases ht_mem : (a, t) ∈ st.proxy.knownEdges
  · have hne : t ≠ m := by
      have hspec := (firstDeviatingIndex_eq_some_spec hk).1
      rw [hqt] at hspec
      rcases hspec with hnot' | hne
      · exact (hnot' ht_mem).elim
      · exact hne
    obtain ⟨_, _, hranks, hw_bounds⟩ := deviating_step_bounds hinv hk
    obtain ⟨hr_true, hr_proxy⟩ := hranks hne
    obtain ⟨_, hw2, hw3⟩ := hw_bounds ht_mem hne
    have hv_le : v ≤ st.proxy.weight' a m := by linarith
    rcases lt_or_eq_of_le hv_le with hlt | heq
    · -- Case (C3): term1 unchanged, term2 strictly decreases, term3 unchanged
      have hm_not_mem : (a, m) ∉ st.proxy.knownEdges := by
        intro hm_in
        have heqm := hinv.proxy_inv.eq_on_known (a, m) hm_in
        have hw1 := (hw_bounds ht_mem hne).1
        linarith
      have hstep := whileStep_of_c3 G.queryOracle hd hnotcond hk
        (by rw [hqt]; exact ht_mem) (by rw [hqv]; exact hlt)
      simp only [OSMInstance.queryOracle_fst] at hstep
      unfold potential
      have hE_eq : (whileStep G.queryOracle st).proxy.knownEdges = st.proxy.knownEdges := by
        rw [hstep]
      have hterm2_lt : weightPotential G (whileStep G.queryOracle st).proxy <
          weightPotential G st.proxy := by
        unfold weightPotential
        refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.card_le_card fun z hz => ?_) ⟨a, Finset.mem_univ _, ?_⟩
        · rw [Finset.mem_filter] at hz ⊢
          exact ⟨Finset.mem_univ _, hz.2.1, lt_of_lt_of_le hz.2.2 (hmono_w i j)⟩
        · refine Finset.sum_lt_sum (fun j _ => Finset.card_le_card fun z hz => ?_)
            ⟨m, Finset.mem_univ _, ?_⟩
          · rw [Finset.mem_filter] at hz ⊢
            exact ⟨Finset.mem_univ _, hz.2.1, lt_of_lt_of_le hz.2.2 (hmono_w a j)⟩
          · apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_true, by linarith⟩, ?_⟩
              rw [hstep]
              dsimp only
              rw [Finset.mem_filter]
              rintro ⟨_, _, hlt'⟩
              rw [updateEdgeWeight_self] at hlt'
              change G.weight a t < v at hlt'
              linarith
            · intro z hz
              rw [Finset.mem_filter] at hz ⊢
              exact ⟨Finset.mem_univ _, hz.2.1, lt_of_lt_of_le hz.2.2 (hmono_w a m)⟩
      have hterm3_eq :
          (∑ i : Fin n, agentRankPotential G (whileStep G.queryOracle st).proxy i) =
            ∑ i : Fin n, agentRankPotential G st.proxy i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hstep]
        exact agentRankPotential_reinsert_bottom_eq G st.proxy hm_not_mem v i
      rw [hE_eq, hterm3_eq]
      omega
    · -- Case (C4): term1 unchanged, term2 unchanged, term3 strictly decreases
      have hw_eq_tm : st.proxy.weight' a t = st.proxy.weight' a m := by linarith
      have hm_mem : (a, m) ∈ st.proxy.knownEdges := by
        by_contra hm_not
        exact lt_asymm (hinv.known_before_unknown a t m hw_eq_tm ht_mem hm_not) hr_proxy
      have hwm_eq : G.weight a m = G.weight a t := by
        have h1 := hinv.proxy_inv.eq_on_known (a, m) hm_mem
        have h2 := hinv.proxy_inv.eq_on_known (a, t) ht_mem
        linarith
      have hstep := whileStep_of_c4 G.queryOracle hd hnotcond hk
        (by rw [hqt]; exact ht_mem) (by rw [hqv]; exact heq)
      simp only [OSMInstance.queryOracle_snd] at hstep
      unfold potential
      have hE_eq : (whileStep G.queryOracle st).proxy.knownEdges = st.proxy.knownEdges := by
        rw [hstep]
      have hw_eq : (whileStep G.queryOracle st).proxy.weight' = st.proxy.weight' := by
        rw [hstep]
      have hterm2_eq : weightPotential G (whileStep G.queryOracle st).proxy =
          weightPotential G st.proxy := by
        unfold weightPotential; rw [hw_eq]
      have hlt_a :
          agentRankPotential G (whileStep G.queryOracle st).proxy a <
            agentRankPotential G st.proxy a := by
        rw [hstep]
        exact agentRankPotential_swap_lt hm_mem ht_mem hwm_eq hr_proxy hr_true
      have hterm3_lt :
          (∑ i : Fin n, agentRankPotential G (whileStep G.queryOracle st).proxy i) <
            ∑ i : Fin n, agentRankPotential G st.proxy i := by
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨a, Finset.mem_univ _, hlt_a⟩
        by_cases hi : i = a
        · rw [hi]; exact hlt_a.le
        · rw [hstep]
          exact (agentRankPotential_swap_eq_of_ne G st.proxy hi).le
      rw [hE_eq, hterm2_eq]
      omega
  · -- Case (C2): term1 strictly decreases by 1, term2 non-increasing, term3 non-increasing
    have hstep := whileStep_of_c2 G.queryOracle hd hnotcond hk (by rw [hqt]; exact ht_mem)
    simp only [OSMInstance.queryOracle_fst, OSMInstance.queryOracle_snd] at hstep
    unfold potential
    have hcard_inc : (whileStep G.queryOracle st).proxy.knownEdges.card =
        st.proxy.knownEdges.card + 1 := by
      rw [hstep]
      exact Finset.card_insert_of_notMem ht_mem
    have hcard_lt : st.proxy.knownEdges.card < n ^ 2 := by
      have hss : st.proxy.knownEdges ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
        exact ⟨(a, t), Finset.mem_univ _, ht_mem⟩
      simpa [sq] using Finset.card_lt_card hss
    have hterm3_le :
        (∑ i : Fin n, agentRankPotential G (whileStep G.queryOracle st).proxy i) ≤
          ∑ i : Fin n, agentRankPotential G st.proxy i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hstep]
      exact agentRankPotential_insert_top_le G st.proxy ht_mem v i
    omega

/-! ### Query accounting and Theorem 4.2 -/

private lemma whileStep_query_increments {n : ℕ} {G : OSMInstance n} {st : AlgState n}
    (hinv : AlgInvariant G st) (hd : st.done = false) :
    (whileStep G.queryOracle st).queryLog.card ≤ st.queryLog.card + n ∧
    (whileStep G.queryOracle st).rawQueryCount = st.rawQueryCount + n ∧
    ((whileStep G.queryOracle st).done = true →
      (whileStep G.queryOracle st).rawQueryCountTwoPass = st.rawQueryCountTwoPass + n) ∧
    ((whileStep G.queryOracle st).done = false →
      (whileStep G.queryOracle st).rawQueryCountTwoPass ≤ st.rawQueryCountTwoPass + 2 * n) ∧
    ((whileStep G.queryOracle st).done = false → ¬ CondC1 G st) := by
  let Mstar := maxMatchingIn st.proxy.weight' st.proxy.knownEdges
  let pair := mwpo st.proxy.weight' st.proxy.profile'
  let M' := pair.1
  let π := pair.2
  have hsw_sum : ∑ k : Fin n, (G.queryOracle (prefixQuery π k)).1 = socialWelfare G π := by
    have hcongr : ∑ k : Fin n, (G.queryOracle (prefixQuery π k)).1 =
        ∑ k : Fin n, queryValue G (prefixQuery π k) :=
      Finset.sum_congr rfl fun k _ => G.queryOracle_fst (prefixQuery π k)
    rw [hcongr]
    exact sum_queryValue_prefixQuery_eq_socialWelfare G π
  have hlog_inc : (st.queryLog ∪ Finset.univ.image (prefixQuery π)).card ≤ st.queryLog.card + n :=
    by
    calc
      (st.queryLog ∪ Finset.univ.image (prefixQuery π)).card
        ≤ st.queryLog.card + (Finset.univ.image (prefixQuery π)).card := Finset.card_union_le _ _
      _ ≤ st.queryLog.card + (Finset.univ : Finset (Fin n)).card :=
        Nat.add_le_add_left Finset.card_image_le _
      _ = st.queryLog.card + n := by simp
  by_cases hc1 : CondC1 G st
  · have h1 : (∑ k : Fin n, (G.queryOracle (prefixQuery π k)).1) =
        matchingWeight st.proxy.weight' M' := by rw [hsw_sum]; exact hc1.1
    rw [whileStep_of_c1 G.queryOracle hd h1 hc1.2]
    exact ⟨hlog_inc, rfl, fun _ => rfl, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  · have hnotcond : ¬ ((∑ k : Fin n, (G.queryOracle (prefixQuery π k)).1) =
        matchingWeight st.proxy.weight' M' ∧
        matchingWeight st.proxy.weight' M' = matchingWeight st.proxy.weight' Mstar) := by
      rw [hsw_sum]; exact hc1
    obtain ⟨k, hk⟩ := firstDeviatingIndex_eq_some_of_not_condC1 hinv hc1
    let a := π k
    let v := queryValue G (prefixQuery π k)
    let t := queryItem G.profile (prefixQuery π k)
    let m := M' a
    have hqv : (G.queryOracle (prefixQuery π k)).1 = v := G.queryOracle_fst _
    have hqt : (G.queryOracle (prefixQuery π k)).2 = t := G.queryOracle_snd _
    have hklt : k.val + 1 ≤ n := k.isLt
    by_cases ht_mem : (a, t) ∈ st.proxy.knownEdges
    · have hne : t ≠ m := by
        have hspec := (firstDeviatingIndex_eq_some_spec hk).1
        rw [hqt] at hspec
        rcases hspec with hnot' | hne
        · exact (hnot' ht_mem).elim
        · exact hne
      obtain ⟨_, _, _, hw_bounds⟩ := deviating_step_bounds hinv hk
      obtain ⟨_, hw2, hw3⟩ := hw_bounds ht_mem hne
      have hvw : v = G.weight a t := by simp [v, a, t, queryValue_eq]
      have hv_le : v ≤ st.proxy.weight' a m := by linarith
      rcases lt_or_eq_of_le hv_le with hlt | heq
      · rw [whileStep_of_c3 G.queryOracle hd hnotcond hk
          (by rw [hqt]; exact ht_mem) (by rw [hqv]; exact hlt)]
        exact ⟨hlog_inc, rfl, fun h => by rw [hd] at h; exact Bool.noConfusion h,
          fun _ => by dsimp only; omega, fun _ => hc1⟩
      · rw [whileStep_of_c4 G.queryOracle hd hnotcond hk
          (by rw [hqt]; exact ht_mem) (by rw [hqv]; exact heq)]
        exact ⟨hlog_inc, rfl, fun h => by rw [hd] at h; exact Bool.noConfusion h,
          fun _ => by dsimp only; omega, fun _ => hc1⟩
    · rw [whileStep_of_c2 G.queryOracle hd hnotcond hk (by rw [hqt]; exact ht_mem)]
      exact ⟨hlog_inc, rfl, fun h => by rw [hd] at h; exact Bool.noConfusion h,
        fun _ => by dsimp only; omega, fun _ => hc1⟩

private lemma iterState_termination_and_queries {n : ℕ} (G : OSMInstance n) (t : ℕ) :
    if (iterState G.queryOracle t).done = true then
      (iterState G.queryOracle t).rawQueryCount ≤
        (n + (n - 1)) + (potential G (phase2 G.queryOracle) + 1) * n ∧
      (iterState G.queryOracle t).rawQueryCountTwoPass ≤
        (n + (n - 1)) + potential G (phase2 G.queryOracle) * (2 * n) + n ∧
      (iterState G.queryOracle t).queryLog.card ≤
        (n + (n - 1)) + (potential G (phase2 G.queryOracle) + 1) * n
    else
      (iterState G.queryOracle t).rawQueryCount +
          potential G (iterState G.queryOracle t) * n ≤
        (n + (n - 1)) + potential G (phase2 G.queryOracle) * n ∧
      (iterState G.queryOracle t).rawQueryCountTwoPass +
          potential G (iterState G.queryOracle t) * (2 * n) ≤
        (n + (n - 1)) + potential G (phase2 G.queryOracle) * (2 * n) ∧
      (iterState G.queryOracle t).queryLog.card +
          potential G (iterState G.queryOracle t) * n ≤
        (n + (n - 1)) + potential G (phase2 G.queryOracle) * n ∧
      potential G (iterState G.queryOracle t) + t ≤ potential G (phase2 G.queryOracle) := by
  induction t with
  | zero =>
    obtain ⟨_, hnot_done, hrc, hrc2, hlog⟩ := algInvariant_phase2 G
    rw [iterState_zero]
    simp only [hnot_done, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, by omega, by omega, by omega⟩
  | succ t ih =>
    rw [iterState_succ]
    have hinv := algInvariant_iterState G t
    set st := iterState G.queryOracle t
    set P0 := potential G (phase2 G.queryOracle)
    set st' := whileStep G.queryOracle st
    by_cases hd : st.done = true
    · rw [ite_eq_left hd] at ih
      have heq : st' = st := whileStep_of_done G.queryOracle hd
      rw [heq, ite_eq_left hd]
      exact ih
    · have hdf : st.done = false := Bool.eq_false_iff.mpr hd
      rw [ite_eq_right hd] at ih
      obtain ⟨h1, h2, h3, h4⟩ := ih
      obtain ⟨hlog_inc, hrc_inc, hrc2_done, hrc2_cont, hnotc1⟩ :=
        whileStep_query_increments hinv hdf
      change st'.queryLog.card ≤ st.queryLog.card + n at hlog_inc
      change st'.rawQueryCount = st.rawQueryCount + n at hrc_inc
      by_cases hd' : st'.done = true
      · rw [ite_eq_left hd']
        have hrc2' : st'.rawQueryCountTwoPass = st.rawQueryCountTwoPass + n := hrc2_done hd'
        have hmul1 : (P0 + 1) * n = P0 * n + n := by ring
        refine ⟨by omega, by omega, by omega⟩
      · have hd'f : st'.done = false := Bool.eq_false_iff.mpr hd'
        rw [ite_eq_right hd']
        have hpot_lt : potential G st' < potential G st :=
          potential_whileStep_lt hinv hdf (hnotc1 hd'f)
        have hrc2' : st'.rawQueryCountTwoPass ≤ st.rawQueryCountTwoPass + 2 * n := hrc2_cont hd'f
        have hmul_le1 : potential G st' * n + n ≤ potential G st * n := by
          have hstep : potential G st' + 1 ≤ potential G st := hpot_lt
          calc
            potential G st' * n + n = (potential G st' + 1) * n := by ring
            _ ≤ potential G st * n := Nat.mul_le_mul_right n hstep
        have hmul_le2 : potential G st' * (2 * n) + 2 * n ≤ potential G st * (2 * n) := by
          have hstep : potential G st' + 1 ≤ potential G st := hpot_lt
          calc
            potential G st' * (2 * n) + 2 * n = (potential G st' + 1) * (2 * n) := by ring
            _ ≤ potential G st * (2 * n) := Nat.mul_le_mul_right (2 * n) hstep
        refine ⟨by omega, by omega, by omega, by omega⟩

private lemma queryLog_card_le_one_of_eq_one (s : Finset (ActionQuery 1)) : s.card ≤ 1 := by
  have hsub : s ⊆ {emptyQuery (0 : Fin 1)} := by
    intro q _
    rw [Finset.mem_singleton]
    have hagent : q.agent = 0 := Subsingleton.elim _ _
    have hsubseq : q.subseq = [] := by
      cases h : q.subseq with
      | nil => rfl
      | cons a rest =>
        exfalso
        have ha : a = q.agent := Subsingleton.elim _ _
        exact q.not_mem (by rw [h, ha]; exact List.mem_cons_self)
    exact ActionQuery.ext hagent hsubseq
  calc
    s.card ≤ ({emptyQuery (0 : Fin 1)} : Finset (ActionQuery 1)).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton _

/-- **Theorem 4.2 (sharper `n^4` bound)** (`thm:matching-poly`, `main.tex:292-294, 570-582`):
for every `n : ℕ` and every `n`-agent OSM instance `G`, Algorithm 1 terminates with a
welfare-optimal action sequence using at most `n^4` distinct oracle queries. -/
theorem thm_matching_poly_n4 {n : ℕ} (G : OSMInstance n) :
    (algMatchingPoly G.queryOracle).done = true ∧
      IsWelfareOptimal G (algMatchingPoly G.queryOracle).output ∧
      (algMatchingPoly G.queryOracle).queryLog.card ≤ n ^ 4 := by
  rw [algMatchingPoly_eq_iterState]
  have hP0 := potential_phase2_le G
  have hterm := iterState_termination_and_queries G (n ^ 2 * (n - 1) + 1)
  have hinv := algInvariant_iterState G (n ^ 2 * (n - 1) + 1)
  have hdone : (iterState G.queryOracle (n ^ 2 * (n - 1) + 1)).done = true := by
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hterm
    omega
  simp only [hdone, ↓reduceIte] at hterm
  refine ⟨hdone, hinv.done_sound hdone, ?_⟩
  by_cases h0 : n = 0
  · subst h0
    have hcard0 : (iterState G.queryOracle (0 ^ 2 * (0 - 1) + 1)).queryLog.card = 0 :=
      Finset.card_eq_zero.mpr (by ext q; exact Fin.elim0 q.agent)
    omega
  · by_cases h1 : n = 1
    · subst h1
      exact queryLog_card_le_one_of_eq_one _
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hsub : m + 2 - 1 = m + 1 := by omega
      have hbound :
          (m + 2 + (m + 2 - 1)) + ((m + 2) ^ 2 * (m + 2 - 1) + 1) * (m + 2) ≤ (m + 2) ^ 4 := by
        rw [hsub]
        nlinarith
      have hmul : (potential G (phase2 G.queryOracle) + 1) * (m + 2) ≤
          ((m + 2) ^ 2 * (m + 2 - 1) + 1) * (m + 2) :=
        Nat.mul_le_mul_right (m + 2) (Nat.add_le_add_right hP0 1)
      omega

/-- **Theorem 4.2** (`thm:matching-poly`, `main.tex:292-294, 570-582`): for every `n : ℕ` and
every `n`-agent OSM instance `G` with query access, Algorithm 1 terminates and uses at most `n^5`
queries to compute a welfare-optimal action sequence. -/
theorem thm_matching_poly {n : ℕ} (G : OSMInstance n) :
    (algMatchingPoly G.queryOracle).done = true ∧
      IsWelfareOptimal G (algMatchingPoly G.queryOracle).output ∧
      (algMatchingPoly G.queryOracle).queryLog.card ≤ n ^ 5 := by
  obtain ⟨hdone, hopt, hq4⟩ := thm_matching_poly_n4 G
  refine ⟨hdone, hopt, ?_⟩
  cases n with
  | zero => simpa using hq4
  | succ m =>
    have hle : (m + 1) ^ 4 ≤ (m + 1) ^ 5 :=
      Nat.pow_le_pow_right (Nat.succ_pos m) (by omega)
    exact le_trans hq4 hle

/-- Uncached raw query bounds for `n ≥ 2`: both single-pass raw oracle calls (`≤ n^4 ≤ n^5`,
matching `main.tex:581`) and two-pass raw oracle calls (`≤ n^5`, without merging lines 394 and
399–402). -/
theorem thm_matching_poly_raw_queries {n : ℕ} (hn : 2 ≤ n) (G : OSMInstance n) :
    (algMatchingPoly G.queryOracle).rawQueryCount ≤ n ^ 4 ∧
      (algMatchingPoly G.queryOracle).rawQueryCount ≤ n ^ 5 ∧
      (algMatchingPoly G.queryOracle).rawQueryCountTwoPass ≤ n ^ 5 := by
  rw [algMatchingPoly_eq_iterState]
  have hP0 := potential_phase2_le G
  have hterm := iterState_termination_and_queries G (n ^ 2 * (n - 1) + 1)
  have hdone : (iterState G.queryOracle (n ^ 2 * (n - 1) + 1)).done = true := by
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hterm
    omega
  simp only [hdone, ↓reduceIte] at hterm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub : m + 2 - 1 = m + 1 := by omega
  have hmul1 : (potential G (phase2 G.queryOracle) + 1) * (m + 2) ≤
      ((m + 2) ^ 2 * (m + 2 - 1) + 1) * (m + 2) :=
    Nat.mul_le_mul_right (m + 2) (Nat.add_le_add_right hP0 1)
  have hmul2 : potential G (phase2 G.queryOracle) * (2 * (m + 2)) ≤
      ((m + 2) ^ 2 * (m + 2 - 1)) * (2 * (m + 2)) :=
    Nat.mul_le_mul_right (2 * (m + 2)) hP0
  have h1 : (m + 2 + (m + 2 - 1)) + ((m + 2) ^ 2 * (m + 2 - 1) + 1) * (m + 2) ≤ (m + 2) ^ 4 := by
    rw [hsub]
    nlinarith
  have h45 : (m + 2) ^ 4 ≤ (m + 2) ^ 5 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (m + 2 + (m + 2 - 1)) + ((m + 2) ^ 2 * (m + 2 - 1)) * (2 * (m + 2)) + (m + 2) ≤
      (m + 2) ^ 5 := by
    rw [hsub]
    have hsq : (m + 2) ^ 5 = (m + 2) ^ 2 * (m + 2) ^ 3 := by ring
    nlinarith [sq_nonneg (m + 1), sq_nonneg (m + 2)]
  exact ⟨by omega, by omega, by omega⟩

/-- **Section 3 specialization** (`main.tex:218, 265-280`): when incident edge weights are
pairwise distinct, Case `(C4)` never occurs (`c4Steps = 0`), and Algorithm 1 computes a
welfare-optimal action sequence using at most `n^4` distinct queries (and at most `n^4` raw
single-pass calls for `n ≥ 2`). -/
theorem thm_matching_poly_distinct_weights {n : ℕ} (G : OSMInstance n)
    (hdist : IsDistinctWeights G.weight) :
    (algMatchingPoly G.queryOracle).done = true ∧
      IsWelfareOptimal G (algMatchingPoly G.queryOracle).output ∧
      (algMatchingPoly G.queryOracle).c4Steps = 0 ∧
      (algMatchingPoly G.queryOracle).queryLog.card ≤ n ^ 4 ∧
      (2 ≤ n → (algMatchingPoly G.queryOracle).rawQueryCount ≤ n ^ 4) := by
  obtain ⟨hdone, hopt, hq4⟩ := thm_matching_poly_n4 G
  have hinv : AlgInvariant G (algMatchingPoly G.queryOracle) := by
    rw [algMatchingPoly_eq_iterState]
    exact algInvariant_iterState G _
  exact ⟨hdone, hopt, hinv.c4_zero_of_distinct hdist, hq4,
    fun hn => (thm_matching_poly_raw_queries hn G).1⟩

/-! ### Theorem 4.3 (repaired existential form) -/

/-- **Theorem 4.3 (repaired existential form)** (`thm:matching-proxy`, `main.tex:299-311`):
for every OSM instance `G`, there exist a proxy state `px` satisfying `ProxyInvariant G px` and
`HasPerfectMatchingIn px.knownEdges`, a maximum-weight matching `M*` in `E*`, a maximum-weight
Pareto-optimal matching `M'` in `G'`, and an action sequence `π` inducing `M'` in `G'` such that
`SW(π; G) = w'(M') = w'(M*)` and `π` is welfare-optimal in `G`. -/
theorem thm_matching_proxy_exists {n : ℕ} (G : OSMInstance n) :
    ∃ (px : ProxyState n) (Mstar M' π : Equiv.Perm (Fin n)),
      ProxyInvariant G px ∧
      IsMaxWeightMatchingIn px.weight' px.knownEdges Mstar ∧
      IsMaxWeightMatching px.weight' M' ∧
      IsParetoEfficientPerm px.profile' M' ∧
      serialDictatorship px.profile' π = M' ∧
      socialWelfare G π = matchingWeight px.weight' M' ∧
      matchingWeight px.weight' M' = matchingWeight px.weight' Mstar ∧
      IsWelfareOptimal G π := by
  let px : ProxyState n :=
    { weight' := G.weight
      profile' := G.profile
      knownEdges := Finset.univ }
  let pair := mwpo G.weight G.profile
  let M' := pair.1
  let π := pair.2
  have hinv : ProxyInvariant G px :=
    ⟨fun _ _ => rfl, fun _ _ => le_rfl, G.rank_consistent⟩
  have hM'_max : IsMaxWeightMatching G.weight M' := mwpo_isMaxWeightMatching G.rank_consistent
  have hM'_po : IsParetoEfficientPerm G.profile M' := mwpo_isParetoEfficientPerm G.rank_consistent
  have hsd : serialDictatorship G.profile π = M' := mwpo_serialDictatorship G.rank_consistent
  have hMstar : IsMaxWeightMatchingIn px.weight' px.knownEdges M' :=
    ⟨fun _ => Finset.mem_univ _, fun M _ => hM'_max M⟩
  have hsw : socialWelfare G π = matchingWeight px.weight' M' :=
    socialWelfare_eq_matchingWeight_of_sd hsd
  have hopt : IsWelfareOptimal G π :=
    isWelfareOptimal_of_socialWelfare_eq_proxy hinv hM'_max hsw
  exact ⟨px, M', M', π, hinv, hMstar, hM'_max, hM'_po, hsd, hsw, rfl, hopt⟩

end Papers.arxiv_2407_04474
