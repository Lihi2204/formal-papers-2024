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
public import Papers.arxiv_2407_04474.PoSD

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Proxy Invariants, Optimality Condition, and While-Loop Case Analysis

This module proves the core invariant and structural lemmas of Section 4 of Caragiannis,
Mehlhorn, and Rathi (`arXiv:2407.04474`):

* **Lemma 4.4** (`lem:invariant`, `main.tex:420-453`): proxy weight overestimation/equality on
  `E*` and proxy rank consistency throughout execution of Algorithm 1.
* **Corollary 4.5** (`cor:wmsw`, `main.tex:456-464`): `w'(M*) ≤ w'(M')` and `SW(π; G) ≤ w'(M')`.
* **Lemma 4.6** (`lem:optimal`, `main.tex:468-477`) & **Theorem 4.3** (repaired conditional form,
  `thm:matching-proxy`, `main.tex:299-311`): if `SW(π; G) = w'(M') = w'(M*)`, then `π` is
  welfare-optimal in `G`.
* **Lemma 4.7** (`lem:while-loop-conditions`, `main.tex:481-510`): mutual exclusivity and
  exhaustiveness of conditions `(C1)`–`(C4)`, and availability of `(i, M'(i))` in `(C3)`–`(C4)`.
* **Corollary 4.9** (`cor:edge`, `main.tex:547-549`): at most `n^2` updates to `E*`.
* **Corollary 4.10** (`cor:weight`, `main.tex:552-559`): every proxy weight `w'(i, j)` equals
  `w(i, j')` for some `j'` and is updated at most `n` times.
-/

public section

namespace Papers.arxiv_2407_04474

open Cslib.GameTheory.RandomAssignment

/-! ### Proxy and algorithm invariants -/

/-- The core proxy-graph invariant of Lemma 4.4 (`lem:invariant`, `main.tex:420-429`) and
Theorem 4.3 (`thm:matching-proxy`, `main.tex:300-306`). -/
structure ProxyInvariant {n : ℕ} (G : OSMInstance n) (px : ProxyState n) : Prop where
  /-- Proxy weights agree with true weights on all known edges `e ∈ E*`. -/
  eq_on_known : ∀ e ∈ px.knownEdges, px.weight' e.1 e.2 = G.weight e.1 e.2
  /-- Proxy weights overestimate true weights on all edges. -/
  overestimate : ∀ i j : Fin n, G.weight i j ≤ px.weight' i j
  /-- Proxy rankings are consistent with proxy weights. -/
  rank_consistent : RankConsistent px.weight' px.profile'

/-- Full inductive state invariant maintained by Algorithm 1 from the end of Phase 2 onward. -/
structure AlgInvariant {n : ℕ} (G : OSMInstance n) (st : AlgState n) : Prop where
  /-- The core proxy-graph invariant (Lemma 4.4). -/
  proxy_inv : ProxyInvariant G st.proxy
  /-- Known edges precede unknown edges within each equal-proxy-weight bucket. -/
  known_before_unknown :
    KnownBeforeUnknown st.proxy.weight' st.proxy.profile' st.proxy.knownEdges
  /-- Every proxy weight `w'(i, j)` equals `w(i, j')` for some item `j'` (Corollary 4.10). -/
  weight_from_true : ∀ i j : Fin n, ∃ j' : Fin n, st.proxy.weight' i j = G.weight i j'
  /-- Proxy weights never exceed the agent's maximum true weight `v_i(∅)`. -/
  weight_le_top : ∀ i j : Fin n, st.proxy.weight' i j ≤ queryValue G (emptyQuery i)
  /-- Every agent's Phase-1 top edge `(i, μ_i(∅))` belongs to `E*`. -/
  top_known : ∀ i : Fin n, (i, queryItem G.profile (emptyQuery i)) ∈ st.proxy.knownEdges
  /-- The known edge set `E*` contains a perfect matching. -/
  has_pm : HasPerfectMatchingIn st.proxy.knownEdges
  /-- The number of edge updates equals `|E*|`. -/
  edge_updates_eq : st.edgeUpdates = st.proxy.knownEdges.card
  /-- Weight-update slack invariant implying `weightUpdates i j ≤ n` (Corollary 4.10). -/
  weight_updates_le : ∀ i j : Fin n,
    st.weightUpdates i j +
      (Finset.univ.filter fun t : Fin n => G.weight i t < st.proxy.weight' i j).card ≤ n
  /-- Whenever `done = true`, the output sequence `st.output` is welfare-optimal in `G`. -/
  done_sound : st.done = true → IsWelfareOptimal G st.output
  /-- Under pairwise distinct incident weights, Case (C4) never occurs. -/
  c4_zero_of_distinct : IsDistinctWeights G.weight → st.c4Steps = 0

/-! ### Corollary 4.5, Lemma 4.6, and Theorem 4.3 (repaired conditional form) -/

/-- **Corollary 4.5** (`cor:wmsw`, `main.tex:456-458`): under the proxy invariant,
`w(M*) = w'(M*) ≤ w'(M')` and `SW(π; G) ≤ w'(M')`. -/
theorem cor_wmsw {n : ℕ} {G : OSMInstance n} {px : ProxyState n}
    (hinv : ProxyInvariant G px) {Mstar M' : Equiv.Perm (Fin n)}
    (hMstar : IsMaxWeightMatchingIn px.weight' px.knownEdges Mstar)
    (hM' : IsMaxWeightMatching px.weight' M') (π : Equiv.Perm (Fin n)) :
    matchingWeight G.weight Mstar = matchingWeight px.weight' Mstar ∧
      matchingWeight px.weight' Mstar ≤ matchingWeight px.weight' M' ∧
      socialWelfare G π ≤ matchingWeight px.weight' M' := by
  refine ⟨?_, hM' Mstar, ?_⟩
  · exact matchingWeight_eq_of_eq_on fun i => (hinv.eq_on_known (i, Mstar i) (hMstar.1 i)).symm
  · calc
      socialWelfare G π = matchingWeight G.weight (serialDictatorship G.profile π) := rfl
      _ ≤ matchingWeight px.weight' (serialDictatorship G.profile π) :=
        matchingWeight_le_of_le _ hinv.overestimate
      _ ≤ matchingWeight px.weight' M' := hM' _

/-- Sharper optimality criterion: `SW(π; G) = w'(M')` alone suffices for welfare optimality. -/
theorem isWelfareOptimal_of_socialWelfare_eq_proxy {n : ℕ} {G : OSMInstance n} {px : ProxyState n}
    (hinv : ProxyInvariant G px) {M' : Equiv.Perm (Fin n)}
    (hM' : IsMaxWeightMatching px.weight' M') {π : Equiv.Perm (Fin n)}
    (heq : socialWelfare G π = matchingWeight px.weight' M') :
    IsWelfareOptimal G π := by
  intro σ
  rw [heq]
  calc
    socialWelfare G σ = matchingWeight G.weight (serialDictatorship G.profile σ) := rfl
    _ ≤ matchingWeight px.weight' (serialDictatorship G.profile σ) :=
      matchingWeight_le_of_le _ hinv.overestimate
    _ ≤ matchingWeight px.weight' M' := hM' _

/-- **Lemma 4.6** (`lem:optimal`, `main.tex:468-470`): whenever `SW(π; G) = w'(M') = w'(M*)` under
the proxy invariant, `π` is welfare-optimal in `G`, `M(π; G)` is maximum-weight in `G`, and `M*`
achieves the maximum matching weight in `G`. -/
theorem lem_optimal {n : ℕ} {G : OSMInstance n} {px : ProxyState n}
    (hinv : ProxyInvariant G px) {Mstar M' π : Equiv.Perm (Fin n)}
    (hMstar : IsMaxWeightMatchingIn px.weight' px.knownEdges Mstar)
    (hM' : IsMaxWeightMatching px.weight' M')
    (hsw : socialWelfare G π = matchingWeight px.weight' M')
    (heq : matchingWeight px.weight' M' = matchingWeight px.weight' Mstar) :
    IsWelfareOptimal G π ∧
      IsMaxWeightMatching G.weight (serialDictatorship G.profile π) ∧
      IsMaxWeightMatching G.weight Mstar := by
  have hopt : IsWelfareOptimal G π := isWelfareOptimal_of_socialWelfare_eq_proxy hinv hM' hsw
  have hMstar_max : IsMaxWeightMatching G.weight Mstar := by
    intro M
    have hw_eq : matchingWeight G.weight Mstar = matchingWeight px.weight' Mstar :=
      (cor_wmsw hinv hMstar hM' π).1
    calc
      matchingWeight G.weight M ≤ matchingWeight px.weight' M :=
        matchingWeight_le_of_le M hinv.overestimate
      _ ≤ matchingWeight px.weight' M' := hM' M
      _ = matchingWeight px.weight' Mstar := heq
      _ = matchingWeight G.weight Mstar := hw_eq.symm
  exact ⟨hopt, welfareOptimal_induces_maxWeightMatching G hopt, hMstar_max⟩

/-- Repaired conditional form of **Theorem 4.3** (`thm:matching-proxy`, `main.tex:299-311`). -/
theorem thm_matching_proxy_cond {n : ℕ} {G : OSMInstance n} {px : ProxyState n}
    (hinv : ProxyInvariant G px) {Mstar M' π : Equiv.Perm (Fin n)}
    (hMstar : IsMaxWeightMatchingIn px.weight' px.knownEdges Mstar)
    (hM' : IsMaxWeightMatching px.weight' M')
    (hsw : socialWelfare G π = matchingWeight px.weight' M')
    (heq : matchingWeight px.weight' M' = matchingWeight px.weight' Mstar) :
    IsWelfareOptimal G π ∧ IsMaxWeightMatching G.weight Mstar :=
  ⟨(lem_optimal hinv hMstar hM' hsw heq).1, (lem_optimal hinv hMstar hM' hsw heq).2.2⟩

/-! ### Phase 1 and Phase 2 invariants -/

/-- Pre-`has_pm` invariant holding after Phase 1 and after every step of Phase 2. -/
private structure PrePhase2Inv {n : ℕ} (G : OSMInstance n) (st : AlgState n) : Prop where
  proxy_inv : ProxyInvariant G st.proxy
  known_before_unknown :
    KnownBeforeUnknown st.proxy.weight' st.proxy.profile' st.proxy.knownEdges
  weight_from_true : ∀ i j : Fin n, ∃ j' : Fin n, st.proxy.weight' i j = G.weight i j'
  weight_le_top : ∀ i j : Fin n, st.proxy.weight' i j ≤ queryValue G (emptyQuery i)
  top_known : ∀ i : Fin n, (i, queryItem G.profile (emptyQuery i)) ∈ st.proxy.knownEdges
  edge_updates_eq : st.edgeUpdates = st.proxy.knownEdges.card
  weight_updates_le : ∀ i j : Fin n,
    st.weightUpdates i j +
      (Finset.univ.filter fun t : Fin n => G.weight i t < st.proxy.weight' i j).card ≤ n
  not_done : st.done = false
  c4_zero : st.c4Steps = 0

private lemma filter_weight_lt_congr {n : ℕ} (G : OSMInstance n) (i : Fin n) {x y : ℝ}
    (h : x = y) :
    (Finset.univ.filter fun u : Fin n => G.weight i u < x).card =
      (Finset.univ.filter fun u : Fin n => G.weight i u < y).card := by
  subst h; rfl

private lemma filter_strict_lt_card_lt {n : ℕ} (G : OSMInstance n) {i : Fin n} {w_old w_new : ℝ}
    {tstar : Fin n} (ht : G.weight i tstar = w_new) (hdec : w_new < w_old) :
    (Finset.univ.filter fun t : Fin n => G.weight i t < w_new).card + 1 ≤
      (Finset.univ.filter fun t : Fin n => G.weight i t < w_old).card := by
  have hss : (Finset.univ.filter fun t : Fin n => G.weight i t < w_new) ⊂
      (Finset.univ.filter fun t : Fin n => G.weight i t < w_old) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨tstar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩, ?_⟩
      simp [ht]
    · intro t hmem
      rw [Finset.mem_filter] at hmem ⊢
      exact ⟨Finset.mem_univ _, lt_trans hmem.2 hdec⟩
  exact Finset.card_lt_card hss

private lemma prePhase2Inv_phase1 {n : ℕ} (G : OSMInstance n) :
    PrePhase2Inv G (phase1 G.queryOracle) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, phase1_done _, phase1_c4Steps _⟩
  · intro e he
    rw [phase1_knownEdges] at he
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨i, rfl⟩ := he
    rw [phase1_weight', OSMInstance.queryOracle_fst, OSMInstance.queryOracle_snd, queryValue_eq]
    rfl
  · intro i j
    rw [phase1_weight', OSMInstance.queryOracle_fst]
    exact queryValue_emptyQuery_ge G i j
  · intro i j₁ j₂ hgt
    rw [phase1_weight', phase1_weight'] at hgt
    exact (lt_irrefl _ hgt).elim
  · intro i j₁ j₂ _ h1in h2out
    rw [phase1_knownEdges] at h1in h2out
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1in h2out
    obtain ⟨i₁, hi₁⟩ := h1in
    have hii : i₁ = i := (Prod.mk.inj hi₁).1
    subst hii
    have hj₁ : j₁ = (G.queryOracle (emptyQuery i₁)).2 := (Prod.mk.inj hi₁).2.symm
    have hj₂ : j₂ ≠ (G.queryOracle (emptyQuery i₁)).2 := fun h => h2out ⟨i₁, by rw [h]⟩
    rw [phase1_profile', hj₁, Equiv.symm_swap, Equiv.swap_apply_right]
    refine Fin.lt_def.mpr ?_
    have hne : Equiv.swap ⟨0, Fin.pos i₁⟩ (G.queryOracle (emptyQuery i₁)).2 j₂ ≠ ⟨0, Fin.pos i₁⟩ :=
      fun h => hj₂ ((Equiv.swap ⟨0, Fin.pos i₁⟩ _).injective (by
        rw [h, Equiv.swap_apply_right]))
    exact Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
  · intro i _
    rw [phase1_weight', OSMInstance.queryOracle_fst, queryValue_eq]
    exact ⟨queryItem G.profile (emptyQuery i), rfl⟩
  · intro i _
    rw [phase1_weight', OSMInstance.queryOracle_fst]
  · intro i
    rw [phase1_knownEdges]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [OSMInstance.queryOracle_snd]⟩
  · rw [phase1_edgeUpdates, phase1_knownEdges]
    rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1)]
    simp
  · intro i j
    rw [phase1_weightUpdates, phase1_weight', OSMInstance.queryOracle_fst]
    have hss : (Finset.univ.filter fun t : Fin n =>
        G.weight i t < queryValue G (emptyQuery i)) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      refine ⟨queryItem G.profile (emptyQuery i), Finset.mem_univ _, ?_⟩
      simp [queryValue_eq]
    have hlt : (Finset.univ.filter fun t : Fin n =>
        G.weight i t < queryValue G (emptyQuery i)).card < n := by
      simpa using Finset.card_lt_card hss
    omega

private lemma prePhase2Inv_phase2Step {n : ℕ} (G : OSMInstance n) {st : AlgState n}
    (hinv : PrePhase2Inv G st) (i : Fin n) :
    PrePhase2Inv G (phase2Step G.queryOracle st i) ∧
      st.proxy.knownEdges ⊆ (phase2Step G.queryOracle st i).proxy.knownEdges ∧
      (i, queryItem G.profile (orderedQuery i)) ∈
        (phase2Step G.queryOracle st i).proxy.knownEdges ∧
      (phase2Step G.queryOracle st i).rawQueryCount = st.rawQueryCount + 1 ∧
      (phase2Step G.queryOracle st i).rawQueryCountTwoPass = st.rawQueryCountTwoPass + 1 ∧
      (phase2Step G.queryOracle st i).queryLog.card ≤ st.queryLog.card + 1 := by
  classical
  let qry := orderedQuery i
  let v := queryValue G qry
  let t := queryItem G.profile qry
  have hqv : (G.queryOracle qry).1 = v := G.queryOracle_fst qry
  have hqt : (G.queryOracle qry).2 = t := G.queryOracle_snd qry
  have hvw : v = G.weight i t := by
    simp [v, t, qry, queryValue_eq]
  have hcard_log : (insert qry st.queryLog).card ≤ st.queryLog.card + 1 :=
    Finset.card_insert_le _ _
  by_cases hmem : (i, t) ∈ st.proxy.knownEdges
  · have hstep := phase2Step_of_mem G.queryOracle st i (by rw [hqt]; exact hmem)
    rw [hstep]
    exact ⟨⟨hinv.proxy_inv, hinv.known_before_unknown, hinv.weight_from_true, hinv.weight_le_top,
      hinv.top_known, hinv.edge_updates_eq, hinv.weight_updates_le, hinv.not_done, hinv.c4_zero⟩,
      Finset.Subset.refl _, hmem, rfl, rfl, hcard_log⟩
  · have hpres := reinsertProfileTop_preserves hinv.proxy_inv.rank_consistent
      hinv.known_before_unknown i t v
    have hstep := phase2Step_of_not_mem G.queryOracle st i (by rw [hqt]; exact hmem)
    simp only [OSMInstance.queryOracle_fst, OSMInstance.queryOracle_snd] at hstep
    rw [hstep]
    refine ⟨⟨⟨?_, ?_, hpres.1⟩, hpres.2, ?_, ?_, ?_, ?_, ?_, hinv.not_done, hinv.c4_zero⟩,
      Finset.subset_insert _ _, Finset.mem_insert_self _ _, rfl, rfl, hcard_log⟩
    · intro e he
      dsimp only at he ⊢
      rcases Finset.mem_insert.mp he with rfl | he'
      · dsimp only
        rw [updateEdgeWeight_self]
        exact hvw
      · have hne : e ≠ (i, t) := fun h => hmem (h ▸ he')
        have hor : e.1 ≠ i ∨ e.2 ≠ t := by
          by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
        rw [updateEdgeWeight_of_ne _ _ _ _ hor]
        exact hinv.proxy_inv.eq_on_known e he'
    · intro a b
      dsimp only
      by_cases hab : a = i ∧ b = t
      · rw [hab.1, hab.2, updateEdgeWeight_self]
        exact hvw.ge
      · have hor : a ≠ i ∨ b ≠ t := by tauto
        rw [updateEdgeWeight_of_ne _ _ _ _ hor]
        exact hinv.proxy_inv.overestimate a b
    · intro a b
      dsimp only
      by_cases hab : a = i ∧ b = t
      · rw [hab.1, hab.2, updateEdgeWeight_self]
        exact ⟨t, hvw⟩
      · have hor : a ≠ i ∨ b ≠ t := by tauto
        rw [updateEdgeWeight_of_ne _ _ _ _ hor]
        exact hinv.weight_from_true a b
    · intro a b
      dsimp only
      by_cases hab : a = i ∧ b = t
      · rw [hab.1, hab.2, updateEdgeWeight_self]
        change v ≤ queryValue G (emptyQuery i)
        rw [hvw]
        exact queryValue_emptyQuery_ge G i t
      · have hor : a ≠ i ∨ b ≠ t := by tauto
        rw [updateEdgeWeight_of_ne _ _ _ _ hor]
        exact hinv.weight_le_top a b
    · intro a
      exact Finset.mem_insert_of_mem (hinv.top_known a)
    · dsimp only
      rw [Finset.card_insert_of_notMem hmem, hinv.edge_updates_eq]
    · intro a b
      dsimp only
      by_cases hab : a = i ∧ b = t
      · rw [hab.1, hab.2, filter_weight_lt_congr G i (updateEdgeWeight_self _ _ _ _)]
        split_ifs with hlt
        · have hlt' : v < st.proxy.weight' i t := hlt
          have hdec := filter_strict_lt_card_lt G hvw.symm hlt'
          have hprev := hinv.weight_updates_le i t
          rw [incEdgeCounter_self]
          change st.weightUpdates i t + 1 +
              (Finset.univ.filter fun u : Fin n => G.weight i u < v).card ≤ n
          omega
        · have hle_old : G.weight i t ≤ st.proxy.weight' i t := hinv.proxy_inv.overestimate i t
          have heq : queryValue G (orderedQuery i) = st.proxy.weight' i t := by
            change v = st.proxy.weight' i t
            have hnotlt : ¬ v < st.proxy.weight' i t := hlt
            linarith
          rw [filter_weight_lt_congr G i heq]
          exact hinv.weight_updates_le i t
      · have hor : a ≠ i ∨ b ≠ t := by tauto
        rw [filter_weight_lt_congr G a (updateEdgeWeight_of_ne _ _ _ _ hor)]
        have hwu : (if v < st.proxy.weight' i t then incEdgeCounter st.weightUpdates i t
            else st.weightUpdates) a b = st.weightUpdates a b := by
          split_ifs
          · exact incEdgeCounter_of_ne _ _ _ hor
          · rfl
        change (if v < st.proxy.weight' i t then incEdgeCounter st.weightUpdates i t
            else st.weightUpdates) a b + _ ≤ n
        rw [hwu]
        exact hinv.weight_updates_le a b

private lemma foldl_phase2Step_spec {n : ℕ} (G : OSMInstance n) (L : List (Fin n))
    (st : AlgState n) (hinv : PrePhase2Inv G st) :
    let res := L.foldl (phase2Step G.queryOracle) st
    PrePhase2Inv G res ∧
      st.proxy.knownEdges ⊆ res.proxy.knownEdges ∧
      (∀ i ∈ L, (i, queryItem G.profile (orderedQuery i)) ∈ res.proxy.knownEdges) ∧
      res.rawQueryCount = st.rawQueryCount + L.length ∧
      res.rawQueryCountTwoPass = st.rawQueryCountTwoPass + L.length ∧
      res.queryLog.card ≤ st.queryLog.card + L.length := by
  induction L generalizing st with
  | nil =>
    exact ⟨hinv, Finset.Subset.refl _, fun _ h => (List.not_mem_nil h).elim, rfl, rfl, le_rfl⟩
  | cons a rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨h1, hsub1, hmem1, hrc1, hrc21, hlog1⟩ := prePhase2Inv_phase2Step G hinv a
    obtain ⟨h2, hsub2, hmem2, hrc2, hrc22, hlog2⟩ := ih (phase2Step G.queryOracle st a) h1
    refine ⟨h2, hsub1.trans hsub2, ?_, by omega, by omega, by omega⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hirest
    · exact hsub2 hmem1
    · exact hmem2 i hirest

/-- `AlgInvariant` and initial query counts hold immediately after Phase 2 (`main.tex:379-387`). -/
theorem algInvariant_phase2 {n : ℕ} (G : OSMInstance n) :
    AlgInvariant G (phase2 G.queryOracle) ∧
      (phase2 G.queryOracle).done = false ∧
      (phase2 G.queryOracle).rawQueryCount = n + (n - 1) ∧
      (phase2 G.queryOracle).rawQueryCountTwoPass = n + (n - 1) ∧
      (phase2 G.queryOracle).queryLog.card ≤ n + (n - 1) := by
  rw [phase2_eq_foldl]
  have h1 := prePhase2Inv_phase1 G
  have hfold := foldl_phase2Step_spec G (List.finRange n).tail (phase1 G.queryOracle) h1
  obtain ⟨hinv2, _, hmem_tail, hrc, hrc2, hlog⟩ := hfold
  have hlen : ((List.finRange n).tail).length = n - 1 := by
    simp [List.length_tail, List.length_finRange]
  have hlog1 : (phase1 G.queryOracle).queryLog.card ≤ n := by
    rw [phase1_queryLog]
    calc
      (Finset.univ.image (emptyQuery (n := n))).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_image_le
      _ = n := by simp
  have hpm : HasPerfectMatchingIn
      (((List.finRange n).tail).foldl (phase2Step G.queryOracle)
        (phase1 G.queryOracle)).proxy.knownEdges := by
    refine ⟨serialDictatorship G.profile (Equiv.refl (Fin n)), fun i => ?_⟩
    have heq_item : serialDictatorship G.profile (Equiv.refl (Fin n)) i =
        queryItem G.profile (orderedQuery i) :=
      (queryItem_orderedQuery_eq_serialDictatorship G.profile i).symm
    rw [heq_item]
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · rw [orderedQuery_zero]
        exact hinv2.top_known 0
      · apply hmem_tail k.succ
        rw [List.finRange_succ, List.tail_cons]
        exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
  refine ⟨⟨hinv2.proxy_inv, hinv2.known_before_unknown, hinv2.weight_from_true,
    hinv2.weight_le_top, hinv2.top_known, hpm, hinv2.edge_updates_eq, hinv2.weight_updates_le,
    fun h => by rw [hinv2.not_done] at h; exact Bool.noConfusion h,
    fun _ => hinv2.c4_zero⟩,
    hinv2.not_done, by rw [hrc, hlen, phase1_rawQueryCount],
    by rw [hrc2, hlen, phase1_rawQueryCountTwoPass], by omega⟩

/-! ### Lemma 4.7: While-loop conditions (C1)–(C4) and deviating-step bounds -/

/-- Condition `(C1)` (`main.tex:484`): `SW(π; G) = w'(M') = w'(M*)`. -/
@[expose] def CondC1 {n : ℕ} (G : OSMInstance n) (st : AlgState n) : Prop :=
  let Mstar := maxMatchingIn st.proxy.weight' st.proxy.knownEdges
  let pair := mwpo st.proxy.weight' st.proxy.profile'
  socialWelfare G pair.2 = matchingWeight st.proxy.weight' pair.1 ∧
    matchingWeight st.proxy.weight' pair.1 = matchingWeight st.proxy.weight' Mstar

/-- Condition `(C2)` (`main.tex:485`): not `(C1)`, and the first deviating edge `(a, t)` is not
in `E*`. -/
@[expose] def CondC2 {n : ℕ} (G : OSMInstance n) (st : AlgState n) : Prop :=
  let pair := mwpo st.proxy.weight' st.proxy.profile'
  ¬ CondC1 G st ∧ ∃ k : Fin n,
    firstDeviatingIndex G.queryOracle st.proxy.knownEdges pair.1 pair.2 = some k ∧
    (pair.2 k, queryItem G.profile (prefixQuery pair.2 k)) ∉ st.proxy.knownEdges

/-- Condition `(C3)` (`main.tex:486`): not `(C1)`, and the first deviating edge `(a, t)` lies in
`E* \ M'` with `w(a, t) < w'(a, M'(a))`. -/
@[expose] def CondC3 {n : ℕ} (G : OSMInstance n) (st : AlgState n) : Prop :=
  let pair := mwpo st.proxy.weight' st.proxy.profile'
  ¬ CondC1 G st ∧ ∃ k : Fin n,
    firstDeviatingIndex G.queryOracle st.proxy.knownEdges pair.1 pair.2 = some k ∧
    (pair.2 k, queryItem G.profile (prefixQuery pair.2 k)) ∈ st.proxy.knownEdges ∧
    queryItem G.profile (prefixQuery pair.2 k) ≠ pair.1 (pair.2 k) ∧
    queryValue G (prefixQuery pair.2 k) < st.proxy.weight' (pair.2 k) (pair.1 (pair.2 k))

/-- Condition `(C4)` (`main.tex:487`): not `(C1)`, and the first deviating edge `(a, t)` lies in
`E* \ M'` with `w(a, t) = w'(a, M'(a))`. -/
@[expose] def CondC4 {n : ℕ} (G : OSMInstance n) (st : AlgState n) : Prop :=
  let pair := mwpo st.proxy.weight' st.proxy.profile'
  ¬ CondC1 G st ∧ ∃ k : Fin n,
    firstDeviatingIndex G.queryOracle st.proxy.knownEdges pair.1 pair.2 = some k ∧
    (pair.2 k, queryItem G.profile (prefixQuery pair.2 k)) ∈ st.proxy.knownEdges ∧
    queryItem G.profile (prefixQuery pair.2 k) ≠ pair.1 (pair.2 k) ∧
    queryValue G (prefixQuery pair.2 k) = st.proxy.weight' (pair.2 k) (pair.1 (pair.2 k))

/-- Whenever `(C1)` fails under `AlgInvariant`, there exists a first turn `k` along `π` where the
oracle returns an edge outside `E* ∩ M'`. -/
lemma firstDeviatingIndex_eq_some_of_not_condC1 {n : ℕ} {G : OSMInstance n} {st : AlgState n}
    (hinv : AlgInvariant G st) (hnot : ¬ CondC1 G st) :
    ∃ k : Fin n,
      firstDeviatingIndex G.queryOracle st.proxy.knownEdges
        (mwpo st.proxy.weight' st.proxy.profile').1
        (mwpo st.proxy.weight' st.proxy.profile').2 = some k := by
  let Mstar := maxMatchingIn st.proxy.weight' st.proxy.knownEdges
  let pair := mwpo st.proxy.weight' st.proxy.profile'
  let M' := pair.1
  let π := pair.2
  cases hdev : firstDeviatingIndex G.queryOracle st.proxy.knownEdges M' π with
  | some k => exact ⟨k, rfl⟩
  | none =>
    exfalso
    apply hnot
    have hall := (firstDeviatingIndex_eq_none_iff G.queryOracle st.proxy.knownEdges M' π).mp hdev
    have hM'in : MatchingIn st.proxy.knownEdges M' := by
      intro i
      have hk := hall (π.symm i)
      rw [hk.2, Equiv.apply_symm_apply] at hk
      exact hk.1
    have hsd_eq : serialDictatorship G.profile π = M' := by
      apply Equiv.ext
      intro i
      have hk := (hall (π.symm i)).2
      rw [OSMInstance.queryOracle_snd, queryItem_prefixQuery_eq_serialDictatorship] at hk
      simpa using hk
    have hMstar_spec := maxMatchingIn_spec (w' := st.proxy.weight') hinv.has_pm
    have hM'_max := mwpo_isMaxWeightMatching hinv.proxy_inv.rank_consistent
    have hle1 : matchingWeight st.proxy.weight' Mstar ≤ matchingWeight st.proxy.weight' M' :=
      hM'_max Mstar
    have hle2 : matchingWeight st.proxy.weight' M' ≤ matchingWeight st.proxy.weight' Mstar :=
      hMstar_spec.2 M' hM'in
    have hsw_eq : socialWelfare G π = matchingWeight st.proxy.weight' M' := by
      rw [socialWelfare_eq_matchingWeight_of_sd hsd_eq]
      exact matchingWeight_eq_of_eq_on fun i =>
        (hinv.proxy_inv.eq_on_known (i, M' i) (hM'in i)).symm
    exact ⟨hsw_eq, le_antisymm hle2 hle1⟩

/-- Availability and rank/weight inequalities (Equation (1) `eq:invariant-decrease`,
`main.tex:440-451`) at the first deviating turn `k`. -/
lemma deviating_step_bounds {n : ℕ} {G : OSMInstance n} {st : AlgState n}
    (hinv : AlgInvariant G st) {k : Fin n}
    (hk : firstDeviatingIndex G.queryOracle st.proxy.knownEdges
      (mwpo st.proxy.weight' st.proxy.profile').1
      (mwpo st.proxy.weight' st.proxy.profile').2 = some k) :
    let pair := mwpo st.proxy.weight' st.proxy.profile'
    let M' := pair.1
    let π := pair.2
    let a := π k
    let t := queryItem G.profile (prefixQuery π k)
    let m := M' a
    m ∉ subseqPicked G.profile (prefixQuery π k).subseq (prefixQuery π k).nodup ∧
    t ∉ subseqPicked st.proxy.profile' (prefixQuery π k).subseq (prefixQuery π k).nodup ∧
    (t ≠ m →
      (G.profile a).symm t < (G.profile a).symm m ∧
      (st.proxy.profile' a).symm m < (st.proxy.profile' a).symm t) ∧
    ((a, t) ∈ st.proxy.knownEdges → t ≠ m →
      G.weight a m ≤ G.weight a t ∧
      G.weight a t = st.proxy.weight' a t ∧
      st.proxy.weight' a t ≤ st.proxy.weight' a m) := by
  let pair := mwpo st.proxy.weight' st.proxy.profile'
  let M' := pair.1
  let π := pair.2
  let a := π k
  let t := queryItem G.profile (prefixQuery π k)
  let m := M' a
  have hsd' : serialDictatorship st.proxy.profile' π = M' :=
    mwpo_serialDictatorship hinv.proxy_inv.rank_consistent
  have hspec := firstDeviatingIndex_eq_some_spec hk
  have hpicked_eq :
      subseqPicked G.profile (prefixQuery π k).subseq (prefixQuery π k).nodup =
        subseqPicked st.proxy.profile' (prefixQuery π k).subseq (prefixQuery π k).nodup := by
    rw [subseqPicked_prefixQuery_eq_image, subseqPicked_prefixQuery_eq_image]
    refine Finset.image_congr fun s hs => ?_
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hslt : s < k := hs
    have hprev := (hspec.2 s hslt).2
    rw [OSMInstance.queryOracle_snd, queryItem_prefixQuery_eq_serialDictatorship] at hprev
    rw [hprev, hsd']
  have hm_avail : m ∉ subseqPicked G.profile (prefixQuery π k).subseq (prefixQuery π k).nodup := by
    rw [hpicked_eq]
    have hm_eq : m = queryItem st.proxy.profile' (prefixQuery π k) := by
      rw [queryItem_prefixQuery_eq_serialDictatorship, hsd']
    rw [hm_eq]
    exact queryItem_not_mem_subseqPicked st.proxy.profile' (prefixQuery π k)
  have ht_avail :
      t ∉ subseqPicked st.proxy.profile' (prefixQuery π k).subseq (prefixQuery π k).nodup := by
    rw [← hpicked_eq]
    exact queryItem_not_mem_subseqPicked G.profile (prefixQuery π k)
  have hranks : t ≠ m →
      (G.profile a).symm t < (G.profile a).symm m ∧
      (st.proxy.profile' a).symm m < (st.proxy.profile' a).symm t := by
    intro hne
    have hr1 : (G.profile a).symm t ≤ (G.profile a).symm m :=
      queryItem_rank_le G.profile (prefixQuery π k) hm_avail
    have hr1_lt : (G.profile a).symm t < (G.profile a).symm m :=
      lt_of_le_of_ne hr1 fun h => hne ((G.profile a).symm.injective h)
    have hm_eq : m = queryItem st.proxy.profile' (prefixQuery π k) := by
      rw [queryItem_prefixQuery_eq_serialDictatorship, hsd']
    have hr2 : (st.proxy.profile' a).symm m ≤ (st.proxy.profile' a).symm t := by
      rw [hm_eq]
      exact queryItem_rank_le st.proxy.profile' (prefixQuery π k) ht_avail
    have hr2_lt : (st.proxy.profile' a).symm m < (st.proxy.profile' a).symm t :=
      lt_of_le_of_ne hr2 fun h => hne.symm ((st.proxy.profile' a).symm.injective h)
    exact ⟨hr1_lt, hr2_lt⟩
  refine ⟨hm_avail, ht_avail, hranks, fun ht_mem hne => ?_⟩
  obtain ⟨hr1, hr2⟩ := hranks hne
  have hw1 : G.weight a m ≤ G.weight a t := G.rank_consistent.weight_le_of_rank_lt hr1
  have hw2 : G.weight a t = st.proxy.weight' a t :=
    (hinv.proxy_inv.eq_on_known (a, t) ht_mem).symm
  have hw3 : st.proxy.weight' a t ≤ st.proxy.weight' a m :=
    hinv.proxy_inv.rank_consistent.weight_le_of_rank_lt hr2
  exact ⟨hw1, hw2, hw3⟩

/-- **Lemma 4.7** (`lem:while-loop-conditions`, `main.tex:481-510`): at any iteration of the
while-loop under `AlgInvariant`, exactly one of `(C1)`, `(C2)`, `(C3)`, `(C4)` holds; moreover,
in `(C3)` or `(C4)`, edge `(a, M'(a))` is available for agent `a` on her turn in `π`. -/
theorem lem_while_loop_conditions {n : ℕ} {G : OSMInstance n} {st : AlgState n}
    (hinv : AlgInvariant G st) :
    (CondC1 G st ∨ CondC2 G st ∨ CondC3 G st ∨ CondC4 G st) ∧
    (CondC1 G st → ¬ CondC2 G st ∧ ¬ CondC3 G st ∧ ¬ CondC4 G st) ∧
    (CondC2 G st → ¬ CondC3 G st ∧ ¬ CondC4 G st) ∧
    (CondC3 G st → ¬ CondC4 G st) ∧
    (∀ k : Fin n,
      firstDeviatingIndex G.queryOracle st.proxy.knownEdges
        (mwpo st.proxy.weight' st.proxy.profile').1
        (mwpo st.proxy.weight' st.proxy.profile').2 = some k →
      (mwpo st.proxy.weight' st.proxy.profile').1 ((mwpo st.proxy.weight' st.proxy.profile').2 k) ∉
        subseqPicked G.profile
          (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k).subseq
          (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k).nodup) := by
  let pair := mwpo st.proxy.weight' st.proxy.profile'
  let M' := pair.1
  let π := pair.2
  refine ⟨?_, ?_, ?_, ?_, fun k hk => (deviating_step_bounds hinv hk).1⟩
  · by_cases hc1 : CondC1 G st
    · exact Or.inl hc1
    · obtain ⟨k, hk⟩ := firstDeviatingIndex_eq_some_of_not_condC1 hinv hc1
      have hspec := (firstDeviatingIndex_eq_some_spec hk).1
      rw [OSMInstance.queryOracle_snd] at hspec
      by_cases ht_mem : (π k, queryItem G.profile (prefixQuery π k)) ∈ st.proxy.knownEdges
      · have hne : queryItem G.profile (prefixQuery π k) ≠ M' (π k) := by
          rcases hspec with hnot | hne
          · exact (hnot ht_mem).elim
          · exact hne
        obtain ⟨_, hw_eq, hw_le⟩ := (deviating_step_bounds hinv hk).2.2.2 ht_mem hne
        have hv_le : queryValue G (prefixQuery π k) ≤ st.proxy.weight' (π k) (M' (π k)) := by
          rw [queryValue_eq, prefixQuery_agent]
          linarith
        rcases lt_or_eq_of_le hv_le with hlt | heq
        · exact Or.inr (Or.inr (Or.inl ⟨hc1, k, hk, ht_mem, hne, hlt⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hc1, k, hk, ht_mem, hne, heq⟩))
      · exact Or.inr (Or.inl ⟨hc1, k, hk, ht_mem⟩)
  · intro hc1
    exact ⟨fun h => h.1 hc1, fun h => h.1 hc1, fun h => h.1 hc1⟩
  · rintro ⟨_, k, hk, hnot⟩
    constructor
    · rintro ⟨_, k', hk', hmem, _, _⟩
      have hkk' : k = k' := Option.some.inj (hk.symm.trans hk')
      subst hkk'
      exact hnot hmem
    · rintro ⟨_, k', hk', hmem, _, _⟩
      have hkk' : k = k' := Option.some.inj (hk.symm.trans hk')
      subst hkk'
      exact hnot hmem
  · rintro ⟨_, k, hk, _, _, hlt⟩ ⟨_, k', hk', _, _, heq⟩
    have hkk' : k = k' := Option.some.inj (hk.symm.trans hk')
    subst hkk'
    exact ne_of_lt hlt heq

/-! ### Lemma 4.4 (while-loop preservation), Corollary 4.9, and Corollary 4.10 -/

/-- **Lemma 4.4** (`lem:invariant`, while-loop step): one iteration of `whileStep` preserves
`AlgInvariant`. -/
theorem algInvariant_whileStep {n : ℕ} {G : OSMInstance n} {st : AlgState n}
    (hinv : AlgInvariant G st) :
    AlgInvariant G (whileStep G.queryOracle st) := by
  classical
  by_cases hdone : st.done = true
  · rw [whileStep_of_done G.queryOracle hdone]
    exact hinv
  · have hdone_f : st.done = false := Bool.eq_false_iff.mpr hdone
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
    by_cases hc1 : CondC1 G st
    · have h1 : (∑ k : Fin n, (G.queryOracle (prefixQuery π k)).1) =
          matchingWeight st.proxy.weight' M' := by rw [hsw_sum]; exact hc1.1
      have hstep := whileStep_of_c1 G.queryOracle hdone_f h1 hc1.2
      rw [hstep]
      have hopt : IsWelfareOptimal G π :=
        isWelfareOptimal_of_socialWelfare_eq_proxy hinv.proxy_inv
          (mwpo_isMaxWeightMatching hinv.proxy_inv.rank_consistent) hc1.1
      exact ⟨hinv.proxy_inv, hinv.known_before_unknown, hinv.weight_from_true, hinv.weight_le_top,
        hinv.top_known, hinv.has_pm, hinv.edge_updates_eq, hinv.weight_updates_le,
        fun _ => hopt, hinv.c4_zero_of_distinct⟩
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
      have hvw : v = G.weight a t := by simp [v, a, t, queryValue_eq]
      by_cases ht_mem : (a, t) ∈ st.proxy.knownEdges
      · have hne : t ≠ m := by
          have hspec := (firstDeviatingIndex_eq_some_spec hk).1
          rw [hqt] at hspec
          rcases hspec with hnot | hne
          · exact (hnot ht_mem).elim
          · exact hne
        obtain ⟨_, _, _, hw_bounds⟩ := deviating_step_bounds hinv hk
        obtain ⟨hw1, hw2, hw3⟩ := hw_bounds ht_mem hne
        have hv_le : v ≤ st.proxy.weight' a m := by linarith
        rcases lt_or_eq_of_le hv_le with hlt | heq
        · -- Case (C3): unknown edge `(a, m)` decreases weight to `v`
          have hm_not_mem : (a, m) ∉ st.proxy.knownEdges := by
            intro hm_in
            have heqm := hinv.proxy_inv.eq_on_known (a, m) hm_in
            linarith
          have hpres := reinsertProfileBottom_preserves hinv.proxy_inv.rank_consistent
            hinv.known_before_unknown hm_not_mem v
          have hstep := whileStep_of_c3 G.queryOracle hdone_f hnotcond hk
            (by rw [hqt]; exact ht_mem) (by rw [hqv]; exact hlt)
          simp only [OSMInstance.queryOracle_fst] at hstep
          rw [hstep]
          refine ⟨⟨?_, ?_, hpres.1⟩, hpres.2, ?_, ?_, hinv.top_known, hinv.has_pm,
            hinv.edge_updates_eq, ?_, fun h => by rw [hdone_f] at h; exact Bool.noConfusion h,
            hinv.c4_zero_of_distinct⟩
          · intro e he
            dsimp only at he ⊢
            have hne_am : e ≠ (a, m) := fun h => hm_not_mem (h ▸ he)
            have hor : e.1 ≠ a ∨ e.2 ≠ m := by
              by_contra h; push Not at h; exact hne_am (Prod.ext h.1 h.2)
            rw [updateEdgeWeight_of_ne _ _ _ _ hor]
            exact hinv.proxy_inv.eq_on_known e he
          · intro i j
            dsimp only
            by_cases hij : i = a ∧ j = m
            · rw [hij.1, hij.2, updateEdgeWeight_self]
              change G.weight a m ≤ v
              rw [hvw]; exact hw1
            · have hor : i ≠ a ∨ j ≠ m := by tauto
              rw [updateEdgeWeight_of_ne _ _ _ _ hor]
              exact hinv.proxy_inv.overestimate i j
          · intro i j
            dsimp only
            by_cases hij : i = a ∧ j = m
            · rw [hij.1, hij.2, updateEdgeWeight_self]; exact ⟨t, hvw⟩
            · have hor : i ≠ a ∨ j ≠ m := by tauto
              rw [updateEdgeWeight_of_ne _ _ _ _ hor]
              exact hinv.weight_from_true i j
          · intro i j
            dsimp only
            by_cases hij : i = a ∧ j = m
            · rw [hij.1, hij.2, updateEdgeWeight_self]
              change v ≤ queryValue G (emptyQuery a)
              rw [hvw]
              exact queryValue_emptyQuery_ge G a t
            · have hor : i ≠ a ∨ j ≠ m := by tauto
              rw [updateEdgeWeight_of_ne _ _ _ _ hor]
              exact hinv.weight_le_top i j
          · intro i j
            dsimp only
            by_cases hij : i = a ∧ j = m
            · rw [hij.1, hij.2, filter_weight_lt_congr G a (updateEdgeWeight_self _ _ _ _),
                incEdgeCounter_self]
              have hdec := filter_strict_lt_card_lt G hvw.symm hlt
              have hprev := hinv.weight_updates_le a m
              change st.weightUpdates a m + 1 +
                  (Finset.univ.filter fun u : Fin n => G.weight a u < v).card ≤ n
              omega
            · have hor : i ≠ a ∨ j ≠ m := by tauto
              rw [filter_weight_lt_congr G i (updateEdgeWeight_of_ne _ _ _ _ hor),
                incEdgeCounter_of_ne _ _ _ hor]
              exact hinv.weight_updates_le i j
        · -- Case (C4): swap ranks of known edges `(a, t)` and `(a, m)` of equal weight
          have hr_mt : (st.proxy.profile' a).symm m < (st.proxy.profile' a).symm t :=
            ((deviating_step_bounds hinv hk).2.2.1 hne).2
          have hw_eq_tm : st.proxy.weight' a t = st.proxy.weight' a m := by linarith
          have hm_mem : (a, m) ∈ st.proxy.knownEdges := by
            by_contra hm_not
            have hlt_tm := hinv.known_before_unknown a t m hw_eq_tm ht_mem hm_not
            exact lt_asymm hlt_tm hr_mt
          have hpres := swapProfileItems_preserves hinv.proxy_inv.rank_consistent
            hinv.known_before_unknown hw_eq_tm ht_mem hm_mem
          have hstep := whileStep_of_c4 G.queryOracle hdone_f hnotcond hk
            (by rw [hqt]; exact ht_mem) (by rw [hqv]; exact heq)
          simp only [OSMInstance.queryOracle_snd] at hstep
          rw [hstep]
          refine ⟨⟨hinv.proxy_inv.eq_on_known, hinv.proxy_inv.overestimate, hpres.1⟩, hpres.2,
            hinv.weight_from_true, hinv.weight_le_top, hinv.top_known, hinv.has_pm,
            hinv.edge_updates_eq, hinv.weight_updates_le,
            fun h => by rw [hdone_f] at h; exact Bool.noConfusion h, fun hdist => ?_⟩
          exfalso
          have hwm := hinv.proxy_inv.eq_on_known (a, m) hm_mem
          have hwt := hinv.proxy_inv.eq_on_known (a, t) ht_mem
          exact hne (hdist a t m (by linarith))
      · -- Case (C2): new edge `(a, t) ∉ E*` learned
        have hpres := reinsertProfileTop_preserves hinv.proxy_inv.rank_consistent
          hinv.known_before_unknown a t v
        have hstep := whileStep_of_c2 G.queryOracle hdone_f hnotcond hk (by rw [hqt]; exact ht_mem)
        simp only [OSMInstance.queryOracle_fst, OSMInstance.queryOracle_snd] at hstep
        rw [hstep]
        refine ⟨⟨?_, ?_, hpres.1⟩, hpres.2, ?_, ?_, ?_, ?_, ?_, ?_,
          fun h => by rw [hdone_f] at h; exact Bool.noConfusion h, hinv.c4_zero_of_distinct⟩
        · intro e he
          dsimp only at he ⊢
          rcases Finset.mem_insert.mp he with rfl | he'
          · dsimp only
            rw [updateEdgeWeight_self]
            exact hvw
          · have hne : e ≠ (a, t) := fun h => ht_mem (h ▸ he')
            have hor : e.1 ≠ a ∨ e.2 ≠ t := by
              by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
            rw [updateEdgeWeight_of_ne _ _ _ _ hor]
            exact hinv.proxy_inv.eq_on_known e he'
        · intro i j
          dsimp only
          by_cases hij : i = a ∧ j = t
          · rw [hij.1, hij.2, updateEdgeWeight_self]
            exact hvw.ge
          · have hor : i ≠ a ∨ j ≠ t := by tauto
            rw [updateEdgeWeight_of_ne _ _ _ _ hor]
            exact hinv.proxy_inv.overestimate i j
        · intro i j
          dsimp only
          by_cases hij : i = a ∧ j = t
          · rw [hij.1, hij.2, updateEdgeWeight_self]; exact ⟨t, hvw⟩
          · have hor : i ≠ a ∨ j ≠ t := by tauto
            rw [updateEdgeWeight_of_ne _ _ _ _ hor]
            exact hinv.weight_from_true i j
        · intro i j
          dsimp only
          by_cases hij : i = a ∧ j = t
          · rw [hij.1, hij.2, updateEdgeWeight_self]
            change v ≤ queryValue G (emptyQuery a)
            rw [hvw]
            exact queryValue_emptyQuery_ge G a t
          · have hor : i ≠ a ∨ j ≠ t := by tauto
            rw [updateEdgeWeight_of_ne _ _ _ _ hor]
            exact hinv.weight_le_top i j
        · intro i
          exact Finset.mem_insert_of_mem (hinv.top_known i)
        · obtain ⟨M0, hM0⟩ := hinv.has_pm
          exact ⟨M0, fun i => Finset.mem_insert_of_mem (hM0 i)⟩
        · dsimp only
          rw [Finset.card_insert_of_notMem ht_mem, hinv.edge_updates_eq]
        · intro i j
          dsimp only
          by_cases hij : i = a ∧ j = t
          · rw [hij.1, hij.2, filter_weight_lt_congr G a (updateEdgeWeight_self _ _ _ _)]
            split_ifs with hlt
            · have hlt' : v < st.proxy.weight' a t := hlt
              have hdec := filter_strict_lt_card_lt G hvw.symm hlt'
              have hprev := hinv.weight_updates_le a t
              rw [incEdgeCounter_self]
              change st.weightUpdates a t + 1 +
                  (Finset.univ.filter fun u : Fin n => G.weight a u < v).card ≤ n
              omega
            · have hle_old := hinv.proxy_inv.overestimate a t
              have heq : queryValue G (prefixQuery π k) = st.proxy.weight' a t := by
                change v = st.proxy.weight' a t
                have hnotlt : ¬ v < st.proxy.weight' a t := hlt
                linarith
              rw [filter_weight_lt_congr G a heq]
              exact hinv.weight_updates_le a t
          · have hor : i ≠ a ∨ j ≠ t := by tauto
            rw [filter_weight_lt_congr G i (updateEdgeWeight_of_ne _ _ _ _ hor)]
            have hwu : (if v < st.proxy.weight' a t then incEdgeCounter st.weightUpdates a t
                else st.weightUpdates) i j = st.weightUpdates i j := by
              split_ifs
              · exact incEdgeCounter_of_ne _ _ _ hor
              · rfl
            change (if v < st.proxy.weight' a t then incEdgeCounter st.weightUpdates a t
                else st.weightUpdates) i j + _ ≤ n
            rw [hwu]
            exact hinv.weight_updates_le i j

/-- **Lemma 4.4** (`lem:invariant`, `main.tex:420-429`): Algorithm 1 maintains `AlgInvariant`
(hence the proxy overestimation, equality on `E*`, and rank consistency) at every iteration `t`. -/
theorem algInvariant_iterState {n : ℕ} (G : OSMInstance n) (t : ℕ) :
    AlgInvariant G (iterState G.queryOracle t) := by
  induction t with
  | zero =>
    rw [iterState_zero]
    exact (algInvariant_phase2 G).1
  | succ t ih =>
    rw [iterState_succ]
    exact algInvariant_whileStep ih

/-- **Corollary 4.9** (`cor:edge`, `main.tex:547-549`): Algorithm 1 updates the set `E*` at most
`n^2` times throughout its execution. -/
theorem cor_edge_updates_le_sq {n : ℕ} (G : OSMInstance n) (t : ℕ) :
    (iterState G.queryOracle t).edgeUpdates ≤ n ^ 2 := by
  have hinv := algInvariant_iterState G t
  rw [hinv.edge_updates_eq]
  calc
    (iterState G.queryOracle t).proxy.knownEdges.card ≤
        (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ _
    _ = n ^ 2 := by simp [sq]

/-- **Corollary 4.10 (part 1)** (`cor:weight`, `main.tex:552-554`): at every iteration `t`, every
proxy weight `w'(i, j)` equals `w(i, j')` for some `j' ∈ [n]`. -/
theorem cor_weight_from_true {n : ℕ} (G : OSMInstance n) (t : ℕ) (i j : Fin n) :
    ∃ j' : Fin n, (iterState G.queryOracle t).proxy.weight' i j = G.weight i j' :=
  (algInvariant_iterState G t).weight_from_true i j

/-- **Corollary 4.10 (part 2)** (`cor:weight`, `main.tex:552-554`): for every edge `(i, j)`,
Algorithm 1 updates `w'(i, j)` at most `n` times throughout its execution. -/
theorem cor_weight_updates_le {n : ℕ} (G : OSMInstance n) (t : ℕ) (i j : Fin n) :
    (iterState G.queryOracle t).weightUpdates i j ≤ n := by
  have h := (algInvariant_iterState G t).weight_updates_le i j
  omega

end Papers.arxiv_2407_04474
