module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safwan Labbi, Daniil Tiapkin, Lorenzo
   Mancini, Paul Mangold, Eric Moulines, "Federated UCBVI: Communication-Efficient Federated
   Regret Minimization with Heterogeneous Agents", arXiv:2410.22908,
   https://arxiv.org/abs/2410.22908. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22908.Algorithm

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Execution Invariants and Conditional Laws of `Fed-UCBVI`

This module proves the two structural invariants of `Fed-UCBVI` on `FedTape` and derives the exact
conditional expectations needed to prove Lemma C.1 (`lem:proba_master_event`), Lemma 4.1
(`lem:communication`), and the regret analysis in Appendix D of `arXiv:2410.22908`.

## Main definitions

* `TapeInvariant`: complete inductive invariant covering slot budgets, global/local/transition
  counter identities, virtual-common kernel alignment, coin-sum TV bound, epoch-snapshot alignment,
  and optimistic value/policy bounds.

## Main results

* `execAt_tapeInvariant`: **Golden Invariant 1** — `TapeInvariant` holds at every step
  `n ≤ T * (M * H)`.
* `execAt_epoch_const_in_episode`, `localCnt_episode_succ`, `localCnt_episode_diff`: within-episode
  epoch constancy and exact per-episode count increments.
* `execHistory_causal`: **Golden Invariant 2** — causal read-set independence from unread tape
  cells.
* `condExp_step_eq`: exact one-step conditional transition law with respect to `stepFiltration`.
* `condExp_episode_agent_bellman_eq`, `condExp_episode_agent_varSum_eq`, `condExp_episode_visit_eq`:
  exact episode-agent and episode conditional expectations for Bellman variance and occupancy
  measures.
-/

public section

namespace Papers.arxiv_2410_22908

universe u v

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

section Invariants

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
  [DecidableEq S] [DecidableEq A] {H M T : ℕ}

/-! ### Golden Invariant 1: Tape-Slot Alignment and Deterministic Counter Invariants -/

/-- Full tape-alignment and algebraic invariant maintained by `execAt n ω` at every step
`n ≤ T * (M * H)`. -/
@[expose] def TapeInvariant (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (n : ℕ) (ω : FedTape S A H M T) : Prop :=
  let st := execAt E hH hM hT δ s₀ initPolicy n ω
  (∀ i' h' s' a', st.localCnt i' h' s' a' ≤ slotsBefore H M n i' h') ∧
  (∀ h' s' a', st.globalCnt h' s' a' = ∑ i' : Fin M, st.localCnt i' h' s' a') ∧
  (∀ h' s' a', ∑ s'' : S, st.globalTransCnt h' s' a' s'' = st.globalCnt h' s' a') ∧
  (∀ h' s' a' s'', st.commonTransCnt h' s' a' s'' =
    ((Finset.range (st.globalCnt h' s' a')).filter fun j ↦
      if hj : j < M * T then ω.commonNext h' s' a' ⟨j, hj⟩ = s'' else False).card) ∧
  (∀ h' s' a', ∑ s'' : S, |(st.globalTransCnt h' s' a' s'' : ℝ) -
      (st.commonTransCnt h' s' a' s'' : ℝ)| ≤
    2 * ∑ j ∈ Finset.range (st.globalCnt h' s' a'),
      if hj : j < M * T then (if ω.mixCoin h' s' a' ⟨j, hj⟩ then (1 : ℝ) else 0) else 0) ∧
  (∀ h' s' a', st.epochGlobalCnt h' s' a' ≤ st.globalCnt h' s' a') ∧
  (∀ i' h' s' a', st.epochLocalCnt i' h' s' a' ≤ st.localCnt i' h' s' a') ∧
  (∀ h' s' a', st.epochGlobalCnt h' s' a' = ∑ i' : Fin M, st.epochLocalCnt i' h' s' a') ∧
  (∀ h' s' a', ∑ s'' : S, st.epochGlobalTransCnt h' s' a' s'' = st.epochGlobalCnt h' s' a') ∧
  (∀ h' s' a' s'', st.epochCommonTransCnt h' s' a' s'' =
    ((Finset.range (st.epochGlobalCnt h' s' a')).filter fun j ↦
      if hj : j < M * T then ω.commonNext h' s' a' ⟨j, hj⟩ = s'' else False).card) ∧
  (∀ h' s' a', ∑ s'' : S, |(st.epochGlobalTransCnt h' s' a' s'' : ℝ) -
      (st.epochCommonTransCnt h' s' a' s'' : ℝ)| ≤
    2 * ∑ j ∈ Finset.range (st.epochGlobalCnt h' s' a'),
      if hj : j < M * T then (if ω.mixCoin h' s' a' ⟨j, hj⟩ then (1 : ℝ) else 0) else 0) ∧
  (st.epochStart ≤ n / (M * H)) ∧
  (st.epochGlobalCnt = (execAt E hH hM hT δ s₀ initPolicy (st.epochStart * (M * H)) ω).globalCnt) ∧
  (st.epochLocalCnt = (execAt E hH hM hT δ s₀ initPolicy (st.epochStart * (M * H)) ω).localCnt) ∧
  (∀ h' s', st.curQ h' s' (st.curPolicy h' s') = st.curV h'.castSucc s') ∧
  (∀ s', st.curV (Fin.last H) s' = 0) ∧
  (∀ h' s', 0 ≤ st.curV h' s' ∧ st.curV h' s' ≤ (H : ℝ)) ∧
  (∀ h' s' a', 0 ≤ st.curQ h' s' a' ∧ st.curQ h' s' a' ≤ (H : ℝ)) ∧
  (st.curQ = fedQUpdate E T δ st.epochLocalCnt st.epochGlobalTransCnt ∧
    st.curV = fedVUpdate E T δ st.epochLocalCnt st.epochGlobalTransCnt)

/-- **Golden Invariant 1**: At every step `n ≤ T * (M * H)`, `execAt` preserves exact tape-slot
alignment, counter identities, the deterministic TV-by-coin bound, and value/policy bounds. -/
theorem execAt_tapeInvariant (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) :
    ∀ n ≤ T * (M * H), TapeInvariant E hH hM hT δ s₀ initPolicy n ω := by
  classical
  intro n
  induction n with
  | zero =>
    intro _
    dsimp [TapeInvariant]
    simp only [initExecState_globalCnt, initExecState_localCnt,
      initExecState_globalTransCnt, initExecState_commonTransCnt,
      initExecState_epochGlobalCnt, initExecState_epochLocalCnt,
      initExecState_epochGlobalTransCnt, initExecState_epochCommonTransCnt,
      initExecState_curPolicy, initExecState_curQ, initExecState_curV,
      initExecState_epochStart]
    have hQ0 : (fun (_ : Fin H) (_ : S) (_ : A) ↦ (H : ℝ)) =
        fedQUpdate E T δ (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) := by
      funext h' s' a'
      exact (fedQUpdate_eq_horizon_of_le_one E hH hM hT hδ0 hδ1 _ _ h' s' a' (by simp)).symm
    have hV0 : (fun (h' : Fin (H + 1)) (_ : S) ↦ if h' = Fin.last H then (0 : ℝ) else (H : ℝ)) =
        fedVUpdate E T δ (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) := by
      funext h' s'
      cases h' using Fin.lastCases with
      | last => simp
      | cast j =>
        have hne : j.castSucc ≠ Fin.last H := Fin.castSucc_ne_last j
        simp only [hne, ↓reduceIte]
        rw [fedVUpdate_castSucc]
        have hq : ∀ a, fedQUpdate E T δ (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) j s' a = (H : ℝ) :=
          fun a ↦ fedQUpdate_eq_horizon_of_le_one E hH hM hT hδ0 hδ1 _ _ j s' a (by simp)
        simp_rw [hq]
        exact (Finset.sup'_const _ _).symm
    refine ⟨fun _ _ _ _ ↦ Nat.zero_le _, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
      fun _ _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl,
      fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
      Nat.zero_le _, by funext h' s' a'; simp, by funext i' h' s' a'; simp,
      fun h' s' ↦ by simp [Fin.castSucc_ne_last], fun _ ↦ by simp,
      fun h' _ ↦ by split_ifs <;> simp, fun _ _ _ ↦ ⟨Nat.cast_nonneg H, le_rfl⟩, hQ0, hV0⟩
  | succ n ih =>
    intro hn1
    have hn_lt : n < T * (M * H) := Nat.lt_of_succ_le hn1
    have hinv := ih (Nat.le_of_succ_le hn1)
    rcases hinv with ⟨hloc, hglob, htr, hcom, htv, hepg, hepl, hepgs, heptr, hepcom, heptv,
      hepst, hepgEq, heplEq, hQpi, hVlast, hVbnd, hQbnd, hQupd, hVupd⟩
    set st := execAt E hH hM hT δ s₀ initPolicy n ω
    let t : ℕ := n / (M * H)
    let iFin : Fin M := ⟨(n / H) % M, Nat.mod_lt _ hM⟩
    let hFin : Fin H := ⟨n % H, Nat.mod_lt _ hH⟩
    let s : S := currentStateAt hT s₀ n st
    let a : A := st.curPolicy hFin s
    have hbounds := local_global_bounds_of_slots hn_lt hH hM hloc hglob s a
    have hloc_lt : st.localCnt iFin hFin s a < T := hbounds.1
    have hglob_lt : st.globalCnt hFin s a < M * T := hbounds.2
    let jIdx : Fin (M * T) := ⟨st.globalCnt hFin s a, hglob_lt⟩
    let kIdx : Fin T := ⟨st.localCnt iFin hFin s a, hloc_lt⟩
    let sCommon : S := ω.commonNext hFin s a jIdx
    let sNext : S := if ω.mixCoin hFin s a jIdx then ω.indivNext iFin hFin s a kIdx else sCommon
    let globalCnt' : Fin H → S → A → ℕ := fun h' s' a' ↦
      st.globalCnt h' s' a' + if h' = hFin ∧ s' = s ∧ a' = a then 1 else 0
    let localCnt' : Fin M → Fin H → S → A → ℕ := fun i' h' s' a' ↦
      st.localCnt i' h' s' a' + if i' = iFin ∧ h' = hFin ∧ s' = s ∧ a' = a then 1 else 0
    let globalTransCnt' : Fin H → S → A → S → ℕ := fun h' s' a' s'' ↦
      st.globalTransCnt h' s' a' s'' +
        if h' = hFin ∧ s' = s ∧ a' = a ∧ s'' = sNext then 1 else 0
    let commonTransCnt' : Fin H → S → A → S → ℕ := fun h' s' a' s'' ↦
      st.commonTransCnt h' s' a' s'' +
        if h' = hFin ∧ s' = s ∧ a' = a ∧ s'' = sCommon then 1 else 0
    have hloc' : ∀ i' h' s' a', localCnt' i' h' s' a' ≤ slotsBefore H M (n + 1) i' h' := by
      intro i' h' s' a'
      rw [slotsBefore_succ]
      dsimp only [localCnt']
      have hle := hloc i' h' s' a'
      split_ifs with h1 h2
      · omega
      · exfalso; exact h2 ⟨(congrArg Fin.val h1.1).symm, (congrArg Fin.val h1.2.1).symm⟩
      · omega
      · omega
    have hglob' : ∀ h' s' a', globalCnt' h' s' a' = ∑ i' : Fin M, localCnt' i' h' s' a' := by
      intro h' s' a'
      dsimp only [globalCnt', localCnt']
      rw [Finset.sum_add_distrib, ← hglob h' s' a']
      congr 1
      by_cases hcond : h' = hFin ∧ s' = s ∧ a' = a
      · simp only [hcond, and_true, ↓reduceIte]
        rw [Finset.sum_eq_single iFin]
        · simp
        · intro i' _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [hcond, and_false, ↓reduceIte, Finset.sum_const_zero]
    have htr' : ∀ h' s' a', ∑ s'' : S, globalTransCnt' h' s' a' s'' = globalCnt' h' s' a' := by
      intro h' s' a'
      dsimp only [globalTransCnt', globalCnt']
      rw [Finset.sum_add_distrib, htr h' s' a']
      congr 1
      by_cases hcond : h' = hFin ∧ s' = s ∧ a' = a
      · rcases hcond with ⟨rfl, rfl, rfl⟩
        simp only [true_and, ↓reduceIte]
        rw [Finset.sum_eq_single sNext]
        · simp
        · intro s'' _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have hnot : ∀ s'' : S, ¬ (h' = hFin ∧ s' = s ∧ a' = a ∧ s'' = sNext) :=
          fun _ h ↦ hcond ⟨h.1, h.2.1, h.2.2.1⟩
        simp [hcond, hnot]
    have hcom' : ∀ h' s' a' s'', commonTransCnt' h' s' a' s'' =
        ((Finset.range (globalCnt' h' s' a')).filter fun j ↦
          if hj : j < M * T then ω.commonNext h' s' a' ⟨j, hj⟩ = s'' else False).card := by
      intro h' s' a' s''
      dsimp only [commonTransCnt', globalCnt']
      by_cases hcond : h' = hFin ∧ s' = s ∧ a' = a
      · rcases hcond with ⟨rfl, rfl, rfl⟩
        simp only [true_and, ↓reduceIte]
        rw [Finset.range_add_one, Finset.filter_insert, hcom hFin s a s'']
        by_cases hs : s'' = sCommon
        · subst hs
          have hpred : (if hj : st.globalCnt hFin s a < M * T then
              ω.commonNext hFin s a ⟨st.globalCnt hFin s a, hj⟩ = sCommon else False) := by
            simp only [hglob_lt, ↓reduceDIte]; rfl
          simp only [hpred, ↓reduceIte]
          rw [Finset.card_insert_of_notMem (by simp)]
        · have hpred : ¬ (if hj : st.globalCnt hFin s a < M * T then
              ω.commonNext hFin s a ⟨st.globalCnt hFin s a, hj⟩ = s'' else False) := by
            simp only [hglob_lt, ↓reduceDIte]; exact Ne.symm hs
          simp only [hpred, hs, ↓reduceIte, add_zero]
      · have hnot : ¬ (h' = hFin ∧ s' = s ∧ a' = a ∧ s'' = sCommon) :=
          fun h ↦ hcond ⟨h.1, h.2.1, h.2.2.1⟩
        simp only [hcond, hnot, ↓reduceIte, add_zero]
        exact hcom h' s' a' s''
    have htv' : ∀ h' s' a', ∑ s'' : S, |(globalTransCnt' h' s' a' s'' : ℝ) -
          (commonTransCnt' h' s' a' s'' : ℝ)| ≤
        2 * ∑ j ∈ Finset.range (globalCnt' h' s' a'),
          if hj : j < M * T then (if ω.mixCoin h' s' a' ⟨j, hj⟩ then (1 : ℝ) else 0) else 0 := by
      intro h' s' a'
      by_cases hcond : h' = hFin ∧ s' = s ∧ a' = a
      · rcases hcond with ⟨rfl, rfl, rfl⟩
        have hg_eq : globalCnt' hFin s a = st.globalCnt hFin s a + 1 := by simp [globalCnt']
        rw [hg_eq, Finset.sum_range_succ]
        simp only [hglob_lt, ↓reduceDIte]
        have hstep_le : ∑ s'' : S, |(globalTransCnt' hFin s a s'' : ℝ) -
              (commonTransCnt' hFin s a s'' : ℝ)| ≤
            (∑ s'' : S, |(st.globalTransCnt hFin s a s'' : ℝ) -
              (st.commonTransCnt hFin s a s'' : ℝ)|) +
            ∑ s'' : S, |(if s'' = sNext then (1 : ℝ) else 0) -
              (if s'' = sCommon then (1 : ℝ) else 0)| := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun s'' _ ↦ ?_
          dsimp only [globalTransCnt', commonTransCnt']
          simp only [true_and, Nat.cast_add]
          have h1 : ((if s'' = sNext then 1 else 0 : ℕ) : ℝ) = if s'' = sNext then 1 else 0 := by
            split_ifs <;> simp
          have h2 : ((if s'' = sCommon then 1 else 0 : ℕ) : ℝ) =
              if s'' = sCommon then 1 else 0 := by
            split_ifs <;> simp
          rw [h1, h2]
          have heq : ((st.globalTransCnt hFin s a s'' : ℝ) + if s'' = sNext then 1 else 0) -
              ((st.commonTransCnt hFin s a s'' : ℝ) + if s'' = sCommon then 1 else 0) =
              ((st.globalTransCnt hFin s a s'' : ℝ) - (st.commonTransCnt hFin s a s'' : ℝ)) +
              ((if s'' = sNext then 1 else 0) - (if s'' = sCommon then 1 else 0)) := by ring
          rw [heq]; exact abs_add_le _ _
        have hcoin_le : ∑ s'' : S, |(if s'' = sNext then (1 : ℝ) else 0) -
              (if s'' = sCommon then (1 : ℝ) else 0)| ≤
            2 * (if ω.mixCoin hFin s a ⟨st.globalCnt hFin s a, hglob_lt⟩ then (1 : ℝ) else 0) := by
          cases hmc : ω.mixCoin hFin s a ⟨st.globalCnt hFin s a, hglob_lt⟩
          · have hsn : sNext = sCommon := by simp [sNext, jIdx, hmc]
            simp [hsn]
          · simp only [↓reduceIte, mul_one]
            calc
              ∑ s'' : S, |(if s'' = sNext then (1 : ℝ) else 0) -
                  (if s'' = sCommon then (1 : ℝ) else 0)|
                  ≤ ∑ s'' : S, ((if s'' = sNext then (1 : ℝ) else 0) +
                      (if s'' = sCommon then (1 : ℝ) else 0)) :=
                Finset.sum_le_sum fun s'' _ ↦ by split_ifs <;> norm_num
              _ = 2 := by rw [Finset.sum_add_distrib]; simp; norm_num
        linarith [htv hFin s a]
      · have h1 : globalCnt' h' s' a' = st.globalCnt h' s' a' := by simp [globalCnt', hcond]
        have h2 : ∀ s'', globalTransCnt' h' s' a' s'' = st.globalTransCnt h' s' a' s'' := by
          intro s''
          have hnot : ¬ (h' = hFin ∧ s' = s ∧ a' = a ∧ s'' = sNext) :=
            fun h ↦ hcond ⟨h.1, h.2.1, h.2.2.1⟩
          simp [globalTransCnt', hnot]
        have h3 : ∀ s'', commonTransCnt' h' s' a' s'' = st.commonTransCnt h' s' a' s'' := by
          intro s''
          have hnot : ¬ (h' = hFin ∧ s' = s ∧ a' = a ∧ s'' = sCommon) :=
            fun h ↦ hcond ⟨h.1, h.2.1, h.2.2.1⟩
          simp [commonTransCnt', hnot]
        simp_rw [h1, h2, h3]
        exact htv h' s' a'
    let doSync : Bool := decide ((n + 1) % (M * H) = 0) &&
      syncTriggeredBool (Fintype.card S) (Fintype.card A) H M T E.epsP δ
        st.epochGlobalCnt st.epochLocalCnt localCnt'
    have hstep_eq : execAt E hH hM hT δ s₀ initPolicy (n + 1) ω =
        if doSync then
          { curState := sNext
            globalCnt := globalCnt'
            localCnt := localCnt'
            globalTransCnt := globalTransCnt'
            commonTransCnt := commonTransCnt'
            epochGlobalCnt := globalCnt'
            epochLocalCnt := localCnt'
            epochGlobalTransCnt := globalTransCnt'
            epochCommonTransCnt := commonTransCnt'
            curPolicy := fedPolicyUpdate E T δ localCnt' globalTransCnt'
            curQ := fedQUpdate E T δ localCnt' globalTransCnt'
            curV := fedVUpdate E T δ localCnt' globalTransCnt'
            epochStart := t + 1
            lastDidSync := true }
        else
          { curState := sNext
            globalCnt := globalCnt'
            localCnt := localCnt'
            globalTransCnt := globalTransCnt'
            commonTransCnt := commonTransCnt'
            epochGlobalCnt := st.epochGlobalCnt
            epochLocalCnt := st.epochLocalCnt
            epochGlobalTransCnt := st.epochGlobalTransCnt
            epochCommonTransCnt := st.epochCommonTransCnt
            curPolicy := st.curPolicy
            curQ := st.curQ
            curV := st.curV
            epochStart := st.epochStart
            lastDidSync := false } := by
      rw [execAt_succ]
      exact execStep_eq_of_lt E hH hM hT δ s₀ n st ω hglob_lt hloc_lt
    dsimp only [TapeInvariant]
    by_cases hdo : doSync = true
    · have hmod0 : (n + 1) % (M * H) = 0 := by
        simpa [doSync] using (Bool.and_eq_true_iff.mp hdo).1
      have hdiv_succ : (n + 1) / (M * H) = t + 1 := by
        have hposMH : 0 < M * H := Nat.mul_pos hM hH
        have h1 := Nat.div_add_mod n (M * H)
        have h2 := Nat.div_add_mod (n + 1) (M * H)
        have hlt := Nat.mod_lt n hposMH
        rw [hmod0, add_zero] at h2
        dsimp only [t]
        have hlt1 : M * H * (n / (M * H)) < M * H * ((n + 1) / (M * H)) := by omega
        have hge : n / (M * H) + 1 ≤ (n + 1) / (M * H) :=
          Nat.lt_of_mul_lt_mul_left hlt1
        have hle2 : M * H * ((n + 1) / (M * H)) ≤ M * H * (n / (M * H) + 1) := by
          rw [Nat.mul_add, mul_one]; omega
        have hle : (n + 1) / (M * H) ≤ n / (M * H) + 1 :=
          Nat.le_of_mul_le_mul_left hle2 hposMH
        omega
      have hn1_eq : (t + 1) * (M * H) = n + 1 := by
        have h2 := Nat.div_add_mod (n + 1) (M * H)
        rw [hdiv_succ, hmod0, add_zero, mul_comm] at h2; exact h2
      let stSync : ExecState S A H M :=
        { curState := sNext
          globalCnt := globalCnt'
          localCnt := localCnt'
          globalTransCnt := globalTransCnt'
          commonTransCnt := commonTransCnt'
          epochGlobalCnt := globalCnt'
          epochLocalCnt := localCnt'
          epochGlobalTransCnt := globalTransCnt'
          epochCommonTransCnt := commonTransCnt'
          curPolicy := fedPolicyUpdate E T δ localCnt' globalTransCnt'
          curQ := fedQUpdate E T δ localCnt' globalTransCnt'
          curV := fedVUpdate E T δ localCnt' globalTransCnt'
          epochStart := t + 1
          lastDidSync := true }
      have hst_eq : execAt E hH hM hT δ s₀ initPolicy (n + 1) ω = stSync := by
        rw [hstep_eq]; simp only [hdo, ↓reduceIte]; rfl
      have hvb := fedVUpdate_bounds E hH hM hT hδ0 hδ1 localCnt' globalTransCnt'
      rw [hst_eq]
      refine ⟨hloc', hglob', htr', hcom', htv', fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl,
        hglob', htr', hcom', htv', by rw [hdiv_succ], ?_, ?_,
        fun h' s' ↦ fedQUpdate_eq_fedVUpdate_policy E T δ localCnt' globalTransCnt' h' s',
        fun s' ↦ fedVUpdate_last E T δ localCnt' globalTransCnt' s', hvb.1, hvb.2, rfl, rfl⟩
      · dsimp only [stSync]; rw [hn1_eq, hst_eq]
      · dsimp only [stSync]; rw [hn1_eq, hst_eq]
    · let stNoSync : ExecState S A H M :=
        { curState := sNext
          globalCnt := globalCnt'
          localCnt := localCnt'
          globalTransCnt := globalTransCnt'
          commonTransCnt := commonTransCnt'
          epochGlobalCnt := st.epochGlobalCnt
          epochLocalCnt := st.epochLocalCnt
          epochGlobalTransCnt := st.epochGlobalTransCnt
          epochCommonTransCnt := st.epochCommonTransCnt
          curPolicy := st.curPolicy
          curQ := st.curQ
          curV := st.curV
          epochStart := st.epochStart
          lastDidSync := false }
      have hst_eq : execAt E hH hM hT δ s₀ initPolicy (n + 1) ω = stNoSync := by
        rw [hstep_eq]; simp only [hdo]; rfl
      rw [hst_eq]
      refine ⟨hloc', hglob', htr', hcom', htv',
        fun h' s' a' ↦ (hepg h' s' a').trans (Nat.le_add_right _ _),
        fun i' h' s' a' ↦ (hepl i' h' s' a').trans (Nat.le_add_right _ _),
        hepgs, heptr, hepcom, heptv,
        hepst.trans (Nat.div_le_div_right (Nat.le_succ n)),
        hepgEq, heplEq, hQpi, hVlast, hVbnd, hQbnd, hQupd, hVupd⟩

/-- Inside any episode `t`, the frozen epoch metadata (`curPolicy`, `curQ`, `curV`, `epoch*`) stays
constant across all `k < M * H` steps. -/
theorem execAt_epoch_const_in_episode (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) :
    ∀ k < M * H,
      let st0 := execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω
      let stk := execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H) + k) ω
      stk.curPolicy = st0.curPolicy ∧ stk.curQ = st0.curQ ∧ stk.curV = st0.curV ∧
        stk.epochGlobalCnt = st0.epochGlobalCnt ∧ stk.epochLocalCnt = st0.epochLocalCnt ∧
        stk.epochGlobalTransCnt = st0.epochGlobalTransCnt ∧
        stk.epochCommonTransCnt = st0.epochCommonTransCnt ∧
        stk.epochStart = st0.epochStart := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.lt_of_succ_lt hk)
    have hnot0 : (t.1 * (M * H) + k + 1) % (M * H) ≠ 0 := by
      have hrew : t.1 * (M * H) + k + 1 = (k + 1) + (M * H) * t.1 := by ring
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
      omega
    have hstep := execStep_epoch_of_mod_ne_zero E hH hM hT δ s₀ hnot0
      (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H) + k) ω) ω
    dsimp only at hprev ⊢
    rw [show t.1 * (M * H) + (k + 1) = (t.1 * (M * H) + k) + 1 by omega, execAt_succ]
    rw [hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1,
      hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2]
    exact hprev

theorem currentStateAt_stepIdx (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T)
    (t : Fin T) (i : Fin M) (h : Fin H) :
    currentStateAt hT s₀ (stepIdx H M t.1 i.1 h.1)
        (execAt E hH hM hT δ s₀ initPolicy (stepIdx H M t.1 i.1 h.1) ω) =
      trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc := by
  rw [currentStateAt_eq, trajState_eq]
  rw [stepIdx_div_mul hH hM t.1 i.2 h.2, stepIdx_mod h.2]
  by_cases h0 : h.1 = 0
  · simp [h0, t.2]
  · simp [h0, stepIdx_eq]

theorem execAt_stepIdx_policy (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T)
    (t : Fin T) (i : Fin M) (h : Fin H) :
    (execAt E hH hM hT δ s₀ initPolicy (stepIdx H M t.1 i.1 h.1) ω).curPolicy =
      epPolicy E hH hM hT δ s₀ initPolicy ω t := by
  have hlt : i.1 * H + h.1 < M * H := by
    have h1 : (i.1 + 1) * H ≤ M * H := Nat.mul_le_mul_right H i.2
    linarith [h.2]
  have heq : stepIdx H M t.1 i.1 h.1 = t.1 * (M * H) + (i.1 * H + h.1) := by
    rw [stepIdx_eq]; ring
  rw [heq]
  exact (execAt_epoch_const_in_episode E hH hM hT δ s₀ initPolicy ω t (i.1 * H + h.1) hlt).1

theorem trajState_succ_eq_mixDraw (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S)
    (initPolicy : Policy S A H) (ω : FedTape S A H M T) (t : Fin T) (i : Fin M) (h : Fin H) :
    let n := stepIdx H M t.1 i.1 h.1
    let st := execAt E hH hM hT δ s₀ initPolicy n ω
    let s := trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc
    let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h
    have hlt := local_global_bounds_of_slots (stepIdx_lt t i h) hH hM
      (execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω n
        (Nat.le_of_lt (stepIdx_lt t i h))).1
      (execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω n
        (Nat.le_of_lt (stepIdx_lt t i h))).2.1 s a
    have hj : st.globalCnt h s a < M * T := by
      simpa [n, st, stepIdx_div_mod hH i.2 h.2, stepIdx_mod h.2] using hlt.2
    have hk : st.localCnt i h s a < T := by
      simpa [n, st, stepIdx_div_mod hH i.2 h.2, stepIdx_mod h.2] using hlt.1
    trajState E hH hM hT δ s₀ initPolicy ω t i h.succ =
      if ω.mixCoin h s a ⟨st.globalCnt h s a, hj⟩ then
        ω.indivNext i h s a ⟨st.localCnt i h s a, hk⟩
      else
        ω.commonNext h s a ⟨st.globalCnt h s a, hj⟩ := by
  intro n st s a hlt hj hk
  have h1 : trajState E hH hM hT δ s₀ initPolicy ω t i h.succ =
      (execAt E hH hM hT δ s₀ initPolicy (n + 1) ω).curState := by
    rw [trajState_eq]
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, n, stepIdx_eq]
    rfl
  rw [h1, execAt_succ]
  have hcs := execStep_curState E hH hM hT δ s₀ n st ω
  dsimp only at hcs
  rw [hcs]
  have hi_eq : (⟨(n / H) % M, Nat.mod_lt _ hM⟩ : Fin M) = i := by
    ext; exact stepIdx_div_mod hH i.2 h.2
  have hh_eq : (⟨n % H, Nat.mod_lt _ hH⟩ : Fin H) = h := by
    ext; exact stepIdx_mod h.2
  have hs_eq : currentStateAt hT s₀ n st = s :=
    currentStateAt_stepIdx E hH hM hT δ s₀ initPolicy ω t i h
  have ha_eq : st.curPolicy h s = a := by
    dsimp only [a, st, n]
    rw [trajAction_eq, execAt_stepIdx_policy E hH hM hT δ s₀ initPolicy ω t i h]
  simp only [hi_eq, hh_eq, hs_eq, ha_eq, hj, hk, ↓reduceDIte]

/-- Exact per-episode count increment: `localCnt` at end of episode `t` minus at start of episode
`t` equals the visit indicator `1_{(s^i_{t,h}, a^i_{t,h}) = (s, a)}`. -/
theorem localCnt_episode_succ (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T)
    (t : Fin T) (i : Fin M) (h : Fin H) (s : S) (a : A) :
    (execAt E hH hM hT δ s₀ initPolicy ((t.1 + 1) * (M * H)) ω).localCnt i h s a =
      (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).localCnt i h s a +
        if trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc = s ∧
            trajAction E hH hM hT δ s₀ initPolicy ω t i h = a then 1 else 0 := by
  have hstep_loc : ∀ m : ℕ,
      (execAt E hH hM hT δ s₀ initPolicy (m + 1) ω).localCnt i h s a =
        (execAt E hH hM hT δ s₀ initPolicy m ω).localCnt i h s a +
          if (m / H) % M = i.1 ∧ m % H = h.1 ∧
              currentStateAt hT s₀ m (execAt E hH hM hT δ s₀ initPolicy m ω) = s ∧
              (execAt E hH hM hT δ s₀ initPolicy m ω).curPolicy
                ⟨m % H, Nat.mod_lt _ hH⟩
                (currentStateAt hT s₀ m (execAt E hH hM hT δ s₀ initPolicy m ω)) = a
          then 1 else 0 := by
    intro m
    set stM := execAt E hH hM hT δ s₀ initPolicy m ω
    change (execStep E hH hM hT δ s₀ m stM ω).localCnt i h s a = _
    rw [execStep_localCnt]
    have hiff : (i = ⟨(m / H) % M, Nat.mod_lt _ hM⟩ ∧ h = ⟨m % H, Nat.mod_lt _ hH⟩ ∧
        s = currentStateAt hT s₀ m stM ∧
        a = stM.curPolicy ⟨m % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ m stM)) ↔
        ((m / H) % M = i.1 ∧ m % H = h.1 ∧
          currentStateAt hT s₀ m stM = s ∧
          stM.curPolicy ⟨m % H, Nat.mod_lt _ hH⟩ (currentStateAt hT s₀ m stM) = a) := by
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨Fin.ext h1.symm, Fin.ext h2.symm, h3.symm, h4.symm⟩
    simp only [hiff]
  have htele : ∀ k : ℕ,
      (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H) + k) ω).localCnt i h s a =
        (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).localCnt i h s a +
          ∑ r ∈ Finset.range k,
            if ((t.1 * (M * H) + r) / H) % M = i.1 ∧ (t.1 * (M * H) + r) % H = h.1 ∧
              currentStateAt hT s₀ (t.1 * (M * H) + r)
                (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H) + r) ω) = s ∧
              (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H) + r) ω).curPolicy
                ⟨(t.1 * (M * H) + r) % H, Nat.mod_lt _ hH⟩
                (currentStateAt hT s₀ (t.1 * (M * H) + r)
                  (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H) + r) ω)) = a
            then 1 else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, hstep_loc, ih, Finset.sum_range_succ, add_assoc]
  have hmul : (t.1 + 1) * (M * H) = t.1 * (M * H) + M * H := by ring
  rw [hmul, htele (M * H)]
  congr 1
  let r₀ : ℕ := i.1 * H + h.1
  have hr₀ : r₀ ∈ Finset.range (M * H) := by
    rw [Finset.mem_range]
    have h1 : (i.1 + 1) * H ≤ M * H := Nat.mul_le_mul_right H i.2
    have h2 : i.1 * H + H = (i.1 + 1) * H := by ring
    dsimp only [r₀]; omega
  rw [Finset.sum_eq_single r₀]
  · have hidx : t.1 * (M * H) + r₀ = stepIdx H M t.1 i.1 h.1 := by
      rw [stepIdx_eq]; dsimp only [r₀]; ring
    simp only [hidx, stepIdx_div_mod hH i.2 h.2, stepIdx_mod h.2,
      currentStateAt_stepIdx E hH hM hT δ s₀ initPolicy ω t i h,
      execAt_stepIdx_policy E hH hM hT δ s₀ initPolicy ω t i h, Fin.eta, true_and]
    rfl
  · intro r hr hne
    rw [Finset.mem_range] at hr
    have hnot : ¬ (((t.1 * (M * H) + r) / H) % M = i.1 ∧ (t.1 * (M * H) + r) % H = h.1 ∧
        currentStateAt hT s₀ (t.1 * (M * H) + r)
          (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H) + r) ω) = s ∧
        (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H) + r) ω).curPolicy
          ⟨(t.1 * (M * H) + r) % H, Nat.mod_lt _ hH⟩
          (currentStateAt hT s₀ (t.1 * (M * H) + r)
            (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H) + r) ω)) = a) := by
      rintro ⟨hdiv, hmod, _, _⟩
      have hr_div : r / H = i.1 := by
        have h1 : (t.1 * (M * H) + r) / H = r / H + t.1 * M := by
          have heq : t.1 * (M * H) + r = r + H * (t.1 * M) := by ring
          rw [heq, Nat.add_mul_div_left _ _ hH]
        rw [h1, mul_comm t.1 M, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))] at hdiv
        exact hdiv
      have hr_mod : r % H = h.1 := by
        have heq : t.1 * (M * H) + r = r + H * (t.1 * M) := by ring
        rw [heq, Nat.add_mul_mod_self_left] at hmod; exact hmod
      have hr_eq : r = r₀ := by
        have h2 := Nat.div_add_mod r H
        rw [hr_div, hr_mod, mul_comm H] at h2; exact h2.symm
      exact hne hr_eq
    simp only [hnot, ↓reduceIte]
  · intro hm; exact absurd hr₀ hm

/-- Cumulative local-count difference between episodes `t₁ ≤ t₂` equals the sum of visit
indicators over `t' ∈ [t₁, t₂)`. -/
theorem localCnt_episode_diff (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T)
    (i : Fin M) (h : Fin H) (s : S) (a : A) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2T : t₂ ≤ T) :
    (execAt E hH hM hT δ s₀ initPolicy (t₂ * (M * H)) ω).localCnt i h s a =
      (execAt E hH hM hT δ s₀ initPolicy (t₁ * (M * H)) ω).localCnt i h s a +
        ∑ t' ∈ Finset.Ico t₁ t₂,
          if ht' : t' < T then
            if trajState E hH hM hT δ s₀ initPolicy ω ⟨t', ht'⟩ i h.castSucc = s ∧
                trajAction E hH hM hT δ s₀ initPolicy ω ⟨t', ht'⟩ i h = a then 1 else 0
          else 0 := by
  induction t₂ with
  | zero =>
    have ht1 : t₁ = 0 := Nat.eq_zero_of_le_zero h12
    subst ht1; simp
  | succ k ih =>
    rcases Nat.le_succ_iff.mp h12 with hle | rfl
    · have hkT : k < T := Nat.lt_of_succ_le h2T
      have hloc := localCnt_episode_succ E hH hM hT δ s₀ initPolicy ω ⟨k, hkT⟩ i h s a
      rw [hloc, ih hle (Nat.le_of_lt hkT), Finset.sum_Ico_succ_top hle, add_assoc]
      simp [hkT]
    · simp

/-! ### Golden Invariant 2: Causal Read-Set Independence -/

/-- **Golden Invariant 2**: If two tapes `ω, ω'` agree on every tape cell already read strictly
before step `n` (i.e., `.common`/`.coin` slots `< globalCnt` and `.indiv` slots `< localCnt`),
then their entire execution histories up to step `n` are identical. -/
theorem execHistory_causal (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    ∀ n ≤ T * (M * H), ∀ (ω ω' : FedTape S A H M T),
      (∀ h' s' a' (j : Fin (M * T)),
        j.1 < (execAt E hH hM hT δ s₀ initPolicy n ω).globalCnt h' s' a' →
        ω.val (.common h' s' a' j) = ω'.val (.common h' s' a' j) ∧
        ω.val (.coin h' s' a' j) = ω'.val (.coin h' s' a' j)) →
      (∀ i' h' s' a' (k : Fin T),
        k.1 < (execAt E hH hM hT δ s₀ initPolicy n ω).localCnt i' h' s' a' →
        ω.val (.indiv i' h' s' a' k) = ω'.val (.indiv i' h' s' a' k)) →
      execHistory E hH hM hT δ s₀ initPolicy n ω =
        execHistory E hH hM hT δ s₀ initPolicy n ω' := by
  intro n
  induction n with
  | zero =>
    intro _ ω ω' _ _
    funext m
    simp [execHistory_apply, execAt_zero]
  | succ n ih =>
    intro hn1 ω ω' hcg hind
    have hn_lt : n < T * (M * H) := Nat.lt_of_succ_le hn1
    have hinv := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω n
      (Nat.le_of_lt hn_lt)
    set st := execAt E hH hM hT δ s₀ initPolicy n ω
    let iFin : Fin M := ⟨(n / H) % M, Nat.mod_lt _ hM⟩
    let hFin : Fin H := ⟨n % H, Nat.mod_lt _ hH⟩
    let s : S := currentStateAt hT s₀ n st
    let a : A := st.curPolicy hFin s
    have hbounds := local_global_bounds_of_slots hn_lt hH hM hinv.1 hinv.2.1 s a
    have hloc_lt : st.localCnt iFin hFin s a < T := hbounds.1
    have hglob_lt : st.globalCnt hFin s a < M * T := hbounds.2
    have hg_mono : ∀ h' s' a', st.globalCnt h' s' a' ≤
        (execAt E hH hM hT δ s₀ initPolicy (n + 1) ω).globalCnt h' s' a' := by
      intro h' s' a'
      rw [execAt_succ, execStep_globalCnt]
      exact Nat.le_add_right _ _
    have hl_mono : ∀ i' h' s' a', st.localCnt i' h' s' a' ≤
        (execAt E hH hM hT δ s₀ initPolicy (n + 1) ω).localCnt i' h' s' a' := by
      intro i' h' s' a'
      rw [execAt_succ, execStep_localCnt]
      exact Nat.le_add_right _ _
    have hhist_prev := ih (Nat.le_of_lt hn_lt) ω ω'
      (fun h' s' a' j hj ↦ hcg h' s' a' j (lt_of_lt_of_le hj (hg_mono h' s' a')))
      (fun i' h' s' a' k hk ↦ hind i' h' s' a' k (lt_of_lt_of_le hk (hl_mono i' h' s' a')))
    have hst_eq : execAt E hH hM hT δ s₀ initPolicy n ω =
        execAt E hH hM hT δ s₀ initPolicy n ω' :=
      congrFun hhist_prev ⟨n, Nat.lt_succ_self n⟩
    have hg_inc : st.globalCnt hFin s a <
        (execAt E hH hM hT δ s₀ initPolicy (n + 1) ω).globalCnt hFin s a := by
      change st.globalCnt hFin s a < (execStep E hH hM hT δ s₀ n st ω).globalCnt hFin s a
      rw [execStep_globalCnt]
      simp [hFin, s, a]
    have hl_inc : st.localCnt iFin hFin s a <
        (execAt E hH hM hT δ s₀ initPolicy (n + 1) ω).localCnt iFin hFin s a := by
      change st.localCnt iFin hFin s a < (execStep E hH hM hT δ s₀ n st ω).localCnt iFin hFin s a
      rw [execStep_localCnt]
      simp [iFin, hFin, s, a]
    have hcc := hcg hFin s a ⟨st.globalCnt hFin s a, hglob_lt⟩ hg_inc
    have hind_cur := hind iFin hFin s a ⟨st.localCnt iFin hFin s a, hloc_lt⟩ hl_inc
    have hstep_eq : execAt E hH hM hT δ s₀ initPolicy (n + 1) ω =
        execAt E hH hM hT δ s₀ initPolicy (n + 1) ω' := by
      have hst' : execAt E hH hM hT δ s₀ initPolicy n ω' = st := hst_eq.symm
      rw [execAt_succ, execAt_succ, hst']
      exact execStep_congr_cells E hH hM hT δ s₀ n st hglob_lt hloc_lt
        hcc.1 (congrArg ULift.down hcc.2) hind_cur
    funext m
    rcases Nat.lt_succ_iff_lt_or_eq.mp m.2 with hlt | heq
    · exact congrFun hhist_prev ⟨m.1, hlt⟩
    · simp only [execHistory_apply, heq]; exact hstep_eq

/-! ### Exact Conditional Expectations Along the Online Execution -/

/-- Exact one-step conditional transition law: given the full history up to step
`n = (t * M + i) * H + h`, the next state `s^i_{t, h+1}` is distributed according to
`E.agentKernel i h s^i_{t, h} a^i_{t, h}`. -/
theorem condExp_step_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (t : Fin T) (i : Fin M) (h : Fin H)
    (φ : (Fin (stepIdx H M t.1 i.1 h.1 + 1) → ExecState S A H M) → S → ℝ) :
    let n := stepIdx H M t.1 i.1 h.1
    (tapeMeasure E T)[fun ω ↦
        φ (execHistory E hH hM hT δ s₀ initPolicy n ω)
          (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ) |
        stepFiltration E hH hM hT δ s₀ initPolicy n] =ᵐ[tapeMeasure E T]
      fun ω ↦ pmfExpect (E.agentKernel i h
        (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
        (trajAction E hH hM hT δ s₀ initPolicy ω t i h))
        (φ (execHistory E hH hM hT δ s₀ initPolicy n ω)) := by
  classical
  intro n
  let g := execHistory E hH hM hT δ s₀ initPolicy n
  let sOf : (Fin (n + 1) → ExecState S A H M) → S := fun b ↦
    currentStateAt hT s₀ n (b ⟨n, Nat.lt_succ_self n⟩)
  let aOf : (Fin (n + 1) → ExecState S A H M) → A := fun b ↦
    (b ⟨n, Nat.lt_succ_self n⟩).curPolicy h (sOf b)
  let hfn : (Fin (n + 1) → ExecState S A H M) → ℝ := fun b ↦
    pmfExpect (E.agentKernel i h (sOf b) (aOf b)) (φ b)
  have hrhs : (fun ω ↦ hfn (g ω)) = fun ω ↦
      pmfExpect (E.agentKernel i h
        (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
        (trajAction E hH hM hT δ s₀ initPolicy ω t i h))
        (φ (execHistory E hH hM hT δ s₀ initPolicy n ω)) := by
    funext ω
    have hs : sOf (g ω) = trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc :=
      currentStateAt_stepIdx E hH hM hT δ s₀ initPolicy ω t i h
    have ha : aOf (g ω) = trajAction E hH hM hT δ s₀ initPolicy ω t i h := by
      dsimp only [aOf, g]
      rw [execHistory_apply, trajAction_eq, hs,
        execAt_stepIdx_policy E hH hM hT δ s₀ initPolicy ω t i h]
    dsimp only [hfn]; rw [hs, ha]
  rw [← hrhs, tapeMeasure_eq_toMeasure]
  refine condExp_comap_eq_of_fiber_sum (tapePMF E T) g
    (fun ω ↦ φ (g ω) (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ)) hfn fun b ↦ ?_
  by_cases hne : ∃ ω₀ : FedTape S A H M T, g ω₀ = b
  · rcases hne with ⟨ω₀, hω₀⟩
    have hn_lt : n < T * (M * H) := stepIdx_lt t i h
    have hinv₀ := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω₀ n (Nat.le_of_lt hn_lt)
    have hst₀ : execAt E hH hM hT δ s₀ initPolicy n ω₀ = b ⟨n, Nat.lt_succ_self n⟩ :=
      congrFun hω₀ ⟨n, Nat.lt_succ_self n⟩
    have hbounds := local_global_bounds_of_slots hn_lt hH hM hinv₀.1 hinv₀.2.1 (sOf b) (aOf b)
    have hj : (b ⟨n, Nat.lt_succ_self n⟩).globalCnt h (sOf b) (aOf b) < M * T := by
      rw [← hst₀]
      simpa [n, stepIdx_div_mod hH i.2 h.2, stepIdx_mod h.2] using hbounds.2
    have hk : (b ⟨n, Nat.lt_succ_self n⟩).localCnt i h (sOf b) (aOf b) < T := by
      rw [← hst₀]
      simpa [n, stepIdx_div_mod hH i.2 h.2, stepIdx_mod h.2] using hbounds.1
    let jIdx : Fin (M * T) := ⟨(b ⟨n, Nat.lt_succ_self n⟩).globalCnt h (sOf b) (aOf b), hj⟩
    let kIdx : Fin T := ⟨(b ⟨n, Nat.lt_succ_self n⟩).localCnt i h (sOf b) (aOf b), hk⟩
    have hrew : ∑ ω : FedTape S A H M T,
        (if g ω = b then (tapePMF E T ω).toReal *
          φ (g ω) (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ) else 0) =
        ∑ ω : FedTape S A H M T,
        (if g ω = b then (tapePMF E T ω).toReal *
          φ b (if ω.mixCoin h (sOf b) (aOf b) jIdx then
            ω.indivNext i h (sOf b) (aOf b) kIdx
          else ω.commonNext h (sOf b) (aOf b) jIdx) else 0) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hgb : g ω = b
      · simp only [hgb, ↓reduceIte]
        have hst : execAt E hH hM hT δ s₀ initPolicy n ω = b ⟨n, Nat.lt_succ_self n⟩ :=
          congrFun hgb ⟨n, Nat.lt_succ_self n⟩
        have hs : trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc = sOf b := by
          rw [← currentStateAt_stepIdx E hH hM hT δ s₀ initPolicy ω t i h, hst]
        have ha : trajAction E hH hM hT δ s₀ initPolicy ω t i h = aOf b := by
          dsimp only [aOf]
          rw [trajAction_eq, ← execAt_stepIdx_policy E hH hM hT δ s₀ initPolicy ω t i h, hs, hst]
        have hmix := trajState_succ_eq_mixDraw E hH hM hT hδ0 hδ1 s₀ initPolicy ω t i h
        dsimp only at hmix
        rw [hmix]
        have hcongr_draw : ∀ (s₁ s₂ : S) (a₁ a₂ : A) (j₁ j₂ : Fin (M * T)) (k₁ k₂ : Fin T),
            s₁ = s₂ → a₁ = a₂ → j₁.1 = j₂.1 → k₁.1 = k₂.1 →
            (if ω.mixCoin h s₁ a₁ j₁ then ω.indivNext i h s₁ a₁ k₁ else ω.commonNext h s₁ a₁ j₁) =
            (if ω.mixCoin h s₂ a₂ j₂ then ω.indivNext i h s₂ a₂ k₂
              else ω.commonNext h s₂ a₂ j₂) := by
          rintro s₁ s₂ a₁ a₂ ⟨j₁, _⟩ ⟨j₂, _⟩ ⟨k₁, _⟩ ⟨k₂, _⟩ rfl rfl rfl rfl; rfl
        rw [hcongr_draw _ (sOf b) _ (aOf b) _ jIdx _ kIdx hs ha
          (by dsimp only [jIdx]; rw [hst, hs, ha])
          (by dsimp only [kIdx]; rw [hst, hs, ha])]
      · simp [hgb]
    rw [hrew]
    refine tapePMF_fiber_sum_mixDraw E T g b i h (sOf b) (aOf b) jIdx kIdx (φ b) fun ω₁ ω₂ hag ↦ ?_
    have hdir : ∀ ω₁ ω₂ : FedTape S A H M T,
        (∀ idx, idx ≠ .coin h (sOf b) (aOf b) jIdx → idx ≠ .common h (sOf b) (aOf b) jIdx →
          idx ≠ .indiv i h (sOf b) (aOf b) kIdx → ω₁.val idx = ω₂.val idx) →
        g ω₁ = b → g ω₂ = b := by
      intro u₁ u₂ hu hg1
      have hst1 : execAt E hH hM hT δ s₀ initPolicy n u₁ = b ⟨n, Nat.lt_succ_self n⟩ :=
        congrFun hg1 ⟨n, Nat.lt_succ_self n⟩
      have heq := execHistory_causal E hH hM hT hδ0 hδ1 s₀ initPolicy n (Nat.le_of_lt hn_lt) u₁ u₂
        (fun h' s' a' j' hj' ↦ by
          have hne_com : TapeIdx.common h' s' a' j' ≠ .common h (sOf b) (aOf b) jIdx := by
            intro heq; cases heq
            rw [hst1] at hj'; exact lt_irrefl _ hj'
          have hne_coin : TapeIdx.coin h' s' a' j' ≠ .coin h (sOf b) (aOf b) jIdx := by
            intro heq; cases heq
            rw [hst1] at hj'; exact lt_irrefl _ hj'
          exact ⟨hu _ (by simp) hne_com (by simp), hu _ hne_coin (by simp) (by simp)⟩)
        (fun i' h' s' a' k' hk' ↦ by
          have hne_ind : TapeIdx.indiv i' h' s' a' k' ≠ .indiv i h (sOf b) (aOf b) kIdx := by
            intro heq; cases heq
            rw [hst1] at hk'; exact lt_irrefl _ hk'
          exact hu _ (by simp) (by simp) hne_ind)
      exact heq.symm.trans hg1
    exact ⟨hdir ω₁ ω₂ hag, hdir ω₂ ω₁ (fun idx h1 h2 h3 ↦ (hag idx h1 h2 h3).symm)⟩
  · push Not at hne
    simp [hne]

/-- General episode-agent conditional expectation theorem for any Bellman-recursive cumulative
observable along agent `i`'s trajectory in episode `t`. -/
theorem condExp_episode_agent_bellman_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S)
    (initPolicy : Policy S A H) (t : Fin T) (i : Fin M)
    (f : Policy S A H → Fin H → S → A → ℝ) (V : Policy S A H → Fin (H + 1) → S → ℝ)
    (hVlast : ∀ π s, V π (Fin.last H) s = 0)
    (hVstep : ∀ π (h : Fin H) s,
      V π h.castSucc s = f π h s (π h s) + pmfExpect (E.agentKernel i h s (π h s)) (V π h.succ)) :
    (tapeMeasure E T)[fun ω ↦
        ∑ h : Fin H,
          f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h) |
        agentFiltration E hH hM hT δ s₀ initPolicy (t.1 * M + i.1)] =ᵐ[tapeMeasure E T]
      fun ω ↦ V (epPolicy E hH hM hT δ s₀ initPolicy ω t) 0 (s₀ t) := by
  let μ := tapeMeasure E T
  let ℱ := stepFiltration E hH hM hT δ s₀ initPolicy
  have hfin : ∀ ψ : FedTape S A H M T → ℝ, Integrable ψ μ := fun ψ ↦ by
    let ω₀ : FedTape S A H M T := (tapePMF E T).support_nonempty.some
    refine Integrable.of_bound measurable_from_top.aestronglyMeasurable
      (Finset.univ.sup' ⟨ω₀, Finset.mem_univ _⟩ (fun ω ↦ ‖ψ ω‖))
      (Filter.Eventually.of_forall fun ω ↦
        Finset.le_sup' (fun ω ↦ ‖ψ ω‖) (Finset.mem_univ ω))
  have hback : ∀ h : Fin (H + 1),
      μ[fun ω ↦ ∑ h' : Fin H, if h.1 ≤ h'.1 then
          f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'
            (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h') else 0 |
        ℱ ((t.1 * M + i.1) * H + h.1)] =ᵐ[μ]
      fun ω ↦ V (epPolicy E hH hM hT δ s₀ initPolicy ω t) h
        (trajState E hH hM hT δ s₀ initPolicy ω t i h) := by
    refine Fin.reverseInduction ?_ ?_
    · have hzero : (fun ω : FedTape S A H M T ↦ ∑ h' : Fin H, if (Fin.last H).1 ≤ h'.1 then
          f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'
            (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h') else 0) = 0 := by
        funext ω
        exact Finset.sum_eq_zero fun h' _ ↦ by
          simp only [Fin.val_last, Nat.not_le.mpr h'.2, ↓reduceIte]
      rw [hzero, condExp_zero]
      exact Filter.Eventually.of_forall fun ω ↦ (hVlast _ _).symm
    · intro h ih
      have hsplit : (fun ω : FedTape S A H M T ↦ ∑ h' : Fin H, if h.castSucc.1 ≤ h'.1 then
            f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'
              (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
              (trajAction E hH hM hT δ s₀ initPolicy ω t i h') else 0) =
          (fun ω ↦ f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h)) +
          (fun ω ↦ ∑ h' : Fin H, if h.succ.1 ≤ h'.1 then
            f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'
              (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
              (trajAction E hH hM hT δ s₀ initPolicy ω t i h') else 0) := by
        funext ω
        dsimp only [Pi.add_apply]
        have hterm : ∀ h' : Fin H,
            (if h.castSucc.1 ≤ h'.1 then
              f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'
                (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t i h') else 0) =
            (if h' = h then
              f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'
                (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t i h') else 0) +
            (if h.succ.1 ≤ h'.1 then
              f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'
                (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t i h') else 0) := by
          intro h'
          by_cases heq : h' = h
          · subst heq; simp
          · have hiff : h.castSucc.1 ≤ h'.1 ↔ h.succ.1 ≤ h'.1 := by
              have hne : h'.1 ≠ h.1 := fun hc ↦ heq (Fin.ext hc)
              simp only [Fin.val_castSucc, Fin.val_succ]; omega
            simp only [heq, ↓reduceIte, zero_add, hiff]
        simp_rw [hterm, Finset.sum_add_distrib]
        simp
      let f1 : FedTape S A H M T → ℝ := fun ω ↦
        f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h
          (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
          (trajAction E hH hM hT δ s₀ initPolicy ω t i h)
      let f2 : FedTape S A H M T → ℝ := fun ω ↦
        ∑ h' : Fin H, if h.succ.1 ≤ h'.1 then
          f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'
            (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h') else 0
      rw [hsplit]
      have hadd := condExp_add (hfin f1) (hfin f2) (ℱ ((t.1 * M + i.1) * H + h.castSucc.1))
      have hsm : StronglyMeasurable[ℱ ((t.1 * M + i.1) * H + h.castSucc.1)]
          (fun ω ↦ f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h)) := by
        let n := stepIdx H M t.1 i.1 h.1
        have heq : (fun ω ↦ f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h
              (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
              (trajAction E hH hM hT δ s₀ initPolicy ω t i h)) =
            fun ω ↦
              let st := execHistory E hH hM hT δ s₀ initPolicy n ω ⟨n, Nat.lt_succ_self n⟩
              let s := currentStateAt hT s₀ n st
              f st.curPolicy h s (st.curPolicy h s) := by
          funext ω
          dsimp only
          rw [execHistory_apply, trajAction_eq,
            currentStateAt_stepIdx E hH hM hT δ s₀ initPolicy ω t i h,
            execAt_stepIdx_policy E hH hM hT δ s₀ initPolicy ω t i h]
        rw [heq]
        exact stronglyMeasurable_comap_top (execHistory E hH hM hT δ s₀ initPolicy n)
          (fun b ↦
            let st := b ⟨n, Nat.lt_succ_self n⟩
            let s := currentStateAt hT s₀ n st
            f st.curPolicy h s (st.curPolicy h s))
      have hfirst : μ[fun ω ↦ f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h) |
            ℱ ((t.1 * M + i.1) * H + h.castSucc.1)] =
          fun ω ↦ f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h) :=
        condExp_of_stronglyMeasurable le_top hsm (hfin _)
      have hle_m : ℱ ((t.1 * M + i.1) * H + h.castSucc.1) ≤
          ℱ ((t.1 * M + i.1) * H + h.succ.1) :=
        ℱ.mono (by simp)
      have htower := condExp_condExp_of_le hle_m le_top
        (μ := μ)
        (f := fun ω ↦ ∑ h' : Fin H, if h.succ.1 ≤ h'.1 then
          f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'
            (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h') else 0)
      have hcongr := condExp_congr_ae (m := ℱ ((t.1 * M + i.1) * H + h.castSucc.1)) ih
      have hstep := condExp_step_eq E hH hM hT hδ0 hδ1 s₀ initPolicy t i h
        (fun b s' ↦ V (b ⟨stepIdx H M t.1 i.1 h.1, Nat.lt_succ_self _⟩).curPolicy h.succ s')
      have hstep_rew : (fun ω ↦
          V (execHistory E hH hM hT δ s₀ initPolicy (stepIdx H M t.1 i.1 h.1) ω
            ⟨stepIdx H M t.1 i.1 h.1, Nat.lt_succ_self _⟩).curPolicy h.succ
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ)) =
          fun ω ↦ V (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ) := by
        funext ω
        rw [execHistory_apply, execAt_stepIdx_policy E hH hM hT δ s₀ initPolicy ω t i h]
      have hstep_rhs : (fun ω ↦ pmfExpect (E.agentKernel i h
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h))
            (fun s' ↦ V (execHistory E hH hM hT δ s₀ initPolicy (stepIdx H M t.1 i.1 h.1) ω
              ⟨stepIdx H M t.1 i.1 h.1, Nat.lt_succ_self _⟩).curPolicy h.succ s')) =
          fun ω ↦ pmfExpect (E.agentKernel i h
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h))
            (V (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ) := by
        funext ω
        simp_rw [execHistory_apply, execAt_stepIdx_policy E hH hM hT δ s₀ initPolicy ω t i h]
      dsimp only at hstep
      rw [hstep_rew, hstep_rhs] at hstep
      have hstep' : μ[fun ω ↦ V (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ) |
            ℱ ((t.1 * M + i.1) * H + h.castSucc.1)] =ᵐ[μ]
          fun ω ↦ pmfExpect (E.agentKernel i h
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h))
            (V (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ) := hstep
      filter_upwards [hadd, htower, hcongr, hstep'] with ω ha htw hc hs
      rw [ha, Pi.add_apply, hfirst, ← htw, hc, hs]
      exact (hVstep (epPolicy E hH hM hT δ s₀ initPolicy ω t) h
        (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)).symm
  have h0 := hback 0
  have hrew0 : (fun ω : FedTape S A H M T ↦ ∑ h' : Fin H, if (0 : Fin (H + 1)).1 ≤ h'.1 then
        f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'
          (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
          (trajAction E hH hM hT δ s₀ initPolicy ω t i h') else 0) =
      fun ω ↦ ∑ h' : Fin H,
        f (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'
          (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
          (trajAction E hH hM hT δ s₀ initPolicy ω t i h') := by
    funext ω; simp
  have hs0 : ∀ ω, trajState E hH hM hT δ s₀ initPolicy ω t i 0 = s₀ t := fun ω ↦ by
    simp [trajState_eq]
  simpa [hrew0, hs0, agentFiltration_apply, ℱ] using h0

/-- Exact conditional expectation of the episode-agent local-variance sum (for `E^{Var}`). -/
theorem condExp_episode_agent_varSum_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S)
    (initPolicy : Policy S A H) (t : Fin T) (i : Fin M) :
    (tapeMeasure E T)[fun ω ↦
        ∑ h : Fin H,
          pmfVar (E.agentKernel i h
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h))
            ((E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ) |
        agentFiltration E hH hM hT δ s₀ initPolicy (t.1 * M + i.1)] =ᵐ[tapeMeasure E T]
      fun ω ↦ (E.agentMDP i).varValueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) 0 (s₀ t) :=
  condExp_episode_agent_bellman_eq E hH hM hT hδ0 hδ1 s₀ initPolicy t i
    (fun π h s a ↦ pmfVar (E.agentKernel i h s a) ((E.agentMDP i).valueFunc π h.succ))
    (fun π h s ↦ (E.agentMDP i).varValueFunc π h s)
    (fun π s ↦ (E.agentMDP i).varValueFunc_last π s)
    (fun π h s ↦ by
      rw [(E.agentMDP i).varValueFunc_castSucc, (E.agentMDP i).varQFunc_eq_bellman,
        E.agentMDP_kernel i])

/-- Exact episode-level conditional expectation of the visit indicator
`1_{(s,a)}(s^i_{t,h}, a^i_{t,h})` equals the occupancy measure `d^{i, π_t}_{s₀(t), h}(s, a)`. -/
theorem condExp_episode_visit_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S)
    (initPolicy : Policy S A H) (t : Fin T) (i : Fin M) (h : Fin H) (s : S) (a : A) :
    (tapeMeasure E T)[fun ω ↦
        if trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc = s ∧
            trajAction E hH hM hT δ s₀ initPolicy ω t i h = a then (1 : ℝ) else 0 |
        episodeFiltration E hH hM hT δ s₀ initPolicy t.1] =ᵐ[tapeMeasure E T]
      fun ω ↦ (E.agentMDP i).occMeasure
        (epPolicy E hH hM hT δ s₀ initPolicy ω t) (s₀ t) h s a := by
  let μ := tapeMeasure E T
  let indRew : Fin H → S → A → ℝ := fun h' s' a' ↦ if h' = h ∧ s' = s ∧ a' = a then 1 else 0
  let Mind : EpisodicMDP S A H :=
    { kernel := E.agentKernel i
      reward := indRew
      reward_nonneg := fun h' s' a' ↦ by dsimp [indRew]; split_ifs <;> norm_num
      reward_le_one := fun h' s' a' ↦ by dsimp [indRew]; split_ifs <;> norm_num }
  have hval_occ : ∀ π : Policy S A H,
      Mind.valueFunc π 0 (s₀ t) = (E.agentMDP i).occMeasure π (s₀ t) h s a := by
    intro π
    rw [Mind.valueFunc_zero_eq_trajExpect π (s₀ t)]
    have hsum : pmfExpect (Mind.trajPMF π (s₀ t))
        (fun τ ↦ ∑ h' : Fin H, Mind.reward h' (τ h') (π h' (τ h'))) =
        ∑ h' : Fin H, pmfExpect (Mind.stateDist π (s₀ t) h'.castSucc)
          (fun s' ↦ Mind.reward h' s' (π h' s')) := by
      simp only [pmfExpect_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h' _ ↦ ?_
      have hm := Mind.trajPMF_map_eval π (s₀ t) h'
      have hex := pmfExpect_map (Mind.trajPMF π (s₀ t)) (fun τ ↦ τ h')
        (fun s' ↦ Mind.reward h' s' (π h' s'))
      rw [hm] at hex
      exact hex.symm
    rw [hsum, Finset.sum_eq_single h]
    · have hsd : Mind.stateDist π (s₀ t) h.castSucc =
          (E.agentMDP i).stateDist π (s₀ t) h.castSucc :=
        EpisodicMDP.stateDist_congr_kernel (E.agentMDP_kernel i).symm π (s₀ t) h.castSucc
      rw [hsd]
      simp only [pmfExpect_eq_sum, Mind, indRew, true_and]
      rw [Finset.sum_eq_single s]
      · by_cases ha : a = π h s
        · rw [(E.agentMDP i).occMeasure_eq_of_eq π (s₀ t) h s a ha]
          simp [ha.symm]
        · rw [(E.agentMDP i).occMeasure_eq_zero_of_ne π (s₀ t) h s a ha]
          simp [Ne.symm ha]
      · intro s' _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro h' _ hne
      simp [pmfExpect_eq_sum, Mind, indRew, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hbell := condExp_episode_agent_bellman_eq E hH hM hT hδ0 hδ1 s₀ initPolicy t i
    (fun _ ↦ indRew) (fun π ↦ Mind.valueFunc π)
    (fun π s' ↦ Mind.valueFunc_last π s')
    (fun π h' s' ↦ by rw [Mind.valueFunc_castSucc, Mind.qFunc_eq_bellman])
  have hsum_ind : (fun ω : FedTape S A H M T ↦ ∑ h' : Fin H, indRew h'
        (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
        (trajAction E hH hM hT δ s₀ initPolicy ω t i h')) =
      fun ω ↦ if trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc = s ∧
          trajAction E hH hM hT δ s₀ initPolicy ω t i h = a then (1 : ℝ) else 0 := by
    funext ω
    rw [Finset.sum_eq_single h]
    · simp [indRew]
    · intro h' _ hne; simp [indRew, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsum_ind] at hbell
  simp_rw [hval_occ] at hbell
  have hle : episodeFiltration E hH hM hT δ s₀ initPolicy t.1 ≤
      agentFiltration E hH hM hT δ s₀ initPolicy (t.1 * M + i.1) := by
    refine (stepFiltration E hH hM hT δ s₀ initPolicy).mono ?_
    have : t.1 * (M * H) = (t.1 * M) * H := by ring
    rw [this]; exact Nat.mul_le_mul_right H (Nat.le_add_right _ _)
  have htower := condExp_condExp_of_le hle le_top (μ := μ)
    (f := fun ω ↦ if trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc = s ∧
      trajAction E hH hM hT δ s₀ initPolicy ω t i h = a then (1 : ℝ) else 0)
  have hcongr := condExp_congr_ae (m := episodeFiltration E hH hM hT δ s₀ initPolicy t.1) hbell
  have hsm : StronglyMeasurable[episodeFiltration E hH hM hT δ s₀ initPolicy t.1]
      (fun ω ↦ (E.agentMDP i).occMeasure
        (epPolicy E hH hM hT δ s₀ initPolicy ω t) (s₀ t) h s a) :=
    stronglyMeasurable_comap_top (execHistory E hH hM hT δ s₀ initPolicy (t.1 * (M * H)))
      (fun b ↦ (E.agentMDP i).occMeasure (b ⟨t.1 * (M * H), Nat.lt_succ_self _⟩).curPolicy
        (s₀ t) h s a)
  have hint : Integrable (fun ω ↦ (E.agentMDP i).occMeasure
      (epPolicy E hH hM hT δ s₀ initPolicy ω t) (s₀ t) h s a) μ := by
    refine Integrable.of_bound measurable_from_top.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((E.agentMDP i).occMeasure_nonneg _ _ _ _ _)]
    exact (E.agentMDP i).occMeasure_le_one _ _ _ _ _
  have hfix := condExp_of_stronglyMeasurable le_top hsm hint
  filter_upwards [htower, hcongr] with ω htw hc
  rw [← htw, hc, hfix]

end Invariants

end Papers.arxiv_2410_22908
