module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Online busy time scheduling with flexible jobs", arXiv:2405.08595,
   https://arxiv.org/abs/2405.08595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08595.Defs
public import Papers.arxiv_2405_08595.OnlineGreedyTrackingCore
public import Papers.arxiv_2405_08595.OnlineGreedyTrackingInv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 Rigid-Job Algorithm — `OnlineGreedyTracking`

Formalization of Algorithm 4 (`alg:online_greedy_tracking`, `main.tex:505-519`) and
Lemma `lem:bounded_general_OnlineGreedyTracking` (`main.tex:521-555`) of
"Online Busy Time Scheduling with Flexible Jobs" by Susanne Albers and
G. Wessel van der Heijden (`arXiv:2405.08595`).

## Main definitions

- `onlineGreedyTrackingSchedule`: Concrete schedule assigning each rigid job `j` to its release
  time and bundle `pairIndexOf j (ogtPairs J p_max) / (g / 2)`.
- `onlineGreedyTrackingAlg`: `p_max`-lookahead online algorithm `OnlineGreedyTracking` for
  bounded parallelism `g ≥ 2` on rigid instances with processing times at most `p_max`.

## Main results

- `ogtPairs_causal_weak`: Lookahead prefix causality under agreement solely on jobs released at
  or before `t + p_max` (supporting composition with `fixInstance` in `BoundedGeneral.lean`).
- `onlineGreedyTracking_span_bound`: Exact decomposition bounding bundle `0` by the union span of
  all rigid intervals and remaining bundles by `(3 / g) * totalLoad J`.
- `onlineGreedyTracking_four_competitive` (`lem:bounded_general_OnlineGreedyTracking`,
  `main.tex:521-523`): `OnlineGreedyTracking` is `4`-competitive for rigid instances with
  `p_max` lookahead and bounded parallelism `g ≥ 2`.
-/

public section

namespace Papers.arxiv_2405_08595

open MeasureTheory Set

/-! ### Weak `p_max`-Lookahead Causality -/

private lemma updatePairs_preserves_jobs_prefix {n : ℕ} (J : JobInstance n) (p_max t : ℝ) :
    ∀ (ps : List (PairState n)) (assigned resNow : Finset (Fin n)),
      let ps' := (updatePairs J p_max t ps assigned resNow).1
      ps'.length = ps.length ∧
      ∀ (s : ℕ) (hs : s < ps.length) (hs' : s < ps'.length), ps[s].jobs ⊆ ps'[s].jobs
  | [], _, _ => ⟨by simp [updatePairs_nil], fun _ hs _ ↦ by simp at hs⟩
  | p :: rest, assigned, resNow => by
      rw [updatePairs_cons]
      have hhead : p.jobs ⊆ (updatePair J p_max t assigned resNow p).1.jobs := by
        rw [updatePair_eq]
        by_cases hidle : p.lastEnd ≤ t
        · simp only [hidle, ↓reduceIte]
          by_cases hS : (releaseAtCands J t assigned resNow).Nonempty
          · simp only [hS, ↓reduceDIte]
            intro x hx; rw [PairState.jobs_eq] at hx ⊢; simp at hx ⊢; tauto
          · simp only [hS, ↓reduceDIte]
            intro x hx; rw [PairState.jobs_eq] at hx ⊢; exact hx
        · simp only [hidle, ↓reduceIte]
          cases pickOverlap J p_max t p.prevEnd p.lastEnd assigned resNow with
          | none =>
            intro x hx; rw [PairState.jobs_eq] at hx ⊢; exact hx
          | some u =>
            by_cases hut : (J u).release = t
            · simp only [hut, ↓reduceIte]
              intro x hx; rw [PairState.jobs_eq] at hx ⊢; simp at hx ⊢; tauto
            · simp only [hut, ↓reduceIte]
              intro x hx; rw [PairState.jobs_eq] at hx ⊢; exact hx
      rcases updatePairs_preserves_jobs_prefix J p_max t rest
          (updatePair J p_max t assigned resNow p).2.1
          (updatePair J p_max t assigned resNow p).2.2 with ⟨hlen, hsub⟩
      refine ⟨by simp [hlen], fun s hs hs' ↦ ?_⟩
      cases s with
      | zero => simpa using hhead
      | succ s' => simpa using hsub s' (Nat.lt_of_succ_lt_succ hs) (by simp at hs'; omega)

private lemma ogtRunList_preserves_pairIndex {n : ℕ} (J : JobInstance n) (p_max : ℝ) :
    ∀ (ts : List ℝ) (ps : List (PairState n)) (assigned : Finset (Fin n)) (s : ℕ)
      (hs : s < ps.length) (j : Fin n),
      j ∈ ps[s].jobs →
      let ps' := (ogtRunList J p_max ts (ps, assigned)).1
      ∃ hs' : s < ps'.length, j ∈ ps'[s].jobs
  | [], ps, _, s, hs, _, hj => by rw [ogtRunList_nil]; exact ⟨hs, hj⟩
  | t :: rest, ps, assigned, s, hs, j, hj => by
      rw [ogtRunList_cons, ogtStep_eq]
      rcases updatePairs_preserves_jobs_prefix J p_max t ps assigned ∅ with ⟨hlen, hsub⟩
      have hs1 : s < ((updatePairs J p_max t ps assigned ∅).1 ++
          (openNewPairs J p_max t (updatePairs J p_max t ps assigned ∅).2.1
            (updatePairs J p_max t ps assigned ∅).2.2).1).length := by
        simp; omega
      have hj1 : j ∈ ((updatePairs J p_max t ps assigned ∅).1 ++
          (openNewPairs J p_max t (updatePairs J p_max t ps assigned ∅).2.1
            (updatePairs J p_max t ps assigned ∅).2.2).1)[s].jobs := by
        rw [List.getElem_append_left (by omega)]
        exact hsub s hs (by omega) hj
      exact ogtRunList_preserves_pairIndex J p_max rest _ _ s hs1 j hj1

private lemma list_eq_of_pairwise_lt {l₁ l₂ : List ℝ}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·)) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((hmem b).mpr (List.mem_cons_self ..)) (by simp)
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (List.mem_cons_self ..)) (by simp)
    | cons b t₂ =>
      have hab : a = b := by
        have ha2 : a ∈ b :: t₂ := (hmem a).mp (List.mem_cons_self ..)
        have hb1 : b ∈ a :: t₁ := (hmem b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha2 with rfl | hat2
        · rfl
        · rcases List.mem_cons.mp hb1 with rfl | hbt1
          · rfl
          · linarith [(List.pairwise_cons.mp h2).1 a hat2, (List.pairwise_cons.mp h1).1 b hbt1]
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2 fun x ↦ ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxt1
        have hne : x ≠ a := ne_of_gt ((List.pairwise_cons.mp h1).1 x hxt1)
        rcases hx.mp (Or.inr hxt1) with rfl | hxt2
        · exact absurd rfl hne
        · exact hxt2
      · intro hxt2
        have hne : x ≠ a := ne_of_gt ((List.pairwise_cons.mp h2).1 x hxt2)
        rcases hx.mpr (Or.inr hxt2) with rfl | hxt1
        · exact absurd rfl hne
        · exact hxt1

private lemma ogtStep_map_eq {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (J₁ : JobInstance n₁) (J₂ : JobInstance n₂) {p_max t_cut t_e : ℝ}
    (hp : 0 < p_max) (hte : t_e ≤ t_cut)
    (hpref : ∀ i : Fin n₁,
      ((J₁ i).release ≤ t_cut + p_max ↔ (J₂ (Fin.castLE h i)).release ≤ t_cut + p_max) ∧
      ((J₁ i).release ≤ t_cut + p_max → J₂ (Fin.castLE h i) = J₁ i))
    (hnew : ∀ j : Fin n₂, n₁ ≤ j.val → t_cut + p_max < (J₂ j).release)
    (ps : List (PairState n₁)) (assigned : Finset (Fin n₁)) :
    let e : Fin n₁ ↪ Fin n₂ := ⟨Fin.castLE h, Fin.castLE_injective h⟩
    let r1 := ogtStep J₁ p_max t_e (ps, assigned)
    ogtStep J₂ p_max t_e (ps.map (PairState.map e), assigned.map e) =
      (r1.1.map (PairState.map e), r1.2.map e) := by
  intro e
  have hvis_mem : ∀ j : Fin n₂, (J₂ j).release ≤ t_e + p_max →
      ∃ i : Fin n₁, Fin.castLE h i = j ∧ J₂ j = J₁ i := fun j hj ↦ by
    have hlt : j.val < n₁ := by
      by_contra hge; linarith [hnew j (Nat.le_of_not_lt hge)]
    let i : Fin n₁ := ⟨j.val, hlt⟩
    have hc : Fin.castLE h i = j := Fin.ext rfl
    have hle1 : (J₁ i).release ≤ t_cut + p_max := (hpref i).1.mpr (by rw [hc]; linarith)
    exact ⟨i, hc, by rw [← hc]; exact (hpref i).2 hle1⟩
  have hover_eq : ∀ prevEnd lastEnd (ass res : Finset (Fin n₁)),
      overlapCands J₂ p_max t_e prevEnd lastEnd (ass.map e) (res.map e) =
        (overlapCands J₁ p_max t_e prevEnd lastEnd ass res).map e := by
    intro prevEnd lastEnd ass res
    ext j
    simp only [mem_overlapCands, Finset.mem_map, e, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hna, hnr, hvis, hpe, hle, hlt⟩
      rcases hvis_mem j hvis with ⟨i, rfl, hjeq⟩
      refine ⟨i, ⟨fun hm ↦ hna ⟨i, hm, rfl⟩, fun hm ↦ hnr ⟨i, hm, rfl⟩, ?_, ?_, ?_, ?_⟩, rfl⟩ <;>
        rwa [← hjeq]
    · rintro ⟨i, ⟨hna, hnr, hvis, hpe, hle, hlt⟩, rfl⟩
      have hjeq : J₂ (Fin.castLE h i) = J₁ i := (hpref i).2 (by linarith)
      refine ⟨fun ⟨a, ha, heq⟩ ↦ hna ((Fin.castLE_injective h heq) ▸ ha),
        fun ⟨a, ha, heq⟩ ↦ hnr ((Fin.castLE_injective h heq) ▸ ha), ?_, ?_, ?_, ?_⟩ <;>
        rwa [hjeq]
  have hpickOver_eq : ∀ prevEnd lastEnd (ass res : Finset (Fin n₁)),
      pickOverlap J₂ p_max t_e prevEnd lastEnd (ass.map e) (res.map e) =
        (pickOverlap J₁ p_max t_e prevEnd lastEnd ass res).map e := by
    intro prevEnd lastEnd ass res
    rw [pickOverlap_eq, pickOverlap_eq, hover_eq prevEnd lastEnd ass res]
    by_cases hne : (overlapCands J₁ p_max t_e prevEnd lastEnd ass res).Nonempty
    · have hne2 : ((overlapCands J₁ p_max t_e prevEnd lastEnd ass res).map e).Nonempty := hne.map
      simp only [hne, hne2, ↓reduceDIte, Option.map_some]
      congr 1
      exact pickMaxD_eq_of_bij h J₁ J₂ _ hne fun i hi ↦
        (hpref i).2 (by linarith [(mem_overlapCands.mp hi).2.2.1])
    · have hne2 : ¬ ((overlapCands J₁ p_max t_e prevEnd lastEnd ass res).map e).Nonempty := by
        simp only [Finset.not_nonempty_iff_eq_empty] at hne ⊢; rw [hne, Finset.map_empty]
      simp only [hne, hne2, ↓reduceDIte, Option.map_none]
  have hrelAt_eq : ∀ (ass res : Finset (Fin n₁)),
      releaseAtCands J₂ t_e (ass.map e) (res.map e) = (releaseAtCands J₁ t_e ass res).map e := by
    intro ass res
    ext j
    simp only [mem_releaseAtCands, Finset.mem_map, e, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hna, hnr, hrt⟩
      rcases hvis_mem j (by linarith) with ⟨i, rfl, hjeq⟩
      exact ⟨i, ⟨fun hm ↦ hna ⟨i, hm, rfl⟩, fun hm ↦ hnr ⟨i, hm, rfl⟩, by rwa [← hjeq]⟩, rfl⟩
    · rintro ⟨i, ⟨hna, hnr, hrt⟩, rfl⟩
      have hjeq : J₂ (Fin.castLE h i) = J₁ i := (hpref i).2 (by linarith)
      exact ⟨fun ⟨a, ha, heq⟩ ↦ hna ((Fin.castLE_injective h heq) ▸ ha),
        fun ⟨a, ha, heq⟩ ↦ hnr ((Fin.castLE_injective h heq) ▸ ha), by rwa [hjeq]⟩
  have hupdPair : ∀ (p : PairState n₁) (ass res : Finset (Fin n₁)),
      let u1 := updatePair J₁ p_max t_e ass res p
      updatePair J₂ p_max t_e (ass.map e) (res.map e) (PairState.map e p) =
        (PairState.map e u1.1, u1.2.1.map e, u1.2.2.map e) := by
    intro p ass res
    rw [updatePair_eq, updatePair_eq]
    simp only [PairState.map_lastEnd, PairState.map_prevEnd, PairState.map_track1,
      PairState.map_track2, PairState.map_lastJob]
    by_cases hidle : p.lastEnd ≤ t_e
    · simp only [hidle, ↓reduceIte]
      rw [hrelAt_eq ass res]
      by_cases hS : (releaseAtCands J₁ t_e ass res).Nonempty
      · have hS2 : ((releaseAtCands J₁ t_e ass res).map e).Nonempty := hS.map
        simp only [hS, hS2, ↓reduceDIte]
        have hjm := pickMaxD_eq_of_bij h J₁ J₂ _ hS fun i hi ↦
          (hpref i).2 (by linarith [(mem_releaseAtCands.mp hi).2.2])
        set j₁ := pickMaxD J₁ (releaseAtCands J₁ t_e ass res) hS
        have hj₁_eq : J₂ (Fin.castLE h j₁) = J₁ j₁ :=
          (hpref j₁).2 (by linarith [(mem_releaseAtCands.mp (pickMaxD_mem J₁ _ hS)).2.2])
        have hins1 : insert (Fin.castLE h j₁) (ass.map e) = (insert j₁ ass).map e :=
          (Finset.map_insert e j₁ ass).symm
        have hins2 : insert (Fin.castLE h j₁) (p.track1.map e) = (insert j₁ p.track1).map e :=
          (Finset.map_insert e j₁ p.track1).symm
        rw [show pickMaxD J₂ ((releaseAtCands J₁ t_e ass res).map e) hS2 = Fin.castLE h j₁ from hjm,
          hj₁_eq, hins1, hins2, hpickOver_eq]
        cases pickOverlap J₁ p_max t_e (some p.lastEnd) (J₁ j₁).deadline (insert j₁ ass) res
        · simp only [Option.map_none]
          exact Prod.ext (by ext <;> simp [PairState.map_track1, PairState.map_track2,
            PairState.map_prevEnd, PairState.map_lastEnd, PairState.map_lastJob,
            PairState.map_reserved, e]) rfl
        · simp only [Option.map_some, Finset.map_insert, e]
          exact Prod.ext (by ext <;> simp [PairState.map_track1, PairState.map_track2,
            PairState.map_prevEnd, PairState.map_lastEnd, PairState.map_lastJob,
            PairState.map_reserved]) (Prod.ext rfl rfl)
      · have hS2 : ¬ ((releaseAtCands J₁ t_e ass res).map e).Nonempty := by
          simp only [Finset.not_nonempty_iff_eq_empty] at hS ⊢; rw [hS, Finset.map_empty]
        simp only [hS, hS2, ↓reduceDIte]
        exact Prod.ext (by ext <;> simp [PairState.map_track1, PairState.map_track2,
          PairState.map_prevEnd, PairState.map_lastEnd, PairState.map_lastJob,
          PairState.map_reserved]) rfl
    · simp only [hidle, ↓reduceIte, hpickOver_eq]
      cases hpo : pickOverlap J₁ p_max t_e p.prevEnd p.lastEnd ass res with
      | none =>
        simp only [Option.map_none]
        exact Prod.ext (by ext <;> simp [PairState.map_track1, PairState.map_track2,
          PairState.map_prevEnd, PairState.map_lastEnd, PairState.map_lastJob,
          PairState.map_reserved]) rfl
      | some u₁ =>
        simp only [Option.map_some, e, Function.Embedding.coeFn_mk]
        have hu₁_eq : J₂ (Fin.castLE h u₁) = J₁ u₁ :=
          (hpref u₁).2 (by linarith [(mem_overlapCands.mp (pickOverlap_some_spec hpo).1).2.2.1])
        rw [hu₁_eq]
        by_cases hut : (J₁ u₁).release = t_e
        · simp only [hut, ↓reduceIte]
          have hins1 : insert (Fin.castLE h u₁) (ass.map e) = (insert u₁ ass).map e :=
            (Finset.map_insert e u₁ ass).symm
          have hins2 : insert (Fin.castLE h u₁) (p.track1.map e) = (insert u₁ p.track1).map e :=
            (Finset.map_insert e u₁ p.track1).symm
          rw [hins1, hins2, hpickOver_eq]
          cases pickOverlap J₁ p_max t_e (some p.lastEnd) (J₁ u₁).deadline (insert u₁ ass) res
          · simp only [Option.map_none]
            exact Prod.ext (by ext <;> simp [PairState.map_track1, PairState.map_track2,
              PairState.map_prevEnd, PairState.map_lastEnd, PairState.map_lastJob,
              PairState.map_reserved, e]) rfl
          · simp only [Option.map_some, Finset.map_insert, e]
            exact Prod.ext (by ext <;> simp [PairState.map_track1, PairState.map_track2,
              PairState.map_prevEnd, PairState.map_lastEnd, PairState.map_lastJob,
              PairState.map_reserved]) (Prod.ext rfl rfl)
        · simp only [hut, ↓reduceIte]
          exact Prod.ext (by ext <;> simp [PairState.map_track1, PairState.map_track2,
            PairState.map_prevEnd, PairState.map_lastEnd, PairState.map_lastJob,
            PairState.map_reserved]) (Prod.ext rfl (Finset.map_insert e u₁ res).symm)
  have hupdPairs : ∀ (qs : List (PairState n₁)) (ass res : Finset (Fin n₁)),
      let u1 := updatePairs J₁ p_max t_e qs ass res
      updatePairs J₂ p_max t_e (qs.map (PairState.map e)) (ass.map e) (res.map e) =
        (u1.1.map (PairState.map e), u1.2.1.map e, u1.2.2.map e) := by
    intro qs
    induction qs with
    | nil => intro ass res; simp [updatePairs_nil]
    | cons p rest ih =>
      intro ass res
      simp only [List.map_cons, updatePairs_cons, hupdPair p ass res, ih]
  have hopen : ∀ (k : ℕ) (ass res : Finset (Fin n₁)),
      (Finset.univ \ ass).card = k →
      let o1 := openNewPairs J₁ p_max t_e ass res
      openNewPairs J₂ p_max t_e (ass.map e) (res.map e) =
        (o1.1.map (PairState.map e), o1.2.1.map e, o1.2.2.map e) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro ass res hk
      rw [openNewPairs_eq, openNewPairs_eq]
      have hrel0 : releaseAtCands J₂ t_e (ass.map e) ∅ = (releaseAtCands J₁ t_e ass ∅).map e := by
        simpa [Finset.map_empty] using hrelAt_eq ass ∅
      rw [hrel0]
      by_cases hS : (releaseAtCands J₁ t_e ass ∅).Nonempty
      · have hS2 : ((releaseAtCands J₁ t_e ass ∅).map e).Nonempty := hS.map
        simp only [hS, hS2, ↓reduceDIte]
        have hjm := pickMaxD_eq_of_bij h J₁ J₂ _ hS fun i hi ↦
          (hpref i).2 (by linarith [(mem_releaseAtCands.mp hi).2.2])
        set j₁ := pickMaxD J₁ (releaseAtCands J₁ t_e ass ∅) hS
        have hj₁_mem := pickMaxD_mem J₁ (releaseAtCands J₁ t_e ass ∅) hS
        have hj₁_eq : J₂ (Fin.castLE h j₁) = J₁ j₁ :=
          (hpref j₁).2 (by linarith [(mem_releaseAtCands.mp hj₁_mem).2.2])
        have hins : insert (Fin.castLE h j₁) (ass.map e) = (insert j₁ ass).map e :=
          (Finset.map_insert e j₁ ass).symm
        have hcard_lt : (Finset.univ \ insert j₁ ass).card < k := by
          rw [← hk]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
          · intro x hx
            rcases Finset.mem_sdiff.mp hx with ⟨hu, hni⟩
            exact Finset.mem_sdiff.mpr ⟨hu, fun ha ↦ hni (Finset.mem_insert_of_mem ha)⟩
          · exact ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (mem_releaseAtCands.mp hj₁_mem).1⟩,
              fun hm ↦ (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self _ _)⟩
        rw [show pickMaxD J₂ ((releaseAtCands J₁ t_e ass ∅).map e) hS2 = Fin.castLE h j₁ from hjm,
          hj₁_eq, hins, hpickOver_eq]
        cases pickOverlap J₁ p_max t_e none (J₁ j₁).deadline (insert j₁ ass) res
        · simp only [Option.map_none, ih _ hcard_lt (insert j₁ ass) res rfl, List.map_cons]
          refine Prod.ext (congrArg (· :: _) ?_) rfl
          ext <;> simp [PairState.map_track1, PairState.map_track2, PairState.map_prevEnd,
            PairState.map_lastEnd, PairState.map_lastJob, PairState.map_reserved, e]
        · simp only [Option.map_some]
          rw [show insert (e _) (res.map e) = (insert _ res).map e from
                (Finset.map_insert e _ res).symm,
            ih _ hcard_lt (insert j₁ ass) (insert _ res) rfl, List.map_cons]
          refine Prod.ext (congrArg (· :: _) ?_) rfl
          ext <;> simp [PairState.map_track1, PairState.map_track2, PairState.map_prevEnd,
            PairState.map_lastEnd, PairState.map_lastJob, PairState.map_reserved, e]
      · have hS2 : ¬ ((releaseAtCands J₁ t_e ass ∅).map e).Nonempty := by
          simp only [Finset.not_nonempty_iff_eq_empty] at hS ⊢; rw [hS, Finset.map_empty]
        simp only [hS, hS2, ↓reduceDIte, List.map_nil]
  rw [ogtStep_eq, ogtStep_eq]
  have h1 := hupdPairs ps assigned ∅
  rw [Finset.map_empty] at h1
  rw [h1]
  dsimp only
  have h2 := hopen _ (updatePairs J₁ p_max t_e ps assigned ∅).2.1
    (updatePairs J₁ p_max t_e ps assigned ∅).2.2 rfl
  rw [h2, List.map_append]

/-- Weak `p_max`-lookahead prefix causality for `ogtPairs`: if two rigid instances with
`MaxProcLe p_max` agree on all prefix jobs releasing at or before `t + p_max` and all new jobs
release strictly after `t + p_max`, then every prefix job releasing at or before `t` receives
the exact same pair index. -/
public lemma ogtPairs_causal_weak {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (J₁ : JobInstance n₁) (J₂ : JobInstance n₂)
    (hRig₁ : IsRigidInstance J₁) (hRig₂ : IsRigidInstance J₂)
    {p_max : ℝ} (hp : 0 < p_max) (hP₁ : MaxProcLe p_max J₁) (hP₂ : MaxProcLe p_max J₂)
    (t : ℝ)
    (hpref : ∀ i : Fin n₁,
      ((J₁ i).release ≤ t + p_max ↔ (J₂ (Fin.castLE h i)).release ≤ t + p_max) ∧
      ((J₁ i).release ≤ t + p_max → J₂ (Fin.castLE h i) = J₁ i))
    (hnew : ∀ j : Fin n₂, n₁ ≤ j.val → t + p_max < (J₂ j).release)
    (i : Fin n₁) (hi : (J₁ i).release ≤ t) :
    pairIndexOf (Fin.castLE h i) (ogtPairs J₂ p_max) = pairIndexOf i (ogtPairs J₁ p_max) := by
  let e : Fin n₁ ↪ Fin n₂ := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  let ts₁_le := (releaseTimes J₁).filter (fun x ↦ decide (x ≤ t))
  let ts₁_gt := (releaseTimes J₁).filter (fun x ↦ decide (t < x))
  let ts₂_le := (releaseTimes J₂).filter (fun x ↦ decide (x ≤ t))
  let ts₂_gt := (releaseTimes J₂).filter (fun x ↦ decide (t < x))
  have hsplit : ∀ {m : ℕ} (J : JobInstance m),
      releaseTimes J = (releaseTimes J).filter (fun x ↦ decide (x ≤ t)) ++
        (releaseTimes J).filter (fun x ↦ decide (t < x)) := fun J ↦ by
    refine list_eq_of_pairwise_lt (releaseTimes_pairwise_lt J) ?_ fun x ↦ ?_
    · rw [List.pairwise_append]
      refine ⟨(releaseTimes_pairwise_lt J).filter _, (releaseTimes_pairwise_lt J).filter _,
        fun a ha b hb ↦ ?_⟩
      have ha' : a ≤ t := of_decide_eq_true (List.mem_filter.mp ha).2
      have hb' : t < b := of_decide_eq_true (List.mem_filter.mp hb).2
      linarith
    · simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hx
        by_cases hle : x ≤ t
        · exact Or.inl ⟨hx, hle⟩
        · exact Or.inr ⟨hx, lt_of_not_ge hle⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hts_eq : ts₂_le = ts₁_le := by
    refine list_eq_of_pairwise_lt ((releaseTimes_pairwise_lt J₂).filter _)
      ((releaseTimes_pairwise_lt J₁).filter _) fun x ↦ ?_
    simp only [ts₂_le, ts₁_le, List.mem_filter, mem_releaseTimes, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨j, rfl⟩, hxt⟩
      have hjlt : j.val < n₁ := by
        by_contra hge; linarith [hnew j (Nat.le_of_not_lt hge)]
      let j' : Fin n₁ := ⟨j.val, hjlt⟩
      have hc : Fin.castLE h j' = j := Fin.ext rfl
      have h1 := (hpref j').1.mpr (by rw [hc]; linarith)
      have h2 := (hpref j').2 h1
      exact ⟨⟨j', by rw [← h2, hc]⟩, hxt⟩
    · rintro ⟨⟨k, rfl⟩, hxt⟩
      have h2 := (hpref k).2 (by linarith)
      exact ⟨⟨Fin.castLE h k, by rw [h2]⟩, hxt⟩
  have hrun_pref : ∀ (ts : List ℝ) (ps : List (PairState n₁)) (ass : Finset (Fin n₁)),
      (∀ x ∈ ts, x ≤ t) →
      let r1 := ogtRunList J₁ p_max ts (ps, ass)
      ogtRunList J₂ p_max ts (ps.map (PairState.map e), ass.map e) =
        (r1.1.map (PairState.map e), r1.2.map e) := by
    intro ts
    induction ts with
    | nil => intro _ _ _; simp [ogtRunList_nil]
    | cons x rest ih =>
      intro ps ass hx
      rw [ogtRunList_cons, ogtRunList_cons,
        ogtStep_map_eq h J₁ J₂ hp (hx x (List.mem_cons_self ..)) hpref hnew ps ass]
      exact ih _ _ fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)
  have hpref_map := hrun_pref ts₁_le [] ∅ fun x hx ↦
    of_decide_eq_true (List.mem_filter.mp hx).2
  simp only [List.map_nil, Finset.map_empty] at hpref_map
  rcases ogtRunList_prefix_covers hRig₁ hP₁ t i hi with ⟨p, hp, hip⟩
  rcases List.getElem_of_mem hp with ⟨s, hs, rfl⟩
  have hfin1 : ∃ hs1 : s < (ogtPairs J₁ p_max).length, i ∈ (ogtPairs J₁ p_max)[s].jobs := by
    rw [ogtPairs_eq, hsplit J₁, ogtRunList_append]
    exact ogtRunList_preserves_pairIndex J₁ p_max ts₁_gt _ _ s hs i hip
  have hfin2 : ∃ hs2 : s < (ogtPairs J₂ p_max).length,
      Fin.castLE h i ∈ (ogtPairs J₂ p_max)[s].jobs := by
    rw [ogtPairs_eq, hsplit J₂, ogtRunList_append]
    dsimp only [ts₂_le, ts₁_le] at hts_eq hpref_map
    rw [hts_eq, hpref_map]
    have hs' : s < ((ogtRunList J₁ p_max ts₁_le ([], ∅)).1.map (PairState.map e)).length := by
      simpa using hs
    have hi2 : Fin.castLE h i ∈
        ((ogtRunList J₁ p_max ts₁_le ([], ∅)).1.map (PairState.map e))[s].jobs := by
      rw [List.getElem_map]
      exact (PairState.mem_jobs_map e _ i).mpr hip
    exact ogtRunList_preserves_pairIndex J₂ p_max ts₂_gt _ _ s hs' (Fin.castLE h i) hi2
  rcases hfin1 with ⟨hs1, hi1⟩
  rcases hfin2 with ⟨hs2, hi2⟩
  have hidx1 := pairIndexOf_eq_of_disjoint (ogtPairs_spec hRig₁ hP₁).2.1 hs1 hi1
  have hidx2 := pairIndexOf_eq_of_disjoint (ogtPairs_spec hRig₂ hP₂).2.1 hs2 hi2
  rw [hidx1, hidx2]

/-! ### `OnlineGreedyTracking` Algorithm and `4`-Competitiveness -/

/-- The schedule produced by `OnlineGreedyTracking` for bounded parallelism `g ≥ 2` and
lookahead `p_max > 0` on a rigid job instance `J`: each job starts at its release time `r_j`
and is assigned to bundle `pairIndexOf j (ogtPairs J p_max) / (g / 2)`. -/
public noncomputable def onlineGreedyTrackingSchedule (g : ℕ) (p_max : ℝ) {n : ℕ}
    (J : JobInstance n) : Schedule n where
  start := fun j ↦ (J j).release
  machine := fun j ↦ pairIndexOf j (ogtPairs J p_max) / (g / 2)

/-- Start-time unfolding lemma for `onlineGreedyTrackingSchedule`. -/
public lemma onlineGreedyTrackingSchedule_start (g : ℕ) (p_max : ℝ) {n : ℕ}
    (J : JobInstance n) (j : Fin n) :
    (onlineGreedyTrackingSchedule g p_max J).start j = (J j).release := by rfl

/-- Machine-assignment unfolding lemma for `onlineGreedyTrackingSchedule`. -/
public lemma onlineGreedyTrackingSchedule_machine (g : ℕ) (p_max : ℝ) {n : ℕ}
    (J : JobInstance n) (j : Fin n) :
    (onlineGreedyTrackingSchedule g p_max J).machine j =
      pairIndexOf j (ogtPairs J p_max) / (g / 2) := by rfl

/-- Feasibility of `onlineGreedyTrackingSchedule` on any rigid instance with `MaxProcLe p_max`
and parallelism `g ≥ 2`. -/
public lemma isFeasible_onlineGreedyTrackingSchedule {g : ℕ} (hg : 2 ≤ g) {p_max : ℝ}
    {n : ℕ} (J : JobInstance n) (hRig : IsRigidInstance J) (hP : MaxProcLe p_max J) :
    IsFeasible (g : ℕ∞) J (onlineGreedyTrackingSchedule g p_max J) := by
  classical
  have hspec := ogtPairs_spec hRig hP
  set ps := ogtPairs J p_max
  set m := g / 2
  have hm_pos : 1 ≤ m := by omega
  have h2m_le : 2 * m ≤ g := by omega
  refine ⟨fun _ ↦ le_rfl, fun j ↦ (J j).flexible, fun k t ↦ ?_⟩
  have hrunning : ∀ j ∈ runningOn J (onlineGreedyTrackingSchedule g p_max J) k t,
      ∃ s : Fin m, ∃ b : Bool,
        ∃ hs : k * m + s.val < ps.length,
          j ∈ (if b then ps[k * m + s.val].track1 else ps[k * m + s.val].track2) := by
    intro j hj
    rcases mem_runningOn.mp hj with ⟨hmj, _⟩
    rw [onlineGreedyTrackingSchedule_machine] at hmj
    rcases pairIndexOf_spec (hspec.2.2.1 j) with ⟨hlt, hjmem⟩
    set idx := pairIndexOf j ps
    have hrem_lt : idx % m < m := Nat.mod_lt idx hm_pos
    have hidx_eq : k * m + idx % m = idx := by
      have hdiv := Nat.div_add_mod idx m
      rw [hmj, mul_comm] at hdiv
      exact hdiv
    have hs : k * m + idx % m < ps.length := hidx_eq.symm ▸ hlt
    have hjmem' : j ∈ ps[k * m + idx % m].jobs := by
      simpa [hidx_eq] using hjmem
    rw [PairState.jobs_eq] at hjmem'
    rcases Finset.mem_union.mp hjmem' with h1 | h2
    · exact ⟨⟨idx % m, hrem_lt⟩, true, hs, by simpa using h1⟩
    · exact ⟨⟨idx % m, hrem_lt⟩, false, hs, by simpa using h2⟩
  let R := runningOn J (onlineGreedyTrackingSchedule g p_max J) k t
  have hcard_le : R.card ≤ 2 * m := by
    choose fS fB fhs hfmem using fun j : R ↦ hrunning j.1 j.2
    have hinj : Function.Injective fun j : R ↦ (fS j, fB j) := by
      intro a b hab
      have hS_eq : fS a = fS b := congrArg Prod.fst hab
      have hB_eq : fB a = fB b := congrArg Prod.snd hab
      apply Subtype.ext
      by_contra hne
      have ha_int : t ∈ Ico (J a.1).release (J a.1).deadline := by
        have h1 := (mem_runningOn.mp a.2).2
        rw [mem_jobInterval, onlineGreedyTrackingSchedule_start,
          (Job.isRigid_iff _).mp (hRig.isRigid a.1)] at h1
        exact h1
      have hb_int : t ∈ Ico (J b.1).release (J b.1).deadline := by
        have h1 := (mem_runningOn.mp b.2).2
        rw [mem_jobInterval, onlineGreedyTrackingSchedule_start,
          (Job.isRigid_iff _).mp (hRig.isRigid b.1)] at h1
        exact h1
      have hma := hfmem a
      have hmb := hfmem b
      have htr : IsTrack J (if fB a then (ps[k * m + (fS a).val]'(fhs a)).track1
          else (ps[k * m + (fS a).val]'(fhs a)).track2) := by
        have hv := hspec.1 (ps[k * m + (fS a).val]'(fhs a)) (List.getElem_mem (fhs a))
        cases fB a
        · simpa using hv.2.1
        · simpa using hv.1
      have hmb' : b.1 ∈ (if fB a then (ps[k * m + (fS a).val]'(fhs a)).track1
          else (ps[k * m + (fS a).val]'(fhs a)).track2) := by
        simpa [hS_eq, hB_eq] using hmb
      exact Set.disjoint_left.mp ((isTrack_iff.mp htr).2 hma hmb' hne) ha_int hb_int
    have hcard_sub : Fintype.card R ≤ Fintype.card (Fin m × Bool) :=
      Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_coe, mul_comm] using hcard_sub
  exact_mod_cast le_trans hcard_le h2m_le

/-- Exact span bound for `onlineGreedyTrackingSchedule`: the first bundle `0` has span at most
the union of all rigid job intervals, and all remaining bundles `k ≥ 1` have total span at most
`(3 / g) * totalLoad J`. -/
public theorem onlineGreedyTracking_span_bound {g : ℕ} (hg : 2 ≤ g) {p_max : ℝ}
    {n : ℕ} (J : JobInstance n) (hRig : IsRigidInstance J) (hP : MaxProcLe p_max J) :
    busyTime J (onlineGreedyTrackingSchedule g p_max J) ≤
      span (⋃ j : Fin n, Ico (J j).release (J j).deadline) +
        (3 / (g : ℝ)) * totalLoad J := by
  classical
  set S := onlineGreedyTrackingSchedule g p_max J
  set ps := ogtPairs J p_max
  set m := g / 2
  have hm_pos : 1 ≤ m := by omega
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hg_pos_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hg_le_3m : (g : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (show g ≤ 3 * m by omega)
  have hspec := ogtPairs_spec hRig hP
  let Bpos : Finset ℕ := (usedMachines S).erase 0
  have hused_sub : usedMachines S ⊆ insert 0 Bpos := fun k hk ↦ by
    by_cases hk0 : k = 0
    · subst hk0; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hk0, hk⟩)
  have hbt_split : busyTime J S = machineSpan J S 0 + ∑ k ∈ Bpos, machineSpan J S k := by
    rw [busyTime_eq_sum_of_subset J S hused_sub,
      Finset.sum_insert (Finset.notMem_erase 0 (usedMachines S))]
  have hB0_le : machineSpan J S 0 ≤ span (⋃ j : Fin n, Ico (J j).release (J j).deadline) := by
    rw [machineSpan_eq]
    refine span_mono_of_ne_top (fun x hx ↦ ?_) ?_
    · rcases mem_machineBusySet.mp hx with ⟨j, _, hxj⟩
      rw [mem_jobInterval, onlineGreedyTrackingSchedule_start,
        (Job.isRigid_iff _).mp (hRig.isRigid j)] at hxj
      exact Set.mem_iUnion.mpr ⟨j, hxj⟩
    · have heq : (⋃ j : Fin n, Ico (J j).release (J j).deadline) =
          ⋃ j ∈ (Finset.univ : Finset (Fin n)), Ico (J j).release (J j).deadline := by simp
      rw [heq]; exact volume_biUnion_Ico_ne_top _ _ _
  let sub (k : ℕ) : Finset (Fin n) := Finset.univ.filter fun j ↦ S.machine j = k
  have hBpos_eq : ∑ k ∈ Bpos, machineSpan J S k =
      ∑ k ∈ Bpos, (1 : ℝ) * span (⋃ j ∈ sub k, Ico (J j).release (J j).deadline) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_mul, machineSpan_eq]
    congr 1; ext x
    simp only [mem_machineBusySet, Set.mem_iUnion, sub, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_jobInterval, Set.mem_Ico]
    refine exists_congr fun j ↦ ?_
    simp only [S, onlineGreedyTrackingSchedule_start, (Job.isRigid_iff _).mp (hRig.isRigid j),
      exists_prop]
  have hpt : ∀ x : ℝ,
      (∑ k ∈ Bpos, (⋃ j ∈ sub k, Ico (J j).release (J j).deadline).indicator (fun _ ↦ (1 : ℝ)) x) ≤
        (1 / (m : ℝ)) *
          ∑ j ∈ (Finset.univ : Finset (Fin n)),
            (Ico (J j).release (J j).deadline).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    let Kx : Finset ℕ := Bpos.filter fun k ↦ x ∈ ⋃ j ∈ sub k, Ico (J j).release (J j).deadline
    have hlhs : (∑ k ∈ Bpos,
        (⋃ j ∈ sub k, Ico (J j).release (J j).deadline).indicator (fun _ ↦ (1 : ℝ)) x) =
        (Kx.card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h : x ∈ ⋃ j ∈ sub k, Ico (J j).release (J j).deadline <;> simp [h]
    have hrhs : (∑ j ∈ (Finset.univ : Finset (Fin n)),
        (Ico (J j).release (J j).deadline).indicator (fun _ ↦ (1 : ℝ)) x) =
        (coverCount J x : ℝ) := by
      rw [coverCount_eq, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : (J j).release ≤ x ∧ x < (J j).deadline <;> simp [h]
    rw [hlhs, hrhs]
    by_cases hne : Kx.Nonempty
    · let kmax := Kx.max' hne
      have hkmax_mem : kmax ∈ Kx := Finset.max'_mem Kx hne
      have hcard_le_kmax : Kx.card ≤ kmax := by
        have hsub : Kx ⊆ Finset.Icc 1 kmax := fun k hk ↦ by
          have hkB : k ∈ Bpos := (Finset.mem_filter.mp hk).1
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hkB).1
          exact Finset.mem_Icc.mpr ⟨by omega, Finset.le_max' Kx k hk⟩
        have := Finset.card_le_card hsub
        simpa [Nat.card_Icc] using this
      have hx_kmax : x ∈ ⋃ j ∈ sub kmax, Ico (J j).release (J j).deadline :=
        (Finset.mem_filter.mp hkmax_mem).2
      rcases Set.mem_iUnion₂.mp hx_kmax with ⟨j, hj, hxj⟩
      have hmj : pairIndexOf j ps / m = kmax := (Finset.mem_filter.mp hj).2
      rcases pairIndexOf_spec (hspec.2.2.1 j) with ⟨hlt, hjmem⟩
      have hmult := hspec.2.2.2 (pairIndexOf j ps) hlt j hjmem x hxj.1 hxj.2
      have hidx_ge : kmax * m ≤ pairIndexOf j ps := by
        have := Nat.div_add_mod (pairIndexOf j ps) m
        rw [hmj, mul_comm] at this; omega
      have hmul_le : Kx.card * m ≤ coverCount J x := by
        have h1 : Kx.card * m ≤ kmax * m := Nat.mul_le_mul_right m hcard_le_kmax
        omega
      have hmul_r : (Kx.card : ℝ) * (m : ℝ) ≤ (coverCount J x : ℝ) := by exact_mod_cast hmul_le
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hm_pos_r]
      exact hmul_r
    · simp only [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hBpos_le : ∑ k ∈ Bpos, machineSpan J S k ≤ (1 / (m : ℝ)) * totalLoad J := by
    rw [hBpos_eq]
    have hsum := sum_span_le_of_pointwise Finset.univ (fun j ↦ (J j).release)
      (fun j ↦ (J j).deadline) (fun j _ ↦ le_of_lt (J j).release_lt_deadline)
      Bpos sub (fun _ _ ↦ Finset.subset_univ _) (fun _ ↦ 1) (1 / (m : ℝ)) hpt
    have hload : ∑ j ∈ (Finset.univ : Finset (Fin n)), ((J j).deadline - (J j).release) =
        totalLoad J := by
      rw [totalLoad_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have := (Job.isRigid_iff _).mp (hRig.isRigid j); linarith
    rwa [hload] at hsum
  have hfrac : (1 / (m : ℝ)) ≤ 3 / (g : ℝ) := by
    rw [div_le_div_iff₀ hm_pos_r hg_pos_r]; linarith
  have hBpos_le3 : ∑ k ∈ Bpos, machineSpan J S k ≤ (3 / (g : ℝ)) * totalLoad J :=
    le_trans hBpos_le (mul_le_mul_of_nonneg_right hfrac (totalLoad_nonneg J))
  rw [hbt_split]; linarith

/-- Algorithm 4 (`alg:online_greedy_tracking`, `main.tex:505-519`):
`OnlineGreedyTracking` as a `p_max`-lookahead online algorithm for bounded parallelism `g ≥ 2`
on rigid instances with processing times at most `p_max`. -/
public noncomputable def onlineGreedyTrackingAlg {g : ℕ} (hg : 2 ≤ g) {p_max : ℝ} (hp : 0 < p_max) :
    OnlineAlgorithm (g : ℕ∞) p_max (fun J ↦ IsRigidInstance J ∧ MaxProcLe p_max J) where
  run J _ := onlineGreedyTrackingSchedule g p_max J
  feasible J hJ := isFeasible_onlineGreedyTrackingSchedule hg J hJ.1 hJ.2
  causal h J₁ J₂ hJ₁ hJ₂ t hpref hnew i := by
    refine ⟨by simp [onlineGreedyTrackingSchedule_start, hpref i], fun hi ↦
      ⟨by simp [onlineGreedyTrackingSchedule_start, hpref i], ?_⟩⟩
    simp only [onlineGreedyTrackingSchedule_machine]
    congr 1
    have hi_rel : (J₁ i).release ≤ t := by
      simpa [onlineGreedyTrackingSchedule_start] using hi
    exact ogtPairs_causal_weak h J₁ J₂ hJ₁.1 hJ₂.1 hp hJ₁.2 hJ₂.2 t
      (fun k ↦ ⟨by rw [hpref k], fun _ ↦ hpref k⟩) hnew i hi_rel

/-- Lemma (`lem:bounded_general_OnlineGreedyTracking`, `main.tex:521-523`):
`OnlineGreedyTracking` is `4`-competitive for bounded parallelism `g ≥ 2` on rigid instances
with `p_max` lookahead. -/
public theorem onlineGreedyTracking_four_competitive {g : ℕ} (hg : 2 ≤ g)
    {p_max : ℝ} (hp : 0 < p_max) :
    (onlineGreedyTrackingAlg hg hp).IsCompetitive 4 := by
  rw [OnlineAlgorithm.isCompetitive_iff]
  intro n J hJ Sstar hSstar
  have hspan := onlineGreedyTracking_span_bound hg J hJ.1 hJ.2
  have hSstar_span : span (⋃ j : Fin n, Ico (J j).release (J j).deadline) ≤ busyTime J Sstar := by
    have hcol := busyTime_collapseToSingle_le J Sstar
    rw [busyTime_single_machine J Sstar.collapseToSingle 0
      (fun j ↦ Schedule.collapseToSingle_machine Sstar j)] at hcol
    have heq : (⋃ j : Fin n, jobInterval J Sstar.collapseToSingle j) =
        ⋃ j : Fin n, Ico (J j).release (J j).deadline := by
      ext x
      simp only [Set.mem_iUnion, mem_jobInterval, Schedule.collapseToSingle_start, Set.mem_Ico]
      refine exists_congr fun j ↦ ?_
      rw [hSstar.start_eq_release_of_isRigid (hJ.1.isRigid j),
        (Job.isRigid_iff _).mp (hJ.1.isRigid j)]
    rwa [heq] at hcol
  have hload := totalLoad_le_mul_busyTime J Sstar hSstar
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have h3_le : (3 / (g : ℝ)) * totalLoad J ≤ 3 * busyTime J Sstar := by
    have h1 : (3 / (g : ℝ)) * totalLoad J ≤ (3 / (g : ℝ)) * ((g : ℝ) * busyTime J Sstar) :=
      mul_le_mul_of_nonneg_left hload (by positivity)
    have h2 : (3 / (g : ℝ)) * ((g : ℝ) * busyTime J Sstar) = 3 * busyTime J Sstar := by
      field_simp [ne_of_gt hg_pos]
    linarith
  dsimp [onlineGreedyTrackingAlg]
  linarith

end Papers.arxiv_2405_08595
