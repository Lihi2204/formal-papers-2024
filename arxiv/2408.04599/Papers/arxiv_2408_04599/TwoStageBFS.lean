module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahar Diskin and Michael Krivelevich, "Components, large and small, are as they should be II:
supercritical percolation on regular graphs of constant degree", arXiv:2408.04599,
https://arxiv.org/abs/2408.04599 (IMRN, 2025, https://doi.org/10.1093/imrn/rnaf167). Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_04599/README.md. -/

public import Papers.arxiv_2408_04599.BFS

/-!
# Two-Stage Modified BFS Exploration for Sprinkling Uniqueness

This module formalizes the two-stage modified BFS exploration used in the alternative proof of
Lemma `\label{l: uniqueness}` in Diskin–Krivelevich (`arXiv:2408.04599`): starting from a single
vertex `v`, edges are accepted according to `ω₁ e || ω₂ e` until `S.card + Q.length` reaches `M₁`,
and according to `ω₁ e` thereafter.

## Main declarations

- `Papers.arxiv_2408_04599.twoStageAccept`: two-phase acceptance rule switching from
  `ω₁ || ω₂` to `ω₁` at explored vertex count `M₁`.
- `Papers.arxiv_2408_04599.twoStageBfsStopTime`,
  `twoStageBfsFinalState`, `twoStageBfsFinalS`: stopping time, terminal BFS state, and final
  explored vertex set.
- `Papers.arxiv_2408_04599.twoStageBfsPolicy`: two-coordinate adaptive edge-query
  policy implementing the two-stage exploration.
- `Papers.arxiv_2408_04599.measureReal_twoStage_event_le_sum_prefix`: upper bound on
  the probability that `G₂` builds a cluster of size `≥ M₁` around `v` out of `G₁`-components of
  size `≤ L`, expressed as a sum of binomial lower tails over `k ∈ [M₁, M₂]`.

## Source correspondence

- `main.tex` (Alternative proof of Lemma `\label{l: uniqueness}`,
  lines 285–298): `twoStageAccept`, `twoStageBfsPolicy`, and
  `measureReal_twoStage_event_le_sum_prefix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04599

open MeasureTheory ProbabilityTheory SimpleGraph

section TwoStageBfs

section

variable {V : Type*} (H : SimpleGraph V)

/-- Acceptance rule for the two-stage BFS: `ω₁ e || ω₂ e` while `S.card + Q.length < M₁`,
and `ω₁ e` once `S.card + Q.length ≥ M₁`. -/
def twoStageAccept (M₁ : ℕ) (ω₁ ω₂ : H.edgeSet → Bool) (st : BfsState H)
    (e : H.edgeSet) : Bool :=
  if st.S.card + st.Q.length < M₁ then ω₁ e || ω₂ e else ω₁ e

/-- Definitional expansion of `twoStageAccept`. -/
theorem twoStageAccept_def (M₁ : ℕ) (ω₁ ω₂ : H.edgeSet → Bool) (st : BfsState H)
    (e : H.edgeSet) :
    twoStageAccept H M₁ ω₁ ω₂ st e =
      if st.S.card + st.Q.length < M₁ then ω₁ e || ω₂ e else ω₁ e := rfl

end

section Ordered

variable {V : Type*} [Fintype V] [LinearOrder V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Stopping time of the two-stage BFS starting from `{v}` under `(ω₁, ω₂)`. -/
noncomputable def twoStageBfsStopTime (v : V) (M₁ : ℕ) (ω₁ ω₂ : H.edgeSet → Bool) : ℕ :=
  genBfsStopTime H {v} (twoStageAccept H M₁ ω₁ ω₂)

/-- Final state at termination of the two-stage BFS. -/
noncomputable def twoStageBfsFinalState (v : V) (M₁ : ℕ)
    (ω₁ ω₂ : H.edgeSet → Bool) : BfsState H :=
  bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) (twoStageBfsStopTime H v M₁ ω₁ ω₂)

/-- Final explored vertex set `S` of the two-stage BFS. -/
noncomputable def twoStageBfsFinalS (v : V) (M₁ : ℕ)
    (ω₁ ω₂ : H.edgeSet → Bool) : Finset V := (twoStageBfsFinalState H v M₁ ω₁ ω₂).S

/-- Two-coordinate adaptive query policy for the two-stage BFS exploration from `{v}`. -/
noncomputable def twoStageBfsPolicy (v : V) (M₁ : ℕ) [Nonempty H.edgeSet] :
    AdaptiveQueryPolicy2 H.edgeSet where
  chooseEdge asked ω₁ ω₂ :=
    simulateUntilUnasked H asked (twoStageAccept H M₁ ω₁ ω₂) (defaultUnaskedEdge asked)
      (asked.card + 1) (popExhausted H (bfsInit H {v}))
  chooseEdge_congr _ _ _ _ _ h₁ h₂ :=
    simulateUntilUnasked_congr (fun _ e he ↦ by simp [twoStageAccept, h₁ e he, h₂ e he]) _ _ _
  chooseEdge_not_mem _ _ _ hne :=
    simulateUntilUnasked_not_mem _ (defaultUnaskedEdge_not_mem hne) _ _

variable {H}

private lemma twoStageBfsStopTime_spec (v : V) (M₁ : ℕ) (ω₁ ω₂ : H.edgeSet → Bool) :
    (twoStageBfsFinalState H v M₁ ω₁ ω₂).Q = [] :=
  genBfsStopTime_spec H {v} (twoStageAccept H M₁ ω₁ ω₂)

private lemma twoStageBfsStopTime_le (v : V) (M₁ : ℕ) (ω₁ ω₂ : H.edgeSet → Bool) :
    twoStageBfsStopTime H v M₁ ω₁ ω₂ ≤ Fintype.card H.edgeSet :=
  genBfsStopTime_le H {v} (twoStageAccept H M₁ ω₁ ω₂)

private lemma askedSeq2_twoStage_eq (v : V) (M₁ : ℕ) [Nonempty H.edgeSet]
    (ω₁ ω₂ : H.edgeSet → Bool) :
    ∀ k ≤ twoStageBfsStopTime H v M₁ ω₁ ω₂,
      askedSeq2 (twoStageBfsPolicy H v M₁) (ω₁, ω₂) k =
        (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) k).queried
  | 0, _ => by simp
  | k + 1, hk => by
    have hk_lt : k < twoStageBfsStopTime H v M₁ ω₁ ω₂ := hk
    have hih := askedSeq2_twoStage_eq v M₁ ω₁ ω₂ k hk_lt.le
    have hQ_ne := genBfsStopTime_min H {v} (twoStageAccept H M₁ ω₁ ω₂) hk_lt
    obtain ⟨_, hred⟩ := bfsTrace_inv H {v} (twoStageAccept H M₁ ω₁ ω₂) k
    cases hQ : (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) k).Q with
    | nil => exact False.elim (hQ_ne hQ)
    | cons u rest =>
      obtain ⟨w, hadj, hnext, _, _, _⟩ := nextBfsEdge_eq_some_of_nonempty hQ (hred u rest hQ)
      set e : H.edgeSet := ⟨s(u, w), H.mem_edgeSet.mpr hadj⟩
      have hsim : (twoStageBfsPolicy H v M₁).chooseEdge
          (askedSeq2 (twoStageBfsPolicy H v M₁) (ω₁, ω₂) k) ω₁ ω₂ = e := by
        change simulateUntilUnasked H _ (twoStageAccept H M₁ ω₁ ω₂) _ _ _ = e
        rw [hih]
        exact simulateUntilUnasked_bfsTrace_start H {v} (twoStageAccept H M₁ ω₁ ω₂) _ hnext
      rw [askedSeq2_succ, hsim, hih,
        bfsTrace_queried_succ H {v} (twoStageAccept H M₁ ω₁ ω₂) k hnext]

private lemma twoStageBfs_retained_subset_union (v : V) (M₁ : ℕ) (ω₁ ω₂ : H.edgeSet → Bool) :
    ∀ t, (bfsRetainedTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t : Set H.edgeSet) ⊆
      {e | (ω₁ e || ω₂ e) = true}
  | 0 => by simp
  | t + 1 => by
    intro e he; simp only [bfsRetainedTrace_succ, Finset.mem_coe] at he
    cases hnext : nextBfsEdge H (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t) with
    | none => rw [hnext] at he; exact twoStageBfs_retained_subset_union v M₁ ω₁ ω₂ t he
    | some p =>
      rcases p with ⟨w, e'⟩; rw [hnext] at he
      by_cases hacc : twoStageAccept H M₁ ω₁ ω₂
          (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t) e' = true
      · simp only [hacc, ↓reduceIte, Finset.mem_insert] at he
        rcases he with rfl | he_prev
        · simp only [twoStageAccept_def] at hacc
          split_ifs at hacc
          · exact hacc
          · cases h1 : ω₁ e <;> cases h2 : ω₂ e <;> simp_all
        · exact twoStageBfs_retained_subset_union v M₁ ω₁ ω₂ t he_prev
      · simp only [hacc, Bool.false_eq_true, ↓reduceIte] at he
        exact twoStageBfs_retained_subset_union v M₁ ω₁ ω₂ t he

private lemma twoStageBfs_cut_queried_not_retained (v : V) (M₁ : ℕ) (ω₁ ω₂ : H.edgeSet → Bool)
    {x y : V} (hx : x ∈ twoStageBfsFinalS H v M₁ ω₁ ω₂)
    (hy : y ∉ twoStageBfsFinalS H v M₁ ω₁ ω₂) (h : H.Adj x y) :
    (⟨s(x, y), H.mem_edgeSet.mpr h⟩ : H.edgeSet) ∈
        (twoStageBfsFinalState H v M₁ ω₁ ω₂).queried ∧
      (⟨s(x, y), H.mem_edgeSet.mpr h⟩ : H.edgeSet) ∉
        bfsRetainedTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) (twoStageBfsStopTime H v M₁ ω₁ ω₂) := by
  have hinv := (bfsTrace_inv H {v} (twoStageAccept H M₁ ω₁ ω₂)
    (twoStageBfsStopTime H v M₁ ω₁ ω₂)).1
  have hQ := twoStageBfsStopTime_spec v M₁ ω₁ ω₂
  have hyT : y ∈ (twoStageBfsFinalState H v M₁ ω₁ ω₂).T := by
    have huniv := hinv.union_eq_univ ▸ Finset.mem_univ y
    change y ∈ (twoStageBfsFinalState H v M₁ ω₁ ω₂).S ∪
      (twoStageBfsFinalState H v M₁ ω₁ ω₂).Q.toFinset ∪
      (twoStageBfsFinalState H v M₁ ω₁ ω₂).T at huniv
    rw [hQ] at huniv; simp only [List.toFinset_nil, Finset.union_empty, Finset.mem_union] at huniv
    exact huniv.resolve_left hy
  exact ⟨hinv.queried_ST x hx y hyT h, fun hret ↦ hinv.retained_no_T _ hret y (by simp) hyT⟩

private lemma twoStageBfs_final_card_mem (v : V) {M₁ M₂ L : ℕ}
    (hM₁ : 1 ≤ M₁) (hM₂ : M₁ * L ≤ M₂) {ω₁ ω₂ : H.edgeSet → Bool}
    (hAv1 : M₁ ≤ (H.bondCluster (fun e ↦ ω₁ e || ω₂ e) v).ncard)
    (hAv2 : ∀ u ∈ H.bondCluster (fun e ↦ ω₁ e || ω₂ e) v, (H.bondCluster ω₁ u).ncard ≤ L) :
    M₁ ≤ (twoStageBfsFinalS H v M₁ ω₁ ω₂).card ∧
      (twoStageBfsFinalS H v M₁ ω₁ ω₂).card ≤ M₂ := by
  set S_fin := twoStageBfsFinalS H v M₁ ω₁ ω₂
  set t_stop := twoStageBfsStopTime H v M₁ ω₁ ω₂
  have hinv := (bfsTrace_inv H {v} (twoStageAccept H M₁ ω₁ ω₂) t_stop).1
  have hQ := twoStageBfsStopTime_spec v M₁ ω₁ ω₂
  have hv_S : v ∈ S_fin := by
    have hv := hinv.U_sub (Finset.mem_singleton_self v)
    change v ∈ (twoStageBfsFinalState H v M₁ ω₁ ω₂).S ∪
      (twoStageBfsFinalState H v M₁ ω₁ ω₂).Q.toFinset at hv
    rw [hQ] at hv; simpa [S_fin, twoStageBfsFinalS] using hv
  have hS_ge : M₁ ≤ S_fin.card := by
    by_contra hlt
    have hS_lt : S_fin.card < M₁ := Nat.lt_of_not_ge hlt
    have hphase1 : ∀ s ≤ t_stop,
        (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) s).S.card +
          (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) s).Q.length < M₁ := by
      intro s hs
      have hm := bfsTrace_SQ_card_mono {v} (twoStageAccept H M₁ ω₁ ω₂) hs
      change _ ≤ (twoStageBfsFinalState H v M₁ ω₁ ω₂).S.card +
        (twoStageBfsFinalState H v M₁ ω₁ ω₂).Q.length at hm
      rw [hQ] at hm; exact lt_of_le_of_lt (by simpa [S_fin, twoStageBfsFinalS] using hm) hS_lt
    have hclosed : ∀ x ∈ S_fin, ∀ y ∉ S_fin,
        ¬ (H.bondOpenGraph (fun e ↦ ω₁ e || ω₂ e)).Adj x y := by
      intro x hx y hy hadj
      rcases (H.bondOpenGraph_adj _ x y).mp hadj with ⟨hH, hω⟩
      obtain ⟨he_q, he_nret⟩ := twoStageBfs_cut_queried_not_retained v M₁ ω₁ ω₂ hx hy hH
      obtain ⟨s, hs, w, hw⟩ :=
        bfsTrace_exists_query_step {v} (twoStageAccept H M₁ ω₁ ω₂) t_stop he_q
      have hacc : twoStageAccept H M₁ ω₁ ω₂ (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) s)
          ⟨s(x, y), H.mem_edgeSet.mpr hH⟩ = true := by simp [twoStageAccept, hphase1 s hs.le, hω]
      exact he_nret (bfsRetainedTrace_mono {v} (twoStageAccept H M₁ ω₁ ω₂) hs
        (by simp [hw, hacc]))
    have hsub : H.bondCluster (fun e ↦ ω₁ e || ω₂ e) v ⊆ (S_fin : Set V) := fun u hu ↦ by
      obtain ⟨p⟩ := (mem_bondCluster _ _ _ _).mp hu; exact mem_of_walk_closed hclosed p hv_S
    have hnc :=
      (Set.ncard_le_ncard hsub (Finset.finite_toSet S_fin)).trans_eq (Set.ncard_coe_finset _)
    omega
  refine ⟨hS_ge, ?_⟩
  have hex_t1 : ∃ t ≤ t_stop,
      M₁ ≤ (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t).S.card +
        (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t).Q.length := by
    refine ⟨t_stop, le_rfl, ?_⟩
    change M₁ ≤ (twoStageBfsFinalState H v M₁ ω₁ ω₂).S.card +
      (twoStageBfsFinalState H v M₁ ω₁ ω₂).Q.length
    rw [hQ]; simpa [S_fin, twoStageBfsFinalS] using hS_ge
  let t₁ := by classical exact Nat.find hex_t1
  have ht1_spec : t₁ ≤ t_stop ∧
      M₁ ≤ (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t₁).S.card +
        (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t₁).Q.length := by
    classical exact Nat.find_spec hex_t1
  have ht1_eq : (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t₁).S.card +
      (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t₁).Q.length = M₁ := by
    cases ht1_zero : t₁ with
    | zero =>
      have h0_card := bfsTrace_zero_card_SQ H {v} (twoStageAccept H M₁ ω₁ ω₂)
      simp only [Finset.card_singleton] at h0_card
      have ht1_ge := ht1_spec.2; rw [ht1_zero, h0_card] at ht1_ge; omega
    | succ k =>
      have hk_lt : k < t₁ := by rw [ht1_zero]; exact Nat.lt_succ_self k
      have hk_lt_M₁ : (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) k).S.card +
          (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) k).Q.length < M₁ := by
        by_contra hge; classical
        exact Nat.find_min hex_t1 hk_lt ⟨hk_lt.le.trans ht1_spec.1, Nat.le_of_not_lt hge⟩
      have hstep_le := bfsTrace_SQ_card_step_le {v} (twoStageAccept H M₁ ω₁ ω₂) k
      have ht1_ge := ht1_spec.2; rw [ht1_zero] at ht1_ge; omega
  set st₁ := bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t₁
  set B₁ : Finset V := st₁.S ∪ st₁.Q.toFinset
  have hinv₁ := (bfsTrace_inv H {v} (twoStageAccept H M₁ ω₁ ω₂) t₁).1
  have hB₁_card : B₁.card = M₁ := by
    rw [Finset.card_union_of_disjoint hinv₁.disjoint_SQ, List.toFinset_card_of_nodup hinv₁.nodup]
    exact ht1_eq
  have hB₁_sub : ∀ u ∈ B₁, u ∈ H.bondCluster (fun e ↦ ω₁ e || ω₂ e) v := fun u hu ↦ by
    obtain ⟨u₀, hu₀, hr⟩ := hinv₁.reach_retained u hu
    have hu₀_eq : u₀ = v := Finset.mem_singleton.mp hu₀
    rw [hu₀_eq] at hr; rw [mem_bondCluster]
    refine Reachable.mono (H.bondOpenGraph_mono fun e ↦ ?_) hr
    simp only [decide_eq_true_eq, Bool.le_iff_imp]
    exact fun he ↦ twoStageBfs_retained_subset_union v M₁ ω₁ ω₂ t₁ he
  have hsub_union : ∀ t, t₁ ≤ t →
      ((bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t).S ∪
        (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t).Q.toFinset : Set V) ⊆
        ⋃ u ∈ B₁, H.bondCluster ω₁ u := by
    intro t ht; induction t with
    | zero =>
      have ht0 : t₁ = 0 := Nat.eq_zero_of_le_zero ht
      intro x hx; have hx' : x ∈ B₁ := by simpa [B₁, st₁, ht0] using hx
      exact Set.mem_biUnion hx' (H.self_mem_bondCluster ω₁ x)
    | succ t ih =>
      rcases eq_or_lt_of_le ht with heq | hlt
      · intro x hx; have hx' : x ∈ B₁ := by simpa [B₁, st₁, ← heq] using hx
        exact Set.mem_biUnion hx' (H.self_mem_bondCluster ω₁ x)
      · have ht_le : t₁ ≤ t := Nat.lt_succ_iff.mp hlt
        have hih := ih ht_le
        have hphase2 : M₁ ≤ (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t).S.card +
            (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t).Q.length :=
          ht1_eq.symm.trans_le
            (bfsTrace_SQ_card_mono {v} (twoStageAccept H M₁ ω₁ ω₂) ht_le)
        intro x hx
        have hx' : x ∈ (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) (t + 1)).S ∪
            (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) (t + 1)).Q.toFinset := by simpa using hx
        rw [bfsStep_SQ_union_subset {v} (twoStageAccept H M₁ ω₁ ω₂) t] at hx'
        obtain ⟨_, hred_t⟩ := bfsTrace_inv H {v} (twoStageAccept H M₁ ω₁ ω₂) t
        cases hQ_t : (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t).Q with
        | nil =>
          have hnone : nextBfsEdge H (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t) = none :=
            nextBfsEdge_nil H hQ_t
          rw [hnone] at hx'; exact hih (by simpa [Finset.coe_union] using hx')
        | cons u rest =>
          obtain ⟨w, hadj, hnext, _, _, _⟩ :=
            nextBfsEdge_eq_some_of_nonempty hQ_t (hred_t u rest hQ_t)
          rw [hnext] at hx'
          by_cases hacc : twoStageAccept H M₁ ω₁ ω₂
              (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t)
              ⟨s(u, w), H.mem_edgeSet.mpr hadj⟩ = true
          · simp only [hacc, ↓reduceIte, Finset.mem_insert] at hx'
            rcases hx' with hxw | hx_prev
            · have hω₁ : ω₁ ⟨s(u, w), H.mem_edgeSet.mpr hadj⟩ = true := by
                simpa [twoStageAccept, Nat.not_lt.mpr hphase2] using hacc
              have hu_mem : u ∈ ((bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t).S ∪
                  (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t).Q.toFinset : Set V) := by
                simp [hQ_t]
              obtain ⟨b, hbB, hbu⟩ := Set.mem_iUnion₂.mp (hih hu_mem)
              rw [hxw]; exact Set.mem_biUnion hbB (hbu.trans
                (show (H.bondOpenGraph ω₁).Adj u w from ⟨hadj, hω₁⟩).reachable)
            · exact hih (by simpa [Finset.coe_union] using hx_prev)
          · simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hx'
            exact hih (by simpa [Finset.coe_union] using hx')
  have hS_sub : (S_fin : Set V) ⊆
      ↑(B₁.biUnion fun u ↦ (Set.toFinite (H.bondCluster ω₁ u)).toFinset) := by
    intro x hx
    have hx' : x ∈ ((bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t_stop).S ∪
        (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t_stop).Q.toFinset : Set V) := by
      simpa [S_fin, twoStageBfsFinalS, twoStageBfsFinalState] using Or.inl hx
    obtain ⟨u, huB, hux⟩ := Set.mem_iUnion₂.mp (hsub_union t_stop ht1_spec.1 hx')
    simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, Set.Finite.mem_toFinset]
    exact ⟨u, huB, hux⟩
  calc
    S_fin.card ≤ (B₁.biUnion fun u ↦ (Set.toFinite (H.bondCluster ω₁ u)).toFinset).card :=
      Finset.card_le_card (Finset.coe_subset.mp hS_sub)
    _ ≤ ∑ u ∈ B₁, (Set.toFinite (H.bondCluster ω₁ u)).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ B₁, L := Finset.sum_le_sum fun u hu ↦ by
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]; exact hAv2 u (hB₁_sub u hu)
    _ = M₁ * L := by simp [hB₁_card]
    _ ≤ M₂ := hM₂

private lemma twoStageBfs_stopTime_and_count (v : V) (M₁ : ℕ) [Nonempty H.edgeSet]
    (ω₁ ω₂ : H.edgeSet → Bool) :
    (H.edgeFinset.filter fun e ↦
        (∃ x ∈ e, x ∈ twoStageBfsFinalS H v M₁ ω₁ ω₂) ∧
        (∃ y ∈ e, y ∉ twoStageBfsFinalS H v M₁ ω₁ ω₂)).card +
      ((twoStageBfsFinalS H v M₁ ω₁ ω₂).card - 1) ≤
      twoStageBfsStopTime H v M₁ ω₁ ω₂ ∧
    (Finset.univ.filter fun t : Fin (Fintype.card H.edgeSet) ↦
        t.1 < twoStageBfsStopTime H v M₁ ω₁ ω₂ ∧
        (extractBits2 (twoStageBfsPolicy H v M₁) (ω₁, ω₂)).1 t = true).card ≤
      (twoStageBfsFinalS H v M₁ ω₁ ω₂).card - 1 := by
  set S_fin := twoStageBfsFinalS H v M₁ ω₁ ω₂
  set t_stop := twoStageBfsStopTime H v M₁ ω₁ ω₂
  set R_fin := bfsRetainedTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t_stop
  have hinv := (bfsTrace_inv H {v} (twoStageAccept H M₁ ω₁ ω₂) t_stop).1
  have hQ := twoStageBfsStopTime_spec v M₁ ω₁ ω₂
  have hcard_R : R_fin.card = S_fin.card - 1 := by
    have hc := hinv.card_retained
    change R_fin.card = (twoStageBfsFinalState H v M₁ ω₁ ω₂).S.card +
      (twoStageBfsFinalState H v M₁ ω₁ ω₂).Q.length - ({v} : Finset V).card at hc
    rw [hQ] at hc; simpa [S_fin, twoStageBfsFinalS] using hc
  have hcard_stop : (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t_stop).queried.card = t_stop :=
    bfsTrace_queried_card_le_stop H {v} (twoStageAccept H M₁ ω₁ ω₂)
      (le_refl (twoStageBfsStopTime H v M₁ ω₁ ω₂))
  constructor
  · rw [card_cutEdges_eq_filter_edgeSet H S_fin]
    have hpart := Finset.card_sdiff_add_card_eq_card hinv.retained_sub
    rw [hcard_stop, hcard_R] at hpart; rw [← hpart]
    refine Nat.add_le_add_right (Finset.card_le_card fun e he ↦ ?_) _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨⟨x, hx_e, hx_S⟩, ⟨y, hy_e, hy_S⟩⟩
    have he_eq : (e : Sym2 V) = s(x, y) := by
      have hxy : x ≠ y := fun heq ↦ hy_S (heq ▸ hx_S)
      exact (Sym2.mem_and_mem_iff hxy).mp ⟨hx_e, hy_e⟩
    have hadj : H.Adj x y := by rw [← mem_edgeSet, ← he_eq]; exact e.2
    obtain ⟨hq, hnret⟩ := twoStageBfs_cut_queried_not_retained v M₁ ω₁ ω₂ hx_S hy_S hadj
    have hsub : (⟨s(x, y), H.mem_edgeSet.mpr hadj⟩ : H.edgeSet) = e := Subtype.ext he_eq.symm
    rw [hsub] at hq hnret
    exact Finset.mem_sdiff.mpr ⟨hq, hnret⟩
  · rw [← hcard_R]
    refine Finset.card_le_card_of_injOn (fun t ↦ querySeq2 (twoStageBfsPolicy H v M₁) (ω₁, ω₂) t)
      (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ querySeq2_injective _ _ h)
    rw [Finset.mem_coe, Finset.mem_filter] at ht
    rcases ht with ⟨_, ht_lt, hω₁⟩
    rw [extractBits2_fst_apply_eq] at hω₁
    have hQ_ne := genBfsStopTime_min H {v} (twoStageAccept H M₁ ω₁ ω₂) ht_lt
    obtain ⟨_, hred⟩ := bfsTrace_inv H {v} (twoStageAccept H M₁ ω₁ ω₂) t.1
    cases hQt : (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t.1).Q with
    | nil => exact False.elim (hQ_ne hQt)
    | cons u rest =>
      obtain ⟨w, hadj, hnext, _, _, _⟩ := nextBfsEdge_eq_some_of_nonempty hQt (hred u rest hQt)
      set e : H.edgeSet := ⟨s(u, w), H.mem_edgeSet.mpr hadj⟩
      have hq_eq : querySeq2 (twoStageBfsPolicy H v M₁) (ω₁, ω₂) t = e := by
        change simulateUntilUnasked H (askedSeq2 (twoStageBfsPolicy H v M₁) (ω₁, ω₂) t.1)
          (twoStageAccept H M₁ ω₁ ω₂) _ _ _ = e
        rw [askedSeq2_twoStage_eq v M₁ ω₁ ω₂ t.1 ht_lt.le]
        exact simulateUntilUnasked_bfsTrace_start H {v} (twoStageAccept H M₁ ω₁ ω₂) _ hnext
      dsimp only at hω₁ ⊢; rw [hq_eq] at hω₁ ⊢
      have hacc : twoStageAccept H M₁ ω₁ ω₂
          (bfsTrace H {v} (twoStageAccept H M₁ ω₁ ω₂) t.1) e = true := by simp [twoStageAccept, hω₁]
      exact Finset.mem_coe.mpr (bfsRetainedTrace_mono {v} (twoStageAccept H M₁ ω₁ ω₂) ht_lt
        (by simp [hnext, hacc]))

private lemma measureReal_twoStage_event_le_sum_prefix_ordered (p₁ p₂ : unitInterval)
    (v : V) {M₁ M₂ L : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : M₁ * L ≤ M₂) (M_cut : ℕ → ℕ)
    (hcut : ∀ k ∈ Finset.Icc M₁ M₂, ∀ S : Finset V, S.card = k →
      M_cut k ≤ (H.edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ S) ∧ (∃ y ∈ e, y ∉ S)).card) :
    ((H.bondMeasure p₁).prod (H.bondMeasure p₂)).real
        {z : (H.edgeSet → Bool) × (H.edgeSet → Bool) |
          M₁ ≤ (H.bondCluster (fun e ↦ z.1 e || z.2 e) v).ncard ∧
          ∀ u ∈ H.bondCluster (fun e ↦ z.1 e || z.2 e) v, (H.bondCluster z.1 u).ncard ≤ L} ≤
      ∑ k ∈ Finset.Icc M₁ M₂,
        if M_cut k + (k - 1) ≤ Fintype.card H.edgeSet then
          (bernoulliHomMeasure (Fin (M_cut k + (k - 1))) p₁).real
            {X | (Finset.univ.filter fun i ↦ X i = true).card ≤ k - 1}
        else 0 := by
  let A_v : Set ((H.edgeSet → Bool) × (H.edgeSet → Bool)) :=
    {z | M₁ ≤ (H.bondCluster (fun e ↦ z.1 e || z.2 e) v).ncard ∧
      ∀ u ∈ H.bondCluster (fun e ↦ z.1 e || z.2 e) v, (H.bondCluster z.1 u).ncard ≤ L}
  change ((H.bondMeasure p₁).prod (H.bondMeasure p₂)).real A_v ≤ _
  by_cases hE : Nonempty H.edgeSet
  · let policy := twoStageBfsPolicy H v M₁; let m := Fintype.card H.edgeSet
    have hm_pre : ((H.bondMeasure p₁).prod (H.bondMeasure p₂)).real A_v =
        ((bernoulliHomMeasure (Fin m) p₁).prod (bernoulliHomMeasure (Fin m) p₂)).real
          (runFromBits2 policy ⁻¹' A_v) := by
      have hm := (measurePreserving_runFromBits2 policy p₁ p₂).measurable
      rw [H.bondMeasure_def, H.bondMeasure_def,
        ← (measurePreserving_runFromBits2 policy p₁ p₂).map_eq,
        map_measureReal_apply hm (Set.Countable.measurableSet (Set.to_countable A_v))]
    let B : ℕ → Set ((Fin m → Bool) × (Fin m → Bool)) := fun k ↦
      if hk : M_cut k + (k - 1) ≤ m then
        {X : Fin m → Bool | (Finset.univ.filter fun i : Fin (M_cut k + (k - 1)) ↦
          X ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ = true).card ≤ k - 1} ×ˢ Set.univ
      else ∅
    have hsub : runFromBits2 policy ⁻¹' A_v ⊆ ⋃ k ∈ Finset.Icc M₁ M₂, B k := by
      intro Z hZ; rcases Z with ⟨X, Y⟩; simp only [Set.mem_preimage] at hZ
      set z := runFromBits2 policy (X, Y)
      obtain ⟨hk1, hk2⟩ := twoStageBfs_final_card_mem v hM₁ hM₂ hZ.1 hZ.2
      set k := (twoStageBfsFinalS H v M₁ z.1 z.2).card
      have hk_mem : k ∈ Finset.Icc M₁ M₂ := Finset.mem_Icc.mpr ⟨hk1, hk2⟩
      obtain ⟨hstop_ge, hcnt_le⟩ := twoStageBfs_stopTime_and_count v M₁ z.1 z.2
      have hcut_k := hcut k hk_mem (twoStageBfsFinalS H v M₁ z.1 z.2) rfl
      have hN_le_stop : M_cut k + (k - 1) ≤ twoStageBfsStopTime H v M₁ z.1 z.2 := by omega
      have hN_le_m : M_cut k + (k - 1) ≤ m :=
        hN_le_stop.trans (twoStageBfsStopTime_le v M₁ z.1 z.2)
      have hext : (extractBits2 policy z).1 = X :=
        congrArg Prod.fst (extractBits2_runFromBits2 policy (X, Y))
      rw [hext] at hcnt_le
      refine Set.mem_iUnion₂.mpr ⟨k, hk_mem, ?_⟩
      simp only [B, hN_le_m, ↓reduceDIte, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true]
      have hle_prefix : (Finset.univ.filter fun i : Fin (M_cut k + (k - 1)) ↦
          X ⟨i.1, Nat.lt_of_lt_of_le i.2 hN_le_m⟩ = true).card ≤
          (Finset.univ.filter fun t : Fin m ↦
            t.1 < twoStageBfsStopTime H v M₁ z.1 z.2 ∧ X t = true).card := by
        refine Finset.card_le_card_of_injOn
          (fun i : Fin (M_cut k + (k - 1)) ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hN_le_m⟩)
          (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨lt_of_lt_of_le i.2 hN_le_stop, hi⟩
      exact hle_prefix.trans hcnt_le
    rw [hm_pre]
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
    by_cases hk : M_cut k + (k - 1) ≤ m
    · simp only [B, hk, ↓reduceDIte]
      split_ifs
      · rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
        exact (measureReal_prefix_count_le p₁ hk (k - 1)).le
      · exact absurd hk (by assumption)
    · simp only [B, hk, ↓reduceDIte, measureReal_empty]
      split_ifs <;> first | exact measureReal_nonneg | exact le_rfl
  · rw [not_nonempty_iff] at hE
    have hcard0 : Fintype.card H.edgeSet = 0 := Fintype.card_eq_zero
    by_cases hcond : M₁ = 1 ∧ 0 < L
    · have hk_mem : 1 ∈ Finset.Icc M₁ M₂ :=
        Finset.mem_Icc.mpr ⟨hcond.1.le, le_trans (Nat.le_mul_of_pos_right 1 hcond.2)
          (hcond.1 ▸ hM₂)⟩
      have hcut1 : M_cut 1 = 0 := by
        have hc := hcut 1 hk_mem {v} (Finset.card_singleton v)
        have he0 : H.edgeFinset.card = 0 := by rw [edgeFinset_card, hcard0]
        have hle0 := hc.trans (Finset.card_filter_le _ _); omega
      have hN0 : M_cut 1 + (1 - 1) ≤ Fintype.card H.edgeSet := by omega
      have hterm1 : (if M_cut 1 + (1 - 1) ≤ Fintype.card H.edgeSet then
          (bernoulliHomMeasure (Fin (M_cut 1 + (1 - 1))) p₁).real
            {X | (Finset.univ.filter fun i ↦ X i = true).card ≤ 1 - 1} else 0) = 1 := by
        simp only [hN0, ↓reduceIte]
        have huniv : {X : Fin (M_cut 1 + (1 - 1)) → Bool |
            (Finset.univ.filter fun i ↦ X i = true).card ≤ 1 - 1} = Set.univ := by
          ext X; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          have hle1 :
              (Finset.univ.filter fun i : Fin (M_cut 1 + (1 - 1)) ↦ X i = true).card ≤ 0 := by
            have := Finset.card_filter_le (Finset.univ : Finset (Fin (M_cut 1 + (1 - 1))))
              (fun i ↦ X i = true)
            simp [hcut1]
          exact hle1.trans (Nat.zero_le _)
        rw [huniv]; simp
      have h1_le := Finset.single_le_sum (f := fun k ↦
          if M_cut k + (k - 1) ≤ Fintype.card H.edgeSet then
            (bernoulliHomMeasure (Fin (M_cut k + (k - 1))) p₁).real
              {X | (Finset.univ.filter fun i ↦ X i = true).card ≤ k - 1} else 0)
        (fun _ _ ↦ by split_ifs <;> first | exact measureReal_nonneg | exact le_rfl) hk_mem
      rw [hterm1] at h1_le
      exact measureReal_le_one.trans h1_le
    · have hA0 : A_v = ∅ := by
        ext ⟨ω₁, ω₂⟩
        simp only [A_v, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hle hfor
        have hsub : H.bondCluster (fun e ↦ ω₁ e || ω₂ e) v ⊆ {v} := fun u hu ↦ by
          obtain ⟨p⟩ := (mem_bondCluster _ _ _ _).mp hu
          cases p with
          | nil => rfl
          | cons hadj _ =>
            rcases (H.bondOpenGraph_adj _ _ _).mp hadj with ⟨hH, _⟩
            exact False.elim (hE.false ⟨_, H.mem_edgeSet.mpr hH⟩)
        have hnc := (Set.ncard_le_ncard hsub (Set.finite_singleton v)).trans_eq
          (Set.ncard_singleton v)
        have hM1_eq : M₁ = 1 := by omega
        have hL0 : L = 0 := by by_contra hLp; exact hcond ⟨hM1_eq, Nat.pos_of_ne_zero hLp⟩
        have hc1 := hfor v (H.self_mem_bondCluster _ v)
        have hpos : 0 < (H.bondCluster ω₁ v).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, H.self_mem_bondCluster ω₁ v⟩
        omega
      rw [hA0, measureReal_empty]
      exact Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> first | exact measureReal_nonneg | exact le_rfl

end Ordered

section Unordered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Two-stage BFS upper bound** (alternative two-stage BFS proof of `\label{l: uniqueness}`):
for `1 ≤ M₁`, `M₁ * L ≤ M₂`, and a cut-size lower bound `M_cut k` on `k ∈ [M₁, M₂]`, the product
percolation probability of `A_v` is bounded above by the sum over `k ∈ [M₁, M₂]` of the
binomial lower-tail probabilities `P(Bin(M_cut k + (k - 1), p₁) ≤ k - 1)`. -/
theorem measureReal_twoStage_event_le_sum_prefix
    (H : SimpleGraph V) [DecidableRel H.Adj] (p₁ p₂ : unitInterval)
    (v : V) {M₁ M₂ L : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : M₁ * L ≤ M₂) (M_cut : ℕ → ℕ)
    (hcut : ∀ k ∈ Finset.Icc M₁ M₂, ∀ S : Finset V, S.card = k →
      M_cut k ≤ (H.edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ S) ∧ (∃ y ∈ e, y ∉ S)).card) :
    ((H.bondMeasure p₁).prod (H.bondMeasure p₂)).real
        {z : (H.edgeSet → Bool) × (H.edgeSet → Bool) |
          M₁ ≤ (H.bondCluster (fun e ↦ z.1 e || z.2 e) v).ncard ∧
          ∀ u ∈ H.bondCluster (fun e ↦ z.1 e || z.2 e) v, (H.bondCluster z.1 u).ncard ≤ L} ≤
      ∑ k ∈ Finset.Icc M₁ M₂,
        if M_cut k + (k - 1) ≤ Fintype.card H.edgeSet then
          (bernoulliHomMeasure (Fin (M_cut k + (k - 1))) p₁).real
            {X | (Finset.univ.filter fun i ↦ X i = true).card ≤ k - 1}
        else 0 := by
  let instLO : LinearOrder V :=
    LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  refine @measureReal_twoStage_event_le_sum_prefix_ordered V _ instLO H _ p₁ p₂ v M₁ M₂ L hM₁ hM₂
    M_cut (fun k hk S hS ↦ ?_)
  convert hcut k hk S hS

end Unordered

end TwoStageBfs

end Papers.arxiv_2408_04599
