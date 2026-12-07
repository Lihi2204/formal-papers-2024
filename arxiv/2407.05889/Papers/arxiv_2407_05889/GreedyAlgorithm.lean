module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Pranshu Gupta,
   Domenico Mergoni Cecchelli, Olaf Parczyk, Amedeo Sgueglia, "Dirac's theorem for graphs of
   bounded bandwidth", arXiv:2407.05889v1, https://arxiv.org/abs/2407.05889v1, DOI:
   https://doi.org/10.37236/13474. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.SpanningSubdivision
public import Papers.arxiv_2407_05889.GreedyState

/-!
# Greedy Multi-Path Algorithm and Degree-Sequence Spanning Subdivisions

This module proves the crash-freeness and gap-filling invariants of the greedy multi-path
algorithm (Algorithm 1) under the left-umbrella property and specializes them to
graphs of bounded bandwidth satisfying the degree-sequence hypothesis (Theorem 5).

## Main declarations

* `Papers.arxiv_2407_05889.greedyStateSeq_no_crash_lt`,
  `Papers.arxiv_2407_05889.greedyRun_no_crash_lt`: no path crashes strictly left of `n - ℓ`
  (Claim 7).
* `Papers.arxiv_2407_05889.greedyRun_exists_right_gap`,
  `Papers.arxiv_2407_05889.greedyRun_visited_eq_univ`: unvisited vertices `< n - ℓ` have unvisited
  right neighbors, so `greedyRun G starts` visits `Fin n` (Claim 8).
* `Papers.arxiv_2407_05889.greedyRun_isRootedKTwoLSpanningSubdivision`: spanning
  `K_{2, ℓ}`-subdivision rooted at `0` and `n - 1` from `greedyRun`.
* `Papers.arxiv_2407_05889.isRootedKTwoLSpanningSubdivision_fin_of_degree_seq`,
  `Papers.arxiv_2407_05889.isRootedKTwoLSpanningSubdivision_of_degree_seq`: degree-sequence theorem
  for spanning `K_{2, ℓ}`-subdivisions (Theorem 5).
* `Papers.arxiv_2407_05889.greedyAlgorithm_no_crash_le`,
  `Papers.arxiv_2407_05889.greedyAlgorithm_gap_has_right_neighbor_gap`: degree-sequence
  specializations of Claim 7 and Claim 8.

## Source correspondence

Corresponds to Theorem 5 (lines 109--114) and Section 2 (Algorithm 1, Claim 7, Claim 8,
lines 254--370) of `main.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2407_05889

open SimpleGraph

/-! ### Helper Lemmas for Degree Accounting, Step Extraction, and Frozen Jumps -/

private lemma ncard_neighborSet_eq_left_add_right {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    (G.neighborSet i).ncard =
      {w : Fin n | w < i ∧ G.Adj w i}.ncard + {u : Fin n | i < u ∧ G.Adj i u}.ncard := by
  have hun : G.neighborSet i =
      {w : Fin n | w < i ∧ G.Adj w i} ∪ {u : Fin n | i < u ∧ G.Adj i u} := by
    ext u; simp only [mem_neighborSet, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hu; rcases lt_trichotomy u i with hlt | rfl | hgt
      · exact .inl ⟨hlt, hu.symm⟩
      · exact absurd rfl (G.ne_of_adj hu)
      · exact .inr ⟨hgt, hu⟩
    · exact fun h ↦ h.elim (fun h1 ↦ h1.2.symm) (fun h2 ↦ h2.2)
  have hdisj : Disjoint {w : Fin n | w < i ∧ G.Adj w i} {u : Fin n | i < u ∧ G.Adj i u} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd (lt_trans h1.1 h2.1) (lt_irrefl _)
  rw [hun, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

private lemma right_neighbors_card_ge {n ℓ : ℕ} {G K : SimpleGraph (Fin n)} (hGK : G ≤ K)
    {i : Fin n}
    (hloc : ({w : Fin n | w < i ∧ K.Adj w i}.ncard + ℓ ≤ (G.neighborSet i).ncard) ∨
      ((∀ u : Fin n, K.Adj i u → G.Adj i u) ∧ ℓ ≤ {u : Fin n | i < u ∧ K.Adj i u}.ncard)) :
    ℓ ≤ {u : Fin n | i < u ∧ G.Adj i u}.ncard := by
  rcases hloc with hA | ⟨hfull, hB⟩
  · have hsub : {w : Fin n | w < i ∧ G.Adj w i} ⊆ {w : Fin n | w < i ∧ K.Adj w i} :=
      fun _ hw ↦ ⟨hw.1, hGK hw.2⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [ncard_neighborSet_eq_left_add_right] at hA; omega
  · have hsub : {u : Fin n | i < u ∧ K.Adj i u} ⊆ {u : Fin n | i < u ∧ G.Adj i u} :=
      fun u hu ↦ ⟨hu.1, hfull u hu.2⟩
    exact hB.trans (Set.ncard_le_ncard hsub (Set.toFinite _))

private lemma contradiction_of_bad_left_set {n ℓ : ℕ} {G K : SimpleGraph (Fin n)} (hℓ : 1 ≤ ℓ)
    (hGK : G ≤ K) (hUmb : HasLeftUmbrella K) {i : Fin n}
    (hloc : ({w : Fin n | w < i ∧ K.Adj w i}.ncard + ℓ ≤ (G.neighborSet i).ncard) ∨
      ((∀ u : Fin n, K.Adj i u → G.Adj i u) ∧ ℓ ≤ {u : Fin n | i < u ∧ K.Adj i u}.ncard))
    {W : Finset (Fin n)}
    (hW_bound : {u : Fin n | i < u ∧ G.Adj i u}.ncard ≤ W.card + ℓ - 1)
    (hW_prop : ∀ w ∈ W, w < i ∧ ¬ G.Adj w i ∧ ∃ z : Fin n, i < z ∧ G.Adj w z) :
    False := by
  have hR_ge := right_neighbors_card_ge hGK hloc
  have hW_ge1 : 1 ≤ W.card := by omega
  have hWK : ∀ w ∈ W, w < i ∧ K.Adj w i := fun w hw ↦ by
    obtain ⟨hwi, _, z, hiz, hwz⟩ := hW_prop w hw; exact ⟨hwi, hUmb hwi hiz (hGK hwz)⟩
  rcases hloc with hA | ⟨hfull, _⟩
  · have hdisj : Disjoint (W : Set (Fin n)) {w : Fin n | w < i ∧ G.Adj w i} :=
      Set.disjoint_left.mpr fun w hw1 hw2 ↦ (hW_prop w hw1).2.1 hw2.2
    have hsub : (W : Set (Fin n)) ∪ {w : Fin n | w < i ∧ G.Adj w i} ⊆
        {w : Fin n | w < i ∧ K.Adj w i} :=
      fun w h ↦ h.elim (hWK w) (fun hw ↦ ⟨hw.1, hGK hw.2⟩)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_coe_finset] at hle
    rw [ncard_neighborSet_eq_left_add_right] at hA; omega
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp hW_ge1
    exact (hW_prop w hw).2.1 (hfull w (hWK w hw).2.symm).symm

private lemma greedyPick_eq_of_paths_ne {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {starts : Fin ℓ → Fin n} {t : ℕ} {q : Fin ℓ}
    (hne : (greedyStateSeq G starts (t + 1)).paths q ≠ (greedyStateSeq G starts t).paths q) :
    ∃ (hact : (greedyActive (greedyStateSeq G starts t)).Nonempty),
      greedyPick (greedyStateSeq G starts t) hact = q ∧
      (greedyStateSeq G starts t).crashed q = false ∧
      (∀ q' : Fin ℓ, (greedyStateSeq G starts t).crashed q' = false →
        greedyEnd G starts t q ≤ greedyEnd G starts t q') ∧
      ∃ z ∈ G.neighborSet (greedyEnd G starts t q),
        z ∉ greedyVisited (greedyStateSeq G starts t) ∧
        (∀ w ∈ G.neighborSet (greedyEnd G starts t q),
          w ∉ greedyVisited (greedyStateSeq G starts t) → z ≤ w) ∧
        (greedyStateSeq G starts (t + 1)).paths q = (greedyStateSeq G starts t).paths q ++ [z] ∧
        greedyEnd G starts (t + 1) q = z ∧
        (greedyStateSeq G starts (t + 1)).crashed = (greedyStateSeq G starts t).crashed ∧
        (∀ q' ≠ q, (greedyStateSeq G starts (t + 1)).paths q' =
          (greedyStateSeq G starts t).paths q') := by
  rw [greedyStateSeq_succ] at hne ⊢
  rcases greedyStep_cases G (greedyStateSeq G starts t) (greedyStateSeq_ne_nil G starts t) with
    ⟨_, hstep⟩ | ⟨hact, hcr, hle, ⟨z, hz_adj, hz_nmem, hz_min, hstep⟩ | ⟨_, hstep⟩⟩
  · exact absurd (congrArg (·.paths q) hstep) hne
  · have hpick : greedyPick (greedyStateSeq G starts t) hact = q := by
      by_contra hne_q; rw [hstep] at hne; exact hne (Function.update_of_ne (Ne.symm hne_q) _ _)
    have hupd : (greedyStep G (greedyStateSeq G starts t)).paths q =
        (greedyStateSeq G starts t).paths q ++ [z] := by
      rw [hstep, hpick]; exact Function.update_self _ _ _
    have hend : greedyEnd G starts (t + 1) q = z := by
      rw [greedyEnd_eq_iff, greedyStateSeq_succ, hupd]; simp
    have hgl : ((greedyStateSeq G starts t).paths (greedyPick _ hact)).getLast
        (greedyStateSeq_ne_nil G starts t _) = greedyEnd G starts t q := by
      rw [hpick, greedyEnd_def]
    rw [hgl] at hz_adj hz_min hle
    refine ⟨hact, hpick, hpick ▸ hcr, fun q' hq' ↦ ?_, z, hz_adj, hz_nmem, hz_min, hupd, hend,
      by rw [hstep], fun q' hq' ↦ by rw [hstep, hpick]; exact Function.update_of_ne hq' _ _⟩
    simpa only [← greedyEnd_def] using hle q' hq'
  · exact absurd (congrArg (·.paths q) hstep) hne

private lemma greedyPick_eq_of_crashed_step {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {starts : Fin ℓ → Fin n} {t : ℕ} {q : Fin ℓ}
    (h0 : (greedyStateSeq G starts t).crashed q = false)
    (h1 : (greedyStateSeq G starts (t + 1)).crashed q = true) :
    ∃ (hact : (greedyActive (greedyStateSeq G starts t)).Nonempty),
      greedyPick (greedyStateSeq G starts t) hact = q ∧
      (∀ q' : Fin ℓ, (greedyStateSeq G starts t).crashed q' = false →
        greedyEnd G starts t q ≤ greedyEnd G starts t q') ∧
      (∀ w ∈ G.neighborSet (greedyEnd G starts t q),
        w ∈ greedyVisited (greedyStateSeq G starts t)) ∧
      (greedyStateSeq G starts (t + 1)).paths = (greedyStateSeq G starts t).paths := by
  rw [greedyStateSeq_succ] at h1 ⊢
  rcases greedyStep_cases G (greedyStateSeq G starts t) (greedyStateSeq_ne_nil G starts t) with
    ⟨hall, _⟩ | ⟨hact, _, hle, ⟨_, _, _, _, hstep⟩ | ⟨hall, hstep⟩⟩
  · exact absurd (hall q) (by simp [h0])
  · rw [hstep, h0] at h1; cases h1
  · have hpick : greedyPick (greedyStateSeq G starts t) hact = q := by
      by_contra hne_q; rw [hstep] at h1; dsimp only at h1
      rw [Function.update_of_ne (Ne.symm hne_q), h0] at h1; cases h1
    have hgl : ((greedyStateSeq G starts t).paths (greedyPick _ hact)).getLast
        (greedyStateSeq_ne_nil G starts t _) = greedyEnd G starts t q := by
      rw [hpick, greedyEnd_def]
    rw [hgl] at hle hall
    exact ⟨hact, hpick, fun q' hq' ↦ by simpa only [← greedyEnd_def] using hle q' hq', hall,
      by rw [hstep]⟩

private lemma greedyStateSeq_no_crash_zero {n ℓ : ℕ} (G : SimpleGraph (Fin n))
    {starts : Fin ℓ → Fin n} (hℓ : 1 ≤ ℓ) (hinj : Function.Injective starts)
    (h0 : starts ⟨0, hℓ⟩ = ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩)
    (hdeg0 : ℓ ≤ (G.neighborSet ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩).ncard) (t : ℕ) (j : Fin ℓ) :
    (greedyStateSeq G starts t).crashed j = true →
      greedyEnd G starts t j ≠ ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩ := by
  let z0 : Fin n := ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩; let j0 : Fin ℓ := ⟨0, hℓ⟩
  intro hcr heq
  have pick_zero : ∀ hact : (greedyActive (greedyStateSeq G starts 0)).Nonempty,
      (∀ q, (greedyStateSeq G starts 0).crashed q = false →
        ((greedyStateSeq G starts 0).paths (greedyPick _ hact)).getLast
          (greedyStateSeq_ne_nil G starts 0 _) ≤
          ((greedyStateSeq G starts 0).paths q).getLast (greedyStateSeq_ne_nil G starts 0 _)) →
      greedyPick (greedyStateSeq G starts 0) hact = j0 := fun _ hle ↦ by
    have h1 := hle j0 (by simp)
    simp only [greedyStateSeq_zero, greedyInit_paths, List.getLast_singleton] at h1
    rw [show starts j0 = z0 from h0] at h1
    exact hinj ((Fin.ext (Nat.eq_zero_of_le_zero h1)).trans h0.symm)
  rcases greedyStep_cases G (greedyStateSeq G starts 0) (greedyStateSeq_ne_nil G starts 0) with
    ⟨hall, _⟩ | ⟨hact', _, hle', ⟨v', hv', _, _, hstep1⟩ | ⟨hall, _⟩⟩
  · have := hall j0; simp at this
  · have hpick0 := pick_zero hact' hle'
    have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hcr; simp at hcr
    have hupd1 : (greedyStateSeq G starts 1).paths j0 = [z0, v'] := by
      rw [greedyStateSeq_succ, hstep1, hpick0]; simp [j0, h0, z0]
    have hj_eq : j = j0 := by
      by_contra hne
      have hz0_j : z0 ∈ (greedyStateSeq G starts t).paths j := by
        change ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩ ∈ (greedyStateSeq G starts t).paths j
        rw [← heq]; exact greedyEnd_mem G starts t j
      exact greedyStateSeq_disjoint G hinj t hne hz0_j
        ((greedyStateSeq_prefix G starts ht_pos j0).subset (by rw [hupd1]; simp))
    subst hj_eq; rw [greedyEnd_eq_iff] at heq
    obtain ⟨r, hr⟩ := greedyStateSeq_prefix G starts ht_pos j0
    have hnodup := greedyStateSeq_nodup G hinj t j0; rw [← hr, hupd1] at hnodup heq
    have hne_z0 : v' ≠ z0 := fun heq_v ↦ by
      rw [hpick0] at hv'
      simp only [greedyStateSeq_zero, greedyInit_paths, List.getLast_singleton] at hv'
      rw [show starts j0 = z0 from h0] at hv'; exact G.ne_of_adj hv' heq_v.symm
    cases r with
    | nil =>
      simp only [List.append_nil, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some_inj] at heq; exact hne_z0 heq
    | cons y r' =>
      rw [List.cons_append, List.cons_append, List.nil_append, List.getLast?_cons_cons] at heq
      rw [List.cons_append, List.cons_append, List.nil_append, List.nodup_cons] at hnodup
      exact hnodup.1 (List.mem_of_getLast? heq)
  · have hpick0 := pick_zero hact' hle'
    rw [hpick0] at hall
    simp only [greedyStateSeq_zero, greedyInit_paths, List.getLast_singleton] at hall
    rw [show starts j0 = z0 from h0] at hall
    have hvis_card : (greedyVisited (greedyInit starts) : Set (Fin n)).ncard ≤ ℓ := by
      have hun : greedyVisited (greedyInit starts) = Finset.univ.image starts := by
        ext x; simp only [mem_greedyVisited_iff, greedyInit_paths, List.mem_singleton,
          Finset.mem_image, Finset.mem_univ, true_and]
        exact exists_congr fun _ ↦ eq_comm
      rw [Set.ncard_coe_finset, hun]; exact Finset.card_image_le.trans (by simp)
    have hssub : G.neighborSet z0 ⊂ (greedyVisited (greedyInit starts) : Set (Fin n)) :=
      ⟨fun w hw ↦ Finset.mem_coe.mpr (hall w hw), fun hsub ↦ G.loopless.irrefl z0
        (hsub (Finset.mem_coe.mpr ((mem_greedyVisited_iff _ _).mpr ⟨j0, by simp [j0, h0, z0]⟩)))⟩
    have hlt := Set.ncard_lt_ncard hssub (Set.toFinite _); dsimp [z0] at hlt; omega

private lemma exists_min_crash_lt {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    (hbad : ∃ t : ℕ, ∃ j : Fin ℓ, (greedyStateSeq G starts t).crashed j = true ∧
      (greedyEnd G starts t j).val < n - ℓ) :
    ∃ (v_i : Fin n) (t₀ : ℕ) (j_c : Fin ℓ),
      v_i.val < n - ℓ ∧
      (∀ t : ℕ, ∀ j : Fin ℓ, (greedyStateSeq G starts t).crashed j = true →
        v_i ≤ greedyEnd G starts t j) ∧
      (∀ t ≤ t₀, ∀ j : Fin ℓ, (greedyStateSeq G starts t).crashed j = true →
        greedyEnd G starts t j ≠ v_i) ∧
      (greedyStateSeq G starts t₀).crashed j_c = false ∧
      (greedyStateSeq G starts (t₀ + 1)).crashed j_c = true ∧
      greedyEnd G starts t₀ j_c = v_i ∧
      (∀ v' ∈ G.neighborSet v_i, v' ∈ greedyVisited (greedyStateSeq G starts t₀)) := by
  classical
  let badVerts : Finset (Fin n) := Finset.univ.filter fun v ↦
    v.val < n - ℓ ∧ ∃ t j, (greedyStateSeq G starts t).crashed j = true ∧ greedyEnd G starts t j = v
  have hne : badVerts.Nonempty := by
    rcases hbad with ⟨t, j, hcr, hlt⟩
    exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, t, j, hcr, rfl⟩⟩
  let v_i := badVerts.min' hne; have hv_mem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
  have hmin : ∀ t j, (greedyStateSeq G starts t).crashed j = true → v_i ≤ greedyEnd G starts t j :=
    fun t j hcr ↦ by
      by_contra hlt
      exact absurd (Finset.min'_le badVerts _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_trans (lt_of_not_ge hlt) hv_mem.2.1, t, j, hcr, rfl⟩)) (not_le_of_gt (lt_of_not_ge hlt))
  have hex_t := hv_mem.2.2; let tc := Nat.find hex_t
  have htc_spec : ∃ j, (greedyStateSeq G starts tc).crashed j = true ∧
      greedyEnd G starts tc j = v_i := Nat.find_spec hex_t
  have htc_pos : 0 < tc := Nat.pos_of_ne_zero fun h ↦ by
    rw [h] at htc_spec; rcases htc_spec with ⟨j, hcr, _⟩; simp at hcr
  let t₀ := tc - 1; have htc_eq : tc = t₀ + 1 := (Nat.sub_add_cancel htc_pos).symm
  rw [htc_eq] at htc_spec; rcases htc_spec with ⟨j_c, hcr_c, heq_c⟩
  have hno_earlier : ∀ t ≤ t₀, ∀ j, (greedyStateSeq G starts t).crashed j = true →
      greedyEnd G starts t j ≠ v_i := fun t ht j hcr hj_eq ↦
    Nat.find_min hex_t (by omega) ⟨j, hcr, hj_eq⟩
  have hcr_t0 : (greedyStateSeq G starts t₀).crashed j_c = false :=
    Bool.eq_false_iff.mpr fun htrue ↦ hno_earlier t₀ le_rfl j_c htrue
      ((greedyEnd_congr_paths
        (greedyStateSeq_paths_eq_of_crashed G starts (Nat.le_succ t₀) htrue)).symm.trans heq_c)
  obtain ⟨_, _, _, hall, hp_eq⟩ := greedyPick_eq_of_crashed_step hcr_t0 hcr_c
  rw [greedyEnd_congr_paths (congrFun hp_eq j_c)] at heq_c
  exact ⟨v_i, t₀, j_c, hv_mem.2.1, hmin, hno_earlier, hcr_t0, hcr_c, heq_c,
    by simpa only [heq_c] using hall⟩

private lemma neighborSet_subset_greedyVisited_of_crashed {n ℓ : ℕ} (G : SimpleGraph (Fin n))
    (starts : Fin ℓ → Fin n) {T : ℕ} {q : Fin ℓ} {u : Fin n}
    (hcr : (greedyStateSeq G starts T).crashed q = true) (hend : greedyEnd G starts T q = u) :
    ∀ x ∈ G.neighborSet u, x ∈ greedyVisited (greedyStateSeq G starts T) := by
  classical
  have hex : ∃ t ≤ T, (greedyStateSeq G starts t).crashed q = true := ⟨T, le_rfl, hcr⟩
  let tc := Nat.find hex
  have htc_spec : tc ≤ T ∧ (greedyStateSeq G starts tc).crashed q = true := Nat.find_spec hex
  have htc_pos : 0 < tc := Nat.pos_of_ne_zero fun h ↦ by
    have hc0 := htc_spec.2; rw [h] at hc0; simp at hc0
  let t₀ := tc - 1; have htc_eq : tc = t₀ + 1 := (Nat.sub_add_cancel htc_pos).symm
  have hcr0 : (greedyStateSeq G starts t₀).crashed q = false :=
    Bool.eq_false_iff.mpr fun h ↦ Nat.find_min hex (by omega) ⟨by omega, h⟩
  obtain ⟨_, _, _, hall, hp_eq⟩ := greedyPick_eq_of_crashed_step hcr0 (htc_eq ▸ htc_spec.2)
  have hpT := greedyStateSeq_paths_eq_of_crashed G starts htc_spec.1 htc_spec.2
  have hend0 : greedyEnd G starts t₀ q = u := by
    rw [greedyEnd_congr_paths (congrFun hp_eq q).symm, ← htc_eq,
      greedyEnd_congr_paths hpT.symm]; exact hend
  exact fun x hx ↦ greedyVisited_mono_of_le G starts (by omega : t₀ ≤ T) (hall x (hend0.symm ▸ hx))

private lemma greedy_jump_edge_prop {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    {v_i : Fin n} {q : Fin ℓ} {tw : ℕ} (hlt : greedyEnd G starts tw q < v_i)
    (hupd : (greedyStateSeq G starts (tw + 1)).paths q =
      (greedyStateSeq G starts tw).paths q ++ [greedyEnd G starts (tw + 1) q])
    (hle : v_i ≤ greedyEnd G starts (tw + 1) q)
    (hnmem_tw : v_i ∉ greedyVisited (greedyStateSeq G starts tw))
    (hnmem_next : v_i ∉ greedyVisited (greedyStateSeq G starts (tw + 1))) :
    greedyEnd G starts tw q < v_i ∧ ¬ G.Adj (greedyEnd G starts tw q) v_i ∧
      ∃ z : Fin n, v_i < z ∧ G.Adj (greedyEnd G starts tw q) z := by
  have hne_p : (greedyStateSeq G starts (tw + 1)).paths q ≠
      (greedyStateSeq G starts tw).paths q := fun h ↦ by
    have := congrArg List.length h; rw [hupd] at this; simp at this
  obtain ⟨_, _, _, _, z, hz_adj, _, hz_min, _, hend, _, _⟩ := greedyPick_eq_of_paths_ne hne_p
  have hlt_z : v_i < z := lt_of_le_of_ne (hend ▸ hle) fun h ↦
    hnmem_next ((mem_greedyVisited_iff _ _).mpr
      ⟨q, by rw [h, ← hend]; exact greedyEnd_mem G starts (tw + 1) q⟩)
  exact ⟨hlt, fun hadj ↦ absurd (lt_of_le_of_lt (hz_min v_i hadj hnmem_tw) hlt_z) (lt_irrefl _),
    z, hlt_z, hz_adj⟩

private lemma greedy_frozen_exit_inj {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    {v_i : Fin n} {t₁ t₂ tw₁ tw₂ : ℕ} {q₁ q₂ : Fin ℓ} {u₁ u₂ : Fin n} (hne_u : u₁ ≠ u₂)
    (hstep1 : (greedyStateSeq G starts (t₁ + 1)).paths q₁ ≠ (greedyStateSeq G starts t₁).paths q₁)
    (hstep2 : (greedyStateSeq G starts (t₂ + 1)).paths q₂ ≠ (greedyStateSeq G starts t₂).paths q₂)
    (hend1 : greedyEnd G starts t₁ q₁ = u₁) (hend2 : greedyEnd G starts t₂ q₂ = u₂)
    (hgt1 : v_i < u₁) (hgt2 : v_i < u₂) (htw1_le : t₁ + 1 ≤ tw₁) (htw2_le : t₂ + 1 ≤ tw₂)
    (hupdw1 : (greedyStateSeq G starts (tw₁ + 1)).paths q₁ =
      (greedyStateSeq G starts tw₁).paths q₁ ++ [greedyEnd G starts (tw₁ + 1) q₁])
    (hupdw2 : (greedyStateSeq G starts (tw₂ + 1)).paths q₂ =
      (greedyStateSeq G starts tw₂).paths q₂ ++ [greedyEnd G starts (tw₂ + 1) q₂])
    (hnmem1 : greedyEnd G starts (t₁ + 1) q₁ ∉ greedyVisited (greedyStateSeq G starts t₁))
    (hnmem2 : greedyEnd G starts (t₂ + 1) q₂ ∉ greedyVisited (greedyStateSeq G starts t₂))
    (hfr1 : ∀ s, t₁ + 1 ≤ s → s ≤ tw₁ → greedyEnd G starts s q₁ < v_i ∧
      ∀ q' ≠ q₁,
        (greedyStateSeq G starts s).paths q' = (greedyStateSeq G starts (t₁ + 1)).paths q')
    (hfr2 : ∀ s, t₂ + 1 ≤ s → s ≤ tw₂ → greedyEnd G starts s q₂ < v_i ∧
      ∀ q' ≠ q₂,
        (greedyStateSeq G starts s).paths q' = (greedyStateSeq G starts (t₂ + 1)).paths q') :
    greedyEnd G starts tw₁ q₁ ≠ greedyEnd G starts tw₂ q₂ := by
  have hne_t : t₁ ≠ t₂ := fun ht_eq ↦ by
    subst ht_eq
    obtain ⟨hact1, hpick1, _⟩ := greedyPick_eq_of_paths_ne hstep1
    obtain ⟨hact2, hpick2, _⟩ := greedyPick_eq_of_paths_ne hstep2
    have hq : q₁ = q₂ :=
      hpick1.symm.trans ((congrArg (greedyPick _) (Subsingleton.elim hact1 hact2)).trans hpick2)
    subst hq; exact hne_u (hend1.symm.trans hend2)
  have horder : ∀ (ta tb twa twb : ℕ) (qa qb : Fin ℓ) (ub : Fin n), ta < tb →
      (greedyStateSeq G starts (tb + 1)).paths qb ≠ (greedyStateSeq G starts tb).paths qb →
      greedyEnd G starts tb qb = ub → v_i < ub → ta + 1 ≤ twa → tb + 1 ≤ twb →
      (greedyStateSeq G starts (twa + 1)).paths qa =
        (greedyStateSeq G starts twa).paths qa ++ [greedyEnd G starts (twa + 1) qa] →
      greedyEnd G starts (tb + 1) qb ∉ greedyVisited (greedyStateSeq G starts tb) →
      (∀ s, ta + 1 ≤ s → s ≤ twa → greedyEnd G starts s qa < v_i ∧ ∀ q' ≠ qa,
        (greedyStateSeq G starts s).paths q' = (greedyStateSeq G starts (ta + 1)).paths q') →
      greedyEnd G starts twa qa ≠ greedyEnd G starts twb qb := by
    intro ta tb twa twb qa qb ub hlt hsb hendb hgtb hwa hwb hupda hnmb hfra
    have htw_lt : twa < tb := by
      by_contra hle; push Not at hle
      by_cases hq_eq : qa = qb
      · subst hq_eq; have hlt_v := (hfra tb (by omega) hle).1; rw [hendb] at hlt_v
        exact absurd (lt_trans hgtb hlt_v) (lt_irrefl _)
      · rcases eq_or_lt_of_le hle with htw_eq | hlt_tb
        · have hne_wa : (greedyStateSeq G starts (twa + 1)).paths qa ≠
              (greedyStateSeq G starts twa).paths qa := fun h ↦ by
            have := congrArg List.length h; rw [hupda] at this; simp at this
          obtain ⟨hact_a, hpick_a, _⟩ := greedyPick_eq_of_paths_ne hne_wa
          obtain ⟨hact_b, hpick_b, _⟩ := greedyPick_eq_of_paths_ne (htw_eq ▸ hsb)
          exact hq_eq (hpick_a.symm.trans ((congrArg (greedyPick _) (Subsingleton.elim hact_a
            (htw_eq ▸ hact_b))).trans (htw_eq ▸ hpick_b)))
        · exact hsb (((hfra (tb + 1) (by omega) hlt_tb).2 qb (Ne.symm hq_eq)).trans
            ((hfra tb (by omega) (Nat.le_of_lt hlt_tb)).2 qb (Ne.symm hq_eq)).symm)
    have hmem_tb := greedyVisited_mono_of_le G starts (Nat.le_of_lt htw_lt)
      ((mem_greedyVisited_iff _ _).mpr ⟨qa, greedyEnd_mem G starts twa qa⟩)
    exact fun h ↦ greedyStep_frozen_not_mem G starts hwb hnmb (h ▸ hmem_tb)
  rcases lt_or_gt_of_ne hne_t with hlt | hgt
  · exact horder t₁ t₂ tw₁ tw₂ q₁ q₂ u₂ hlt hstep2 hend2 hgt2 htw1_le htw2_le hupdw1 hnmem2 hfr1
  · exact (horder t₂ t₁ tw₂ tw₁ q₂ q₁ u₁ hgt hstep1 hend1 hgt1 htw2_le htw1_le hupdw2 hnmem1
      hfr2).symm

private lemma backward_frozen_exit {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    {v_i u : Fin n} {T : ℕ}
    (hnocrash : ∀ t ≤ T, ∀ j, (greedyStateSeq G starts t).crashed j = true →
      v_i ≤ greedyEnd G starts t j)
    (hvu : v_i < u) (hadj : G.Adj u v_i) {t_u : ℕ} {q_u : Fin ℓ} (ht_le : t_u + 1 ≤ T)
    (hend : greedyEnd G starts t_u q_u = u)
    (hne : (greedyStateSeq G starts (t_u + 1)).paths q_u ≠ (greedyStateSeq G starts t_u).paths q_u)
    (hnmem0 : v_i ∉ greedyVisited (greedyStateSeq G starts t_u))
    (hnmem1 : v_i ∉ greedyVisited (greedyStateSeq G starts (t_u + 1)))
    (hT : (greedyStateSeq G starts T).crashed q_u = true ∨ v_i ≤ greedyEnd G starts T q_u) :
    ∃ t_w : ℕ, t_u + 1 ≤ t_w ∧ t_w < T ∧ greedyEnd G starts t_w q_u < v_i ∧
      (greedyStateSeq G starts (t_w + 1)).paths q_u =
        (greedyStateSeq G starts t_w).paths q_u ++ [greedyEnd G starts (t_w + 1) q_u] ∧
      v_i ≤ greedyEnd G starts (t_w + 1) q_u ∧
      greedyEnd G starts (t_u + 1) q_u ∉ greedyVisited (greedyStateSeq G starts t_u) ∧
      (∀ s, t_u + 1 ≤ s → s ≤ t_w → greedyEnd G starts s q_u < v_i ∧
        ∀ q' ≠ q_u, (greedyStateSeq G starts s).paths q' =
          (greedyStateSeq G starts (t_u + 1)).paths q') := by
  obtain ⟨_, _, hcr, hmin, uhat, _, huhat_nmem, huhat_min, _, huhat_eq, hcr_eq, hoth⟩ :=
    greedyPick_eq_of_paths_ne hne
  have huhat_lt : greedyEnd G starts (t_u + 1) q_u < v_i := by
    rw [huhat_eq]; exact lt_of_le_of_ne (huhat_min v_i (hend ▸ hadj) hnmem0) fun h ↦
      hnmem1 ((mem_greedyVisited_iff _ _).mpr
        ⟨q_u, by rw [← h, ← huhat_eq]; exact greedyEnd_mem G starts (t_u + 1) q_u⟩)
  have hoth_next : ∀ q' ≠ q_u, (greedyStateSeq G starts (t_u + 1)).crashed q' = false →
      v_i < greedyEnd G starts (t_u + 1) q' := fun q' hq' hcrq' ↦ by
    rw [hcr_eq] at hcrq'; rw [greedyEnd_congr_paths (hoth q' hq')]
    exact lt_of_lt_of_le (hend ▸ hvu) (hmin q' hcrq')
  obtain ⟨t_w, htw1, htw2, htw3, htw4, htw5, htw6⟩ :=
    greedyStep_frozen G starts hnocrash ht_le (by rw [hcr_eq]; exact hcr) huhat_lt hoth_next hT
  exact ⟨t_w, htw1, htw2, htw3, htw4, htw5, huhat_eq ▸ huhat_nmem,
    fun s hs1 hs2 ↦ ⟨(htw6 s hs1 hs2).2.1, (htw6 s hs1 hs2).2.2⟩⟩

private lemma greedy_frozen_inj_and_prop {n ℓ : ℕ} (G : SimpleGraph (Fin n))
    (starts : Fin ℓ → Fin n) {v_i : Fin n} {S : Finset (Fin n)} {T' : ℕ}
    (hvi_nmem : ∀ t ≤ T', v_i ∉ greedyVisited (greedyStateSeq G starts t))
    {t_u : Fin n → ℕ} {q_u : Fin n → Fin ℓ} {t_w : Fin n → ℕ}
    (hS : ∀ u ∈ S, v_i < u ∧ t_u u + 1 ≤ t_w u ∧ t_w u < T' ∧
      greedyEnd G starts (t_u u) (q_u u) = u ∧
      (greedyStateSeq G starts (t_u u + 1)).paths (q_u u) ≠
        (greedyStateSeq G starts (t_u u)).paths (q_u u) ∧
      greedyEnd G starts (t_u u + 1) (q_u u) ∉ greedyVisited (greedyStateSeq G starts (t_u u)) ∧
      greedyEnd G starts (t_w u) (q_u u) < v_i ∧
      (greedyStateSeq G starts (t_w u + 1)).paths (q_u u) =
        (greedyStateSeq G starts (t_w u)).paths (q_u u) ++
          [greedyEnd G starts (t_w u + 1) (q_u u)] ∧
      v_i ≤ greedyEnd G starts (t_w u + 1) (q_u u) ∧
      (∀ s, t_u u + 1 ≤ s → s ≤ t_w u → greedyEnd G starts s (q_u u) < v_i ∧
        ∀ q' ≠ q_u u, (greedyStateSeq G starts s).paths q' =
          (greedyStateSeq G starts (t_u u + 1)).paths q')) :
    (∀ u ∈ S, greedyEnd G starts (t_w u) (q_u u) < v_i ∧
      ¬ G.Adj (greedyEnd G starts (t_w u) (q_u u)) v_i ∧
      ∃ z : Fin n, v_i < z ∧ G.Adj (greedyEnd G starts (t_w u) (q_u u)) z) ∧
    Set.InjOn (fun u ↦ greedyEnd G starts (t_w u) (q_u u)) S := by
  refine ⟨fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ heq ↦ ?_⟩
  · obtain ⟨_, _, htw2, _, _, _, hlt_w, hupd_w, hle_w, _⟩ := hS u hu
    exact greedy_jump_edge_prop G starts hlt_w hupd_w hle_w
      (hvi_nmem _ (by omega)) (hvi_nmem _ htw2)
  · by_contra hne_u
    obtain ⟨hvu1, htw1_1, _, hend1, hne1, hnmem1, _, hupd1, _, hfr1⟩ := hS u₁ hu₁
    obtain ⟨hvu2, htw1_2, _, hend2, hne2, hnmem2, _, hupd2, _, hfr2⟩ := hS u₂ hu₂
    exact greedy_frozen_exit_inj G starts hne_u hne1 hne2 hend1 hend2 hvu1 hvu2
      htw1_1 htw1_2 hupd1 hupd2 hnmem1 hnmem2 hfr1 hfr2 heq

private lemma greedy_first_entry_jc_props {n ℓ : ℕ} (G : SimpleGraph (Fin n))
    (starts : Fin ℓ → Fin n) (hinj : Function.Injective starts) {v_i : Fin n} {t₀ t_v : ℕ}
    {j_c : Fin ℓ} (hcr_t0 : (greedyStateSeq G starts t₀).crashed j_c = false)
    (heq_c : greedyEnd G starts t₀ j_c = v_i) (htv_lt : t_v < t₀)
    (htv_nmem : v_i ∉ greedyVisited (greedyStateSeq G starts t_v))
    (htv_mem : v_i ∈ greedyVisited (greedyStateSeq G starts (t_v + 1))) :
    (greedyStateSeq G starts (t_v + 1)).paths j_c =
      (greedyStateSeq G starts t_v).paths j_c ++ [v_i] ∧
    (∀ hact : (greedyActive (greedyStateSeq G starts t_v)).Nonempty,
      greedyPick (greedyStateSeq G starts t_v) hact = j_c) ∧
    (∀ t, t_v + 1 ≤ t → t ≤ t₀ → greedyEnd G starts t j_c = v_i) ∧
    (∀ t < t₀, ∀ hact : (greedyActive (greedyStateSeq G starts t)).Nonempty,
      v_i < greedyEnd G starts t (greedyPick _ hact) → t ≤ t_v) := by
  have htv_eq_jc : (greedyStateSeq G starts (t_v + 1)).paths j_c =
      (greedyStateSeq G starts t_v).paths j_c ++ [v_i] := by
    rcases greedyStep_cases G (greedyStateSeq G starts t_v)
        (greedyStateSeq_ne_nil G starts t_v) with
      ⟨_, hstep_v⟩ | ⟨hact_v, _, _, ⟨v', _, _, _, hstep_v⟩ | ⟨_, hstep_v⟩⟩
    · rw [greedyStateSeq_succ, hstep_v] at htv_mem; exact absurd htv_mem htv_nmem
    · have hv'_eq : v' = v_i := by
        rw [greedyStateSeq_succ, hstep_v, mem_greedyVisited_iff] at htv_mem
        rcases htv_mem with ⟨q, hq⟩; dsimp only at hq
        by_cases hqp : q = greedyPick _ hact_v
        · subst hqp; rw [Function.update_self, List.mem_append, List.mem_singleton] at hq
          exact hq.elim
            (fun h ↦ False.elim (htv_nmem ((mem_greedyVisited_iff _ _).mpr ⟨_, h⟩))) Eq.symm
        · rw [Function.update_of_ne hqp] at hq
          exact False.elim (htv_nmem ((mem_greedyVisited_iff _ _).mpr ⟨q, hq⟩))
      have hjc_eq : j_c = greedyPick _ hact_v := by
        by_contra hne
        have hmem_jc : v_i ∈ (greedyStateSeq G starts (t_v + 1)).paths (greedyPick _ hact_v) := by
          rw [greedyStateSeq_succ, hstep_v]; dsimp only; rw [Function.update_self, hv'_eq]; simp
        exact greedyStateSeq_disjoint G hinj t₀ hne (heq_c ▸ greedyEnd_mem G starts t₀ j_c)
          ((greedyStateSeq_prefix G starts htv_lt _).subset hmem_jc)
      rw [greedyStateSeq_succ, hstep_v]; dsimp only; rw [← hjc_eq, Function.update_self, hv'_eq]
    · exfalso
      have hvis_eq : greedyVisited (greedyStateSeq G starts (t_v + 1)) =
          greedyVisited (greedyStateSeq G starts t_v) := by
        rw [greedyStateSeq_succ, hstep_v]; ext x; simp only [mem_greedyVisited_iff]
      rw [hvis_eq] at htv_mem; exact htv_nmem htv_mem
  have htv_ne : (greedyStateSeq G starts (t_v + 1)).paths j_c ≠
      (greedyStateSeq G starts t_v).paths j_c := fun h ↦ by
    have := congrArg List.length h; rw [htv_eq_jc] at this; simp at this
  have htv_pick : ∀ hact : (greedyActive (greedyStateSeq G starts t_v)).Nonempty,
      greedyPick (greedyStateSeq G starts t_v) hact = j_c := fun hact ↦ by
    obtain ⟨hact', hpick', _⟩ := greedyPick_eq_of_paths_ne htv_ne
    exact (congrArg (greedyPick _) (Subsingleton.elim hact hact')).trans hpick'
  have hjc_last_ge : ∀ t, t_v + 1 ≤ t → t ≤ t₀ → greedyEnd G starts t j_c = v_i := fun t ht1 ht2 ↦
    (path_eq_of_mem_of_getLast G hinj ht2
      ((greedyStateSeq_prefix G starts ht1 j_c).subset (by rw [htv_eq_jc]; simp)) heq_c).1
  have hpick_gt_le_tv : ∀ t < t₀, ∀ hact : (greedyActive (greedyStateSeq G starts t)).Nonempty,
      v_i < greedyEnd G starts t (greedyPick _ hact) → t ≤ t_v := fun t ht0 hact hgt ↦ by
    by_contra hlt_not
    have hcr_jc : (greedyStateSeq G starts t).crashed j_c = false :=
      Bool.eq_false_iff.mpr fun h ↦ by
        have := greedyStateSeq_crashed_mono G starts (Nat.le_of_lt ht0) h; simp [hcr_t0] at this
    rcases greedyStep_cases G (greedyStateSeq G starts t) (greedyStateSeq_ne_nil G starts t) with
      ⟨hall, _⟩ | ⟨_, _, hle_t, _⟩
    · exact absurd (hall j_c) (by simp [hcr_jc])
    · have hle_jc := hle_t j_c hcr_jc; simp only [← greedyEnd_def] at hle_jc
      rw [hjc_last_ge t (by omega) (Nat.le_of_lt ht0)] at hle_jc
      exact absurd (lt_of_lt_of_le hgt hle_jc) (lt_irrefl _)
  exact ⟨htv_eq_jc, htv_pick, hjc_last_ge, hpick_gt_le_tv⟩

private lemma greedy_first_jump_w0 {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    (hℓ : 1 ≤ ℓ) (h0 : starts ⟨0, hℓ⟩ = ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩) {v_i : Fin n}
    (hv_ne0 : v_i ≠ ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩) {t₀ t_v t_first : ℕ}
    (hmin : ∀ t : ℕ, ∀ j : Fin ℓ, (greedyStateSeq G starts t).crashed j = true →
      v_i ≤ greedyEnd G starts t j)
    (hno_earlier : ∀ t ≤ t₀, ∀ j : Fin ℓ, (greedyStateSeq G starts t).crashed j = true →
      greedyEnd G starts t j ≠ v_i)
    (hvi_nmem_le : ∀ t ≤ t_v, v_i ∉ greedyVisited (greedyStateSeq G starts t))
    (hpick_gt_le_tv : ∀ t < t₀, ∀ hact : (greedyActive (greedyStateSeq G starts t)).Nonempty,
      v_i < greedyEnd G starts t (greedyPick _ hact) → t ≤ t_v)
    (ht_first_lt : t_first < t₀)
    (ht_first_gt : ∃ hact : (greedyActive (greedyStateSeq G starts t_first)).Nonempty,
      v_i < greedyEnd G starts t_first (greedyPick _ hact))
    (ht_first_min : ∀ t < t_first,
      ¬ ∃ hact : (greedyActive (greedyStateSeq G starts t)).Nonempty,
        v_i < greedyEnd G starts t (greedyPick _ hact)) :
    ∃ t₁ : ℕ, t₁ < t_first ∧
      greedyEnd G starts t₁ ⟨0, hℓ⟩ < v_i ∧
      ¬ G.Adj (greedyEnd G starts t₁ ⟨0, hℓ⟩) v_i ∧
      ∃ z : Fin n, v_i < z ∧ G.Adj (greedyEnd G starts t₁ ⟨0, hℓ⟩) z := by
  classical
  have ht_first_le_tv : t_first ≤ t_v :=
    hpick_gt_le_tv t_first ht_first_lt ht_first_gt.choose ht_first_gt.choose_spec
  let j0 : Fin ℓ := ⟨0, hℓ⟩
  have hcr_j0_first : (greedyStateSeq G starts t_first).crashed j0 = false := by
    by_contra hnot; have hcr_true := Bool.eq_true_of_not_eq_false hnot
    rcases eq_or_lt_of_le (hmin t_first j0 hcr_true) with heq_vi | hgt_vi
    · exact hno_earlier t_first (Nat.le_of_lt ht_first_lt) j0 hcr_true heq_vi.symm
    · have hex_cr : ∃ tc0 ≤ t_first, (greedyStateSeq G starts tc0).crashed j0 = true :=
        ⟨t_first, le_rfl, hcr_true⟩
      let tc0 := Nat.find hex_cr
      have htc0_le : tc0 ≤ t_first := (Nat.find_spec hex_cr).1
      have htc0_cr : (greedyStateSeq G starts tc0).crashed j0 = true := (Nat.find_spec hex_cr).2
      have htc0_pos : 0 < tc0 := Nat.pos_of_ne_zero fun h ↦ by rw [h] at htc0_cr; simp at htc0_cr
      let t_bef := tc0 - 1; have hbef_add : t_bef + 1 = tc0 := Nat.sub_add_cancel htc0_pos
      have hcr_bef : (greedyStateSeq G starts t_bef).crashed j0 = false :=
        Bool.eq_false_iff.mpr fun h ↦ Nat.find_min hex_cr (by omega) ⟨by omega, h⟩
      obtain ⟨hact_b, hpick_b, _, _, hp_eq_b⟩ :=
        greedyPick_eq_of_crashed_step hcr_bef (hbef_add ▸ htc0_cr)
      have hp_eq1 := greedyStateSeq_paths_eq_of_crashed G starts htc0_le htc0_cr
      have hlast_eq : greedyEnd G starts t_bef (greedyPick _ hact_b) =
          greedyEnd G starts t_first j0 := by
        rw [hpick_b, ← greedyEnd_congr_paths (congrFun hp_eq_b j0), hbef_add,
          greedyEnd_congr_paths hp_eq1.symm]
      exact ht_first_min t_bef (by omega) ⟨hact_b, hlast_eq ▸ hgt_vi⟩
  have hj0_gt_first : v_i < greedyEnd G starts t_first j0 := by
    obtain ⟨_, hlt_f⟩ := ht_first_gt
    rcases greedyStep_cases G (greedyStateSeq G starts t_first)
        (greedyStateSeq_ne_nil G starts t_first) with
      ⟨hall, _⟩ | ⟨_, _, hle_f, _⟩
    · exact absurd (hall j0) (by simp [hcr_j0_first])
    · have h1 := hle_f j0 hcr_j0_first; simp only [← greedyEnd_def] at h1
      exact lt_of_lt_of_le hlt_f h1
  have hex_j0_ge : ∃ t, v_i ≤ greedyEnd G starts t j0 := ⟨t_first, le_of_lt hj0_gt_first⟩
  let t1_succ := Nat.find hex_j0_ge
  have ht1_spec : v_i ≤ greedyEnd G starts t1_succ j0 := Nat.find_spec hex_j0_ge
  have ht1_le : t1_succ ≤ t_first := Nat.find_min' hex_j0_ge (le_of_lt hj0_gt_first)
  have ht1_pos : 0 < t1_succ := Nat.pos_of_ne_zero fun hz ↦ by
    rw [hz, greedyEnd_zero] at ht1_spec
    have h0' : (starts j0).val = 0 := by rw [h0]
    have hvi_pos : 0 < v_i.val := Nat.pos_of_ne_zero fun hv0 ↦ hv_ne0 (Fin.ext hv0)
    have hval : v_i.val ≤ (starts j0).val := ht1_spec; omega
  let t₁ := t1_succ - 1; have ht1_succ_eq : t₁ + 1 = t1_succ := Nat.sub_add_cancel ht1_pos
  have hw0_lt : greedyEnd G starts t₁ j0 < v_i :=
    lt_of_not_ge (Nat.find_min hex_j0_ge (by omega))
  have hne_j0 : (greedyStateSeq G starts (t₁ + 1)).paths j0 ≠
      (greedyStateSeq G starts t₁).paths j0 := fun heq_p ↦ by
    have h1 := greedyEnd_congr_paths heq_p.symm; rw [ht1_succ_eq] at h1
    exact absurd (lt_of_le_of_lt ht1_spec (h1 ▸ hw0_lt)) (lt_irrefl _)
  obtain ⟨_, _, _, _, _, _, _, _, hupd_1, hend_1, _⟩ := greedyPick_eq_of_paths_ne hne_j0
  exact ⟨t₁, by omega, greedy_jump_edge_prop G starts hw0_lt (hend_1 ▸ hupd_1)
    (ht1_succ_eq ▸ ht1_spec) (hvi_nmem_le t₁ (by omega)) (hvi_nmem_le (t₁ + 1) (by omega))⟩

private lemma greedy_frozen_u0_ext {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    (hℓ : 1 ≤ ℓ) {v_i : Fin n} {t₀ t_v t_first : ℕ} {j_c : Fin ℓ}
    (hmin : ∀ t : ℕ, ∀ j : Fin ℓ, (greedyStateSeq G starts t).crashed j = true →
      v_i ≤ greedyEnd G starts t j)
    (hcr_t0 : (greedyStateSeq G starts t₀).crashed j_c = false)
    (hcr_c : (greedyStateSeq G starts (t₀ + 1)).crashed j_c = true)
    (heq_c : greedyEnd G starts t₀ j_c = v_i)
    (hvi_nmem_le : ∀ t ≤ t_v, v_i ∉ greedyVisited (greedyStateSeq G starts t))
    (htv_pick : ∀ hact : (greedyActive (greedyStateSeq G starts t_v)).Nonempty,
      greedyPick (greedyStateSeq G starts t_v) hact = j_c)
    (hpick_gt_le_tv : ∀ t < t₀, ∀ hact : (greedyActive (greedyStateSeq G starts t)).Nonempty,
      v_i < greedyEnd G starts t (greedyPick _ hact) → t ≤ t_v)
    (ht_first_min : ∀ t < t_first,
      ¬ ∃ hact : (greedyActive (greedyStateSeq G starts t)).Nonempty,
        v_i < greedyEnd G starts t (greedyPick _ hact))
    (U : Finset (Fin n)) (hU_prop : ∀ u ∈ U, v_i < u ∧ G.Adj v_i u)
    (hU_vis : ∀ u ∈ U, u ∈ greedyVisited (greedyStateSeq G starts t₀))
    (U₀ : Finset (Fin n))
    (hU0_def : U₀ = U \ (Finset.univ.erase j_c).image (greedyEnd G starts t₀))
    (u' : Fin n) (hu'_def : u' = greedyEnd G starts t_v j_c) :
    ∃ (t_u : Fin n → ℕ) (q_u : Fin n → Fin ℓ) (t_w : Fin n → ℕ), ∀ u ∈ U₀.erase u',
      v_i < u ∧ t_first ≤ t_u u ∧ t_u u < t_v ∧ t_u u + 1 ≤ t_w u ∧ t_w u < t₀ ∧
      greedyEnd G starts (t_u u) (q_u u) = u ∧
      (greedyStateSeq G starts (t_u u + 1)).paths (q_u u) ≠
        (greedyStateSeq G starts (t_u u)).paths (q_u u) ∧
      greedyEnd G starts (t_u u + 1) (q_u u) ∉ greedyVisited (greedyStateSeq G starts (t_u u)) ∧
      greedyEnd G starts (t_w u) (q_u u) < v_i ∧
      (greedyStateSeq G starts (t_w u + 1)).paths (q_u u) =
        (greedyStateSeq G starts (t_w u)).paths (q_u u) ++
          [greedyEnd G starts (t_w u + 1) (q_u u)] ∧
      v_i ≤ greedyEnd G starts (t_w u + 1) (q_u u) ∧
      (∀ s, t_u u + 1 ≤ s → s ≤ t_w u → greedyEnd G starts s (q_u u) < v_i ∧
        ∀ q' ≠ q_u u, (greedyStateSeq G starts s).paths q' =
          (greedyStateSeq G starts (t_u u + 1)).paths q') := by
  classical
  have hu_ext_step : ∀ u : Fin n, ∃ (t_u : ℕ) (q_u : Fin ℓ) (t_w : ℕ), u ∈ U₀.erase u' →
      v_i < u ∧ t_first ≤ t_u ∧ t_u < t_v ∧ t_u + 1 ≤ t_w ∧ t_w < t₀ ∧
      greedyEnd G starts t_u q_u = u ∧
      (greedyStateSeq G starts (t_u + 1)).paths q_u ≠ (greedyStateSeq G starts t_u).paths q_u ∧
      greedyEnd G starts (t_u + 1) q_u ∉ greedyVisited (greedyStateSeq G starts t_u) ∧
      greedyEnd G starts t_w q_u < v_i ∧
      (greedyStateSeq G starts (t_w + 1)).paths q_u =
        (greedyStateSeq G starts t_w).paths q_u ++ [greedyEnd G starts (t_w + 1) q_u] ∧
      v_i ≤ greedyEnd G starts (t_w + 1) q_u ∧
      (∀ s, t_u + 1 ≤ s → s ≤ t_w → greedyEnd G starts s q_u < v_i ∧
        ∀ q' ≠ q_u, (greedyStateSeq G starts s).paths q' =
          (greedyStateSeq G starts (t_u + 1)).paths q') := fun u ↦ by
    by_cases hu : u ∈ U₀.erase u'
    · have hu_ne_u' := (Finset.mem_erase.mp hu).1
      have hmem0 : u ∈ U₀ := (Finset.mem_erase.mp hu).2
      rw [hU0_def, Finset.mem_sdiff] at hmem0
      have hu_U := hmem0.1; have hu_nE := hmem0.2
      have hu_prop := hU_prop u hu_U
      obtain ⟨q_u, hq_mem⟩ := (mem_greedyVisited_iff _ _).mp (hU_vis u hu_U)
      have hnot_last : greedyEnd G starts t₀ q_u ≠ u := fun hlast ↦ by
        by_cases hqj : q_u = j_c
        · subst hqj; rw [heq_c] at hlast; exact ne_of_gt hu_prop.1 hlast.symm
        · exact hu_nE
            (Finset.mem_image.mpr ⟨q_u, Finset.mem_erase.mpr ⟨hqj, Finset.mem_univ _⟩, hlast⟩)
      obtain ⟨t_u, htu_lt, _, htu_end, htu_ne⟩ :=
        exists_step_of_not_getLast G starts hq_mem hnot_last
      obtain ⟨hact_u, hpick_u, _⟩ := greedyPick_eq_of_paths_ne htu_ne
      have htu_gt_end : v_i < greedyEnd G starts t_u (greedyPick _ hact_u) := by
        rw [hpick_u, htu_end]; exact hu_prop.1
      have htu_ge_first : t_first ≤ t_u := by
        by_contra hlt_f
        exact ht_first_min t_u (not_le.mp hlt_f) ⟨hact_u, htu_gt_end⟩
      have htu_lt_tv : t_u < t_v := by
        rcases eq_or_lt_of_le (hpick_gt_le_tv t_u htu_lt hact_u htu_gt_end) with rfl | hlt_tv
        · exfalso; exact hu_ne_u' (hu'_def ▸ ((htv_pick hact_u ▸ hpick_u) ▸ htu_end).symm)
        · exact hlt_tv
      have ht0_cond : (greedyStateSeq G starts t₀).crashed q_u = true ∨
          v_i ≤ greedyEnd G starts t₀ q_u := by
        by_cases hcr_q : (greedyStateSeq G starts t₀).crashed q_u = true
        · exact .inl hcr_q
        · obtain ⟨_, _, hle0, _⟩ := greedyPick_eq_of_crashed_step hcr_t0 hcr_c
          exact .inr (heq_c ▸ hle0 q_u (Bool.eq_false_iff.mpr hcr_q))
      obtain ⟨t_w, htw1, htw2, htw3, htw4, htw5, hnmem, hfr⟩ :=
        backward_frozen_exit G starts (fun t _ j hj ↦ hmin t j hj) hu_prop.1 hu_prop.2.symm
          htu_lt htu_end htu_ne (hvi_nmem_le t_u (Nat.le_of_lt htu_lt_tv))
          (hvi_nmem_le (t_u + 1) htu_lt_tv) ht0_cond
      exact ⟨t_u, q_u, t_w, fun _ ↦ ⟨hu_prop.1, htu_ge_first, htu_lt_tv, htw1, htw2, htu_end,
        htu_ne, hnmem, htw3, htw4, htw5, hfr⟩⟩
    · exact ⟨0, ⟨0, hℓ⟩, 0, fun h ↦ absurd h hu⟩
  choose t_u q_u t_w htu_spec using hu_ext_step
  exact ⟨t_u, q_u, t_w, htu_spec⟩

private lemma greedy_frozen_u1_set {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    (hℓ : 1 ≤ ℓ) {v_i : Fin n} {t₀ t_v t_first : ℕ} {j_c : Fin ℓ}
    (hmin : ∀ t : ℕ, ∀ j : Fin ℓ, (greedyStateSeq G starts t).crashed j = true →
      v_i ≤ greedyEnd G starts t j)
    (hcr_t0 : (greedyStateSeq G starts t₀).crashed j_c = false)
    (hcr_c : (greedyStateSeq G starts (t₀ + 1)).crashed j_c = true)
    (heq_c : greedyEnd G starts t₀ j_c = v_i)
    (hvi_nmem_le : ∀ t ≤ t_v, v_i ∉ greedyVisited (greedyStateSeq G starts t))
    (htv_eq_jc : (greedyStateSeq G starts (t_v + 1)).paths j_c =
      (greedyStateSeq G starts t_v).paths j_c ++ [v_i])
    (htv_pick : ∀ hact : (greedyActive (greedyStateSeq G starts t_v)).Nonempty,
      greedyPick (greedyStateSeq G starts t_v) hact = j_c)
    (hpick_gt_le_tv : ∀ t < t₀, ∀ hact : (greedyActive (greedyStateSeq G starts t)).Nonempty,
      v_i < greedyEnd G starts t (greedyPick _ hact) → t ≤ t_v)
    (ht_first_min : ∀ t < t_first,
      ¬ ∃ hact : (greedyActive (greedyStateSeq G starts t)).Nonempty,
        v_i < greedyEnd G starts t (greedyPick _ hact))
    (U : Finset (Fin n)) (hU_prop : ∀ u ∈ U, v_i < u ∧ G.Adj v_i u)
    (hU_vis : ∀ u ∈ U, u ∈ greedyVisited (greedyStateSeq G starts t₀)) :
    ∃ (U₁ : Finset (Fin n)) (t_u : Fin n → ℕ) (q_u : Fin n → Fin ℓ) (t_w : Fin n → ℕ),
      U.card - ℓ ≤ U₁.card ∧
      ∀ u ∈ U₁,
        v_i < u ∧ t_first ≤ t_u u ∧ t_u u + 1 ≤ t_w u ∧ t_w u < t_v ∧
        greedyEnd G starts (t_u u) (q_u u) = u ∧
        (greedyStateSeq G starts (t_u u + 1)).paths (q_u u) ≠
          (greedyStateSeq G starts (t_u u)).paths (q_u u) ∧
        greedyEnd G starts (t_u u + 1) (q_u u) ∉ greedyVisited (greedyStateSeq G starts (t_u u)) ∧
        greedyEnd G starts (t_w u) (q_u u) < v_i ∧
        (greedyStateSeq G starts (t_w u + 1)).paths (q_u u) =
          (greedyStateSeq G starts (t_w u)).paths (q_u u) ++
            [greedyEnd G starts (t_w u + 1) (q_u u)] ∧
        v_i ≤ greedyEnd G starts (t_w u + 1) (q_u u) ∧
        (∀ s, t_u u + 1 ≤ s → s ≤ t_w u → greedyEnd G starts s (q_u u) < v_i ∧
          ∀ q' ≠ q_u u, (greedyStateSeq G starts s).paths q' =
            (greedyStateSeq G starts (t_u u + 1)).paths q') := by
  classical
  let u' := greedyEnd G starts t_v j_c
  let E := (Finset.univ.erase j_c).image (greedyEnd G starts t₀)
  have hE_card : E.card ≤ ℓ - 1 := Finset.card_image_le.trans (by
    simp [Finset.card_erase_of_mem (Finset.mem_univ j_c)])
  let U₀ := U \ E
  have hU0_card : U.card - (ℓ - 1) ≤ U₀.card := by
    have := Finset.card_sdiff_add_card_inter U E
    have hinter : (U ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
    dsimp only [U₀]; omega
  obtain ⟨t_u, q_u, t_w, htu_spec⟩ := greedy_frozen_u0_ext G starts hℓ hmin hcr_t0 hcr_c heq_c
    hvi_nmem_le htv_pick hpick_gt_le_tv ht_first_min U hU_prop hU_vis U₀ rfl u' rfl
  have htw_le_tv : ∀ u ∈ U₀.erase u', t_w u ≤ t_v := fun u hu ↦ by
    by_contra hlt_tw; push Not at hlt_tw
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hfr⟩ := htu_spec u hu
    by_cases hqj : q_u u = j_c
    · have hlt_v := (hfr (t_v + 1) (by omega) hlt_tw).1
      have hlast_jc : greedyEnd G starts (t_v + 1) j_c = v_i := by
        rw [greedyEnd_eq_iff, htv_eq_jc]; simp
      rw [hqj, hlast_jc] at hlt_v; exact absurd hlt_v (lt_irrefl _)
    · have hlen := congrArg List.length
        (((hfr (t_v + 1) (by omega) hlt_tw).2 j_c (Ne.symm hqj)).trans
          ((hfr t_v (by omega) (Nat.le_of_lt hlt_tw)).2 j_c (Ne.symm hqj)).symm)
      rw [htv_eq_jc] at hlen; simp at hlen
  have htw_eq_tv_imp : ∀ u ∈ U₀.erase u', t_w u = t_v → q_u u = j_c ∧ u' ∉ U₀ :=
    fun u hu htw_eq ↦ by
      obtain ⟨_, _, _, _, _, _, _, _, hlt_w, hupd_w, _⟩ := htu_spec u hu
      have hne_tv : (greedyStateSeq G starts (t_v + 1)).paths (q_u u) ≠
          (greedyStateSeq G starts t_v).paths (q_u u) := fun h ↦ by
        have := congrArg List.length h; rw [← htw_eq, hupd_w] at this; simp at this
      have hq_jc : q_u u = j_c := by
        obtain ⟨hact, hpick, _⟩ := greedyPick_eq_of_paths_ne hne_tv
        exact hpick.symm.trans (htv_pick hact)
      have hu'_lt : u' < v_i := by rwa [htw_eq, hq_jc] at hlt_w
      exact ⟨hq_jc, fun hmem ↦
        absurd (lt_trans (hU_prop u' (Finset.mem_sdiff.mp hmem).1).1 hu'_lt) (lt_irrefl _)⟩
  let U₁ : Finset (Fin n) :=
    if h : ∃ u ∈ U₀.erase u', t_w u = t_v then (U₀.erase u').erase h.choose else U₀.erase u'
  have hU1_sub : U₁ ⊆ U₀.erase u' := by
    dsimp only [U₁]; split_ifs
    · exact Finset.erase_subset _ _
    · exact Finset.Subset.rfl
  have hU1_card : U.card - ℓ ≤ U₁.card := by
    dsimp only [U₁]; split_ifs with h
    · obtain ⟨hch_in, hch_eq⟩ := h.choose_spec
      have hu'_nU0 := (htw_eq_tv_imp h.choose hch_in hch_eq).2
      rw [Finset.card_erase_of_mem hch_in, Finset.erase_eq_of_notMem hu'_nU0]; omega
    · have hge_er : U₀.card - 1 ≤ (U₀.erase u').card := by
        by_cases hu' : u' ∈ U₀
        · rw [Finset.card_erase_of_mem hu']
        · rw [Finset.erase_eq_of_notMem hu']; omega
      omega
  have htw_lt_tv : ∀ u ∈ U₁, t_w u < t_v := fun u hu ↦ by
    have hu' := hU1_sub hu
    refine lt_of_le_of_ne (htw_le_tv u hu') fun htw_eq ↦ ?_
    dsimp only [U₁] at hu; split_ifs at hu with h
    · have hne_u := (Finset.mem_erase.mp hu).1; obtain ⟨hch_in, hch_eq⟩ := h.choose_spec
      have hq1 := (htw_eq_tv_imp u hu' htw_eq).1
      have hq2 := (htw_eq_tv_imp h.choose hch_in hch_eq).1
      obtain ⟨hvu1, _, htu2_1, _, _, hend1, _, _, _, _, _, hfr1⟩ := htu_spec u hu'
      obtain ⟨hvu2, _, htu2_2, _, _, hend2, _, _, _, _, _, hfr2⟩ := htu_spec h.choose hch_in
      have hne_t : t_u u ≠ t_u h.choose := fun heqt ↦ by
        rw [heqt, hq1, ← hq2] at hend1; exact hne_u (hend1.symm.trans hend2)
      rcases lt_or_gt_of_ne hne_t with hlt | hgt
      · have hlt_v := (hfr1 (t_u h.choose) (by omega) (by rw [htw_eq]; exact le_of_lt htu2_2)).1
        rw [hq1, ← hq2, hend2] at hlt_v; exact absurd (lt_trans hvu2 hlt_v) (lt_irrefl _)
      · have hlt_v := (hfr2 (t_u u) (by omega) (by rw [hch_eq]; exact le_of_lt htu2_1)).1
        rw [hq2, ← hq1, hend1] at hlt_v; exact absurd (lt_trans hvu1 hlt_v) (lt_irrefl _)
    · exact h ⟨u, hu', htw_eq⟩
  refine ⟨U₁, t_u, q_u, t_w, hU1_card, fun u hu ↦ ?_⟩
  obtain ⟨hvu, htf, _, htw1, _, hend, hne, hnmem, hlt_w, hupd_w, hle_w, hfr⟩ :=
    htu_spec u (hU1_sub hu)
  exact ⟨hvu, htf, htw1, htw_lt_tv u hu, hend, hne, hnmem, hlt_w, hupd_w, hle_w, hfr⟩

/-! ### Left-Umbrella Crash and Gap Claims (Claim 7, Claim 8) -/

/-- Abstract left-umbrella version of Claim 7: at no step `t` does any path crash
at a vertex `< n - ℓ`. -/
theorem greedyStateSeq_no_crash_lt {n ℓ : ℕ} {G K : SimpleGraph (Fin n)} {starts : Fin ℓ → Fin n}
    (hℓ : 1 ≤ ℓ) (hGK : G ≤ K) (hUmb : HasLeftUmbrella K) (hinj : Function.Injective starts)
    (h0 : starts ⟨0, hℓ⟩ = ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩)
    (hdeg0 : ℓ ≤ (G.neighborSet ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩).ncard)
    (hloc : ∀ i : Fin n, 1 ≤ i.val → i.val < n - ℓ →
      ({w : Fin n | w < i ∧ K.Adj w i}.ncard + ℓ ≤ (G.neighborSet i).ncard) ∨
        ((∀ u : Fin n, K.Adj i u → G.Adj i u) ∧
          ℓ ≤ {u : Fin n | i < u ∧ K.Adj i u}.ncard)) :
    ∀ t : ℕ, ∀ j : Fin ℓ, (greedyStateSeq G starts t).crashed j = true →
      n - ℓ ≤ (greedyEnd G starts t j).val := by
  classical
  by_contra hbad; push Not at hbad
  obtain ⟨v_i, t₀, j_c, hv_lt, hmin, hno_earlier, hcr_t0, hcr_c, heq_c, hall_vis⟩ :=
    exists_min_crash_lt G starts hbad
  have hv_ne0 : v_i ≠ ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩ := fun hv0 ↦ by
    have hnz := greedyStateSeq_no_crash_zero G hℓ hinj h0 hdeg0 (t₀ + 1) j_c hcr_c
    obtain ⟨_, _, _, _, hp_eq⟩ := greedyPick_eq_of_crashed_step hcr_t0 hcr_c
    rw [← greedyEnd_congr_paths (congrFun hp_eq j_c)] at heq_c; exact hnz (heq_c.trans hv0)
  have hloc_vi := hloc v_i (Nat.pos_of_ne_zero fun hv0 ↦ hv_ne0 (Fin.ext hv0)) hv_lt
  let U := Finset.univ.filter fun u : Fin n ↦ v_i < u ∧ G.Adj v_i u
  have hcard_U : {u : Fin n | v_i < u ∧ G.Adj v_i u}.ncard = U.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [U]
  have hU_ge : ℓ ≤ U.card := hcard_U ▸ right_neighbors_card_ge hGK hloc_vi
  have hU_vis : ∀ u ∈ U, u ∈ greedyVisited (greedyStateSeq G starts t₀) :=
    fun u hu ↦ hall_vis u (Finset.mem_filter.mp hu).2.2
  by_cases hsubcase : ∀ t < t₀, ∀ j : Fin ℓ,
      (greedyStateSeq G starts (t + 1)).paths j ≠ (greedyStateSeq G starts t).paths j →
      greedyEnd G starts t j ≤ v_i
  · have hsub_U : U ⊆ (Finset.univ.erase j_c).image (greedyEnd G starts t₀) := fun u hu ↦ by
      have hu_gt : v_i < u := (Finset.mem_filter.mp hu).2.1
      obtain ⟨q, hq_mem⟩ := (mem_greedyVisited_iff _ _).mp (hU_vis u hu)
      have hq_last : greedyEnd G starts t₀ q = u := by
        by_contra hnot_last
        obtain ⟨t, ht, _, hlt_u, hne⟩ := exists_step_of_not_getLast G starts hq_mem hnot_last
        exact absurd (lt_of_lt_of_le hu_gt (hlt_u ▸ hsubcase t ht q hne)) (lt_irrefl _)
      have hq_ne : q ≠ j_c := fun h ↦ by
        subst h; exact (ne_of_gt hu_gt) (hq_last.symm.trans heq_c)
      exact Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hq_ne, Finset.mem_univ _⟩, hq_last⟩
    have hcard_le := (Finset.card_le_card hsub_U).trans Finset.card_image_le
    simp [Finset.card_erase_of_mem (Finset.mem_univ j_c)] at hcard_le; omega
  · push Not at hsubcase
    have hvi_not0 : v_i ∉ greedyVisited (greedyStateSeq G starts 0) := fun hmem0 ↦ by
      rw [mem_greedyVisited_iff] at hmem0; rcases hmem0 with ⟨q, hq0⟩
      have hq_jc : q = j_c := by
        by_contra hne
        exact greedyStateSeq_disjoint G hinj t₀ hne
          ((greedyStateSeq_prefix G starts (Nat.zero_le t₀) q).subset hq0)
          (heq_c ▸ greedyEnd_mem G starts t₀ j_c)
      subst hq_jc; rcases hsubcase with ⟨t, ht_lt, q', hne_p, hgt_t⟩
      obtain ⟨hlast_t, _⟩ := path_eq_of_mem_of_getLast G hinj (Nat.le_of_lt ht_lt)
        ((greedyStateSeq_prefix G starts (Nat.zero_le t) q).subset hq0) heq_c
      have hcr_q_t : (greedyStateSeq G starts t).crashed q = false :=
        Bool.eq_false_iff.mpr fun h ↦ by
          have := greedyStateSeq_crashed_mono G starts (Nat.le_of_lt ht_lt) h; simp [hcr_t0] at this
      obtain ⟨_, _, _, hle_t, _⟩ := greedyPick_eq_of_paths_ne hne_p
      exact absurd (lt_of_le_of_lt (hlast_t ▸ hle_t q hcr_q_t) hgt_t) (lt_irrefl _)
    have hvi_t0 : v_i ∈ greedyVisited (greedyStateSeq G starts t₀) :=
      (mem_greedyVisited_iff _ _).mpr ⟨j_c, heq_c ▸ greedyEnd_mem G starts t₀ j_c⟩
    obtain ⟨t_v, htv_lt, htv_nmem, htv_mem⟩ := exists_step_first_mem G starts hvi_t0 hvi_not0
    have hvi_nmem_le : ∀ t ≤ t_v, v_i ∉ greedyVisited (greedyStateSeq G starts t) := fun t ht h ↦
      htv_nmem (greedyVisited_mono_of_le G starts ht h)
    obtain ⟨htv_eq_jc, htv_pick, _, hpick_gt_le_tv⟩ :=
      greedy_first_entry_jc_props G starts hinj hcr_t0 heq_c htv_lt htv_nmem htv_mem
    have hex_pick : ∃ t < t₀, ∃ hact : (greedyActive (greedyStateSeq G starts t)).Nonempty,
        v_i < greedyEnd G starts t (greedyPick _ hact) := by
      rcases hsubcase with ⟨t, ht0, j, hne_p, hgt_p⟩
      obtain ⟨hact, hpick, _⟩ := greedyPick_eq_of_paths_ne hne_p
      exact ⟨t, ht0, hact, hpick ▸ hgt_p⟩
    let t_first := Nat.find hex_pick; have ht_first_spec := Nat.find_spec hex_pick
    have ht_first_min : ∀ t < t_first,
        ¬ ∃ hact : (greedyActive (greedyStateSeq G starts t)).Nonempty,
          v_i < greedyEnd G starts t (greedyPick _ hact) :=
      fun t ht h ↦ Nat.find_min hex_pick ht ⟨ht.trans ht_first_spec.1, h⟩
    obtain ⟨t₁, ht1_lt, hw0_prop⟩ := greedy_first_jump_w0 G starts hℓ h0 hv_ne0 hmin
      hno_earlier hvi_nmem_le hpick_gt_le_tv ht_first_spec.1 ht_first_spec.2 ht_first_min
    let w₀ := greedyEnd G starts t₁ ⟨0, hℓ⟩
    obtain ⟨U₁, t_u, q_u, t_w, hU1_card, htu_spec⟩ := greedy_frozen_u1_set G starts hℓ hmin
      hcr_t0 hcr_c heq_c hvi_nmem_le htv_eq_jc htv_pick hpick_gt_le_tv ht_first_min U
      (fun u hu ↦ (Finset.mem_filter.mp hu).2) hU_vis
    let w : Fin n → Fin n := fun u ↦ greedyEnd G starts (t_w u) (q_u u)
    obtain ⟨hw_prop, hw_inj⟩ := greedy_frozen_inj_and_prop G starts hvi_nmem_le (S := U₁)
      fun u hu ↦ by
        obtain ⟨hvu, _, htw1, htw2, hend, hne, hnmem, hlt_w, hupd_w, hle_w, hfr⟩ := htu_spec u hu
        exact ⟨hvu, htw1, htw2, hend, hne, hnmem, hlt_w, hupd_w, hle_w, hfr⟩
    have hw_ne_w0 : ∀ u ∈ U₁, w u ≠ w₀ := fun u hu heq ↦ by
      obtain ⟨_, htf, htw1, _, _, _, hnmem, _⟩ := htu_spec u hu
      have hmem_w0 : w₀ ∈ greedyVisited (greedyStateSeq G starts (t_u u)) :=
        greedyVisited_mono_of_le G starts (by omega : t₁ ≤ t_u u)
          ((mem_greedyVisited_iff _ _).mpr ⟨⟨0, hℓ⟩, greedyEnd_mem G starts t₁ ⟨0, hℓ⟩⟩)
      have heq' : greedyEnd G starts (t_w u) (q_u u) = w₀ := heq
      exact greedyStep_frozen_not_mem G starts htw1 hnmem (heq' ▸ hmem_w0)
    let W : Finset (Fin n) := insert w₀ (U₁.image w)
    have hw0_nmem : w₀ ∉ U₁.image w := fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨u, hu, heq⟩; exact hw_ne_w0 u hu heq
    have hW_card : 1 + (U.card - ℓ) ≤ W.card := by
      rw [Finset.card_insert_of_notMem hw0_nmem, Finset.card_image_of_injOn hw_inj]; omega
    have hW_bound : {u : Fin n | v_i < u ∧ G.Adj v_i u}.ncard ≤ W.card + ℓ - 1 := by
      rw [hcard_U]; omega
    refine contradiction_of_bad_left_set hℓ hGK hUmb hloc_vi hW_bound fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx_im
    · exact hw0_prop
    · rcases Finset.mem_image.mp hx_im with ⟨u, hu, rfl⟩; exact hw_prop u hu

/-- At termination (`t = n + ℓ`), no path has crashed strictly left of `n - ℓ`. -/
theorem greedyRun_no_crash_lt {n ℓ : ℕ} {G K : SimpleGraph (Fin n)} {starts : Fin ℓ → Fin n}
    (hℓ : 1 ≤ ℓ) (hGK : G ≤ K) (hUmb : HasLeftUmbrella K) (hinj : Function.Injective starts)
    (h0 : starts ⟨0, hℓ⟩ = ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩)
    (hdeg0 : ℓ ≤ (G.neighborSet ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩).ncard)
    (hloc : ∀ i : Fin n, 1 ≤ i.val → i.val < n - ℓ →
      ({w : Fin n | w < i ∧ K.Adj w i}.ncard + ℓ ≤ (G.neighborSet i).ncard) ∨
        ((∀ u : Fin n, K.Adj i u → G.Adj i u) ∧
          ℓ ≤ {u : Fin n | i < u ∧ K.Adj i u}.ncard)) :
    ∀ j : Fin ℓ, n - ℓ ≤ (greedyEnd G starts (n + ℓ) j).val := fun j ↦
  greedyStateSeq_no_crash_lt hℓ hGK hUmb hinj h0 hdeg0 hloc (n + ℓ) j
    (greedyRun_all_crashed G starts j)

private lemma greedyRun_endpoints_eq_right {n ℓ : ℕ} {G K : SimpleGraph (Fin n)}
    {starts : Fin ℓ → Fin n} (hℓ : 1 ≤ ℓ) (hGK : G ≤ K) (hUmb : HasLeftUmbrella K)
    (hinj : Function.Injective starts)
    (h0 : starts ⟨0, hℓ⟩ = ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩)
    (hdeg0 : ℓ ≤ (G.neighborSet ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩).ncard)
    (hloc : ∀ i : Fin n, 1 ≤ i.val → i.val < n - ℓ →
      ({w : Fin n | w < i ∧ K.Adj w i}.ncard + ℓ ≤ (G.neighborSet i).ncard) ∨
        ((∀ u : Fin n, K.Adj i u → G.Adj i u) ∧
          ℓ ≤ {u : Fin n | i < u ∧ K.Adj i u}.ncard)) :
    ∀ v : Fin n, n - ℓ ≤ v.val → ∃ j : Fin ℓ, greedyEnd G starts (n + ℓ) j = v := by
  classical
  have hle_n : ℓ ≤ n := by simpa using Fintype.card_le_of_injective starts hinj
  let f : Fin ℓ → Fin n := fun j ↦ greedyEnd G starts (n + ℓ) j
  have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
    by_contra hne
    have heq' : greedyEnd G starts (n + ℓ) j₁ = greedyEnd G starts (n + ℓ) j₂ := heq
    exact greedyStateSeq_disjoint G hinj (n + ℓ) hne (greedyEnd_mem G starts (n + ℓ) j₁)
      (by rw [heq']; exact greedyEnd_mem G starts (n + ℓ) j₂)
  let R : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ n - ℓ ≤ v.val
  have hR_card : R.card = ℓ := by
    symm; rw [← Fintype.card_fin ℓ, ← Finset.card_univ]
    refine Finset.card_bij (s := (Finset.univ : Finset (Fin ℓ))) (t := R)
      (fun i _ ↦ ⟨n - ℓ + i.val, by have := i.isLt; omega⟩)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun v hv ↦ ⟨⟨v.val - (n - ℓ), by have := (Finset.mem_filter.mp hv).2; have := v.isLt; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hv).2; dsimp; omega)⟩)
  have him_sub : Finset.univ.image f ⊆ R := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      greedyRun_no_crash_lt hℓ hGK hUmb hinj h0 hdeg0 hloc j⟩
  have him_eq := Finset.eq_of_subset_of_card_le him_sub (by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin, hR_card])
  intro v hv
  have hvR : v ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  rw [← him_eq] at hvR
  rcases Finset.mem_image.mp hvR with ⟨j, _, hj⟩
  exact ⟨j, hj⟩

/-- Abstract left-umbrella version of Claim 8: any unvisited vertex `< n - ℓ` at
termination has an unvisited right neighbor. -/
theorem greedyRun_exists_right_gap {n ℓ : ℕ} {G K : SimpleGraph (Fin n)} {starts : Fin ℓ → Fin n}
    (hℓ : 1 ≤ ℓ) (hGK : G ≤ K) (hUmb : HasLeftUmbrella K) (hinj : Function.Injective starts)
    (h0 : starts ⟨0, hℓ⟩ = ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩)
    (hdeg0 : ℓ ≤ (G.neighborSet ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩).ncard)
    (hloc : ∀ i : Fin n, 1 ≤ i.val → i.val < n - ℓ →
      ({w : Fin n | w < i ∧ K.Adj w i}.ncard + ℓ ≤ (G.neighborSet i).ncard) ∨
        ((∀ u : Fin n, K.Adj i u → G.Adj i u) ∧
          ℓ ≤ {u : Fin n | i < u ∧ K.Adj i u}.ncard))
    {i : Fin n} (hi : i.val < n - ℓ) (hgap : i ∉ greedyVisited (greedyRun G starts)) :
    ∃ u : Fin n, i < u ∧ G.Adj i u ∧ u ∉ greedyVisited (greedyRun G starts) := by
  classical
  have hi_ne0 : i ≠ ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩ := fun h ↦ hgap (by
    rw [greedyRun_def, mem_greedyVisited_iff]
    refine ⟨⟨0, hℓ⟩, (greedyStateSeq_prefix G starts (Nat.zero_le (n + ℓ)) ⟨0, hℓ⟩).subset ?_⟩
    rw [greedyStateSeq_zero, greedyInit_paths, h0, ← h, List.mem_singleton])
  have hloc_i := hloc i (Nat.pos_of_ne_zero fun hz ↦ hi_ne0 (Fin.ext hz)) hi
  let U := Finset.univ.filter fun u : Fin n ↦ i < u ∧ G.Adj i u
  have hcard_U : {u : Fin n | i < u ∧ G.Adj i u}.ncard = U.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [U]
  have hU_ge : ℓ ≤ U.card := hcard_U ▸ right_neighbors_card_ge hGK hloc_i
  by_contra hno_gap; push Not at hno_gap
  have hU_vis : ∀ u ∈ U, u ∈ greedyVisited (greedyStateSeq G starts (n + ℓ)) := fun u hu ↦ by
    have h1 := (Finset.mem_filter.mp hu).2; rw [← greedyRun_def]; exact hno_gap u h1.1 h1.2
  have hi_nmem_le : ∀ t ≤ n + ℓ, i ∉ greedyVisited (greedyStateSeq G starts t) := fun t ht h ↦
    hgap (greedyRun_def G starts ▸ greedyVisited_mono_of_le G starts ht h)
  have hnocrash : ∀ t ≤ n + ℓ, ∀ j : Fin ℓ, (greedyStateSeq G starts t).crashed j = true →
      i ≤ greedyEnd G starts t j := fun t _ j hcr ↦
    Fin.le_iff_val_le_val.mpr (le_of_lt (lt_of_lt_of_le hi
      (greedyStateSeq_no_crash_lt hℓ hGK hUmb hinj h0 hdeg0 hloc t j hcr)))
  have hu_step : ∀ u : Fin n, ∃ (t_u : ℕ) (q_u : Fin ℓ) (t_w : ℕ), u ∈ U →
      i < u ∧ t_u + 1 ≤ t_w ∧ t_w < n + ℓ ∧ greedyEnd G starts t_u q_u = u ∧
      (greedyStateSeq G starts (t_u + 1)).paths q_u ≠ (greedyStateSeq G starts t_u).paths q_u ∧
      greedyEnd G starts (t_u + 1) q_u ∉ greedyVisited (greedyStateSeq G starts t_u) ∧
      greedyEnd G starts t_w q_u < i ∧
      (greedyStateSeq G starts (t_w + 1)).paths q_u =
        (greedyStateSeq G starts t_w).paths q_u ++ [greedyEnd G starts (t_w + 1) q_u] ∧
      i ≤ greedyEnd G starts (t_w + 1) q_u ∧
      (∀ s, t_u + 1 ≤ s → s ≤ t_w → greedyEnd G starts s q_u < i ∧
        ∀ q' ≠ q_u, (greedyStateSeq G starts s).paths q' =
          (greedyStateSeq G starts (t_u + 1)).paths q') := fun u ↦ by
    by_cases hu : u ∈ U
    · have hu_prop := (Finset.mem_filter.mp hu).2
      obtain ⟨q_u, hq_mem⟩ := (mem_greedyVisited_iff _ _).mp (hU_vis u hu)
      have hnot_last : greedyEnd G starts (n + ℓ) q_u ≠ u := fun hlast ↦
        hi_nmem_le (n + ℓ) le_rfl (neighborSet_subset_greedyVisited_of_crashed G starts
          (greedyRun_def G starts ▸ greedyRun_all_crashed G starts q_u) hlast i hu_prop.2.symm)
      obtain ⟨t_u, htu_lt, _, htu_end, htu_ne⟩ :=
        exists_step_of_not_getLast G starts hq_mem hnot_last
      obtain ⟨t_w, htw1, htw2, htw3, htw4, htw5, hnmem, hfr⟩ :=
        backward_frozen_exit G starts hnocrash hu_prop.1 hu_prop.2.symm htu_lt htu_end htu_ne
          (hi_nmem_le t_u (Nat.le_of_lt htu_lt)) (hi_nmem_le (t_u + 1) htu_lt)
          (.inl (greedyRun_def G starts ▸ greedyRun_all_crashed G starts _))
      exact ⟨t_u, q_u, t_w, fun _ ↦ ⟨hu_prop.1, htw1, htw2, htu_end, htu_ne, hnmem,
        htw3, htw4, htw5, hfr⟩⟩
    · exact ⟨0, ⟨0, hℓ⟩, 0, fun h ↦ absurd h hu⟩
  choose t_u q_u t_w htu_spec using hu_step
  let w : Fin n → Fin n := fun u ↦ greedyEnd G starts (t_w u) (q_u u)
  obtain ⟨hw_prop, hw_inj⟩ := greedy_frozen_inj_and_prop G starts hi_nmem_le (S := U) htu_spec
  let W : Finset (Fin n) := U.image w
  have hW_bound : {u : Fin n | i < u ∧ G.Adj i u}.ncard ≤ W.card + ℓ - 1 := by
    rw [hcard_U, Finset.card_image_of_injOn hw_inj]; omega
  refine contradiction_of_bad_left_set hℓ hGK hUmb hloc_i hW_bound fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩; exact hw_prop u hu

/-- At termination, `greedyRun G starts` visits every vertex of `Fin n`. -/
theorem greedyRun_visited_eq_univ {n ℓ : ℕ} {G K : SimpleGraph (Fin n)} {starts : Fin ℓ → Fin n}
    (hℓ : 1 ≤ ℓ) (hGK : G ≤ K) (hUmb : HasLeftUmbrella K) (hinj : Function.Injective starts)
    (h0 : starts ⟨0, hℓ⟩ = ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩)
    (hdeg0 : ℓ ≤ (G.neighborSet ⟨0, Fin.pos (starts ⟨0, hℓ⟩)⟩).ncard)
    (hloc : ∀ i : Fin n, 1 ≤ i.val → i.val < n - ℓ →
      ({w : Fin n | w < i ∧ K.Adj w i}.ncard + ℓ ≤ (G.neighborSet i).ncard) ∨
        ((∀ u : Fin n, K.Adj i u → G.Adj i u) ∧
          ℓ ≤ {u : Fin n | i < u ∧ K.Adj i u}.ncard)) :
    greedyVisited (greedyRun G starts) = Finset.univ := by
  have hind : ∀ k : ℕ, ∀ v : Fin n, n - k ≤ v.val → v ∈ greedyVisited (greedyRun G starts) := by
    intro k; induction k with
    | zero => intro v hv; exfalso; have := v.isLt; omega
    | succ k ih =>
      intro v hv
      by_cases hright : n - ℓ ≤ v.val
      · obtain ⟨j, rfl⟩ := greedyRun_endpoints_eq_right hℓ hGK hUmb hinj h0 hdeg0 hloc v hright
        rw [greedyRun_def, mem_greedyVisited_iff]; exact ⟨j, greedyEnd_mem G starts (n + ℓ) j⟩
      · have hlt : v.val < n - ℓ := Nat.lt_of_not_ge hright
        by_cases hprev : n - k ≤ v.val
        · exact ih v hprev
        · by_contra hgap
          obtain ⟨u, hvu, _, hugap⟩ :=
            greedyRun_exists_right_gap hℓ hGK hUmb hinj h0 hdeg0 hloc hlt hgap
          have hlt1 : v.val < u.val := hvu; exact hugap (ih u (by omega))
  ext v; simp only [Finset.mem_univ, iff_true]; exact hind n v (by simp)

/-! ### Spanning `K_{2, ℓ}`-Subdivision from Greedy Run and Degree Sequence (Theorem 5) -/

/-- Under the left-umbrella conditions plus endpoint adjacency to `0` and `n - 1` (and no edge
`0-(n - 1)` when `ℓ ≥ 2`), `greedyRun G starts` yields a spanning subdivision of `K_{2, ℓ}` rooted
at `0` and `n - 1`. -/
theorem greedyRun_isRootedKTwoLSpanningSubdivision {n ℓ : ℕ} {G K : SimpleGraph (Fin n)}
    {starts : Fin ℓ → Fin n} (hℓ : 1 ≤ ℓ) (hn : ℓ + 2 ≤ n) (hGK : G ≤ K)
    (hUmb : HasLeftUmbrella K) (hinj : Function.Injective starts)
    (h0 : starts ⟨0, hℓ⟩ = ⟨0, by omega⟩)
    (hdeg0 : ℓ ≤ (G.neighborSet ⟨0, by omega⟩).ncard)
    (hadj0 : ∀ j : Fin ℓ, j.val ≠ 0 → G.Adj ⟨0, by omega⟩ (starts j))
    (hadj_last : ∀ u : Fin n, n - ℓ ≤ u.val → u.val < n - 1 → G.Adj u ⟨n - 1, by omega⟩)
    (hno_0n : ℓ = 1 ∨ ¬ G.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    (hloc : ∀ i : Fin n, 1 ≤ i.val → i.val < n - ℓ →
      ({w : Fin n | w < i ∧ K.Adj w i}.ncard + ℓ ≤ (G.neighborSet i).ncard) ∨
        ((∀ u : Fin n, K.Adj i u → G.Adj i u) ∧
          ℓ ≤ {u : Fin n | i < u ∧ K.Adj i u}.ncard)) :
    G.IsRootedKTwoLSpanningSubdivision ℓ ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  let u : Fin n := ⟨0, by omega⟩; let v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := fun h ↦ by have := congrArg Fin.val h; dsimp [u, v] at this; omega
  let s : Fin ℓ → Fin n := starts; let t : Fin ℓ → Fin n := fun j ↦ greedyEnd G starts (n + ℓ) j
  have hne : ∀ j : Fin ℓ, ((greedyRun G starts).paths j) ≠ [] := fun j ↦ by
    rw [greedyRun_def]; exact greedyStateSeq_ne_nil G starts (n + ℓ) j
  have hhead_eq : ∀ j : Fin ℓ, ((greedyRun G starts).paths j).head (hne j) = s j := fun j ↦ by
    have h := greedyStateSeq_head G starts (n + ℓ) j
    rw [← greedyRun_def, List.head?_eq_some_head (hne j), Option.some_inj] at h; exact h
  have hlast_eq : ∀ j : Fin ℓ, ((greedyRun G starts).paths j).getLast (hne j) = t j := fun j ↦
    Option.some_inj.mp ((List.getLast?_eq_some_getLast (hne j)).symm.trans
      ((congrArg (fun x ↦ List.getLast? (x.paths j)) (greedyRun_def G starts)).trans
        ((greedyEnd_eq_iff G starts (n + ℓ) j (t j)).mp rfl)))
  let P : ∀ j : Fin ℓ, G.Walk (s j) (t j) := fun j ↦
    (Walk.ofSupport ((greedyRun G starts).paths j) (hne j)
      (greedyRun_def G starts ▸ greedyStateSeq_isChain G starts (n + ℓ) j)).copy
      (hhead_eq j) (hlast_eq j)
  have hsupp : ∀ j : Fin ℓ, (P j).support = (greedyRun G starts).paths j := fun j ↦ by
    dsimp only [P]; rw [Walk.support_copy, Walk.support_ofSupport]
  have hvis_univ := greedyRun_visited_eq_univ hℓ hGK hUmb hinj h0 hdeg0 hloc
  have hright_end := greedyRun_endpoints_eq_right hℓ hGK hUmb hinj h0 hdeg0 hloc
  have hs_avoid : ∀ j : Fin ℓ, u ∈ (P j).support → s j = u := fun j hu ↦ by
    rw [hsupp] at hu
    have hu0 : u ∈ (greedyRun G starts).paths ⟨0, hℓ⟩ := by
      rw [greedyRun_def]
      exact (greedyStateSeq_prefix G starts (Nat.zero_le (n + ℓ)) ⟨0, hℓ⟩).subset (by simp [h0, u])
    have hj0 : j = ⟨0, hℓ⟩ := by
      by_contra hne_j; rw [greedyRun_def] at hu hu0
      exact greedyStateSeq_disjoint G hinj (n + ℓ) hne_j hu hu0
    rw [hj0]; exact h0
  have ht_avoid : ∀ j : Fin ℓ, v ∈ (P j).support → t j = v := fun j hv ↦ by
    rw [hsupp] at hv; obtain ⟨j_end, hj_end⟩ := hright_end v (by dsimp [v]; omega)
    have hj_eq : j = j_end := by
      by_contra hne_j; rw [greedyRun_def] at hv
      exact greedyStateSeq_disjoint G hinj (n + ℓ) hne_j hv
        (hj_end ▸ greedyEnd_mem G starts (n + ℓ) j_end)
    dsimp only [t]; rw [hj_eq, hj_end]
  refine IsRootedKTwoLSpanningSubdivision.of_paths huv P
    (fun j ↦ by
      rw [Walk.isPath_def, hsupp, greedyRun_def]; exact greedyStateSeq_nodup G hinj (n + ℓ) j)
    (fun j₁ j₂ hne_j ↦ by
      rw [hsupp, hsupp, greedyRun_def]; exact greedyStateSeq_disjoint G hinj (n + ℓ) hne_j)
    (fun z ↦ by
      have hz := hvis_univ ▸ Finset.mem_univ z; rw [mem_greedyVisited_iff] at hz
      rcases hz with ⟨j, hj⟩; exact .inr (.inr ⟨j, by rw [hsupp]; exact hj⟩))
    (fun j ↦ by
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · left; rw [show j = ⟨0, hℓ⟩ from Fin.ext hj0]; exact h0
      · right; exact hadj0 j (Nat.ne_of_gt hjpos))
    (fun j ↦ by
      have hge := greedyRun_no_crash_lt hℓ hGK hUmb hinj h0 hdeg0 hloc j
      rcases Nat.lt_or_ge (t j).val (n - 1) with hlt | hge1
      · right; exact hadj_last (t j) hge hlt
      · left; exact Fin.ext (le_antisymm (Nat.le_sub_one_of_lt (t j).isLt) hge1))
    hs_avoid ht_avoid ?_
  intro j
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · have hj_eq : j = ⟨0, hℓ⟩ := Fin.ext hj0
    by_cases htv : t j = v
    · have h3 : 3 ≤ (P j).support.length := by
        rcases hno_0n with rfl | hno_adj
        · have hsub : (Finset.univ : Finset (Fin n)) ⊆ ((P j).support).toFinset := fun x _ ↦ by
            have hx := hvis_univ ▸ Finset.mem_univ x; rw [mem_greedyVisited_iff] at hx
            rcases hx with ⟨q, hq⟩; rw [List.mem_toFinset, hsupp, ← Subsingleton.elim q j]; exact hq
          have hle := Finset.card_le_card hsub; rw [Finset.card_univ, Fintype.card_fin] at hle
          exact (by omega : 3 ≤ n).trans (hle.trans (List.toFinset_card_le _))
        · have hlen_ge2 : 2 ≤ (P j).length := by
            by_contra hlt2; have hle1 : (P j).length ≤ 1 := by omega
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hl0 | hl1
            · have hs_t := (P j).eq_of_length_eq_zero hl0
              dsimp only [s] at hs_t; rw [hj_eq, h0] at hs_t; rw [hj_eq] at htv
              exact huv (hs_t.trans htv)
            · have hadj_st := (P j).adj_of_length_eq_one hl1
              dsimp only [s] at hadj_st; rw [hj_eq, h0] at hadj_st; rw [hj_eq] at htv
              rw [htv] at hadj_st; exact hno_adj hadj_st
          rw [Walk.length_support]; omega
      have hnodup : (P j).support.Nodup := by
        rw [hsupp, greedyRun_def]; exact greedyStateSeq_nodup G hinj (n + ℓ) j
      have h0_eq : (P j).support[0]'(by omega) = u := by
        have := (P j).head_support; rw [List.head_eq_getElem] at this
        exact this.trans (by dsimp only [s]; rw [hj_eq, h0])
      have hlast_eq : (P j).support[(P j).support.length - 1]'(by omega) = v := by
        have := (P j).getLast_support; rw [List.getLast_eq_getElem] at this; exact this.trans htv
      refine ⟨(P j).support[1]'(by omega), List.getElem_mem (by omega), ?_, ?_⟩
      · intro hzu; have := hnodup.getElem_inj_iff.mp (hzu.trans h0_eq.symm); omega
      · intro hzv; have := hnodup.getElem_inj_iff.mp (hzv.trans hlast_eq.symm); omega
    · refine ⟨t j, by rw [hsupp, greedyRun_def]; exact greedyEnd_mem G starts (n + ℓ) j, ?_, htv⟩
      intro htu; have hge := greedyRun_no_crash_lt hℓ hGK hUmb hinj h0 hdeg0 hloc j
      have := congrArg Fin.val htu; dsimp [t, u] at this; omega
  · have hj_ne0 : j ≠ ⟨0, hℓ⟩ := fun h ↦ by rw [h] at hjpos; exact Nat.lt_irrefl 0 hjpos
    have hno_adj : ¬ G.Adj u v := hno_0n.resolve_left (by omega)
    have hs_mem : s j ∈ (P j).support := by
      rw [hsupp, greedyRun_def]
      exact (greedyStateSeq_prefix G starts (Nat.zero_le (n + ℓ)) j).subset (by simp [s])
    refine ⟨s j, hs_mem, fun hsu ↦ hj_ne0 (hinj (hsu.trans h0.symm)), fun hsv ↦ ?_⟩
    apply hno_adj; dsimp only [u, v]; rw [← hsv]; exact hadj0 j (Nat.ne_of_gt hjpos)

private lemma ncard_neighborSet_le_sub_one {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) :
    (G.neighborSet x).ncard ≤ n - 1 := by
  have hsub : G.neighborSet x ⊆ Set.univ \ {x} := fun y hy ↦
    ⟨Set.mem_univ _, fun hmem ↦ G.ne_of_adj hy (Set.mem_singleton_iff.mp hmem).symm⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hcard : (Set.univ \ ({x} : Set (Fin n))).ncard = n - 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ x)) (Set.toFinite _)]; simp
  omega

private lemma deg_seq_n_ge_k_add_two {n k ℓ : ℕ} {G : SimpleGraph (Fin n)} (hℓ2 : 2 ≤ ℓ)
    (hn : ℓ + 2 ≤ n)
    (hdeg : ∀ i : Fin n,
      min (ℓ + i.val) (min (k + ℓ) (k + (n - 1 - i.val))) ≤ (G.neighborSet i).ncard) :
    k + 2 ≤ n := by
  by_contra hlt; let j : Fin n := ⟨n - 2, by omega⟩
  have h1 := hdeg j; have hj_val : j.val = n - 2 := rfl; rw [hj_val] at h1
  have h2 := ncard_neighborSet_le_sub_one G j; omega

private lemma deg_seq_loc {n k ℓ : ℕ} {G : SimpleGraph (Fin n)} (hℓk : ℓ ≤ k)
    (hdeg : ∀ i : Fin n,
      min (ℓ + i.val) (min (k + ℓ) (k + (n - 1 - i.val))) ≤ (G.neighborSet i).ncard)
    {i : Fin n} (hi : i.val < n - ℓ) :
    {w : Fin n | w < i ∧ ((pathGraph n).graphPower k).Adj w i}.ncard + ℓ ≤
      (G.neighborSet i).ncard := by
  classical
  let L_K := Finset.univ.filter fun w : Fin n ↦ w < i ∧ ((pathGraph n).graphPower k).Adj w i
  have hcard_LK : {w : Fin n | w < i ∧ ((pathGraph n).graphPower k).Adj w i}.ncard = L_K.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [L_K]
  have hL_card : L_K.card = min i.val k := by
    symm; rw [← Fintype.card_fin (min i.val k), ← Finset.card_univ]
    refine Finset.card_bij (s := (Finset.univ : Finset (Fin (min i.val k)))) (t := L_K)
      (fun a _ ↦ ⟨i.val - (a.val + 1), by have := a.isLt; omega⟩)
      (fun a _ ↦ by
        have ha := a.isLt; rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega), ?_⟩
        rw [graphPower_pathGraph_adj]
        exact ⟨Fin.ext_iff.ne.mpr (by dsimp; omega), by dsimp; omega⟩)
      (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun w hw ↦ by
        rw [Finset.mem_filter, graphPower_pathGraph_adj] at hw
        have hwi := hw.2.1; have hdist : i.val - w.val ≤ k := by have := hw.2.2.2; omega
        exact ⟨⟨i.val - w.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
  rw [hcard_LK, hL_card]; have hdi := hdeg i; omega

private lemma deg_seq_adj_last {n k ℓ : ℕ} {G : SimpleGraph (Fin n)} (hℓk : ℓ ≤ k)
    (hn : ℓ + 2 ≤ n) (hbw : G ≤ (pathGraph n).graphPower k)
    (hdeg : ∀ i : Fin n,
      min (ℓ + i.val) (min (k + ℓ) (k + (n - 1 - i.val))) ≤ (G.neighborSet i).ncard)
    {u : Fin n} (hge : n - ℓ ≤ u.val) (hlt : u.val < n - 1) :
    G.Adj u ⟨n - 1, by omega⟩ := by
  let K := (pathGraph n).graphPower k
  have hK_deg : (K.neighborSet u).ncard = min u.val k + min (n - 1 - u.val) k :=
    ncard_neighborSet_graphPower_pathGraph n k u
  have hG_le_n1 := ncard_neighborSet_le_sub_one G u
  have hdu := hdeg u; have hku : k ≤ u.val := by omega
  have hK_eq : (K.neighborSet u).ncard = k + (n - 1 - u.val) := by rw [hK_deg]; omega
  have hset_eq : G.neighborSet u = K.neighborSet u :=
    Set.eq_of_subset_of_ncard_le (neighborSet_mono hbw u) (by omega) (Set.toFinite _)
  have hK_adj : ⟨n - 1, by omega⟩ ∈ K.neighborSet u := by
    rw [mem_neighborSet, graphPower_pathGraph_adj]
    exact ⟨Fin.ext_iff.ne.mpr (by dsimp; omega), by dsimp; omega⟩
  rw [← hset_eq, mem_neighborSet] at hK_adj; exact hK_adj

/-- `Fin n` version of Theorem 5: if `G ≤ (pathGraph n).graphPower k` and every
vertex `i` satisfies `deg_G(i) ≥ min (ℓ + i) (min (k + ℓ) (k + n - 1 - i))`, then `G` contains a
spanning subdivision of `K_{2, ℓ}` rooted at `0` and `n - 1`. -/
theorem isRootedKTwoLSpanningSubdivision_fin_of_degree_seq {n k ℓ : ℕ} {G : SimpleGraph (Fin n)}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hn : ℓ + 2 ≤ n) (hbw : G ≤ (pathGraph n).graphPower k)
    (hdeg : ∀ i : Fin n,
      min (ℓ + i.val) (min (k + ℓ) (k + (n - 1 - i.val))) ≤ (G.neighborSet i).ncard) :
    G.IsRootedKTwoLSpanningSubdivision ℓ ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  let _ : NeZero n := ⟨by omega⟩
  have hdeg0 : ℓ ≤ (G.neighborSet ⟨0, by omega⟩).ncard := by
    have h0 := hdeg ⟨0, by omega⟩; simp only [add_zero, tsub_zero] at h0; omega
  have hno_0n : ℓ = 1 ∨ ¬ G.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
    rcases Nat.eq_or_lt_of_le hℓ with rfl | hℓ2
    · exact .inl rfl
    · right; have hkn := deg_seq_n_ge_k_add_two hℓ2 hn hdeg; intro hadj
      have hK := hbw hadj; rw [graphPower_pathGraph_adj] at hK; dsimp at hK; omega
  refine greedyRun_isRootedKTwoLSpanningSubdivision hℓ hn hbw
    (hasLeftUmbrella_graphPower_pathGraph n k) (greedyStarts_injective G hdeg0)
    (greedyStarts_of_val_eq_zero G rfl) hdeg0
    (fun j hj ↦ greedyStarts_adj_zero G hdeg0 (Nat.pos_of_ne_zero hj))
    (fun u hge hlt ↦ deg_seq_adj_last hℓk hn hbw hdeg hge hlt) hno_0n
    (fun i _ hi ↦ .inl (deg_seq_loc hℓk hdeg hi))

/-- Theorem 5 (`main.tex:109-114`): if `k ≥ ℓ ≥ 1`, `n ≥ ℓ + 2`,
`v : Fin n ≃ V` witnesses `bw(G) ≤ k`, and every `i : Fin n` satisfies
`deg_G(v i) ≥ min (ℓ + i) (k + ℓ) (k + n - 1 - i)`, then `G` contains a spanning subdivision of
`K_{2, ℓ}` rooted at `v 0` and `v (n - 1)`. -/
theorem isRootedKTwoLSpanningSubdivision_of_degree_seq {V : Type*} {n k ℓ : ℕ}
    (G : SimpleGraph V) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hn : ℓ + 2 ≤ n) (v : Fin n ≃ V)
    (hbw : ∀ ⦃i j : Fin n⦄, G.Adj (v i) (v j) → Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ k)
    (hdeg : ∀ i : Fin n,
      min (ℓ + i.val) (min (k + ℓ) (k + (n - 1 - i.val))) ≤ (G.neighborSet (v i)).ncard) :
    G.IsRootedKTwoLSpanningSubdivision ℓ (v ⟨0, by omega⟩) (v ⟨n - 1, by omega⟩) := by
  let e : G.comap v ≃g G := Iso.comap v G
  have hbw' : G.comap v ≤ (pathGraph n).graphPower k := fun i j hij ↦ by
    rw [graphPower_pathGraph_adj]; exact ⟨(G.comap v).ne_of_adj hij, hbw hij⟩
  have hdeg' : ∀ i : Fin n,
      min (ℓ + i.val) (min (k + ℓ) (k + (n - 1 - i.val))) ≤
        ((G.comap v).neighborSet i).ncard := fun i ↦ by
    have hcard : ((G.comap v).neighborSet i).ncard = (G.neighborSet (v i)).ncard := by
      rw [← Set.ncard_image_of_injective _ e.injective, e.image_neighborSet, Iso.comap_apply]
    rw [hcard]; exact hdeg i
  exact (e.isRootedKTwoLSpanningSubdivision_iff ℓ ⟨0, by omega⟩ ⟨n - 1, by omega⟩).mp
    (isRootedKTwoLSpanningSubdivision_fin_of_degree_seq hℓ hℓk hn hbw' hdeg')

/-- Direct specialization of Claim 7 under the degree-sequence hypotheses of
Theorem 5: no path generated by the greedy algorithm crashes at a vertex with 1-based
index `≤ n - ℓ`. -/
theorem greedyAlgorithm_no_crash_le {n k ℓ : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hbw : G ≤ (pathGraph n).graphPower k)
    (hdeg : ∀ i : Fin n,
      min (ℓ + i.val) (min (k + ℓ) (k + (n - 1 - i.val))) ≤ (G.neighborSet i).ncard)
    (t : ℕ) (j : Fin ℓ)
    (hle : (greedyEnd G (greedyStarts G ℓ) t j).val + 1 ≤ n - ℓ) :
    (greedyStateSeq G (greedyStarts G ℓ) t).crashed j = false := by
  have hdeg0 : ℓ ≤ (G.neighborSet ⟨0, NeZero.pos n⟩).ncard := by
    have h0 := hdeg ⟨0, NeZero.pos n⟩; simp only [add_zero, tsub_zero] at h0; omega
  by_contra hnot
  have hge := greedyStateSeq_no_crash_lt hℓ hbw (hasLeftUmbrella_graphPower_pathGraph n k)
    (greedyStarts_injective G hdeg0) (greedyStarts_of_val_eq_zero G rfl) hdeg0
    (fun i _ hi ↦ .inl (deg_seq_loc hℓk hdeg hi)) t j (Bool.eq_true_of_not_eq_false hnot)
  omega

/-- Direct specialization of Claim 8 under the degree-sequence hypotheses of
Theorem 5: if `i` is unvisited at termination of `greedyRun G (greedyStarts G ℓ)`, then
some right neighbor of `i` is also unvisited. -/
theorem greedyAlgorithm_gap_has_right_neighbor_gap {n k ℓ : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hbw : G ≤ (pathGraph n).graphPower k)
    (hdeg : ∀ i : Fin n,
      min (ℓ + i.val) (min (k + ℓ) (k + (n - 1 - i.val))) ≤ (G.neighborSet i).ncard)
    {i : Fin n} (hgap : i ∉ greedyVisited (greedyRun G (greedyStarts G ℓ))) :
    ∃ u : Fin n, i < u ∧ G.Adj i u ∧ u ∉ greedyVisited (greedyRun G (greedyStarts G ℓ)) := by
  have hdeg0 : ℓ ≤ (G.neighborSet ⟨0, NeZero.pos n⟩).ncard := by
    have h0 := hdeg ⟨0, NeZero.pos n⟩; simp only [add_zero, tsub_zero] at h0; omega
  have hi_lt : i.val < n - ℓ := by
    by_contra hge; push Not at hge
    obtain ⟨j, hj⟩ := greedyRun_endpoints_eq_right hℓ hbw
      (hasLeftUmbrella_graphPower_pathGraph n k) (greedyStarts_injective G hdeg0)
      (greedyStarts_of_val_eq_zero G rfl) hdeg0
      (fun x _ hx ↦ .inl (deg_seq_loc hℓk hdeg hx)) i hge
    exact hgap (by
      rw [greedyRun_def, mem_greedyVisited_iff]
      exact ⟨j, hj ▸ greedyEnd_mem G (greedyStarts G ℓ) (n + ℓ) j⟩)
  exact greedyRun_exists_right_gap hℓ hbw (hasLeftUmbrella_graphPower_pathGraph n k)
    (greedyStarts_injective G hdeg0) (greedyStarts_of_val_eq_zero G rfl) hdeg0
    (fun x _ hx ↦ .inl (deg_seq_loc hℓk hdeg hx)) hi_lt hgap

end Papers.arxiv_2407_05889
