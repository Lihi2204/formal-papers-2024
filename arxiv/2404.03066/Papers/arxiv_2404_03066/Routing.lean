module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matin Macktoobian, Zhan Shu, Qing Zhao,
   "Traffic Divergence Theory: An Analysis Formalism for Dynamic Networks", arXiv:2404.03066 (v1),
   https://arxiv.org/abs/2404.03066 (DOI: 10.1109/ACCESS.2024.3383436). Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2404_03066.Basic
public import Papers.arxiv_2404_03066.MaximalDistribution
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.Chain

/-!
# Traffic Divergence Theory: Congestion-Avoiding Minimum-Hop Routing

Formalizes the two-phase congestion-avoiding minimum-hop router on finite `SimpleGraph V`
networks, shortest-path and per-hop optimality, route traffic divergence integration, and concrete
examples under standard Lean axioms (`arXiv:2404.03066v1`, `alg.pdf` and Section 4.1 of
`paper.tex`):
- `phaseOneHopCount`, `adjMatrix_pow_ne_zero_iff_exists_walk`, `phaseOneHopCount_eq_dist`:
  minimum-hop discovery via `G.adjMatrix ℕ ^ k` and identification with `G.dist u v`.
- `candidateSet`, `candidateSet_nonempty`, `mem_candidateSet_spec`,
  `candidateSet_zero_eq_singleton`: backward shortest-path predecessor candidate sets.
- `nodeDiscrepancy`, `maxNeighborDiscrepancy`, `exists_optimal_nextHop`, `selectNextHop`:
  `ℓ¹` and `ℓ^∞` neighbor-rate discrepancy scores (resolving Line 10 of `alg.pdf`) and
  `<`-tie-broken selection.
- `congestionAvoidingRouter`, `congestionAvoidingRouter_isShortestPath`, `routerRouteSet`,
  `congestionAvoidingRouter_routeTD_eq_sum_map`: router correctness, route-set TD decomposition,
  and `exampleThreeGraph` / `diamondRouterGraph` verifications.
-/

public section

namespace Papers.arxiv_2404_03066

open SimpleGraph

section PhaseOne

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Minimal `k < Fintype.card V` with `(G.adjMatrix ℕ ^ k) u v ≠ 0`, or `0` if none exists. -/
def phaseOneHopCount (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  ((List.range (Fintype.card V)).find? fun k ↦ decide ((G.adjMatrix ℕ ^ k) u v ≠ 0)).getD 0

/-- Unapplied definitional expansion of `phaseOneHopCount`. -/
theorem phaseOneHopCount_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    phaseOneHopCount G = fun u v ↦ ((List.range (Fintype.card V)).find?
      fun k ↦ decide ((G.adjMatrix ℕ ^ k) u v ≠ 0)).getD 0 := by rfl

/-- Evaluation of `phaseOneHopCount` on vertices `u` and `v`. -/
@[simp, grind =]
theorem phaseOneHopCount_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    phaseOneHopCount G u v = ((List.range (Fintype.card V)).find?
      fun k ↦ decide ((G.adjMatrix ℕ ^ k) u v ≠ 0)).getD 0 := by rfl

/-- `(G.adjMatrix ℕ ^ k) u v ≠ 0` iff there is a walk of length `k` from `u` to `v` in `G`. -/
theorem adjMatrix_pow_ne_zero_iff_exists_walk (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (u v : V) :
    (G.adjMatrix ℕ ^ k) u v ≠ 0 ↔ ∃ p : G.Walk u v, p.length = k := by
  rw [G.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id, ← Nat.pos_iff_ne_zero,
    Fintype.card_pos_iff]
  exact ⟨fun ⟨⟨p, hp⟩⟩ ↦ ⟨p, hp⟩, fun ⟨p, hp⟩ ↦ ⟨⟨p, hp⟩⟩⟩

/-- Entry `(u, v)` of `G.adjMatrix ℕ` is nonzero if and only if `G.Adj u v`. -/
theorem adjMatrix_nat_ne_zero_iff_adj {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (u v : W) : G.adjMatrix ℕ u v ≠ 0 ↔ G.Adj u v := by
  rw [adjMatrix_apply]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ one_ne_zero⟩
  · exact ⟨fun h0 ↦ (h0 rfl).elim, fun hadj ↦ (h hadj).elim⟩

/-- Whenever `G.Reachable u v`, `phaseOneHopCount G u v` equals `G.dist u v`. -/
theorem phaseOneHopCount_eq_dist (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (hr : G.Reachable u v) : phaseOneHopCount G u v = G.dist u v := by
  obtain ⟨p, hp_path, hp_len⟩ := hr.exists_path_of_dist
  have hd_lt : G.dist u v < Fintype.card V := hp_len ▸ hp_path.length_lt
  have hd_ne : (G.adjMatrix ℕ ^ G.dist u v) u v ≠ 0 :=
    (adjMatrix_pow_ne_zero_iff_exists_walk G (G.dist u v) u v).mpr ⟨p, hp_len⟩
  rw [phaseOneHopCount_apply]
  set pred : ℕ → Bool := fun k ↦ decide ((G.adjMatrix ℕ ^ k) u v ≠ 0)
  have hex : ∃ k ∈ List.range (Fintype.card V), pred k = true :=
    ⟨G.dist u v, List.mem_range.mpr hd_lt, decide_eq_true hd_ne⟩
  rcases Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex) with ⟨k₀, hk₀⟩
  rw [hk₀, Option.getD_some]
  have hpred_k₀ : pred k₀ = true := List.find?_some hk₀
  obtain ⟨q₀, hq₀⟩ :=
    (adjMatrix_pow_ne_zero_iff_exists_walk G k₀ u v).mp (of_decide_eq_true hpred_k₀)
  have hd_le_k₀ : G.dist u v ≤ k₀ := hq₀ ▸ G.dist_le q₀
  rcases List.find?_eq_some_iff_append.mp hk₀ with ⟨_, xs, ys, hxs_eq, hxs_not⟩
  have hpw : List.Pairwise (· < ·) (xs ++ k₀ :: ys) := hxs_eq ▸ List.pairwise_lt_range
  have hys : ∀ y ∈ ys, k₀ < y := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1
  rcases List.mem_append.mp (hxs_eq ▸ List.mem_range.mpr hd_lt) with hmem_xs | hmem_tail
  · exact absurd (decide_eq_true hd_ne) (by simpa [pred] using hxs_not _ hmem_xs)
  · rcases List.mem_cons.mp hmem_tail with heq | hmem_ys
    · exact heq.symm
    · exact absurd (hys _ hmem_ys) (not_lt_of_ge hd_le_k₀)

/-- For any reachable pair `(u, v)`, `phaseOneHopCount G u v < Fintype.card V`. -/
theorem phaseOneHopCount_lt_card (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (hr : G.Reachable u v) : phaseOneHopCount G u v < Fintype.card V := by
  obtain ⟨p, hp_path, hp_len⟩ := hr.exists_path_of_dist
  rw [phaseOneHopCount_eq_dist G hr, ← hp_len]; exact hp_path.length_lt

/-- At `k = phaseOneHopCount G u v`, `(G.adjMatrix ℕ ^ k) u v ≠ 0` when `G.Reachable u v`. -/
theorem adjMatrix_pow_phaseOneHopCount_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hr : G.Reachable u v) :
    (G.adjMatrix ℕ ^ phaseOneHopCount G u v) u v ≠ 0 := by
  obtain ⟨p, _, hp_len⟩ := hr.exists_path_of_dist
  rw [phaseOneHopCount_eq_dist G hr, adjMatrix_pow_ne_zero_iff_exists_walk]; exact ⟨p, hp_len⟩

/-- Every power `k < phaseOneHopCount G u v` has `(G.adjMatrix ℕ ^ k) u v = 0` when reachable. -/
theorem adjMatrix_pow_eq_zero_of_lt_phaseOneHopCount (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hr : G.Reachable u v) {k : ℕ} (hk : k < phaseOneHopCount G u v) :
    (G.adjMatrix ℕ ^ k) u v = 0 := by
  rw [phaseOneHopCount_eq_dist G hr] at hk; by_contra hne
  obtain ⟨q, hq⟩ := (adjMatrix_pow_ne_zero_iff_exists_walk G k u v).mp hne
  exact absurd (hq ▸ G.dist_le q) (not_le_of_gt hk)

end PhaseOne

section PhaseTwoCandidates

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Backward candidate finset of vertices `z` at `rem` hops from `u` and adjacent to `cur`. -/
def candidateSet (G : SimpleGraph V) [DecidableRel G.Adj] (u cur : V) (rem : ℕ) : Finset V :=
  Finset.univ.filter fun z ↦ (G.adjMatrix ℕ ^ rem) u z ≠ 0 ∧ G.adjMatrix ℕ z cur ≠ 0

/-- Unapplied definitional expansion of `candidateSet`. -/
theorem candidateSet_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    candidateSet G = fun u cur rem ↦
      Finset.univ.filter fun z ↦ (G.adjMatrix ℕ ^ rem) u z ≠ 0 ∧ G.adjMatrix ℕ z cur ≠ 0 := by rfl

/-- Membership characterization for `candidateSet`. -/
@[simp, grind =]
theorem mem_candidateSet_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u cur z : V} {rem : ℕ} :
    z ∈ candidateSet G u cur rem ↔
      (G.adjMatrix ℕ ^ rem) u z ≠ 0 ∧ G.adjMatrix ℕ z cur ≠ 0 := by simp [candidateSet]

/-- Nonemptiness of `candidateSet G u cur rem` when `G.Reachable u cur` and `dist = rem + 1`. -/
theorem candidateSet_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] {u cur : V} {rem : ℕ}
    (hr : G.Reachable u cur) (hdist : G.dist u cur = rem + 1) :
    (candidateSet G u cur rem).Nonempty := by
  obtain ⟨p, _, hp_len⟩ := hr.exists_path_of_dist
  have hp_not_nil : ¬ p.Nil := fun hnil ↦ by
    rw [Walk.length_eq_zero_iff.mpr hnil, hdist] at hp_len; omega
  refine ⟨p.penultimate, mem_candidateSet_iff.mpr ⟨?_, ?_⟩⟩
  · exact (adjMatrix_pow_ne_zero_iff_exists_walk G rem u _).mpr
      ⟨p.dropLast, by rw [Walk.length_dropLast, hp_len, hdist]; omega⟩
  · exact (adjMatrix_nat_ne_zero_iff_adj G p.penultimate cur).mpr (p.adj_penultimate hp_not_nil)

/-- Metric characterization of `z ∈ candidateSet G u cur rem` when `G.dist u cur = rem + 1`. -/
theorem mem_candidateSet_spec (G : SimpleGraph V) [DecidableRel G.Adj] {u cur z : V} {rem : ℕ}
    (hdist : G.dist u cur = rem + 1) :
    z ∈ candidateSet G u cur rem ↔ G.Adj z cur ∧ G.Reachable u z ∧ G.dist u z = rem := by
  rw [mem_candidateSet_iff, adjMatrix_pow_ne_zero_iff_exists_walk, adjMatrix_nat_ne_zero_iff_adj]
  refine ⟨fun ⟨⟨q, hq⟩, hadj⟩ ↦ ?_, fun ⟨hadj, hr_uz, hdist_uz⟩ ↦ ?_⟩
  · have hr_uz : G.Reachable u z := q.reachable
    have hle : G.dist u z ≤ rem := hq ▸ G.dist_le q
    obtain ⟨p₀, hp₀⟩ := hr_uz.exists_walk_length_eq_dist
    have hwalk := G.dist_le (p₀.concat hadj)
    simp only [Walk.length_concat, hp₀, hdist] at hwalk; exact ⟨hadj, hr_uz, by omega⟩
  · obtain ⟨p₀, hp₀⟩ := hr_uz.exists_walk_length_eq_dist
    exact ⟨⟨p₀, hp₀.trans hdist_uz⟩, hadj⟩

/-- At `rem = 0`, if `G.Adj u cur`, `candidateSet G u cur 0` collapses to `{u}`. -/
theorem candidateSet_zero_eq_singleton (G : SimpleGraph V) [DecidableRel G.Adj] {u cur : V}
    (hadj : G.Adj u cur) : candidateSet G u cur 0 = {u} := by
  ext z
  rw [mem_candidateSet_iff, pow_zero, Matrix.one_apply, adjMatrix_nat_ne_zero_iff_adj,
    Finset.mem_singleton]
  split_ifs with huz
  · subst huz; exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨one_ne_zero, hadj⟩⟩
  · exact ⟨fun ⟨h0, _⟩ ↦ (h0 rfl).elim, fun hzu ↦ (huz hzu.symm).elim⟩

end PhaseTwoCandidates

section DiscrepancyAndSelection

variable {V : Type*}

/-- Neighborhood `ℓ¹` relative traffic rate discrepancy of switch `z` in `G`. -/
noncomputable def nodeDiscrepancy [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (square : V → ℝ) (z : V) : ℝ :=
  ∑ y ∈ G.neighborFinset z, |relTrafficRate square z y - 1|

/-- Unapplied definitional expansion of `nodeDiscrepancy`. -/
theorem nodeDiscrepancy_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (square : V → ℝ) :
    nodeDiscrepancy G square =
      fun z ↦ ∑ y ∈ G.neighborFinset z, |relTrafficRate square z y - 1| := by rfl

/-- Evaluation of `nodeDiscrepancy` at switch `z`. -/
@[simp, grind =]
theorem nodeDiscrepancy_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (square : V → ℝ) (z : V) :
    nodeDiscrepancy G square z =
      ∑ y ∈ G.neighborFinset z, |relTrafficRate square z y - 1| := by rfl

/-- Nonnegativity of `nodeDiscrepancy`. -/
theorem nodeDiscrepancy_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (square : V → ℝ) (z : V) : 0 ≤ nodeDiscrepancy G square z :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Under local maximal traffic distribution on `G`, `nodeDiscrepancy G square z = 0`. -/
theorem nodeDiscrepancy_eq_zero_of_local [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {square : V → ℝ} (hloc : IsLocallyMaximallyDistributed G square) (z : V) :
    nodeDiscrepancy G square z = 0 := by
  rw [nodeDiscrepancy_apply]; refine Finset.sum_eq_zero fun y hy ↦ ?_
  rw [(isLocallyMaximallyDistributed_iff.mp hloc) z y ((mem_neighborFinset G z y).mp hy),
    sub_self, abs_zero]

/-- Under `ε`-neighborhood distribution, `nodeDiscrepancy G square z ≤ (G.degree z : ℝ) * ε`. -/
theorem nodeDiscrepancy_le_of_epsilon [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {square : V → ℝ} {ε : ℝ} (heps : IsEpsilonDistributed G square ε) (z : V) :
    nodeDiscrepancy G square z ≤ (G.degree z : ℝ) * ε := by
  rw [nodeDiscrepancy_apply]
  refine (Finset.sum_le_sum fun y hy ↦
    (isEpsilonDistributed_iff.mp heps) z y ((mem_neighborFinset G z y).mp hy)).trans_eq ?_
  rw [Finset.sum_const, G.card_neighborFinset_eq_degree z, nsmul_eq_mul]

/-- Neighborhood `ℓ^∞` relative traffic rate discrepancy of switch `z` (`0` if isolated). -/
noncomputable def maxNeighborDiscrepancy [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (square : V → ℝ) (z : V) : ℝ :=
  if h : (G.neighborFinset z).Nonempty then
    (G.neighborFinset z).sup' h fun y ↦ |relTrafficRate square z y - 1| else 0

/-- Unapplied definitional expansion of `maxNeighborDiscrepancy`. -/
theorem maxNeighborDiscrepancy_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (square : V → ℝ) :
    maxNeighborDiscrepancy G square = fun z ↦ if h : (G.neighborFinset z).Nonempty then
      (G.neighborFinset z).sup' h fun y ↦ |relTrafficRate square z y - 1| else 0 := by rfl

/-- Evaluation of `maxNeighborDiscrepancy` at switch `z`. -/
@[simp, grind =]
theorem maxNeighborDiscrepancy_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (square : V → ℝ) (z : V) :
    maxNeighborDiscrepancy G square z = if h : (G.neighborFinset z).Nonempty then
      (G.neighborFinset z).sup' h fun y ↦ |relTrafficRate square z y - 1| else 0 := by rfl

/-- Nonnegativity of `maxNeighborDiscrepancy`. -/
theorem maxNeighborDiscrepancy_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (square : V → ℝ) (z : V) : 0 ≤ maxNeighborDiscrepancy G square z := by
  rw [maxNeighborDiscrepancy_apply]; split_ifs with h
  · obtain ⟨y, hy⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (f := fun w ↦ |relTrafficRate square z w - 1|) hy)
  · exact le_refl 0

/-- Every neighbor `y ∈ G.neighborFinset z` is bounded by `maxNeighborDiscrepancy G square z`. -/
theorem abs_relTrafficRate_sub_one_le_maxNeighborDiscrepancy [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (square : V → ℝ) {z y : V} (hy : y ∈ G.neighborFinset z) :
    |relTrafficRate square z y - 1| ≤ maxNeighborDiscrepancy G square z := by
  rw [maxNeighborDiscrepancy_apply]; split_ifs with hne
  · exact Finset.le_sup' (f := fun w ↦ |relTrafficRate square z w - 1|) hy
  · exact (hne ⟨y, hy⟩).elim

/-- Upper bound comparing `nodeDiscrepancy` against degree times `maxNeighborDiscrepancy`. -/
theorem nodeDiscrepancy_le_degree_mul_maxNeighborDiscrepancy [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (square : V → ℝ) (z : V) :
    nodeDiscrepancy G square z ≤ (G.degree z : ℝ) * maxNeighborDiscrepancy G square z := by
  rw [nodeDiscrepancy_apply]
  refine (Finset.sum_le_sum fun y hy ↦
    abs_relTrafficRate_sub_one_le_maxNeighborDiscrepancy G square hy).trans_eq ?_
  rw [Finset.sum_const, G.card_neighborFinset_eq_degree z, nsmul_eq_mul]

/-- Existence of a score-minimizing candidate in any nonempty finite vertex set `S`. -/
theorem exists_optimal_nextHop (score : V → ℝ) (S : Finset V) (hS : S.Nonempty) :
    ∃ z ∈ S, ∀ w ∈ S, score z ≤ score w := by simpa using S.exists_min_image score hS

private lemma filter_score_le_inf'_nonempty (score : V → ℝ) {S : Finset V} (hS : S.Nonempty) :
    (S.filter fun z ↦ score z ≤ S.inf' hS score).Nonempty := by
  rcases S.exists_mem_eq_inf' hS score with ⟨z, hzS, hzeq⟩
  exact ⟨z, Finset.mem_filter.mpr ⟨hzS, hzeq.symm.le⟩⟩

/-- Deterministic `<`-tie-broken minimizer of `score` over a nonempty candidate finset `S`. -/
noncomputable def selectNextHop [LinearOrder V] (score : V → ℝ) (S : Finset V)
    (hS : S.Nonempty) : V :=
  (S.filter fun z ↦ score z ≤ S.inf' hS score).min' (filter_score_le_inf'_nonempty score hS)

/-- Membership of `selectNextHop score S hS` in the candidate finset `S`. -/
theorem selectNextHop_mem [LinearOrder V] (score : V → ℝ) {S : Finset V} (hS : S.Nonempty) :
    selectNextHop score S hS ∈ S :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (filter_score_le_inf'_nonempty score hS))).1

/-- Score minimality of `selectNextHop score S hS` over all `w ∈ S`. -/
theorem selectNextHop_le [LinearOrder V] (score : V → ℝ) {S : Finset V} (hS : S.Nonempty)
    {w : V} (hw : w ∈ S) : score (selectNextHop score S hS) ≤ score w :=
  le_trans (Finset.mem_filter.mp (Finset.min'_mem _ (filter_score_le_inf'_nonempty score hS))).2
    (Finset.inf'_le score hw)

/-- Among candidates `w ∈ S` with `score w ≤ score (selectNextHop score S hS)`, `selectNextHop` is
`<`-minimal in `V`. -/
theorem selectNextHop_tie_break [LinearOrder V] (score : V → ℝ) {S : Finset V} (hS : S.Nonempty)
    {w : V} (hw : w ∈ S) (hle : score w ≤ score (selectNextHop score S hS)) :
    selectNextHop score S hS ≤ w := by
  have hinf : score (selectNextHop score S hS) ≤ S.inf' hS score :=
    (Finset.mem_filter.mp (Finset.min'_mem _ (filter_score_le_inf'_nonempty score hS))).2
  exact Finset.min'_le (S.filter fun z ↦ score z ≤ S.inf' hS score) w
    (Finset.mem_filter.mpr ⟨hw, le_trans hle hinf⟩)

/-- Unique characterization of `selectNextHop` by membership, minimality, and `<`-tie-breaking. -/
theorem selectNextHop_eq_iff [LinearOrder V] (score : V → ℝ) {S : Finset V} (hS : S.Nonempty)
    {z : V} :
    selectNextHop score S hS = z ↔
      z ∈ S ∧ (∀ w ∈ S, score z ≤ score w) ∧ ∀ w ∈ S, score w ≤ score z → z ≤ w := by
  refine ⟨fun h ↦ ?_, fun ⟨hzS, hmin, htie⟩ ↦ ?_⟩
  · subst h
    exact ⟨selectNextHop_mem score hS, fun _ hw ↦ selectNextHop_le score hS hw,
      fun _ hw hle ↦ selectNextHop_tie_break score hS hw hle⟩
  · exact le_antisymm
      (selectNextHop_tie_break score hS hzS (hmin _ (selectNextHop_mem score hS)))
      (htie _ (selectNextHop_mem score hS) (selectNextHop_le score hS hzS))

/-- Selecting from any candidate set equal to `{a}` returns `a`. -/
theorem selectNextHop_eq_of_eq_singleton [LinearOrder V] (score : V → ℝ) {S : Finset V}
    (hS : S.Nonempty) {a : V} (ha : S = {a}) : selectNextHop score S hS = a := by
  subst ha; exact Finset.mem_singleton.mp (selectNextHop_mem score hS)

end DiscrepancyAndSelection

section RouterAndCorrectness

private lemma exists_walk_of_isChain {W : Type*} {G : SimpleGraph W} :
    ∀ (L : List W) {u v : W},
      L.head? = some u → L.getLast? = some v → L.IsChain G.Adj → ∃ p : G.Walk u v, p.support = L
  | [], _, _, hhead, _, _ => by simp at hhead
  | [a], u, v, hhead, hlast, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead hlast; exact ⟨Walk.nil, rfl⟩
  | a :: b :: rest, u, v, hhead, hlast, hchain => by
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rw [List.getLast?_cons_cons] at hlast
    rcases List.isChain_cons_cons.mp hchain with ⟨hadj, hchain_tail⟩
    obtain ⟨q, hq⟩ := exists_walk_of_isChain (b :: rest) rfl hlast hchain_tail
    exact ⟨Walk.cons hadj q, by simp [hq]⟩

section ParametricRouter

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Backward hop-list accumulator tracing `rem` shortest-path steps from `cur` back to `u`. -/
noncomputable def backwardHopList (G : SimpleGraph V) [DecidableRel G.Adj] (score : V → ℝ)
    (u : V) : ℕ → V → List V
  | 0, cur => [cur]
  | rem + 1, cur =>
      if h : (candidateSet G u cur rem).Nonempty then
        cur :: backwardHopList G score u rem (selectNextHop score (candidateSet G u cur rem) h)
      else [cur]

private lemma backwardHopList_zero (G : SimpleGraph V) [DecidableRel G.Adj] (score : V → ℝ)
    (u cur : V) : backwardHopList G score u 0 cur = [cur] := by rfl

private lemma backwardHopList_succ_of_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    (score : V → ℝ) (u cur : V) (rem : ℕ) (hne : (candidateSet G u cur rem).Nonempty) :
    backwardHopList G score u (rem + 1) cur =
      cur :: backwardHopList G score u rem (selectNextHop score (candidateSet G u cur rem) hne) :=
  by rw [backwardHopList]; split_ifs; rfl

/-- Congestion-avoiding minimum-hop router returning the forward hop list from `u` to `v`. -/
noncomputable def congestionAvoidingRouter (G : SimpleGraph V) [DecidableRel G.Adj]
    (score : V → ℝ) (u v : V) : List V :=
  (backwardHopList G score u (phaseOneHopCount G u v) v).reverse

/-- Unapplied definitional expansion of `congestionAvoidingRouter`. -/
theorem congestionAvoidingRouter_def (G : SimpleGraph V) [DecidableRel G.Adj] (score : V → ℝ) :
    congestionAvoidingRouter G score =
      fun u v ↦ (backwardHopList G score u (phaseOneHopCount G u v) v).reverse := by rfl

/-- Evaluation of `congestionAvoidingRouter` on `(u, v)`. -/
@[simp, grind =]
theorem congestionAvoidingRouter_apply (G : SimpleGraph V) [DecidableRel G.Adj] (score : V → ℝ)
    (u v : V) :
    congestionAvoidingRouter G score u v =
      (backwardHopList G score u (phaseOneHopCount G u v) v).reverse := by rfl

private lemma backwardHopList_spec (G : SimpleGraph V) [DecidableRel G.Adj] (score : V → ℝ)
    (u : V) :
    ∀ (rem : ℕ) (cur : V), G.Reachable u cur → G.dist u cur = rem →
      let L := (backwardHopList G score u rem cur).reverse
      L.head? = some u ∧ L.getLast? = some cur ∧ L.length = rem + 1 ∧ L.IsChain G.Adj ∧
        (∀ (i : ℕ) (hi : i + 1 < L.length), ∀ w ∈ candidateSet G u (L[i + 1]) i,
          score (L[i]'(Nat.lt_of_succ_lt hi)) ≤ score w) := by
  intro rem
  induction rem with
  | zero =>
    intro cur hr hdist
    have hcur : u = cur := hr.dist_eq_zero_iff.mp hdist
    subst hcur; dsimp only; rw [backwardHopList_zero, List.reverse_singleton]
    exact ⟨rfl, rfl, rfl, List.isChain_singleton _, fun _ hi ↦ by simp at hi⟩
  | succ rem ih =>
    intro cur hr hdist
    have hne : (candidateSet G u cur rem).Nonempty := candidateSet_nonempty G hr hdist
    set next := selectNextHop score (candidateSet G u cur rem) hne
    rcases (mem_candidateSet_spec G hdist).mp (selectNextHop_mem score hne) with
      ⟨hadj_next, hr_next, hdist_next⟩
    rcases ih next hr_next hdist_next with ⟨hhead, hlast, hlen, hchain, hopt⟩
    set R := (backwardHopList G score u rem next).reverse
    have hR_ne : R ≠ [] := List.ne_nil_of_length_eq_add_one hlen
    dsimp only; rw [backwardHopList_succ_of_nonempty G score u cur rem hne, List.reverse_cons]
    refine ⟨(List.head?_append_of_ne_nil R hR_ne).trans hhead, List.getLast?_concat, ?_, ?_, ?_⟩
    · rw [List.length_append, hlen, List.length_singleton]
    · refine hchain.append (List.isChain_singleton cur) fun x hx y hy ↦ ?_
      rw [hlast, Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
      subst hx hy; exact hadj_next
    · intro i hi w hw
      have hi_le : i ≤ rem := by rw [List.length_append, hlen, List.length_singleton] at hi; omega
      rcases Nat.lt_or_eq_of_le hi_le with hilt | rfl
      · have hi1 : i + 1 < R.length := by omega
        have hi0 : i < R.length := by omega
        rw [List.getElem_append_left hi1] at hw; rw [List.getElem_append_left hi0]
        exact hopt i hi1 w hw
      · have hi0 : i < R.length := by omega
        have hRi : R[i] = next := by
          have hlast_eq : R.getLast hR_ne = next :=
            Option.some.inj ((List.getLast?_eq_some_getLast hR_ne).symm.trans hlast)
          rw [← hlast_eq, List.getLast_eq_getElem]; congr 1; omega
        have hRcur : (R ++ [cur])[i + 1] = cur := by
          have hidx : i + 1 = R.length := by omega
          simp [hidx]
        rw [hRcur] at hw; rw [List.getElem_append_left hi0, hRi]
        exact selectNextHop_le score hne hw

/-- For reachable `(u, v)`, `congestionAvoidingRouter G score u v` is a duplicate-free `G.Adj`
chain from `u` to `v` of length `G.dist u v + 1`. -/
theorem congestionAvoidingRouter_isShortestPath (G : SimpleGraph V) [DecidableRel G.Adj]
    (score : V → ℝ) {u v : V} (hr : G.Reachable u v) :
    let L := congestionAvoidingRouter G score u v
    L.head? = some u ∧ L.getLast? = some v ∧ L.length = G.dist u v + 1 ∧
      L.IsChain G.Adj ∧ L.Nodup := by
  dsimp only; rw [congestionAvoidingRouter_apply, phaseOneHopCount_eq_dist G hr]
  rcases backwardHopList_spec G score u (G.dist u v) v hr rfl with ⟨hhead, hlast, hlen, hchain, _⟩
  obtain ⟨p, hp_supp⟩ := exists_walk_of_isChain _ hhead hlast hchain
  have hp_len : p.length = G.dist u v := by
    have hsupp := p.length_support; rw [hp_supp, hlen] at hsupp; omega
  exact ⟨hhead, hlast, hlen, hchain, hp_supp ▸ (p.isPath_of_length_eq_dist hp_len).support_nodup⟩

/-- Every reachable routed hop list is the support of a simple shortest path `p : G.Walk u v`. -/
theorem congestionAvoidingRouter_exists_isPath (G : SimpleGraph V) [DecidableRel G.Adj]
    (score : V → ℝ) {u v : V} (hr : G.Reachable u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = G.dist u v ∧
      p.support = congestionAvoidingRouter G score u v := by
  rcases congestionAvoidingRouter_isShortestPath G score hr with ⟨hhead, hlast, hlen, hchain, _⟩
  obtain ⟨p, hp_supp⟩ := exists_walk_of_isChain _ hhead hlast hchain
  have hp_len : p.length = G.dist u v := by
    have hsupp := p.length_support; rw [hp_supp, hlen] at hsupp; omega
  exact ⟨p, p.isPath_of_length_eq_dist hp_len, hp_len, hp_supp⟩

/-- Per-hop score minimality at each hop `i` along `congestionAvoidingRouter G score u v`. -/
theorem congestionAvoidingRouter_step_minimal (G : SimpleGraph V) [DecidableRel G.Adj]
    (score : V → ℝ) {u v : V} (hr : G.Reachable u v) (i : ℕ)
    (hi : i + 1 < (congestionAvoidingRouter G score u v).length)
    {w : V} (hw : w ∈ candidateSet G u ((congestionAvoidingRouter G score u v)[i + 1]) i) :
    score ((congestionAvoidingRouter G score u v)[i]'(Nat.lt_of_succ_lt hi)) ≤ score w := by
  have heq : congestionAvoidingRouter G score u v =
      (backwardHopList G score u (G.dist u v) v).reverse := by
    rw [congestionAvoidingRouter_apply, phaseOneHopCount_eq_dist G hr]
  rcases backwardHopList_spec G score u (G.dist u v) v hr rfl with ⟨_, _, _, _, hopt⟩
  have hi' : i + 1 < (backwardHopList G score u (G.dist u v) v).reverse.length := by rwa [← heq]
  have hw' : w ∈ candidateSet G u ((backwardHopList G score u (G.dist u v) v).reverse[i + 1]) i :=
    by simpa only [heq] using hw
  simpa only [heq] using hopt i hi' w hw'

/-- Singleton route family `{(congestionAvoidingRouter G score u v).toFinset}` from `u` to `v`. -/
noncomputable def routerRouteSet (G : SimpleGraph V) [DecidableRel G.Adj] (score : V → ℝ)
    (u v : V) : Finset (Finset V) :=
  {(congestionAvoidingRouter G score u v).toFinset}

/-- Unapplied definitional expansion of `routerRouteSet`. -/
theorem routerRouteSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (score : V → ℝ) :
    routerRouteSet G score = fun u v ↦ {(congestionAvoidingRouter G score u v).toFinset} := by rfl

/-- Evaluation of `routerRouteSet` on `(u, v)`. -/
@[simp, grind =]
theorem routerRouteSet_apply (G : SimpleGraph V) [DecidableRel G.Adj] (score : V → ℝ) (u v : V) :
    routerRouteSet G score u v = {(congestionAvoidingRouter G score u v).toFinset} := by rfl

/-- Cardinality `G.dist u v + 1` of `(congestionAvoidingRouter G score u v).toFinset`. -/
theorem congestionAvoidingRouter_card_toFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (score : V → ℝ) {u v : V} (hr : G.Reachable u v) :
    (congestionAvoidingRouter G score u v).toFinset.card = G.dist u v + 1 := by
  rcases congestionAvoidingRouter_isShortestPath G score hr with ⟨_, _, hlen, _, hnodup⟩
  rw [List.toFinset_card_of_nodup hnodup, hlen]

/-- Route TD of `(congestionAvoidingRouter G score u v).toFinset` equals the sum of `nodeTD G f`
along the routed path for any reachable `(u, v)` and link flow `f` on `G`. -/
theorem congestionAvoidingRouter_routeTD_eq_sum_map (G : SimpleGraph V) [DecidableRel G.Adj]
    (score : V → ℝ) {u v : V} (hr : G.Reachable u v) {f : V → V → ℝ} (hf : IsLinkFlow G f) :
    routeTD f (congestionAvoidingRouter G score u v).toFinset =
      ((congestionAvoidingRouter G score u v).map (nodeTD G f)).sum := by
  obtain ⟨p, hp, _, hsupp⟩ := congestionAvoidingRouter_exists_isPath G score hr
  rw [← hsupp, isPath_routeTD_eq_sum_map hp hf]

/-- Summing `routeTD f` over `routerRouteSet G score u v` equals the sum of `nodeTD G f` along
`congestionAvoidingRouter G score u v` for reachable `(u, v)` and link flow `f`. -/
theorem sum_routerRouteSet_routeTD (G : SimpleGraph V) [DecidableRel G.Adj] (score : V → ℝ)
    {u v : V} (hr : G.Reachable u v) {f : V → V → ℝ} (hf : IsLinkFlow G f) :
    ∑ ρ ∈ routerRouteSet G score u v, routeTD f ρ =
      ((congestionAvoidingRouter G score u v).map (nodeTD G f)).sum := by
  rw [routerRouteSet_apply, Finset.sum_singleton,
    congestionAvoidingRouter_routeTD_eq_sum_map G score hr hf]

end ParametricRouter

/-- On `exampleThreeGraph` (`Fin 6`), routing `0` to `2` returns `[0, 1, 2]` for every score. -/
theorem congestionAvoidingRouter_exampleThreeGraph (score : Fin 6 → ℝ) :
    congestionAvoidingRouter exampleThreeGraph score 0 2 = [0, 1, 2] := by
  have h01 : exampleThreeGraph.Adj 0 1 := by simp [exampleThreeGraph_adj]
  have h12 : exampleThreeGraph.Adj 1 2 := by simp [exampleThreeGraph_adj]
  let p012 : exampleThreeGraph.Walk 0 2 := Walk.cons h01 (Walk.cons h12 Walk.nil)
  have hr : exampleThreeGraph.Reachable 0 2 := p012.reachable
  have hdist : exampleThreeGraph.dist 0 2 = 2 := by
    refine le_antisymm (exampleThreeGraph.dist_le p012) ?_
    have h1lt := hr.one_lt_dist_of_ne_of_not_adj (by decide) (by simp [exampleThreeGraph_adj])
    omega
  have hcand1 : candidateSet exampleThreeGraph 0 2 1 = {1} := by
    ext z; rw [mem_candidateSet_iff, pow_one, adjMatrix_nat_ne_zero_iff_adj,
      adjMatrix_nat_ne_zero_iff_adj, Finset.mem_singleton]
    fin_cases z <;> simp [exampleThreeGraph_adj]
  have hcand0 := candidateSet_zero_eq_singleton exampleThreeGraph h01
  have hne1 : (candidateSet exampleThreeGraph 0 2 1).Nonempty := ⟨1, by rw [hcand1]; simp⟩
  have hne0 : (candidateSet exampleThreeGraph 0 1 0).Nonempty := ⟨0, by rw [hcand0]; simp⟩
  rw [congestionAvoidingRouter_apply, phaseOneHopCount_eq_dist exampleThreeGraph hr, hdist,
    backwardHopList_succ_of_nonempty exampleThreeGraph score 0 2 1 hne1,
    selectNextHop_eq_of_eq_singleton score hne1 hcand1,
    backwardHopList_succ_of_nonempty exampleThreeGraph score 0 1 0 hne0,
    selectNextHop_eq_of_eq_singleton score hne0 hcand0, backwardHopList_zero]; rfl

/-- Four-switch diamond network on `Fin 4` with two-hop routes `0 → 1 → 3` and `0 → 2 → 3`. -/
def diamondRouterGraph : SimpleGraph (Fin 4) where
  Adj a b := ((a = 0 ∨ a = 3) ∧ (b = 1 ∨ b = 2)) ∨ ((b = 0 ∨ b = 3) ∧ (a = 1 ∨ a = 2))
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

/-- Adjacency characterization for `diamondRouterGraph`. -/
theorem diamondRouterGraph_adj (a b : Fin 4) :
    diamondRouterGraph.Adj a b ↔
      ((a = 0 ∨ a = 3) ∧ (b = 1 ∨ b = 2)) ∨ ((b = 0 ∨ b = 3) ∧ (a = 1 ∨ a = 2)) := Iff.rfl

/-- Decidable adjacency instance for `diamondRouterGraph`. -/
scoped instance instDecidableRelDiamondRouterGraphAdj : DecidableRel diamondRouterGraph.Adj :=
  fun a b ↦ decidable_of_iff _ (diamondRouterGraph_adj a b).symm

/-- On `diamondRouterGraph` with `square = ![1, 2, 1, 1]`, candidates `{1, 2}` route via `2` to
give `[0, 2, 3]` under `nodeDiscrepancy`. -/
theorem congestionAvoidingRouter_diamondRouterGraph :
    let square : Fin 4 → ℝ := ![1, 2, 1, 1]
    candidateSet diamondRouterGraph 0 3 1 = {1, 2} ∧
      congestionAvoidingRouter diamondRouterGraph
        (nodeDiscrepancy diamondRouterGraph square) 0 3 = [0, 2, 3] := by
  intro square
  have hcand1 : candidateSet diamondRouterGraph 0 3 1 = {1, 2} := by
    ext z; rw [mem_candidateSet_iff, pow_one, adjMatrix_nat_ne_zero_iff_adj,
      adjMatrix_nat_ne_zero_iff_adj]; fin_cases z <;> simp [diamondRouterGraph_adj]
  refine ⟨hcand1, ?_⟩
  have h02 : diamondRouterGraph.Adj 0 2 := by simp [diamondRouterGraph_adj]
  have h23 : diamondRouterGraph.Adj 2 3 := by simp [diamondRouterGraph_adj]
  let p023 : diamondRouterGraph.Walk 0 3 := Walk.cons h02 (Walk.cons h23 Walk.nil)
  have hr : diamondRouterGraph.Reachable 0 3 := p023.reachable
  have hdist : diamondRouterGraph.dist 0 3 = 2 := by
    refine le_antisymm (diamondRouterGraph.dist_le p023) ?_
    have h1lt := hr.one_lt_dist_of_ne_of_not_adj (by decide) (by simp [diamondRouterGraph_adj])
    omega
  have hnb1 : diamondRouterGraph.neighborFinset 1 = {0, 3} := by
    ext y; rw [mem_neighborFinset, diamondRouterGraph_adj]; fin_cases y <;> simp
  have hnb2 : diamondRouterGraph.neighborFinset 2 = {0, 3} := by
    ext y; rw [mem_neighborFinset, diamondRouterGraph_adj]; fin_cases y <;> simp
  have hdisc1 : nodeDiscrepancy diamondRouterGraph square 1 = 2 := by
    rw [nodeDiscrepancy_apply, hnb1, Finset.sum_pair (by decide)]; simp [square]; norm_num
  have hdisc2 : nodeDiscrepancy diamondRouterGraph square 2 = 0 := by
    rw [nodeDiscrepancy_apply, hnb2, Finset.sum_pair (by decide)]; simp [square]
  set sc := nodeDiscrepancy diamondRouterGraph square
  have hne1 : (candidateSet diamondRouterGraph 0 3 1).Nonempty := ⟨1, by rw [hcand1]; simp⟩
  have hmem2 : (2 : Fin 4) ∈ candidateSet diamondRouterGraph 0 3 1 := by rw [hcand1]; simp
  have hsel1 : selectNextHop sc (candidateSet diamondRouterGraph 0 3 1) hne1 = 2 := by
    have hmem : selectNextHop sc (candidateSet diamondRouterGraph 0 3 1) hne1 ∈
        ({1, 2} : Finset (Fin 4)) := hcand1 ▸ selectNextHop_mem sc hne1
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · linarith [selectNextHop_le sc hne1 hmem2, h1 ▸ hdisc1, hdisc2]
    · exact Finset.mem_singleton.mp h2
  have hcand0 := candidateSet_zero_eq_singleton diamondRouterGraph h02
  have hne0 : (candidateSet diamondRouterGraph 0 2 0).Nonempty := ⟨0, by rw [hcand0]; simp⟩
  rw [congestionAvoidingRouter_apply, phaseOneHopCount_eq_dist diamondRouterGraph hr, hdist,
    backwardHopList_succ_of_nonempty diamondRouterGraph _ 0 3 1 hne1, hsel1,
    backwardHopList_succ_of_nonempty diamondRouterGraph _ 0 2 0 hne0,
    selectNextHop_eq_of_eq_singleton _ hne0 hcand0, backwardHopList_zero]; rfl

end RouterAndCorrectness

end Papers.arxiv_2404_03066
