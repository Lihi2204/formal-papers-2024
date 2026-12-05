module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelhakim Abdellaoui, Loubna Benabbou,
   Issmail El Hallaoui, "Towards a connection between the capacitated vehicle routing problem
   and the constrained centroid-based clustering", arXiv:2403.14013,
   https://arxiv.org/abs/2403.14013. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2403_14013.Clustering

/-!
# Constrained Clustering Links, Route-Piece Relinking MILP, and Preprocessing Rules

Formalizes the pairwise link constraints from Section 5.2 and the ruin-and-recreate route-cutting
and relinking stage from Section 5.3 of *Towards a connection between the capacitated vehicle
routing problem and the constrained centroid-based clustering* (`arXiv:2403.14013v1`, 2024-03-20):

1. **Constrained clustering link relations (`MustLinked`, `CannotLinked`)**:
   pairwise must-link equivalence and cannot-link separation on $K$-cluster partitions, comparison
   with the biconditional $m \in S_k \leftrightarrow p \notin S_k$ ($K = 2$ equivalence vs.
   $K \ge 3$ impossibility), and capacity-induced subset and pairwise cannot-link properties of
   `IsCCBCFeasible`.
2. **Route cutting and relinking (`LeftPiece`, `RightPiece`, `cutRouteAt`, `relinkRoute`)**:
   splitting any route `[c₁, …, c_m]` at cut position `p` into a depot-starting prefix and a
   depot-ending suffix, enumerating all edge cuts (`routeLeftPieces`, `routeRightPieces`), and
   proving exact demand additivity (`relinkDemand_eq_add`) and Euclidean travel-cost conservation
   (`relinkCost_eq_add`, `cutRouteAt_cost_eq`).
3. **Route-piece relinking MILP (`IsRuinRecreateFeasible`, `IsRuinRecreateBinaryFeasible`)**:
   embedding cut route partitions into `IsRuinRecreateBinaryFeasible` with preserved total travel
   cost (`exists_isRuinRecreateBinaryFeasible_of_cutRoutes`), recovering `IsSPPFeasible` solutions
   from binary relinking solutions (`exists_isSPPFeasible_of_isRuinRecreateBinaryFeasible`), and
   exhibiting a strictly fractional $z = 1/2$ solution under $z_{ot} \ge 0$
   (`exists_strictly_fractional_z_half_feasible`).
4. **Preprocessing arc-elimination rules and sharpness counterexamples**:
   - **Rule 1 (Common client)**: proved under additive visit multiplicity
     (`elimRule1_common_client_of_additive`) and refuted under Boolean OR incidence
     (`elimRule1_fails_for_or_incidence`).
   - **Rule 2 (Capacity exceedance)**: proved under binary $z_{ot} \in \{0, 1\}$
     (`elimRule2_capacity_of_binary`) and refuted under $z_{ot} \ge 0$ alone
     (`elimRule2_fails_without_binary`).
   - **Rule 3 (Global capacity gap)**: proved under binary $z_{ot}$ and total route-count bound
     $\sum_{o, t} z_{ot} \le K$ (`elimRule3_capGap_of_count_le`), and refuted without
     $\sum_{o, t} z_{ot} \le K$ (`elimRule3_fails_without_count_bound`).
5. **Re-optimization witness on $I^*$ (`iStar_ruinRecreate_improves_ccbc`)**:
   cutting the CCBC routes and relinking pieces yields the CVRP-optimal routes with strictly lower
   total Euclidean routing cost.

## Main declarations

- `Papers.arxiv_2403_14013.MustLinked`, `CannotLinked`, `cannotLinked_iff_mem_iff_notMem`,
  `not_exists_mem_iff_notMem_of_three_le`, `cannotLinked_of_isCCBCFeasible`
- `Papers.arxiv_2403_14013.LeftPiece`, `RightPiece`, `cutRouteAt`, `routeLeftPieces`,
  `routeRightPieces`, `relinkRoute`, `relinkDemand`, `relinkCost`
- `Papers.arxiv_2403_14013.relinkDemand_eq_add`, `relinkCost_eq_add`, `cutRouteAt_relinkRoute`,
  `cutRouteAt_cost_eq`
- `Papers.arxiv_2403_14013.ruinRecreateObj`, `IsRuinRecreateFeasible`,
  `IsRuinRecreateBinaryFeasible`, `exists_isRuinRecreateBinaryFeasible_of_cutRoutes`,
  `exists_isSPPFeasible_of_isRuinRecreateBinaryFeasible`,
  `exists_strictly_fractional_z_half_feasible`
- `Papers.arxiv_2403_14013.globalCapGap`, `arcCapGap`,
  `elimRule1_common_client_of_additive`, `elimRule1_fails_for_or_incidence`,
  `elimRule2_capacity_of_binary`, `elimRule2_fails_without_binary`,
  `elimRule3_capGap_of_count_le`, `elimRule3_fails_without_count_bound`
- `Papers.arxiv_2403_14013.iStar_ruinRecreate_improves_ccbc`

## Source correspondence

- `paper.tex`:
  - Section 5.2: `MustLinked`, `CannotLinked`,
    `cannotLinked_iff_mem_iff_notMem`, `not_exists_mem_iff_notMem_of_three_le`,
    `not_subset_of_isCCBCFeasible`, `cannotLinked_of_isCCBCFeasible`.
  - Section 5.3, Eqs. (35)–(40):
    `LeftPiece`, `RightPiece`, `cutRouteAt`, `relinkRoute`, `ruinRecreateObj`,
    `IsRuinRecreateFeasible`, `IsRuinRecreateBinaryFeasible`,
    `exists_isRuinRecreateBinaryFeasible_of_cutRoutes`,
    `exists_isSPPFeasible_of_isRuinRecreateBinaryFeasible`,
    `exists_strictly_fractional_z_half_feasible`.
  - Section 5.3, preprocessing equations (Eqs. (41)–(44)):
    `globalCapGap`, `arcCapGap`, `elimRule1_common_client_of_additive`,
    `elimRule1_fails_for_or_incidence`, `elimRule2_capacity_of_binary`,
    `elimRule2_fails_without_binary`, `elimRule3_capGap_of_count_le`,
    `elimRule3_fails_without_count_bound`.
  - Section 4.1, Table 5 & Section 5.3: `iStar_ruinRecreate_improves_ccbc`.
-/

public section

open Finset ProbabilityTheory

namespace Papers.arxiv_2403_14013

/-! ### Constrained Clustering Link Relations -/

section ConstrainedClusteringLinks

variable {n : ℕ}

/-- Pairwise must-link relation on a `K`-cluster family `S`: customers `m` and `p` belong to the
exact same clusters (`m ∈ S k ↔ p ∈ S k` for every `k`). -/
def MustLinked {K : ℕ} (S : Fin K → Finset (Fin n)) (m p : Fin n) : Prop :=
  ∀ k : Fin K, m ∈ S k ↔ p ∈ S k

lemma mustLinked_def {K : ℕ} (S : Fin K → Finset (Fin n)) (m p : Fin n) :
    MustLinked S m p = ∀ k : Fin K, m ∈ S k ↔ p ∈ S k := by
  unfold MustLinked; exact Eq.refl _

@[simp, grind =]
lemma mustLinked_iff {K : ℕ} (S : Fin K → Finset (Fin n)) (m p : Fin n) :
    MustLinked S m p ↔ ∀ k : Fin K, m ∈ S k ↔ p ∈ S k := by
  unfold MustLinked; exact Iff.rfl

/-- `MustLinked S` is an equivalence relation on customers `Fin n`. -/
theorem mustLinked_equivalence {K : ℕ} (S : Fin K → Finset (Fin n)) :
    Equivalence (MustLinked S) := by
  refine ⟨fun x ↦ ?_, fun h ↦ ?_, fun h₁ h₂ ↦ ?_⟩
  · rw [mustLinked_iff]; intro _; exact Iff.rfl
  · rw [mustLinked_iff] at h ⊢; exact fun k ↦ (h k).symm
  · rw [mustLinked_iff] at h₁ h₂ ⊢; exact fun k ↦ (h₁ k).trans (h₂ k)

/-- Pairwise cannot-link relation on a `K`-cluster family `S`: customers `m` and `p` never appear
together in the same cluster `S k`. -/
def CannotLinked {K : ℕ} (S : Fin K → Finset (Fin n)) (m p : Fin n) : Prop :=
  ∀ k : Fin K, ¬(m ∈ S k ∧ p ∈ S k)

lemma cannotLinked_def {K : ℕ} (S : Fin K → Finset (Fin n)) (m p : Fin n) :
    CannotLinked S m p = ∀ k : Fin K, ¬(m ∈ S k ∧ p ∈ S k) := by
  unfold CannotLinked; exact Eq.refl _

@[simp, grind =]
lemma cannotLinked_iff {K : ℕ} (S : Fin K → Finset (Fin n)) (m p : Fin n) :
    CannotLinked S m p ↔ ∀ k : Fin K, ¬(m ∈ S k ∧ p ∈ S k) := by
  unfold CannotLinked; exact Iff.rfl

lemma cannotLinked_symm {K : ℕ} {S : Fin K → Finset (Fin n)} {m p : Fin n}
    (h : CannotLinked S m p) : CannotLinked S p m := by
  rw [cannotLinked_iff] at h ⊢
  exact fun k ⟨hp, hm⟩ ↦ h k ⟨hm, hp⟩

/-- Compatibility of must-link and cannot-link relations: if `m` is must-linked to `p` and `p` is
cannot-linked to `q`, then `m` is cannot-linked to `q`. -/
theorem cannotLinked_of_mustLinked {K : ℕ} {S : Fin K → Finset (Fin n)} {m p q : Fin n}
    (hml : MustLinked S m p) (hcl : CannotLinked S p q) : CannotLinked S m q := by
  rw [mustLinked_iff] at hml
  rw [cannotLinked_iff] at hcl ⊢
  exact fun k ⟨hm, hq⟩ ↦ hcl k ⟨(hml k).mp hm, hq⟩

/-- On a 2-cluster partition `S : Fin 2 → Finset (Fin n)`, `CannotLinked S m p` is equivalent to
the biconditional condition `∀ k : Fin 2, m ∈ S k ↔ p ∉ S k`. -/
theorem cannotLinked_iff_mem_iff_notMem {S : Fin 2 → Finset (Fin n)}
    (hS : IsClusteringFeasible n 2 S) (m p : Fin n) :
    CannotLinked S m p ↔ ∀ k : Fin 2, m ∈ S k ↔ p ∉ S k := by
  have hpart : IsClusterPartition Finset.univ Finset.univ S := by
    rwa [← isClusteringFeasible_def]
  rw [cannotLinked_iff]
  constructor
  · intro hcl k
    refine ⟨fun hm hp ↦ hcl k ⟨hm, hp⟩, fun hp_not ↦ ?_⟩
    obtain ⟨kp, _, hkp⟩ := hpart.exists_mem_of_mem (Finset.mem_univ p)
    obtain ⟨km, _, hkm⟩ := hpart.exists_mem_of_mem (Finset.mem_univ m)
    have hkp_ne : kp ≠ k := fun heq ↦ hp_not (heq ▸ hkp)
    have hkm_ne : km ≠ kp := fun heq ↦ hcl kp ⟨heq ▸ hkm, hkp⟩
    fin_cases k <;> fin_cases kp <;> fin_cases km <;> simp_all
  · exact fun h k ⟨hm, hp⟩ ↦ (h k).mp hm hp

/-- On any `K`-cluster partition with `3 ≤ K`, no pair `(m, p)` of customers can satisfy the
biconditional condition `∀ k : Fin K, m ∈ S k ↔ p ∉ S k`, since at least one cluster contains
neither `m` nor `p`. -/
theorem not_exists_mem_iff_notMem_of_three_le {K : ℕ} (hK : 3 ≤ K)
    {S : Fin K → Finset (Fin n)} (hS : IsClusteringFeasible n K S) :
    ¬∃ m p : Fin n, ∀ k : Fin K, m ∈ S k ↔ p ∉ S k := by
  rintro ⟨m, p, hmp⟩
  have hpart : IsClusterPartition Finset.univ Finset.univ S := by
    rwa [← isClusteringFeasible_def]
  obtain ⟨km, _, hkm⟩ := hpart.exists_mem_of_mem (Finset.mem_univ m)
  obtain ⟨kp, _, hkp⟩ := hpart.exists_mem_of_mem (Finset.mem_univ p)
  have hlt : ({km, kp} : Finset (Fin K)).card < (Finset.univ : Finset (Fin K)).card := by
    have hle : ({km, kp} : Finset (Fin K)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_fin]
    omega
  obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
  have hm_not : m ∉ S k :=
    Finset.disjoint_left.mp (hpart.disjoint (Finset.mem_univ km) (Finset.mem_univ k)
      (Ne.symm hk_not.1)) hkm
  have hp_not : p ∉ S k :=
    Finset.disjoint_left.mp (hpart.disjoint (Finset.mem_univ kp) (Finset.mem_univ k)
      (Ne.symm hk_not.2)) hkp
  exact hm_not ((hmp k).mpr hp_not)

/-- Capacity-induced subset exclusion for `IsCCBCFeasible`: if the total demand of `T` exceeds
`inst.capacity`, then no cluster `S k` of a CCBC-feasible partition can contain `T`. -/
theorem not_subset_of_isCCBCFeasible {inst : CVRPInstance n} (hwp : IsWellPosed inst)
    {K : ℕ} {S : Fin K → Finset (Fin n)} (hS : IsCCBCFeasible inst K S)
    {T : Finset (Fin n)} (hT : inst.capacity < clusterDemand inst T) (k : Fin K) :
    ¬(T ⊆ S k) := by
  intro hsub
  rw [isWellPosed_iff] at hwp
  rw [isCCBCFeasible_iff] at hS
  have hle : clusterDemand inst T ≤ clusterDemand inst (S k) := by
    rw [clusterDemand_def, clusterDemand_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hwp.2.1 i.succ
  linarith [hS.2 k]

/-- Capacity-induced pairwise cannot-link property for `IsCCBCFeasible`: any two distinct customers
whose combined demand exceeds `inst.capacity` are cannot-linked in every CCBC partition. -/
theorem cannotLinked_of_isCCBCFeasible {inst : CVRPInstance n} (hwp : IsWellPosed inst)
    {K : ℕ} {S : Fin K → Finset (Fin n)} (hS : IsCCBCFeasible inst K S)
    {m p : Fin n} (hne : m ≠ p)
    (hdem : inst.capacity < inst.demand m.succ + inst.demand p.succ) :
    CannotLinked S m p := by
  rw [cannotLinked_iff]
  intro k ⟨hm, hp⟩
  have hsub : ({m, p} : Finset (Fin n)) ⊆ S k := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hm
    · exact (Finset.mem_singleton.mp hx') ▸ hp
  have hgt : inst.capacity < clusterDemand inst ({m, p} : Finset (Fin n)) := by
    rwa [clusterDemand_def, Finset.sum_pair hne]
  exact not_subset_of_isCCBCFeasible hwp hS hgt k hsub

end ConstrainedClusteringLinks

/-! ### Route Pieces, Cutting, and Relinking -/

section RoutePiecesAndCutting

variable {n : ℕ}

/-- A left route piece $prl_o$ starting at the depot `0` and visiting `customers`. -/
@[ext]
structure LeftPiece (n : ℕ) where
  /-- Customer sequence visited from the depot before a cut. -/
  customers : List (Fin n)
  deriving DecidableEq

/-- A right route piece $prr_t$ visiting `customers` and returning to the depot `0`. -/
@[ext]
structure RightPiece (n : ℕ) where
  /-- Customer sequence visited after a cut before returning to the depot. -/
  customers : List (Fin n)
  deriving DecidableEq

/-- Cutting a route `r` at index `p` produces `(⟨r.customers.take p⟩, ⟨r.customers.drop p⟩)`. -/
def cutRouteAt (r : Route n) (p : ℕ) : LeftPiece n × RightPiece n :=
  (⟨r.customers.take p⟩, ⟨r.customers.drop p⟩)

lemma cutRouteAt_def (r : Route n) (p : ℕ) :
    cutRouteAt r p = (⟨r.customers.take p⟩, ⟨r.customers.drop p⟩) := by
  unfold cutRouteAt; exact Eq.refl _

/-- Finite set of all left pieces generated by cutting route `r` across all edge positions
`0, 1, …, r.customers.length`. -/
def routeLeftPieces (r : Route n) : Finset (LeftPiece n) :=
  (Finset.range (r.customers.length + 1)).image fun p ↦ (cutRouteAt r p).1

lemma routeLeftPieces_def (r : Route n) :
    routeLeftPieces r =
      (Finset.range (r.customers.length + 1)).image fun p ↦ (cutRouteAt r p).1 := by
  unfold routeLeftPieces; exact Eq.refl _

lemma cutRouteAt_fst_mem_routeLeftPieces (r : Route n) {p : ℕ}
    (hp : p ≤ r.customers.length) :
    (cutRouteAt r p).1 ∈ routeLeftPieces r := by
  rw [routeLeftPieces_def]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))

/-- Finite set of all right pieces generated by cutting route `r` across all edge positions
`0, 1, …, r.customers.length`. -/
def routeRightPieces (r : Route n) : Finset (RightPiece n) :=
  (Finset.range (r.customers.length + 1)).image fun p ↦ (cutRouteAt r p).2

lemma routeRightPieces_def (r : Route n) :
    routeRightPieces r =
      (Finset.range (r.customers.length + 1)).image fun p ↦ (cutRouteAt r p).2 := by
  unfold routeRightPieces; exact Eq.refl _

lemma cutRouteAt_snd_mem_routeRightPieces (r : Route n) {p : ℕ}
    (hp : p ≤ r.customers.length) :
    (cutRouteAt r p).2 ∈ routeRightPieces r := by
  rw [routeRightPieces_def]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))

/-- Relinking a left piece `o` and a right piece `t` forms the concatenated route `o ++ t`. -/
def relinkRoute (o : LeftPiece n) (t : RightPiece n) : Route n :=
  ⟨o.customers ++ t.customers⟩

lemma relinkRoute_def (o : LeftPiece n) (t : RightPiece n) :
    relinkRoute o t = ⟨o.customers ++ t.customers⟩ := by
  unfold relinkRoute; exact Eq.refl _

/-- Cutting `r` at any position `p` and immediately relinking recovers `r`. -/
@[simp]
theorem cutRouteAt_relinkRoute (r : Route n) (p : ℕ) :
    relinkRoute (cutRouteAt r p).1 (cutRouteAt r p).2 = r := by
  rw [cutRouteAt_def, relinkRoute_def]
  ext1
  exact List.take_append_drop p r.customers

/-- Total customer demand served by left piece `o`. -/
def leftPieceDemand (inst : CVRPInstance n) (o : LeftPiece n) : ℝ :=
  (o.customers.map fun i ↦ inst.demand i.succ).sum

lemma leftPieceDemand_def (inst : CVRPInstance n) (o : LeftPiece n) :
    leftPieceDemand inst o = (o.customers.map fun i ↦ inst.demand i.succ).sum := by
  unfold leftPieceDemand; exact Eq.refl _

/-- Total customer demand served by right piece `t`. -/
def rightPieceDemand (inst : CVRPInstance n) (t : RightPiece n) : ℝ :=
  (t.customers.map fun i ↦ inst.demand i.succ).sum

lemma rightPieceDemand_def (inst : CVRPInstance n) (t : RightPiece n) :
    rightPieceDemand inst t = (t.customers.map fun i ↦ inst.demand i.succ).sum := by
  unfold rightPieceDemand; exact Eq.refl _

/-- Combined demand $\tau_{ot} = \tau_o + \tau_t$ of relinking `o` and `t`. -/
def relinkDemand (inst : CVRPInstance n) (o : LeftPiece n) (t : RightPiece n) : ℝ :=
  leftPieceDemand inst o + rightPieceDemand inst t

lemma relinkDemand_def (inst : CVRPInstance n) (o : LeftPiece n) (t : RightPiece n) :
    relinkDemand inst o t = leftPieceDemand inst o + rightPieceDemand inst t := by
  unfold relinkDemand; exact Eq.refl _

/-- Demand additivity under relinking: `routeDemand` of `relinkRoute o t` equals
`relinkDemand inst o t`. -/
theorem relinkDemand_eq_add (inst : CVRPInstance n) (o : LeftPiece n) (t : RightPiece n) :
    routeDemand inst (relinkRoute o t) = relinkDemand inst o t := by
  rw [routeDemand_def, relinkRoute_def, relinkDemand_def, leftPieceDemand_def,
    rightPieceDemand_def, List.map_append, List.sum_append]

/-- Walk `[0] ++ o.customers.map Fin.succ` from the depot along left piece `o`. -/
def LeftPiece.toWalk (o : LeftPiece n) : List (Fin (n + 1)) :=
  0 :: o.customers.map Fin.succ

lemma LeftPiece.toWalk_def (o : LeftPiece n) :
    o.toWalk = 0 :: o.customers.map Fin.succ := by
  unfold LeftPiece.toWalk; exact Eq.refl _

lemma LeftPiece.toWalk_ne_nil (o : LeftPiece n) : o.toWalk ≠ [] := by
  rw [LeftPiece.toWalk_def]
  exact List.cons_ne_nil _ _

/-- Walk `t.customers.map Fin.succ ++ [0]` from right piece `t` back to the depot. -/
def RightPiece.toWalk (t : RightPiece n) : List (Fin (n + 1)) :=
  t.customers.map Fin.succ ++ [0]

lemma RightPiece.toWalk_def (t : RightPiece n) :
    t.toWalk = t.customers.map Fin.succ ++ [0] := by
  unfold RightPiece.toWalk; exact Eq.refl _

lemma RightPiece.toWalk_ne_nil (t : RightPiece n) : t.toWalk ≠ [] := by
  rw [RightPiece.toWalk_def]
  exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)

/-- Euclidean travel cost $\delta_{ot}$ of relinking left piece `o` and right piece `t`:
walk cost of `0 :: o` plus bridge distance from the last node of `0 :: o` to the first node of
`t ++ [0]` plus walk cost of `t ++ [0]`. -/
noncomputable def relinkCost (inst : CVRPInstance n) (o : LeftPiece n) (t : RightPiece n) : ℝ :=
  walkListCost inst.coords o.toWalk +
    dist (inst.coords (o.toWalk.getLast o.toWalk_ne_nil))
      (inst.coords (t.toWalk.head t.toWalk_ne_nil)) +
    walkListCost inst.coords t.toWalk

lemma relinkCost_def (inst : CVRPInstance n) (o : LeftPiece n) (t : RightPiece n) :
    relinkCost inst o t =
      walkListCost inst.coords o.toWalk +
        dist (inst.coords (o.toWalk.getLast o.toWalk_ne_nil))
          (inst.coords (t.toWalk.head t.toWalk_ne_nil)) +
        walkListCost inst.coords t.toWalk := by
  unfold relinkCost; exact Eq.refl _

lemma relinkCost_nonneg (inst : CVRPInstance n) (o : LeftPiece n) (t : RightPiece n) :
    0 ≤ relinkCost inst o t := by
  rw [relinkCost_def]
  exact add_nonneg (add_nonneg (walkListCost_nonneg _ _) dist_nonneg) (walkListCost_nonneg _ _)

/-- Exact travel-cost identity: `routeCost inst (relinkRoute o t) = relinkCost inst o t`. -/
theorem relinkCost_eq_add (inst : CVRPInstance n) (o : LeftPiece n) (t : RightPiece n) :
    routeCost inst (relinkRoute o t) = relinkCost inst o t := by
  rw [routeCost_def, Route.toFullWalk_def, relinkRoute_def, relinkCost_def]
  have hwalk : 0 :: ((o.customers ++ t.customers).map Fin.succ ++ [0]) =
      o.toWalk ++ t.toWalk := by
    rw [LeftPiece.toWalk_def, RightPiece.toWalk_def]
    simp [List.map_append, List.append_assoc]
  rw [hwalk]
  exact walkListCost_append inst.coords o.toWalk t.toWalk o.toWalk_ne_nil t.toWalk_ne_nil

/-- Cutting a route `r` at position `p` preserves exact route travel cost when relinked. -/
theorem cutRouteAt_cost_eq (inst : CVRPInstance n) (r : Route n) (p : ℕ) :
    relinkCost inst (cutRouteAt r p).1 (cutRouteAt r p).2 = routeCost inst r := by
  rw [← relinkCost_eq_add, cutRouteAt_relinkRoute]

/-- Boolean customer-membership indicator $\gamma_{iot} \in \{0, 1\}$, equal to `1` if customer `i`
appears in either left piece `o` or right piece `t`, and `0` otherwise. -/
def piecePairIncidence (i : Fin n) (o : LeftPiece n) (t : RightPiece n) : ℝ :=
  if i ∈ o.customers ∨ i ∈ t.customers then 1 else 0

lemma piecePairIncidence_def (i : Fin n) (o : LeftPiece n) (t : RightPiece n) :
    piecePairIncidence i o t = if i ∈ o.customers ∨ i ∈ t.customers then 1 else 0 := by
  unfold piecePairIncidence; exact Eq.refl _

@[simp, grind =]
lemma piecePairIncidence_of_mem {i : Fin n} {o : LeftPiece n} {t : RightPiece n}
    (h : i ∈ o.customers ∨ i ∈ t.customers) : piecePairIncidence i o t = 1 := by
  rw [piecePairIncidence_def]; simp [h]

@[simp, grind =]
lemma piecePairIncidence_of_notMem {i : Fin n} {o : LeftPiece n} {t : RightPiece n}
    (h : ¬(i ∈ o.customers ∨ i ∈ t.customers)) : piecePairIncidence i o t = 0 := by
  rw [piecePairIncidence_def]; simp [h]

lemma piecePairIncidence_binary (i : Fin n) (o : LeftPiece n) (t : RightPiece n) :
    piecePairIncidence i o t = 0 ∨ piecePairIncidence i o t = 1 := by
  by_cases h : i ∈ o.customers ∨ i ∈ t.customers
  · right; exact piecePairIncidence_of_mem h
  · left; exact piecePairIncidence_of_notMem h

end RoutePiecesAndCutting

/-! ### Route-Piece Relinking MILP, Re-Optimization Embedding, and SPP Recovery -/

section RuinRecreateMILP

variable {n : ℕ}

/-- Total travel-cost objective $\sum_{o \in \mathit{PL}} \sum_{t \in \mathit{PR}} \delta_{ot}
z_{ot}$ of the ruin-and-recreate route-piece relinking problem. -/
noncomputable def ruinRecreateObj (inst : CVRPInstance n)
    (PL : Finset (LeftPiece n)) (PR : Finset (RightPiece n))
    (z : LeftPiece n → RightPiece n → ℝ) : ℝ :=
  ∑ o ∈ PL, ∑ t ∈ PR, relinkCost inst o t * z o t

lemma ruinRecreateObj_def (inst : CVRPInstance n)
    (PL : Finset (LeftPiece n)) (PR : Finset (RightPiece n))
    (z : LeftPiece n → RightPiece n → ℝ) :
    ruinRecreateObj inst PL PR z = ∑ o ∈ PL, ∑ t ∈ PR, relinkCost inst o t * z o t := by
  unfold ruinRecreateObj; exact Eq.refl _

/-- Feasibility predicate for the relaxed-`z` route-piece relinking formulation:
exact coverage of each customer, flow conservation at right pieces (`∑_o z_{ot} = w_t`) and left
pieces (`∑_t z_{ot} = u_o`), pairwise capacity bound (`τ_{ot} z_{ot} ≤ Q`), nonnegativity
`z_{ot} ≥ 0`, and binary piece-selection variables `u_o, w_t ∈ {0, 1}`. -/
def IsRuinRecreateFeasible (inst : CVRPInstance n)
    (PL : Finset (LeftPiece n)) (PR : Finset (RightPiece n))
    (z : LeftPiece n → RightPiece n → ℝ) (u : LeftPiece n → ℝ) (w : RightPiece n → ℝ) : Prop :=
  (∀ i : Fin n, ∑ o ∈ PL, ∑ t ∈ PR, piecePairIncidence i o t * z o t = 1) ∧
  (∀ t ∈ PR, ∑ o ∈ PL, z o t = w t) ∧
  (∀ o ∈ PL, ∑ t ∈ PR, z o t = u o) ∧
  (∀ o ∈ PL, ∀ t ∈ PR, relinkDemand inst o t * z o t ≤ inst.capacity) ∧
  (∀ o ∈ PL, ∀ t ∈ PR, 0 ≤ z o t) ∧
  (∀ o ∈ PL, u o = 0 ∨ u o = 1) ∧
  (∀ t ∈ PR, w t = 0 ∨ w t = 1)

lemma isRuinRecreateFeasible_def (inst : CVRPInstance n)
    (PL : Finset (LeftPiece n)) (PR : Finset (RightPiece n))
    (z : LeftPiece n → RightPiece n → ℝ) (u : LeftPiece n → ℝ) (w : RightPiece n → ℝ) :
    IsRuinRecreateFeasible inst PL PR z u w =
      ((∀ i : Fin n, ∑ o ∈ PL, ∑ t ∈ PR, piecePairIncidence i o t * z o t = 1) ∧
      (∀ t ∈ PR, ∑ o ∈ PL, z o t = w t) ∧
      (∀ o ∈ PL, ∑ t ∈ PR, z o t = u o) ∧
      (∀ o ∈ PL, ∀ t ∈ PR, relinkDemand inst o t * z o t ≤ inst.capacity) ∧
      (∀ o ∈ PL, ∀ t ∈ PR, 0 ≤ z o t) ∧
      (∀ o ∈ PL, u o = 0 ∨ u o = 1) ∧
      (∀ t ∈ PR, w t = 0 ∨ w t = 1)) := by
  unfold IsRuinRecreateFeasible; exact Eq.refl _

lemma isRuinRecreateFeasible_iff (inst : CVRPInstance n)
    (PL : Finset (LeftPiece n)) (PR : Finset (RightPiece n))
    (z : LeftPiece n → RightPiece n → ℝ) (u : LeftPiece n → ℝ) (w : RightPiece n → ℝ) :
    IsRuinRecreateFeasible inst PL PR z u w ↔
      (∀ i : Fin n, ∑ o ∈ PL, ∑ t ∈ PR, piecePairIncidence i o t * z o t = 1) ∧
      (∀ t ∈ PR, ∑ o ∈ PL, z o t = w t) ∧
      (∀ o ∈ PL, ∑ t ∈ PR, z o t = u o) ∧
      (∀ o ∈ PL, ∀ t ∈ PR, relinkDemand inst o t * z o t ≤ inst.capacity) ∧
      (∀ o ∈ PL, ∀ t ∈ PR, 0 ≤ z o t) ∧
      (∀ o ∈ PL, u o = 0 ∨ u o = 1) ∧
      (∀ t ∈ PR, w t = 0 ∨ w t = 1) := by
  unfold IsRuinRecreateFeasible; exact Iff.rfl

/-- Binary-`z` strengthening of `IsRuinRecreateFeasible`, requiring `z o t ∈ {0, 1}` on all
candidate piece pairs in `PL × PR`. -/
def IsRuinRecreateBinaryFeasible (inst : CVRPInstance n)
    (PL : Finset (LeftPiece n)) (PR : Finset (RightPiece n))
    (z : LeftPiece n → RightPiece n → ℝ) (u : LeftPiece n → ℝ) (w : RightPiece n → ℝ) : Prop :=
  IsRuinRecreateFeasible inst PL PR z u w ∧
  ∀ o ∈ PL, ∀ t ∈ PR, z o t = 0 ∨ z o t = 1

lemma isRuinRecreateBinaryFeasible_def (inst : CVRPInstance n)
    (PL : Finset (LeftPiece n)) (PR : Finset (RightPiece n))
    (z : LeftPiece n → RightPiece n → ℝ) (u : LeftPiece n → ℝ) (w : RightPiece n → ℝ) :
    IsRuinRecreateBinaryFeasible inst PL PR z u w =
      (IsRuinRecreateFeasible inst PL PR z u w ∧
        ∀ o ∈ PL, ∀ t ∈ PR, z o t = 0 ∨ z o t = 1) := by
  unfold IsRuinRecreateBinaryFeasible; exact Eq.refl _

lemma isRuinRecreateBinaryFeasible_iff (inst : CVRPInstance n)
    (PL : Finset (LeftPiece n)) (PR : Finset (RightPiece n))
    (z : LeftPiece n → RightPiece n → ℝ) (u : LeftPiece n → ℝ) (w : RightPiece n → ℝ) :
    IsRuinRecreateBinaryFeasible inst PL PR z u w ↔
      IsRuinRecreateFeasible inst PL PR z u w ∧
      ∀ o ∈ PL, ∀ t ∈ PR, z o t = 0 ∨ z o t = 1 := by
  unfold IsRuinRecreateBinaryFeasible; exact Iff.rfl

/-- Re-optimization embedding: if `K` capacity-feasible routes partition all `n` customers and
their cut pieces at positions `p k` belong to `PL` and `PR` with pairwise distinct left pieces and
pairwise distinct right pieces, then re-matching those cut pieces yields a binary-feasible
relinking solution with `∑ z = K` and objective equal to the sum of original route travel costs. -/
theorem exists_isRuinRecreateBinaryFeasible_of_cutRoutes {inst : CVRPInstance n}
    (hwp : IsWellPosed inst) {K : ℕ} (routes : Fin K → Route n) (p : Fin K → ℕ)
    {PL : Finset (LeftPiece n)} {PR : Finset (RightPiece n)}
    (hpart : IsClusteringFeasible n K (fun k ↦ (routes k).customers.toFinset))
    (hcap : ∀ k : Fin K, IsCapFeasibleRoute inst (routes k))
    (hPL : ∀ k : Fin K, (cutRouteAt (routes k) (p k)).1 ∈ PL)
    (hPR : ∀ k : Fin K, (cutRouteAt (routes k) (p k)).2 ∈ PR)
    (hinjL : Function.Injective fun k : Fin K ↦ (cutRouteAt (routes k) (p k)).1)
    (hinjR : Function.Injective fun k : Fin K ↦ (cutRouteAt (routes k) (p k)).2) :
    ∃ (z : LeftPiece n → RightPiece n → ℝ) (u : LeftPiece n → ℝ) (w : RightPiece n → ℝ),
      IsRuinRecreateBinaryFeasible inst PL PR z u w ∧
      ∑ o ∈ PL, ∑ t ∈ PR, z o t = (K : ℝ) ∧
      ruinRecreateObj inst PL PR z = ∑ k : Fin K, routeCost inst (routes k) := by
  classical
  rw [isWellPosed_iff] at hwp
  have hcl : IsClusterPartition Finset.univ Finset.univ
      (fun k ↦ (routes k).customers.toFinset) := by
    rwa [← isClusteringFeasible_def]
  let oK : Fin K → LeftPiece n := fun k ↦ (cutRouteAt (routes k) (p k)).1
  let tK : Fin K → RightPiece n := fun k ↦ (cutRouteAt (routes k) (p k)).2
  let z : LeftPiece n → RightPiece n → ℝ := fun o t ↦
    if ∃ k : Fin K, o = oK k ∧ t = tK k then 1 else 0
  let u : LeftPiece n → ℝ := fun o ↦ if ∃ k : Fin K, o = oK k then 1 else 0
  let w : RightPiece n → ℝ := fun t ↦ if ∃ k : Fin K, t = tK k then 1 else 0
  have hz_sum : ∀ f : LeftPiece n → RightPiece n → ℝ,
      ∑ o ∈ PL, ∑ t ∈ PR, f o t * z o t = ∑ k : Fin K, f (oK k) (tK k) := fun f ↦ by
    have hprod : ∑ o ∈ PL, ∑ t ∈ PR, f o t * z o t =
        ∑ ot ∈ (PL ×ˢ PR).filter (fun ot ↦ ∃ k : Fin K, ot.1 = oK k ∧ ot.2 = tK k),
          f ot.1 ot.2 := by
      rw [Finset.sum_filter, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun ot _ ↦ ?_
      simp only [z]
      split_ifs <;> simp
    rw [hprod]
    symm
    refine Finset.sum_bij (fun k _ ↦ (oK k, tK k)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k _
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hPL k, hPR k⟩, ⟨k, rfl, rfl⟩⟩
    · intro a _ b _ hab
      exact hinjL (Prod.ext_iff.mp hab).1
    · rintro ⟨o, t⟩ hot
      obtain ⟨_, k, rfl, rfl⟩ := Finset.mem_filter.mp hot
      exact ⟨k, Finset.mem_univ k, rfl⟩
  refine ⟨z, u, w, ?_, ?_, ?_⟩
  · rw [isRuinRecreateBinaryFeasible_iff, isRuinRecreateFeasible_iff]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      rw [hz_sum (piecePairIncidence i)]
      obtain ⟨k, ⟨_, hik⟩, huniq⟩ := hcl.existsUnique_mem_of_mem (Finset.mem_univ i)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      have hmem_k : i ∈ (oK k).customers ∨ i ∈ (tK k).customers := by
        have hi_route : i ∈ (relinkRoute (oK k) (tK k)).customers := by
          rw [cutRouteAt_relinkRoute]
          exact List.mem_toFinset.mp hik
        simpa [relinkRoute_def, List.mem_append] using hi_route
      have hzero : ∑ k' ∈ Finset.univ.erase k, piecePairIncidence i (oK k') (tK k') = 0 :=
        Finset.sum_eq_zero fun k' hk' ↦ by
          have hne : k' ≠ k := (Finset.mem_erase.mp hk').1
          have hnot : ¬(i ∈ (oK k').customers ∨ i ∈ (tK k').customers) := by
            intro hmem'
            have hi_route' : i ∈ (relinkRoute (oK k') (tK k')).customers := by
              simpa [relinkRoute_def, List.mem_append] using hmem'
            rw [cutRouteAt_relinkRoute] at hi_route'
            exact hne (huniq k' ⟨Finset.mem_univ k', List.mem_toFinset.mpr hi_route'⟩)
          exact piecePairIncidence_of_notMem hnot
      rw [piecePairIncidence_of_mem hmem_k, hzero, add_zero]
    · intro t ht
      by_cases hex : ∃ k : Fin K, t = tK k
      · obtain ⟨k, rfl⟩ := hex
        rw [← Finset.add_sum_erase PL _ (hPL k)]
        have hz1 : z (oK k) (tK k) = 1 := ite_eq_left ⟨k, rfl, rfl⟩
        have h0 : ∑ o ∈ PL.erase (oK k), z o (tK k) = 0 := Finset.sum_eq_zero fun o ho ↦ by
          have hone : o ≠ oK k := (Finset.mem_erase.mp ho).1
          exact ite_eq_right fun ⟨k', ho', ht'⟩ ↦ hone (ho'.trans (congrArg oK (hinjR ht'.symm)))
        have hw1 : w (tK k) = 1 := ite_eq_left ⟨k, rfl⟩
        rw [hz1, h0, add_zero, hw1]
      · have hw0 : w t = 0 := ite_eq_right hex
        rw [hw0]
        exact Finset.sum_eq_zero fun o _ ↦ ite_eq_right fun ⟨k, _, ht'⟩ ↦ hex ⟨k, ht'⟩
    · intro o ho
      by_cases hex : ∃ k : Fin K, o = oK k
      · obtain ⟨k, rfl⟩ := hex
        rw [← Finset.add_sum_erase PR _ (hPR k)]
        have hz1 : z (oK k) (tK k) = 1 := ite_eq_left ⟨k, rfl, rfl⟩
        have h0 : ∑ t ∈ PR.erase (tK k), z (oK k) t = 0 := Finset.sum_eq_zero fun t ht ↦ by
          have htne : t ≠ tK k := (Finset.mem_erase.mp ht).1
          exact ite_eq_right fun ⟨k', ho', ht'⟩ ↦ htne (ht'.trans (congrArg tK (hinjL ho'.symm)))
        have hu1 : u (oK k) = 1 := ite_eq_left ⟨k, rfl⟩
        rw [hz1, h0, add_zero, hu1]
      · have hu0 : u o = 0 := ite_eq_right hex
        rw [hu0]
        exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun ⟨k, ho', _⟩ ↦ hex ⟨k, ho'⟩
    · intro o _ t _
      by_cases hex : ∃ k : Fin K, o = oK k ∧ t = tK k
      · have hz1 : z o t = 1 := ite_eq_left hex
        obtain ⟨k, rfl, rfl⟩ := hex
        rw [hz1, mul_one, ← relinkDemand_eq_add, cutRouteAt_relinkRoute]
        exact (isCapFeasibleRoute_iff _ _).mp (hcap k)
      · have hz0 : z o t = 0 := ite_eq_right hex
        rw [hz0, mul_zero]
        exact hwp.2.2.1.le
    · intro o _ t _; simp only [z]; split_ifs <;> norm_num
    · intro o _; simp only [u]; split_ifs <;> simp
    · intro t _; simp only [w]; split_ifs <;> simp
    · intro o _ t _; simp only [z]; split_ifs <;> simp
  · calc ∑ o ∈ PL, ∑ t ∈ PR, z o t
        = ∑ o ∈ PL, ∑ t ∈ PR, (1 : ℝ) * z o t := by simp
      _ = ∑ _k : Fin K, (1 : ℝ) := hz_sum (fun _ _ ↦ 1)
      _ = (K : ℝ) := by simp
  · rw [ruinRecreateObj_def, hz_sum (relinkCost inst)]
    exact Finset.sum_congr rfl fun k _ ↦ cutRouteAt_cost_eq inst (routes k) (p k)

/-- SPP recovery from binary relinking: when `PL` and `PR` have duplicate-free customer lists,
every active pair `(o, t)` (`z o t = 1`) has disjoint nonempty customer lists, and at most
`inst.numVehicles` links are active, `IsRuinRecreateBinaryFeasible` induces an `IsSPPFeasible` CVRP
solution with identical objective value. -/
theorem exists_isSPPFeasible_of_isRuinRecreateBinaryFeasible {inst : CVRPInstance n}
    {PL : Finset (LeftPiece n)} {PR : Finset (RightPiece n)}
    (hPL_nd : ∀ o ∈ PL, o.customers.Nodup) (hPR_nd : ∀ t ∈ PR, t.customers.Nodup)
    {z : LeftPiece n → RightPiece n → ℝ} {u : LeftPiece n → ℝ} {w : RightPiece n → ℝ}
    (hdisj_sel : ∀ o ∈ PL, ∀ t ∈ PR, z o t = 1 →
      (o.customers.toFinset ∩ t.customers.toFinset = ∅ ∧ (o.customers ≠ [] ∨ t.customers ≠ [])))
    (hz : IsRuinRecreateBinaryFeasible inst PL PR z u w)
    (hcap_cnt : ∑ o ∈ PL, ∑ t ∈ PR, z o t ≤ (inst.numVehicles : ℝ)) :
    ∃ (R : Finset (Route n)) (θ : Fin inst.numVehicles → Route n → ℝ),
      IsSPPFeasible inst R θ ∧ sppObjective inst R θ = ruinRecreateObj inst PL PR z := by
  classical
  rw [isRuinRecreateBinaryFeasible_iff] at hz
  rcases hz with ⟨hz_feas, hz_bin⟩
  rw [isRuinRecreateFeasible_iff] at hz_feas
  rcases hz_feas with ⟨hcov, _, _, hcap_pair, _, _, _⟩
  let sel : Finset (LeftPiece n × RightPiece n) := (PL ×ˢ PR).filter fun ot ↦ z ot.1 ot.2 = 1
  have hsum_sel : ∀ f : LeftPiece n → RightPiece n → ℝ,
      ∑ ot ∈ sel, f ot.1 ot.2 = ∑ o ∈ PL, ∑ t ∈ PR, f o t * z o t := fun f ↦ by
    rw [Finset.sum_filter, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ot hot ↦ ?_
    rcases Finset.mem_product.mp hot with ⟨ho, ht⟩
    rcases hz_bin ot.1 ho ot.2 ht with h0 | h1
    · simp [h0]
    · simp [h1]
  have hsel_card : sel.card ≤ inst.numVehicles := by
    have hsum : (sel.card : ℝ) = ∑ o ∈ PL, ∑ t ∈ PR, z o t := by
      calc (sel.card : ℝ) = ∑ _ot ∈ sel, (1 : ℝ) := by simp
        _ = ∑ o ∈ PL, ∑ t ∈ PR, 1 * z o t := hsum_sel (fun _ _ ↦ 1)
        _ = ∑ o ∈ PL, ∑ t ∈ PR, z o t := by simp
    exact_mod_cast (hsum.symm ▸ hcap_cnt)
  let selList : List (LeftPiece n × RightPiece n) := sel.toList
  have hlen : selList.length ≤ inst.numVehicles := by
    simpa [selList, Finset.length_toList] using hsel_card
  let R : Finset (Route n) := sel.image (fun ot ↦ relinkRoute ot.1 ot.2)
  let θ : Fin inst.numVehicles → Route n → ℝ := fun v r ↦
    if hv : (v : ℕ) < selList.length then
      if r = relinkRoute (selList[v]'hv).1 (selList[v]'hv).2 then 1 else 0
    else 0
  have hθ_sum : ∀ f : Route n → ℝ,
      ∑ v : Fin inst.numVehicles, ∑ r ∈ R, f r * θ v r =
      ∑ ot ∈ sel, f (relinkRoute ot.1 ot.2) := fun f ↦ by
    have hinner : ∀ v : Fin inst.numVehicles,
        ∑ r ∈ R, f r * θ v r =
          if hv : (v : ℕ) < selList.length then
            f (relinkRoute (selList[v]'hv).1 (selList[v]'hv).2)
          else 0 := fun v ↦ by
      by_cases hv : (v : ℕ) < selList.length
      · have hot_mem : selList[v]'hv ∈ sel := Finset.mem_toList.mp (List.getElem_mem hv)
        have hrmem : relinkRoute (selList[v]'hv).1 (selList[v]'hv).2 ∈ R :=
          Finset.mem_image_of_mem _ hot_mem
        rw [dite_eq_left hv, ← Finset.add_sum_erase R _ hrmem]
        have h0 : ∑ r ∈ R.erase (relinkRoute (selList[v]'hv).1 (selList[v]'hv).2),
            f r * θ v r = 0 := Finset.sum_eq_zero fun r hr ↦ by
          have hrne : r ≠ relinkRoute (selList[v]'hv).1 (selList[v]'hv).2 :=
            (Finset.mem_erase.mp hr).1
          have hθ0 : θ v r = 0 := by
            simp only [θ, dite_eq_left hv]
            exact ite_eq_right hrne
          rw [hθ0, mul_zero]
        rw [h0, add_zero]
        simp [θ, hv]
      · rw [dite_eq_right hv]
        exact Finset.sum_eq_zero fun r _ ↦ by simp [θ, hv]
    simp_rw [hinner]
    have h1 : (∑ v : Fin inst.numVehicles, if hv : (v : ℕ) < selList.length then
          f (relinkRoute (selList[v]'hv).1 (selList[v]'hv).2) else 0) =
        (selList.map fun ot ↦ f (relinkRoute ot.1 ot.2)).sum := by
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin inst.numVehicles))
        (fun k : Fin inst.numVehicles ↦ (k : ℕ) < selList.length)
        (fun k : Fin inst.numVehicles ↦ if hk : (k : ℕ) < selList.length then
          f (relinkRoute (selList[k]'hk).1 (selList[k]'hk).2) else 0)
      have hzero : ∑ k ∈ Finset.univ.filter
          (fun k : Fin inst.numVehicles ↦ ¬(k : ℕ) < selList.length),
          (if hk : (k : ℕ) < selList.length then
            f (relinkRoute (selList[k]'hk).1 (selList[k]'hk).2) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ dite_eq_right (Finset.mem_filter.mp hk).2
      rw [hzero, add_zero] at hsplit
      rw [← hsplit, ← Fin.sum_univ_getElem (selList.map fun ot ↦ f (relinkRoute ot.1 ot.2))]
      refine Finset.sum_bij (fun k hk ↦ ⟨k.val, by
        simpa [List.length_map] using (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro b _
        have hlt_len : b.val < selList.length := by simpa [List.length_map] using b.isLt
        refine ⟨⟨b.val, lt_of_lt_of_le hlt_len hlen⟩, ?_, Fin.ext rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_len⟩
      · intro k hk
        simp [(Finset.mem_filter.mp hk).2]
    rw [h1, ← List.sum_toFinset _ (Finset.nodup_toList sel)]
    have hto : selList.toFinset = sel := by ext x; simp [selList]
    rw [hto]
  refine ⟨R, θ, (isSPPFeasible_iff inst R θ).mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨⟨o, t⟩, hot, rfl⟩ := Finset.mem_image.mp hr
    have hot_m := Finset.mem_filter.mp hot
    have ho := (Finset.mem_product.mp hot_m.1).1
    have ht := (Finset.mem_product.mp hot_m.1).2
    obtain ⟨hdisj_ot, hne_ot⟩ := hdisj_sel o ho t ht hot_m.2
    refine ⟨(Route.isValid_iff _).mpr ⟨?_, ?_⟩, (isCapFeasibleRoute_iff _ _).mpr ?_⟩
    · rw [relinkRoute_def]
      rcases hne_ot with h | h <;> simp [h]
    · rw [relinkRoute_def, List.nodup_append]
      refine ⟨hPL_nd o ho, hPR_nd t ht, fun a ha b hb heq ↦ ?_⟩
      subst heq
      have hin : a ∈ o.customers.toFinset ∩ t.customers.toFinset :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, List.mem_toFinset.mpr hb⟩
      rw [hdisj_ot] at hin
      exact Finset.notMem_empty a hin
    · rw [relinkDemand_eq_add]
      have hcap := hcap_pair o ho t ht
      rwa [hot_m.2, mul_one] at hcap
  · intro i
    rw [hθ_sum (routeIncidence i), ← hcov i, ← hsum_sel (fun o t ↦ piecePairIncidence i o t)]
    refine Finset.sum_congr rfl fun ot _ ↦ ?_
    by_cases hi : i ∈ (relinkRoute ot.1 ot.2).customers
    · have hi' : i ∈ ot.1.customers ∨ i ∈ ot.2.customers := by
        simpa [relinkRoute_def, List.mem_append] using hi
      rw [routeIncidence_of_mem hi, piecePairIncidence_of_mem hi']
    · have hi' : ¬(i ∈ ot.1.customers ∨ i ∈ ot.2.customers) := by
        simpa [relinkRoute_def, List.mem_append] using hi
      rw [routeIncidence_of_notMem hi, piecePairIncidence_of_notMem hi']
  · calc ∑ v : Fin inst.numVehicles, ∑ r ∈ R, θ v r
        = ∑ v : Fin inst.numVehicles, ∑ r ∈ R, (1 : ℝ) * θ v r := by simp
      _ = ∑ _ot ∈ sel, (1 : ℝ) := hθ_sum (fun _ ↦ 1)
      _ = (sel.card : ℝ) := by simp
      _ ≤ (inst.numVehicles : ℝ) := by exact_mod_cast hsel_card
  · intro v r _
    simp only [θ]
    split_ifs <;> simp
  · rw [sppObjective_def, ruinRecreateObj_def, hθ_sum (routeCost inst),
      ← hsum_sel (relinkCost inst)]
    exact Finset.sum_congr rfl fun ot _ ↦ relinkCost_eq_add inst ot.1 ot.2

/-- Strictly fractional feasible solution when `z` is constrained only by `z ≥ 0` with binary
`u, w ∈ {0, 1}`: a four-customer well-posed CVRP instance with demands `(2, 1, 1, 1)` and capacity
`2` admits `z o t = 1/2` and `u o = w t = 1` on pairwise-disjoint nonempty pieces cut from valid
routes, with `relinkDemand inst o₀ t₀ = 3 > 2 = inst.capacity` while `(3 : ℝ) * (1/2) ≤ 2`. -/
theorem exists_strictly_fractional_z_half_feasible :
    ∃ (inst : CVRPInstance 4) (PL : Finset (LeftPiece 4)) (PR : Finset (RightPiece 4))
      (z : LeftPiece 4 → RightPiece 4 → ℝ) (u : LeftPiece 4 → ℝ) (w : RightPiece 4 → ℝ),
      IsWellPosed inst ∧
      (∀ o ∈ PL, ∀ t ∈ PR, Disjoint o.customers.toFinset t.customers.toFinset) ∧
      IsRuinRecreateFeasible inst PL PR z u w ∧
      (∃ o ∈ PL, ∃ t ∈ PR, z o t = 1 / 2 ∧ inst.capacity < relinkDemand inst o t) := by
  let inst : CVRPInstance 4 :=
    { coords := ![mkPoint 0 0, mkPoint 1 0, mkPoint 2 0, mkPoint 0 1, mkPoint 0 2]
      demand := ![0, 2, 1, 1, 1]
      capacity := 2
      numVehicles := 3 }
  let o₀ : LeftPiece 4 := (cutRouteAt ⟨[0]⟩ 1).1
  let o₁ : LeftPiece 4 := (cutRouteAt ⟨[1, 2]⟩ 1).1
  let t₀ : RightPiece 4 := (cutRouteAt ⟨[1, 2]⟩ 1).2
  let t₁ : RightPiece 4 := (cutRouteAt ⟨[1, 3]⟩ 1).2
  let PL : Finset (LeftPiece 4) := {o₀, o₁}
  let PR : Finset (RightPiece 4) := {t₀, t₁}
  let z : LeftPiece 4 → RightPiece 4 → ℝ := fun o t ↦
    if o ∈ PL ∧ t ∈ PR then 1 / 2 else 0
  let u : LeftPiece 4 → ℝ := fun _ ↦ 1
  let w : RightPiece 4 → ℝ := fun _ ↦ 1
  have ho_ne : o₀ ≠ o₁ := by decide
  have ht_ne : t₀ ≠ t₁ := by decide
  have hwp : IsWellPosed inst := by
    rw [isWellPosed_iff]
    refine ⟨rfl, fun i ↦ ?_, by norm_num [inst], fun i ↦ ?_⟩
    · fin_cases i <;> norm_num [inst]
    · fin_cases i <;> norm_num [inst]
  have ho0 : o₀ ∈ PL := Finset.mem_insert_self _ _
  have ho1 : o₁ ∈ PL := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ht0 : t₀ ∈ PR := Finset.mem_insert_self _ _
  have ht1 : t₁ ∈ PR := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hz00 : z o₀ t₀ = 1 / 2 := ite_eq_left ⟨ho0, ht0⟩
  have hz01 : z o₀ t₁ = 1 / 2 := ite_eq_left ⟨ho0, ht1⟩
  have hz10 : z o₁ t₀ = 1 / 2 := ite_eq_left ⟨ho1, ht0⟩
  have hz11 : z o₁ t₁ = 1 / 2 := ite_eq_left ⟨ho1, ht1⟩
  refine ⟨inst, PL, PR, z, u, w, hwp, ?_,
    (isRuinRecreateFeasible_iff inst PL PR z u w).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    o₀, ho0, t₀, ht0, hz00, ?_⟩
  · intro o ho t ht
    rcases Finset.mem_insert.mp ho with rfl | ho' <;>
      rcases Finset.mem_insert.mp ht with rfl | ht'
    · decide
    · rw [Finset.mem_singleton.mp ht']; decide
    · rw [Finset.mem_singleton.mp ho']; decide
    · rw [Finset.mem_singleton.mp ho', Finset.mem_singleton.mp ht']; decide
  · intro i
    rw [Finset.sum_pair ho_ne, Finset.sum_pair ht_ne, Finset.sum_pair ht_ne,
      hz00, hz01, hz10, hz11]
    simp only [piecePairIncidence_def, o₀, o₁, t₀, t₁, cutRouteAt_def]
    fin_cases i <;> norm_num
  · intro t ht
    have h1 : z o₀ t = 1 / 2 := ite_eq_left ⟨ho0, ht⟩
    have h2 : z o₁ t = 1 / 2 := ite_eq_left ⟨ho1, ht⟩
    rw [Finset.sum_pair ho_ne, h1, h2]
    norm_num [w]
  · intro o ho
    have h1 : z o t₀ = 1 / 2 := ite_eq_left ⟨ho, ht0⟩
    have h2 : z o t₁ = 1 / 2 := ite_eq_left ⟨ho, ht1⟩
    rw [Finset.sum_pair ht_ne, h1, h2]
    norm_num [u]
  · intro o ho t ht
    have hzt : z o t = 1 / 2 := ite_eq_left ⟨ho, ht⟩
    rw [hzt, relinkDemand_def, leftPieceDemand_def, rightPieceDemand_def]
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · rcases Finset.mem_insert.mp ht with rfl | ht'
      · simp only [o₀, t₀, cutRouteAt_def]; norm_num [inst]
      · rw [Finset.mem_singleton.mp ht']
        simp only [o₀, t₁, cutRouteAt_def]; norm_num [inst]
    · rw [Finset.mem_singleton.mp ho']
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · simp only [o₁, t₀, cutRouteAt_def]; norm_num [inst]
      · rw [Finset.mem_singleton.mp ht']
        simp only [o₁, t₁, cutRouteAt_def]; norm_num [inst]
  · intro o ho t ht
    have hzt : z o t = 1 / 2 := ite_eq_left ⟨ho, ht⟩
    rw [hzt]; norm_num
  · intro _ _; right; rfl
  · intro _ _; right; rfl
  · rw [relinkDemand_def, leftPieceDemand_def, rightPieceDemand_def]
    simp only [o₀, t₀, cutRouteAt_def]
    norm_num [inst]

/-! ### Preprocessing Arc-Elimination Rules and Sharpness Counterexamples -/

/-- Preprocessing Rule 1 (common client) under additive visit multiplicity: if left piece `o` and
right piece `t` share at least one customer, and every customer's additive visit count across
selected pairs equals `1` with nonnegative binary `z`, then `z o t = 0`. -/
theorem elimRule1_common_client_of_additive {PL : Finset (LeftPiece n)}
    {PR : Finset (RightPiece n)} {z : LeftPiece n → RightPiece n → ℝ}
    (hnonneg : ∀ o' ∈ PL, ∀ t' ∈ PR, 0 ≤ z o' t')
    (hbin : ∀ o' ∈ PL, ∀ t' ∈ PR, z o' t' = 0 ∨ z o' t' = 1)
    (hadd : ∀ i : Fin n, ∑ o' ∈ PL, ∑ t' ∈ PR,
      ((if i ∈ o'.customers then (1 : ℝ) else 0) +
        (if i ∈ t'.customers then (1 : ℝ) else 0)) * z o' t' = 1)
    {o : LeftPiece n} (ho : o ∈ PL) {t : RightPiece n} (ht : t ∈ PR)
    (hcommon : (o.customers.toFinset ∩ t.customers.toFinset).Nonempty) :
    z o t = 0 := by
  obtain ⟨i, hi⟩ := hcommon
  obtain ⟨hio, hit⟩ := Finset.mem_inter.mp hi
  have hioL : i ∈ o.customers := List.mem_toFinset.mp hio
  have hitL : i ∈ t.customers := List.mem_toFinset.mp hit
  rcases hbin o ho t ht with h0 | h1
  · exact h0
  · exfalso
    have hle : 2 * z o t ≤ ∑ o' ∈ PL, ∑ t' ∈ PR,
        ((if i ∈ o'.customers then (1 : ℝ) else 0) +
          (if i ∈ t'.customers then (1 : ℝ) else 0)) * z o' t' := by
      have hterm : 2 * z o t = ((if i ∈ o.customers then (1 : ℝ) else 0) +
          (if i ∈ t.customers then (1 : ℝ) else 0)) * z o t := by
        rw [ite_eq_left hioL, ite_eq_left hitL]
        ring
      rw [hterm]
      refine le_trans (Finset.single_le_sum (f := fun t' ↦
        ((if i ∈ o.customers then (1 : ℝ) else 0) +
          (if i ∈ t'.customers then (1 : ℝ) else 0)) * z o t') (fun t' ht' ↦ ?_) ht) ?_
      · exact mul_nonneg (by split_ifs <;> norm_num) (hnonneg o ho t' ht')
      · exact Finset.single_le_sum (f := fun o' ↦ ∑ t' ∈ PR,
          ((if i ∈ o'.customers then (1 : ℝ) else 0) +
            (if i ∈ t'.customers then (1 : ℝ) else 0)) * z o' t') (fun o' ho' ↦
          Finset.sum_nonneg fun t' ht' ↦
            mul_nonneg (by split_ifs <;> norm_num) (hnonneg o' ho' t' ht')) ho
    have hsum1 := hadd i
    rw [h1] at hle
    linarith

/-- Sharpness counterexample for Rule 1 under Boolean OR incidence `piecePairIncidence`: cutting
the valid 2-customer route `[0, 1]` at index `1` (`o₀ = ⟨[0]⟩`) and at index `0`
(`t₀ = ⟨[0, 1]⟩`) yields overlapping pieces (`0 ∈ o₀ ∩ t₀`) for which `z o₀ t₀ = 1` satisfies all
constraints of `IsRuinRecreateBinaryFeasible` because Boolean disjunction evaluates repeated visits
to `1`. -/
theorem elimRule1_fails_for_or_incidence :
    ∃ (inst : CVRPInstance 2) (PL : Finset (LeftPiece 2)) (PR : Finset (RightPiece 2))
      (z : LeftPiece 2 → RightPiece 2 → ℝ) (u : LeftPiece 2 → ℝ) (w : RightPiece 2 → ℝ),
      IsWellPosed inst ∧
      IsRuinRecreateBinaryFeasible inst PL PR z u w ∧
      ∃ o ∈ PL, ∃ t ∈ PR,
        (o.customers.toFinset ∩ t.customers.toFinset).Nonempty ∧ z o t = 1 := by
  let inst : CVRPInstance 2 :=
    { coords := ![mkPoint 0 0, mkPoint 1 0, mkPoint 0 1]
      demand := ![0, 1, 1]
      capacity := 3
      numVehicles := 1 }
  let o₀ : LeftPiece 2 := (cutRouteAt ⟨[0, 1]⟩ 1).1
  let t₀ : RightPiece 2 := (cutRouteAt ⟨[0, 1]⟩ 0).2
  let PL : Finset (LeftPiece 2) := {o₀}
  let PR : Finset (RightPiece 2) := {t₀}
  let z : LeftPiece 2 → RightPiece 2 → ℝ := fun _ _ ↦ 1
  let u : LeftPiece 2 → ℝ := fun _ ↦ 1
  let w : RightPiece 2 → ℝ := fun _ ↦ 1
  have hwp : IsWellPosed inst := by
    rw [isWellPosed_iff]
    refine ⟨rfl, fun i ↦ ?_, by norm_num [inst], fun i ↦ ?_⟩
    · fin_cases i <;> norm_num [inst]
    · fin_cases i <;> norm_num [inst]
  refine ⟨inst, PL, PR, z, u, w, hwp,
    (isRuinRecreateBinaryFeasible_iff inst PL PR z u w).mpr
      ⟨(isRuinRecreateFeasible_iff inst PL PR z u w).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩,
    o₀, Finset.mem_singleton_self _, t₀, Finset.mem_singleton_self _, ⟨0, by decide⟩, rfl⟩
  · intro i
    rw [Finset.sum_singleton, Finset.sum_singleton]
    simp only [piecePairIncidence_def, o₀, t₀, cutRouteAt_def, z]
    fin_cases i <;> norm_num
  · intro t _; simp [PL, z, w]
  · intro o _; simp [PR, z, u]
  · intro o ho t ht
    rw [Finset.mem_singleton.mp ho, Finset.mem_singleton.mp ht, relinkDemand_def,
      leftPieceDemand_def, rightPieceDemand_def]
    simp only [o₀, t₀, cutRouteAt_def, z]
    norm_num [inst]
  · intro _ _ _ _; norm_num [z]
  · intro _ _; right; rfl
  · intro _ _; right; rfl
  · intro _ _ _ _; right; rfl

/-- Preprocessing Rule 2 (capacity exceedance): for any binary-feasible relinking solution, if
`relinkDemand inst o t` strictly exceeds `inst.capacity`, then `z o t = 0`. -/
theorem elimRule2_capacity_of_binary {inst : CVRPInstance n}
    {PL : Finset (LeftPiece n)} {PR : Finset (RightPiece n)}
    {z : LeftPiece n → RightPiece n → ℝ} {u : LeftPiece n → ℝ} {w : RightPiece n → ℝ}
    (hz : IsRuinRecreateBinaryFeasible inst PL PR z u w)
    {o : LeftPiece n} (ho : o ∈ PL) {t : RightPiece n} (ht : t ∈ PR)
    (hgt : inst.capacity < relinkDemand inst o t) :
    z o t = 0 := by
  rw [isRuinRecreateBinaryFeasible_iff] at hz
  rcases hz.2 o ho t ht with h0 | h1
  · exact h0
  · exfalso
    have hcap := ((isRuinRecreateFeasible_iff _ _ _ _ _ _).mp hz.1).2.2.2.1 o ho t ht
    rw [h1, mul_one] at hcap
    linarith

/-- Sharpness counterexample for Rule 2 without binary `z`: under `IsRuinRecreateFeasible` (`z ≥ 0`
and `u, w ∈ {0, 1}`), an arc with `relinkDemand inst o t > inst.capacity` can take nonzero value
`z o t = 1/2`. -/
theorem elimRule2_fails_without_binary :
    ∃ (inst : CVRPInstance 4) (PL : Finset (LeftPiece 4)) (PR : Finset (RightPiece 4))
      (z : LeftPiece 4 → RightPiece 4 → ℝ) (u : LeftPiece 4 → ℝ) (w : RightPiece 4 → ℝ),
      IsWellPosed inst ∧
      IsRuinRecreateFeasible inst PL PR z u w ∧
      ∃ o ∈ PL, ∃ t ∈ PR, inst.capacity < relinkDemand inst o t ∧ z o t ≠ 0 := by
  obtain ⟨inst, PL, PR, z, u, w, hwp, _, hfeas, o, ho, t, ht, hz, hcap⟩ :=
    exists_strictly_fractional_z_half_feasible
  exact ⟨inst, PL, PR, z, u, w, hwp, hfeas, o, ho, t, ht, hcap, by linarith⟩

/-- Global capacity gap $\mathcal{CG}_{\mathrm{glob}} = K \cdot Q - \sum_{i=1}^n q_i$ between the
aggregate capacity of `K` vehicles and total customer demand. -/
def globalCapGap (inst : CVRPInstance n) (K : ℕ) : ℝ :=
  (K : ℝ) * inst.capacity - totalDemand inst

lemma globalCapGap_def (inst : CVRPInstance n) (K : ℕ) :
    globalCapGap inst K = (K : ℝ) * inst.capacity - totalDemand inst := by
  unfold globalCapGap; exact Eq.refl _

/-- Arc capacity gap $\mathcal{CG}_{ot} = Q - \tau_{ot}$ between single-vehicle capacity and the
combined demand of relinking `(o, t)`. -/
def arcCapGap (inst : CVRPInstance n) (o : LeftPiece n) (t : RightPiece n) : ℝ :=
  inst.capacity - relinkDemand inst o t

lemma arcCapGap_def (inst : CVRPInstance n) (o : LeftPiece n) (t : RightPiece n) :
    arcCapGap inst o t = inst.capacity - relinkDemand inst o t := by
  unfold arcCapGap; exact Eq.refl _

private lemma sum_nonneg_finset_le_list_sum {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) :
    ∀ l : List α, ∑ a ∈ l.toFinset, f a ≤ (l.map f).sum
  | [] => by simp
  | x :: xs => by
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hx : x ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem hx]
      linarith [sum_nonneg_finset_le_list_sum hf xs, hf x]
    · rw [Finset.sum_insert hx]
      linarith [sum_nonneg_finset_le_list_sum hf xs]

private lemma sum_demand_piecePairIncidence_le_relinkDemand {inst : CVRPInstance n}
    (hwp : IsWellPosed inst) (o : LeftPiece n) (t : RightPiece n) :
    ∑ i : Fin n, inst.demand i.succ * piecePairIncidence i o t ≤ relinkDemand inst o t := by
  have hd_nn : ∀ i : Fin n, 0 ≤ inst.demand i.succ := fun i ↦ ((isWellPosed_iff inst).mp hwp).2.1 _
  have h1 : ∑ i : Fin n, inst.demand i.succ * piecePairIncidence i o t =
      ∑ i ∈ (o.customers ++ t.customers).toFinset, inst.demand i.succ := by
    rw [← Finset.sum_subset (Finset.subset_univ (o.customers ++ t.customers).toFinset)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hmem : i ∈ o.customers ∨ i ∈ t.customers := by
        simpa [List.mem_append] using List.mem_toFinset.mp hi
      rw [piecePairIncidence_of_mem hmem, mul_one]
    · intro i _ hi
      have hnot : ¬(i ∈ o.customers ∨ i ∈ t.customers) := by
        simpa [List.mem_append] using mt List.mem_toFinset.mpr hi
      rw [piecePairIncidence_of_notMem hnot, mul_zero]
  rw [h1, relinkDemand_def, leftPieceDemand_def, rightPieceDemand_def,
    ← List.sum_append, ← List.map_append]
  exact sum_nonneg_finset_le_list_sum hd_nn (o.customers ++ t.customers)

/-- Preprocessing Rule 3 (global capacity gap): when `z` is binary-feasible and at most `K`
relinked routes are selected (`∑ z ≤ K`), any candidate pair `(o, t)` with
`globalCapGap inst K < arcCapGap inst o t` must satisfy `z o t = 0`. -/
theorem elimRule3_capGap_of_count_le {inst : CVRPInstance n} (hwp : IsWellPosed inst)
    {K : ℕ} {PL : Finset (LeftPiece n)} {PR : Finset (RightPiece n)}
    {z : LeftPiece n → RightPiece n → ℝ} {u : LeftPiece n → ℝ} {w : RightPiece n → ℝ}
    (hz : IsRuinRecreateBinaryFeasible inst PL PR z u w)
    (hcnt : ∑ o' ∈ PL, ∑ t' ∈ PR, z o' t' ≤ (K : ℝ))
    {o : LeftPiece n} (ho : o ∈ PL) {t : RightPiece n} (ht : t ∈ PR)
    (hgap : globalCapGap inst K < arcCapGap inst o t) :
    z o t = 0 := by
  have hwp_iff := (isWellPosed_iff inst).mp hwp
  rw [isRuinRecreateBinaryFeasible_iff] at hz
  rcases hz with ⟨hz_feas, hz_bin⟩
  rw [isRuinRecreateFeasible_iff] at hz_feas
  rcases hz_bin o ho t ht with h0 | h1
  · exact h0
  · exfalso
    have hother_slack : ∀ o' ∈ PL, ∀ t' ∈ PR, 0 ≤ arcCapGap inst o' t' * z o' t' := by
      intro o' ho' t' ht'
      rcases hz_bin o' ho' t' ht' with hz0 | hz1
      · simp [hz0]
      · have hcap := hz_feas.2.2.2.1 o' ho' t' ht'
        rw [hz1, mul_one] at hcap
        rw [hz1, mul_one, arcCapGap_def]
        linarith
    have hle_sum : arcCapGap inst o t * z o t ≤
        ∑ o' ∈ PL, ∑ t' ∈ PR, arcCapGap inst o' t' * z o' t' := by
      refine le_trans (Finset.single_le_sum (f := fun t' ↦ arcCapGap inst o t' * z o t')
        (fun t' ht' ↦ hother_slack o ho t' ht') ht) ?_
      exact Finset.single_le_sum (f := fun o' ↦ ∑ t' ∈ PR, arcCapGap inst o' t' * z o' t')
        (fun o' ho' ↦ Finset.sum_nonneg fun t' ht' ↦ hother_slack o' ho' t' ht') ho
    have htot_le : totalDemand inst ≤
        ∑ o' ∈ PL, ∑ t' ∈ PR, relinkDemand inst o' t' * z o' t' := by
      calc totalDemand inst
          = ∑ i : Fin n, inst.demand i.succ *
              (∑ o' ∈ PL, ∑ t' ∈ PR, piecePairIncidence i o' t' * z o' t') := by
            rw [totalDemand_def]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hz_feas.1 i, mul_one]
        _ = ∑ i : Fin n, ∑ o' ∈ PL, ∑ t' ∈ PR,
              inst.demand i.succ * piecePairIncidence i o' t' * z o' t' := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun o' _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t' _ ↦ by ring
        _ = ∑ o' ∈ PL, ∑ t' ∈ PR,
              (∑ i : Fin n, inst.demand i.succ * piecePairIncidence i o' t') * z o' t' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun o' _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t' _ ↦ (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ o' ∈ PL, ∑ t' ∈ PR, relinkDemand inst o' t' * z o' t' := by
            refine Finset.sum_le_sum fun o' ho' ↦ Finset.sum_le_sum fun t' ht' ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (sum_demand_piecePairIncidence_le_relinkDemand hwp o' t')
              (hz_feas.2.2.2.2.1 o' ho' t' ht')
    have hsum_eq : ∑ o' ∈ PL, ∑ t' ∈ PR, arcCapGap inst o' t' * z o' t' =
        (∑ o' ∈ PL, ∑ t' ∈ PR, z o' t') * inst.capacity -
          ∑ o' ∈ PL, ∑ t' ∈ PR, relinkDemand inst o' t' * z o' t' := by
      simp_rw [arcCapGap_def, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [mul_comm]
    have hmul_le : (∑ o' ∈ PL, ∑ t' ∈ PR, z o' t') * inst.capacity ≤ (K : ℝ) * inst.capacity :=
      mul_le_mul_of_nonneg_right hcnt hwp_iff.2.2.1.le
    have hbound : ∑ o' ∈ PL, ∑ t' ∈ PR, arcCapGap inst o' t' * z o' t' ≤ globalCapGap inst K := by
      rw [hsum_eq, globalCapGap_def]
      linarith
    rw [h1, mul_one] at hle_sum
    linarith

/-- Sharpness counterexample for Rule 3 without the route-count bound `∑ z ≤ K`: on a 4-customer
instance with unit demands, capacity `Q = 4`, and `K = 1` (`globalCapGap inst 1 = 0`), selecting
two disjoint relinked routes `[0, 1]` and `[2, 3]` satisfies `IsRuinRecreateBinaryFeasible` on
pairwise-disjoint nonempty pieces while activating arcs with `arcCapGap = 2 > 0`. -/
theorem elimRule3_fails_without_count_bound :
    ∃ (inst : CVRPInstance 4) (K : ℕ) (PL : Finset (LeftPiece 4)) (PR : Finset (RightPiece 4))
      (z : LeftPiece 4 → RightPiece 4 → ℝ) (u : LeftPiece 4 → ℝ) (w : RightPiece 4 → ℝ),
      IsWellPosed inst ∧ 1 ≤ K ∧
      (∀ o ∈ PL, ∀ t ∈ PR, Disjoint o.customers.toFinset t.customers.toFinset) ∧
      IsRuinRecreateBinaryFeasible inst PL PR z u w ∧
      ∃ o ∈ PL, ∃ t ∈ PR, globalCapGap inst K < arcCapGap inst o t ∧ z o t = 1 := by
  let inst : CVRPInstance 4 :=
    { coords := ![mkPoint 0 0, mkPoint 1 0, mkPoint 2 0, mkPoint 0 1, mkPoint 0 2]
      demand := ![0, 1, 1, 1, 1]
      capacity := 4
      numVehicles := 2 }
  let o₀ : LeftPiece 4 := ⟨[0]⟩
  let o₁ : LeftPiece 4 := ⟨[2]⟩
  let t₀ : RightPiece 4 := ⟨[1]⟩
  let t₁ : RightPiece 4 := ⟨[3]⟩
  let PL : Finset (LeftPiece 4) := {o₀, o₁}
  let PR : Finset (RightPiece 4) := {t₀, t₁}
  let z : LeftPiece 4 → RightPiece 4 → ℝ := fun o t ↦
    if (o = o₀ ∧ t = t₀) ∨ (o = o₁ ∧ t = t₁) then 1 else 0
  let u : LeftPiece 4 → ℝ := fun _ ↦ 1
  let w : RightPiece 4 → ℝ := fun _ ↦ 1
  have ho_ne : o₀ ≠ o₁ := by decide
  have ht_ne : t₀ ≠ t₁ := by decide
  have hwp : IsWellPosed inst := by
    rw [isWellPosed_iff]
    refine ⟨rfl, fun i ↦ ?_, by norm_num [inst], fun i ↦ ?_⟩
    · fin_cases i <;> norm_num [inst]
    · fin_cases i <;> norm_num [inst]
  refine ⟨inst, 1, PL, PR, z, u, w, hwp, le_rfl, ?_,
    (isRuinRecreateBinaryFeasible_iff inst PL PR z u w).mpr
      ⟨(isRuinRecreateFeasible_iff inst PL PR z u w).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩,
    o₀, Finset.mem_insert_self _ _, t₀, Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro o ho t ht
    rcases Finset.mem_insert.mp ho with rfl | ho' <;>
      rcases Finset.mem_insert.mp ht with rfl | ht'
    · decide
    · rw [Finset.mem_singleton.mp ht']; decide
    · rw [Finset.mem_singleton.mp ho']; decide
    · rw [Finset.mem_singleton.mp ho', Finset.mem_singleton.mp ht']; decide
  · intro i
    rw [Finset.sum_pair ho_ne, Finset.sum_pair ht_ne, Finset.sum_pair ht_ne]
    simp only [piecePairIncidence_def, z, o₀, o₁, t₀, t₁, ho_ne, ho_ne.symm, ht_ne, ht_ne.symm]
    fin_cases i <;> norm_num
  · intro t ht
    rw [Finset.sum_pair ho_ne]
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · simp [z, ho_ne, ho_ne.symm, ht_ne, w]
    · rw [Finset.mem_singleton.mp ht']
      simp [z, ho_ne, ho_ne.symm, ht_ne.symm, w]
  · intro o ho
    rw [Finset.sum_pair ht_ne]
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · simp [z, ho_ne, ht_ne, ht_ne.symm, u]
    · rw [Finset.mem_singleton.mp ho']
      simp [z, ho_ne.symm, ht_ne, ht_ne.symm, u]
  · intro o ho t ht
    rw [relinkDemand_def, leftPieceDemand_def, rightPieceDemand_def]
    rcases Finset.mem_insert.mp ho with rfl | ho' <;>
      rcases Finset.mem_insert.mp ht with rfl | ht'
    · norm_num [inst, z, o₀, t₀]
    · rw [Finset.mem_singleton.mp ht']
      have hz0 : z o₀ t₁ = 0 := by simp [z, ho_ne, ht_ne.symm]
      rw [hz0]; norm_num [inst]
    · rw [Finset.mem_singleton.mp ho']
      have hz0 : z o₁ t₀ = 0 := by simp [z, ho_ne.symm, ht_ne]
      rw [hz0]; norm_num [inst]
    · rw [Finset.mem_singleton.mp ho', Finset.mem_singleton.mp ht']
      norm_num [inst, z, o₁, t₁]
  · intro _ _ _ _; simp only [z]; split_ifs <;> norm_num
  · intro _ _; right; rfl
  · intro _ _; right; rfl
  · intro _ _ _ _; simp only [z]; split_ifs <;> simp
  · rw [globalCapGap_def, arcCapGap_def, totalDemand_def, Fin.sum_univ_four, relinkDemand_def,
      leftPieceDemand_def, rightPieceDemand_def]
    norm_num [inst, o₀, t₀, Fin.succ]
  · simp [z]

/-- Re-optimization witness on `iStarInstance`: cutting the two symmetric CCBC route orientations
`[0, 1]` and `[1, 0]` (serving cluster `{c₁, c₂}` across multi-start runs) together with `[2, 3]`
produces left pieces `o0 = ⟨[0]⟩`, `o1 = ⟨[1]⟩` and right pieces `t0 = ⟨[]⟩`, `t1 = ⟨[2, 3]⟩`
whose binary-feasible relinking recovers `[0]` and `[1, 2, 3]` and strictly reduces total Euclidean
travel cost below the CCBC routes `[0, 1]` and `[2, 3]`. -/
theorem iStar_ruinRecreate_improves_ccbc :
    let o0 : LeftPiece 4 := (cutRouteAt ⟨[0, 1]⟩ 1).1
    let o1 : LeftPiece 4 := (cutRouteAt ⟨[1, 0]⟩ 1).1
    let t0 : RightPiece 4 := (cutRouteAt ⟨[0, 1]⟩ 2).2
    let t1 : RightPiece 4 := (cutRouteAt ⟨[2, 3]⟩ 0).2
    let PL : Finset (LeftPiece 4) := {o0, o1}
    let PR : Finset (RightPiece 4) := {t0, t1}
    let z : LeftPiece 4 → RightPiece 4 → ℝ := fun o t ↦
      if (o = o0 ∧ t = t0) ∨ (o = o1 ∧ t = t1) then 1 else 0
    let u : LeftPiece 4 → ℝ := fun _ ↦ 1
    let w : RightPiece 4 → ℝ := fun _ ↦ 1
    IsRuinRecreateBinaryFeasible iStarInstance PL PR z u w ∧
    relinkRoute o0 t0 = ⟨[0]⟩ ∧
    relinkRoute o1 t1 = ⟨[1, 2, 3]⟩ ∧
    ruinRecreateObj iStarInstance PL PR z <
      routeCost iStarInstance ⟨[0, 1]⟩ + routeCost iStarInstance ⟨[2, 3]⟩ := by
  intro o0 o1 t0 t1 PL PR z u w
  have ho0_eq : o0 = ⟨[0]⟩ := by simp [o0, cutRouteAt_def]
  have ho1_eq : o1 = ⟨[1]⟩ := by simp [o1, cutRouteAt_def]
  have ht0_eq : t0 = ⟨[]⟩ := by simp [t0, cutRouteAt_def]
  have ht1_eq : t1 = ⟨[2, 3]⟩ := by simp [t1, cutRouteAt_def]
  have ho_ne : o0 ≠ o1 := by rw [ho0_eq, ho1_eq]; decide
  have ht_ne : t0 ≠ t1 := by rw [ht0_eq, ht1_eq]; decide
  have hre0 : relinkRoute o0 t0 = ⟨[0]⟩ := by rw [ho0_eq, ht0_eq, relinkRoute_def]; rfl
  have hre1 : relinkRoute o1 t1 = ⟨[1, 2, 3]⟩ := by rw [ho1_eq, ht1_eq, relinkRoute_def]; rfl
  refine ⟨(isRuinRecreateBinaryFeasible_iff iStarInstance PL PR z u w).mpr
    ⟨(isRuinRecreateFeasible_iff iStarInstance PL PR z u w).mpr
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, hre0, hre1, ?_⟩
  · intro i
    rw [Finset.sum_pair ho_ne, Finset.sum_pair ht_ne, Finset.sum_pair ht_ne]
    fin_cases i <;>
      simp [z, ho0_eq, ho1_eq, ht0_eq, ht1_eq]
  · intro t ht
    rw [Finset.sum_pair ho_ne]
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · simp [z, ho_ne, ho_ne.symm, ht_ne, w]
    · rw [Finset.mem_singleton.mp ht']
      simp [z, ho_ne, ho_ne.symm, ht_ne.symm, w]
  · intro o ho
    rw [Finset.sum_pair ht_ne]
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · simp [z, ho_ne, ht_ne, ht_ne.symm, u]
    · rw [Finset.mem_singleton.mp ho']
      simp [z, ho_ne.symm, ht_ne, ht_ne.symm, u]
  · intro o ho t ht
    rw [relinkDemand_def, leftPieceDemand_def, rightPieceDemand_def, iStarInstance_demand_eq,
      iStarInstance_capacity_eq]
    rcases Finset.mem_insert.mp ho with rfl | ho' <;>
      rcases Finset.mem_insert.mp ht with rfl | ht'
    · have hz1 : z o0 t0 = 1 := by simp [z]
      rw [hz1, ho0_eq, ht0_eq]; norm_num
    · rw [Finset.mem_singleton.mp ht']
      have hz0 : z o0 t1 = 0 := by simp [z, ho_ne, ht_ne.symm]
      rw [hz0]; norm_num
    · rw [Finset.mem_singleton.mp ho']
      have hz0 : z o1 t0 = 0 := by simp [z, ho_ne.symm, ht_ne]
      rw [hz0]; norm_num
    · rw [Finset.mem_singleton.mp ho', Finset.mem_singleton.mp ht']
      have hz1 : z o1 t1 = 1 := by simp [z]
      rw [hz1, ho1_eq, ht1_eq]; norm_num
  · intro _ _ _ _; simp only [z]; split_ifs <;> norm_num
  · intro _ _; right; rfl
  · intro _ _; right; rfl
  · intro _ _ _ _; simp only [z]; split_ifs <;> simp
  · rw [ruinRecreateObj_def, Finset.sum_pair ho_ne, Finset.sum_pair ht_ne, Finset.sum_pair ht_ne]
    simp only [z, ho_ne, ho_ne.symm, ht_ne, ht_ne.symm, and_self, true_or, or_true, and_false,
      false_and, or_self, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    rw [← relinkCost_eq_add iStarInstance o0 t0, ← relinkCost_eq_add iStarInstance o1 t1,
      hre0, hre1]
    exact iStar_cvrp_routes_strictly_cheaper_than_ccbc_routes.2.2.2.2.2.2.2.2

end RuinRecreateMILP

end Papers.arxiv_2403_14013
