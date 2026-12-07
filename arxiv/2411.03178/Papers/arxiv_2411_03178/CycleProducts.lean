module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Grace Wisdom, "Leaky
   forcing and resilience of Cartesian products of $K_n$", arXiv:2411.03178v1,
   https://arxiv.org/abs/2411.03178v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LeakyForcing.DirectProduct

import Papers.arxiv_2411_03178.ColumnExtensions
import Papers.arxiv_2411_03178.PathProducts
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# $1$-Resilience and Partial $2$-Resilience of $K_n \times C_t$

Exact $0$- and $1$-leaky forcing numbers and $1$-resilience of $K_n \times C_t$ for all
`2 ≤ n` and `3 ≤ t`, boundary sharpness at `n = 1`, and partial resolution of the $2$-resilience
question for $K_n \times C_t$ (negative at `K_2 × C_t` and `K_3 × C_3`; positive for all
`K_n × C_4` with `3 ≤ n` and at `K_4 × C_3`), formalized under standard Lean axioms from Rebekah
Herrman and Grace Wisdom, *Leaky forcing and resilience of Cartesian products of $K_n$*
(`arXiv:2411.03178v1`).

## Main declarations

- **Exact $1$-resilience of $K_n \times C_t$**:
  `Papers.arxiv_2411_03178.zeroForcingNumber_complete_tensor_cycle_odd`,
  `Papers.arxiv_2411_03178.leakyForcingNumber_one_complete_tensor_cycle_odd`,
  `Papers.arxiv_2411_03178.isLeakyResilient_one_complete_tensor_cycle_odd`,
  `Papers.arxiv_2411_03178.zeroForcingNumber_complete_tensor_cycle_even`,
  `Papers.arxiv_2411_03178.leakyForcingNumber_one_complete_tensor_cycle_even`,
  `Papers.arxiv_2411_03178.isLeakyResilient_one_complete_tensor_cycle_even`,
  `Papers.arxiv_2411_03178.complete_tensor_cycle_one_resilient`, and
  `Papers.arxiv_2411_03178.zeroForcingNumber_complete_one_tensor_cycle`.
- **Partial resolution of $2$-resilience of $K_n \times C_t$**:
  `Papers.arxiv_2411_03178.not_isLeakyResilient_two_complete_two_tensor_cycle`,
  `Papers.arxiv_2411_03178.not_isLeakyResilient_two_complete_three_tensor_cycle_three`,
  `Papers.arxiv_2411_03178.cycleFourTwoLeakySet`,
  `Papers.arxiv_2411_03178.ncard_cycleFourTwoLeakySet`,
  `Papers.arxiv_2411_03178.isLeakyForcingSet_two_cycleFourTwoLeakySet`,
  `Papers.arxiv_2411_03178.isLeakyResilient_two_complete_tensor_cycle_four`,
  `Papers.arxiv_2411_03178.isLeakyResilient_two_complete_three_tensor_cycle_four`,
  `Papers.arxiv_2411_03178.cycleThreeFourTwoLeakySet`,
  `Papers.arxiv_2411_03178.ncard_cycleThreeFourTwoLeakySet`,
  `Papers.arxiv_2411_03178.isLeakyForcingSet_two_cycleThreeFourTwoLeakySet`,
  `Papers.arxiv_2411_03178.isLeakyResilient_two_complete_four_tensor_cycle_three`,
  `Papers.arxiv_2411_03178.exists_not_isLeakyResilient_two_complete_tensor_cycle_odd`,
  `Papers.arxiv_2411_03178.exists_isLeakyResilient_two_complete_tensor_cycle_odd`, and
  `Papers.arxiv_2411_03178.exists_isLeakyResilient_two_complete_tensor_cycle_even`.

## Source correspondence

Corresponds to `LeakyForcing.tex`:
- $1$-resilience of $K_n \times C_t$ and exact values $(n - 2)t + 2$ (odd $t$) and
  $(n - 2)t + 4$ (even $t$).
- The $2$-resilience problem for $K_n \times C_t$ (even $t$, odd $t$, both, or neither).

## Formalization Notes

None in the cycle-product results formalized in this module. Note that for $n = 2$ and every
$t \ge 3$, $K_2 \times C_t$ is not $2$-resilient ($Z_{(2)} = 2t > Z_{(0)}$), whereas for $n \ge 3$,
$2$-resilience holds at $K_n \times C_4$ ($n \ge 3$) and $K_4 \times C_3$ and fails at
$K_3 \times C_3$.
-/

public section

namespace Papers.arxiv_2411_03178

open PaperLib.SimpleGraph

/-! ### 1. Exact $1$-Resilience of $K_n \times C_t$ -/

section CycleCompleteResilience

private lemma ncard_set_eq_sum_col {n t : ℕ} (S : Set (Fin n × Fin t)) :
    S.ncard = ∑ c : Fin t, ({i : Fin n | (i, c) ∈ S}).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card',
    show S.toFinset = Finset.univ.filter (fun p : Fin n × Fin t ↦ p ∈ S) by ext; simp,
    Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card', show ({i : Fin n | (i, c) ∈ S}).toFinset =
    Finset.univ.filter (fun i : Fin n ↦ (i, c) ∈ S) by ext; simp, Finset.card_filter]

private lemma res_bounds_of_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hlow : k ≤ G.zeroForcingNumber) (hup : leakyForcingNumber G 1 ≤ k) :
    IsLeakyResilient G 1 ∧ leakyForcingNumber G 1 = k ∧ G.zeroForcingNumber = k := by
  have h0le := zeroForcingNumber_le_leakyForcingNumber G 1
  have h0eq := le_antisymm (h0le.trans hup) hlow; have h1eq := le_antisymm hup (hlow.trans h0le)
  exact ⟨(isLeakyResilient_iff G 1).mpr (h1eq.trans h0eq.symm), h1eq, h0eq⟩

private lemma complete_tensor_cycle_odd_bounds {n t : ℕ} (hn : 2 ≤ n) (ht : 3 ≤ t) (hodd : Odd t) :
    IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph t)) 1 ∧
      leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph t)) 1 =
        (n - 2) * t + 2 ∧
      ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph t)).zeroForcingNumber =
        (n - 2) * t + 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact ⟨isLeakyResilient_one_top_fin_two_tensorProd_cycleGraph_odd ht hodd,
      by simpa using
        leakyForcingNumber_one_top_fin_two_tensorProd_cycleGraph_odd ht hodd,
      by simpa using
        zeroForcingNumber_top_fin_two_tensorProd_cycleGraph_odd ht hodd⟩
  · refine res_bounds_of_le
      (le_zeroForcingNumber_top_tensorProd_cycleGraph_odd hn ht) ?_
    have ht1 : t - 1 + 1 = t := Nat.sub_add_cancel (by omega)
    have hpad := leakyForcingNumber_complete_tensor_cycle_succ_le (n := n) (m := t - 1) (by omega) 1
    rw [ht1] at hpad
    have hevm : Even (t - 1) := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k, by omega⟩
    rw [leakyForcingNumber_one_complete_tensor_path_even hn3 hevm] at hpad
    exact hpad.trans_eq (by
      rw [show (n - 2) * (t - 1) + n = (n - 2) * (t - 1 + 1) + 2 by rw [Nat.mul_succ]; omega, ht1])

/-- For `2 ≤ n`, `3 ≤ t`, and `Odd t`, $Z_{(0)}(K_n \times C_t) = (n - 2)t + 2$. -/
theorem zeroForcingNumber_complete_tensor_cycle_odd {n t : ℕ} (hn : 2 ≤ n) (ht : 3 ≤ t)
    (hodd : Odd t) :
    ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph t)).zeroForcingNumber =
      (n - 2) * t + 2 := (complete_tensor_cycle_odd_bounds hn ht hodd).2.2

/-- For `2 ≤ n`, `3 ≤ t`, and `Odd t`, $Z_{(1)}(K_n \times C_t) = (n - 2)t + 2$. -/
theorem leakyForcingNumber_one_complete_tensor_cycle_odd {n t : ℕ} (hn : 2 ≤ n) (ht : 3 ≤ t)
    (hodd : Odd t) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph t)) 1 =
      (n - 2) * t + 2 := (complete_tensor_cycle_odd_bounds hn ht hodd).2.1

/-- For `2 ≤ n`, `3 ≤ t`, and `Odd t`, $K_n \times C_t$ is $1$-resilient. -/
theorem isLeakyResilient_one_complete_tensor_cycle_odd {n t : ℕ} (hn : 2 ≤ n) (ht : 3 ≤ t)
    (hodd : Odd t) :
    IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph t)) 1 :=
  (complete_tensor_cycle_odd_bounds hn ht hodd).1

private lemma complete_tensor_cycle_even_bounds {n t : ℕ} (hn : 2 ≤ n) (ht : 4 ≤ t)
    (heven : Even t) :
    IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph t)) 1 ∧
      leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph t)) 1 =
        (n - 2) * t + 4 ∧
      ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph t)).zeroForcingNumber =
        (n - 2) * t + 4 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact ⟨isLeakyResilient_one_top_fin_two_tensorProd_cycleGraph_even ht heven,
      by simpa using
        leakyForcingNumber_one_top_fin_two_tensorProd_cycleGraph_even ht heven,
      by simpa using
        zeroForcingNumber_top_fin_two_tensorProd_cycleGraph_even ht heven⟩
  · refine res_bounds_of_le
      (le_zeroForcingNumber_top_tensorProd_cycleGraph_even hn ht heven) ?_
    have ht2 : t - 2 + 2 = t := Nat.sub_add_cancel (by omega)
    have hpad := leakyForcingNumber_complete_tensor_cycle_add_two_le (n := n)
      (m := t - 2) (by omega) 1
    rw [ht2] at hpad
    have hevm : Even (t - 2) := by obtain ⟨k, rfl⟩ := heven; exact ⟨k - 1, by omega⟩
    rw [leakyForcingNumber_one_complete_tensor_path_even hn3 hevm] at hpad
    exact hpad.trans_eq (by
      rw [show (n - 2) * (t - 2) + 2 * n = (n - 2) * (t - 2 + 2) + 4 by rw [Nat.mul_add]; omega,
        ht2])

/-- For `2 ≤ n`, `4 ≤ t`, and `Even t`, $Z_{(0)}(K_n \times C_t) = (n - 2)t + 4$. -/
theorem zeroForcingNumber_complete_tensor_cycle_even {n t : ℕ} (hn : 2 ≤ n) (ht : 4 ≤ t)
    (heven : Even t) :
    ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph t)).zeroForcingNumber =
      (n - 2) * t + 4 := (complete_tensor_cycle_even_bounds hn ht heven).2.2

/-- For `2 ≤ n`, `4 ≤ t`, and `Even t`, $Z_{(1)}(K_n \times C_t) = (n - 2)t + 4$. -/
theorem leakyForcingNumber_one_complete_tensor_cycle_even {n t : ℕ} (hn : 2 ≤ n) (ht : 4 ≤ t)
    (heven : Even t) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph t)) 1 =
      (n - 2) * t + 4 := (complete_tensor_cycle_even_bounds hn ht heven).2.1

/-- For `2 ≤ n`, `4 ≤ t`, and `Even t`, $K_n \times C_t$ is $1$-resilient. -/
theorem isLeakyResilient_one_complete_tensor_cycle_even {n t : ℕ} (hn : 2 ≤ n) (ht : 4 ≤ t)
    (heven : Even t) :
    IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph t)) 1 :=
  (complete_tensor_cycle_even_bounds hn ht heven).1

/-- Unified $1$-resilience of $K_n \times C_t$ for all `2 ≤ n` and `3 ≤ t`. -/
theorem complete_tensor_cycle_one_resilient {n t : ℕ} (hn : 2 ≤ n) (ht : 3 ≤ t) :
    let G := (⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph t)
    IsLeakyResilient G 1 ∧ leakyForcingNumber G 1 = G.zeroForcingNumber ∧
      G.zeroForcingNumber = if Odd t then (n - 2) * t + 2 else (n - 2) * t + 4 := by
  rcases Nat.even_or_odd t with hev | hodd
  · have ht4 : 4 ≤ t := by obtain ⟨k, rfl⟩ := hev; omega
    have hno : ¬ Odd t := Nat.not_odd_iff_even.mpr hev
    have hres := isLeakyResilient_one_complete_tensor_cycle_even hn ht4 hev
    exact ⟨hres, (isLeakyResilient_iff _ 1).mp hres,
      by simp [hno, zeroForcingNumber_complete_tensor_cycle_even hn ht4 hev]⟩
  · have hres := isLeakyResilient_one_complete_tensor_cycle_odd hn ht hodd
    exact ⟨hres, (isLeakyResilient_iff _ 1).mp hres,
      by simp [hodd, zeroForcingNumber_complete_tensor_cycle_odd hn ht hodd]⟩

/-- Boundary sharpness at `n = 1`: $K_1 \times C_t$ is edgeless, so $Z_{(0)}(K_1 \times C_t) = t$,
showing `2 ≤ n` is necessary for the `(n - 2)t + 2` and `(n - 2)t + 4` formulas. -/
theorem zeroForcingNumber_complete_one_tensor_cycle {t : ℕ} :
    ((⊤ : SimpleGraph (Fin 1)).tensorProd (SimpleGraph.cycleGraph t)).zeroForcingNumber = t := by
  have hbot : (⊤ : SimpleGraph (Fin 1)).tensorProd (SimpleGraph.cycleGraph t) = ⊥ := by
    ext ⟨i₁, _⟩ ⟨i₂, _⟩; fin_cases i₁; fin_cases i₂; simp [SimpleGraph.tensorProd_adj]
  rw [hbot, SimpleGraph.zeroForcingNumber_bot, Nat.card_prod, Nat.card_fin, Nat.card_fin, one_mul]

end CycleCompleteResilience

/-! ### 2. Partial Resolution of $2$-Resilience for $K_n \times C_t$ -/

section CycleCompleteTwoResilience

/-- For every `3 ≤ t`, $K_2 \times C_t$ is not $2$-resilient ($Z_{(2)} = 2t > Z_{(0)}$). -/
theorem not_isLeakyResilient_two_complete_two_tensor_cycle {t : ℕ} (ht : 3 ≤ t) :
    ¬ IsLeakyResilient ((⊤ : SimpleGraph (Fin 2)).tensorProd (SimpleGraph.cycleGraph t)) 2 := by
  rw [isLeakyResilient_iff]
  rcases Nat.even_or_odd t with hev | hodd
  · have ht4 : 4 ≤ t := by obtain ⟨k, rfl⟩ := hev; omega
    rw [leakyForcingNumber_top_fin_two_tensorProd_cycleGraph_even_of_two_le
        ht4 hev le_rfl,
      zeroForcingNumber_top_fin_two_tensorProd_cycleGraph_even ht4 hev]; omega
  · rw [leakyForcingNumber_top_fin_two_tensorProd_cycleGraph_odd_of_two_le
        ht hodd le_rfl,
      zeroForcingNumber_top_fin_two_tensorProd_cycleGraph_odd ht hodd]; omega

private def prodList (n t : ℕ) : List (Fin n × Fin t) :=
  (List.finRange n).flatMap fun i ↦ (List.finRange t).map (i, ·)

private lemma mem_prodList {n t : ℕ} (p : Fin n × Fin t) : p ∈ prodList n t := by simp [prodList]

private lemma cycleGraph_three_adj_iff (a b : Fin 3) :
    (SimpleGraph.cycleGraph 3).Adj a b ↔ a ≠ b := by fin_cases a <;> fin_cases b <;> decide

private def kc3AdjBool {n : ℕ} (u v : Fin n × Fin 3) : Bool := decide (u.1 ≠ v.1 ∧ u.2 ≠ v.2)

private lemma kc3AdjBool_eq_true {n : ℕ} (u v : Fin n × Fin 3) : kc3AdjBool u v = true ↔
    ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph 3)).Adj u v := by
  simp [kc3AdjBool, SimpleGraph.tensorProd_adj, cycleGraph_three_adj_iff]

private def allSublists {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: as => let r := allSublists as; r ++ r.map (a :: ·)

private lemma filter_mem_allSublists {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.filter p ∈ allSublists l
  | [] => by simp [allSublists]
  | a :: as => by
    dsimp [allSublists, List.filter]; cases p a
    · exact List.mem_append_left _ (filter_mem_allSublists p as)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, filter_mem_allSublists p as, rfl⟩)

private def listBoundaryCount {V : Type*} [DecidableEq V] (allV : List V)
    (adj : V → V → Bool) (S : List V) : Nat :=
  (allV.filter fun v ↦ !(S.elem v) && (S.filter fun w ↦ adj v w).length == 1).length

private lemma isLeakyForcingSet_two_of_list_powerset {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (allV : List V) (hnd : allV.Nodup) (adj : V → V → Bool)
    (hadj : ∀ u v, adj u v = true ↔ G.Adj u v) (U : List V)
    (hpow : (allSublists U).all
      (fun S ↦ S.isEmpty || decide (3 ≤ listBoundaryCount allV adj S)) = true) :
    IsLeakyForcingSet G 2 ({p : V | p ∉ U}) := by
  classical
  refine isLeakyForcingSet_iff_inter_isLeakyFort.mpr fun S ⟨hSne, _, hScard⟩ ↦ ?_
  by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hSU : ∀ x ∈ S, x ∈ U := fun x hxS ↦ by
    by_contra hxU; exact Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxU, hxS⟩
  let Slist : List V := U.filter (fun x ↦ decide (x ∈ S))
  have hSlist_mem : ∀ x, x ∈ Slist ↔ x ∈ S := fun x ↦ by
    simp only [Slist, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSU x h, h⟩⟩
  have hSne_list : Slist.isEmpty = false := by
    obtain ⟨x, hx⟩ := hSne
    exact List.isEmpty_eq_false_iff_exists_mem.mpr ⟨x, (hSlist_mem x).mpr hx⟩
  have hcnt := List.all_eq_true.mp hpow Slist (filter_mem_allSublists _ U)
  simp only [Bool.or_eq_true, hSne_list, Bool.false_eq_true, false_or, decide_eq_true_eq] at hcnt
  let bndList := allV.filter fun v ↦ !(Slist.elem v) && (Slist.filter fun w ↦ adj v w).length == 1
  have hsub_bnd : (bndList.toFinset : Set V) ⊆ leakyFortBoundary G S := by
    intro v hv
    simp only [Finset.mem_coe, List.mem_toFinset, bndList, List.mem_filter, Bool.and_eq_true,
      Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not, beq_iff_eq] at hv
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hv.2.2
    have hwm : w ∈ Slist.filter (fun w ↦ adj v w) := by rw [hw]; exact List.mem_singleton_self _
    rw [List.mem_filter] at hwm
    refine (mem_leakyFortBoundary_iff G S v).mpr ⟨fun hvS ↦ hv.2.1 ((hSlist_mem v).mpr hvS),
      w, ⟨(hadj v w).mp hwm.2, (hSlist_mem w).mp hwm.1⟩, fun z ⟨hzv, hzS⟩ ↦ ?_⟩
    have hzm : z ∈ Slist.filter (fun w ↦ adj v w) :=
      List.mem_filter.mpr ⟨(hSlist_mem z).mpr hzS, (hadj v z).mpr hzv⟩
    rw [hw, List.mem_singleton] at hzm; exact hzm
  have hle3 : 3 ≤ (leakyFortBoundary G S).ncard := by
    calc 3 ≤ bndList.length := hcnt
      _ = bndList.toFinset.card := (List.toFinset_card_of_nodup (hnd.filter _)).symm
      _ = (bndList.toFinset : Set V).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (leakyFortBoundary G S).ncard := Set.ncard_le_ncard hsub_bnd (Set.toFinite _)
  omega

private lemma le_leakyForcingNumber_two_complete_three_tensor_cycle_three :
    6 ≤ leakyForcingNumber ((⊤ : SimpleGraph (Fin 3)).tensorProd (SimpleGraph.cycleGraph 3)) 2 := by
  classical
  let G := (⊤ : SimpleGraph (Fin 3)).tensorProd (SimpleGraph.cycleGraph 3)
  refine le_leakyForcingNumber_iff.mpr fun B hB ↦ ?_; by_contra hlt
  let Bf : Finset (Fin 3 × Fin 3) := B.toFinset
  have hBcard : Bf.card = B.ncard := (Set.ncard_eq_toFinset_card' B).symm
  let U : Finset (Fin 3 × Fin 3) := Finset.univ \ Bf
  have hU4 : 4 ≤ U.card := by
    have hsd := Finset.card_sdiff_of_subset (Finset.subset_univ Bf)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsd
    change U.card = 3 * 3 - Bf.card at hsd; omega
  let rowU : Fin 3 → ℕ := fun r ↦ (Finset.univ.filter fun c : Fin 3 ↦ (r, c) ∈ U).card
  let colU : Fin 3 → ℕ := fun c ↦ (Finset.univ.filter fun r : Fin 3 ↦ (r, c) ∈ U).card
  have hsum_row : (∑ r : Fin 3, rowU r) = U.card := by
    rw [show U = Finset.univ.filter (· ∈ U) by ext; simp, Finset.card_filter,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [rowU, Finset.card_filter]
  have hsum_col : (∑ c : Fin 3, colU c) = U.card := by
    rw [show U = Finset.univ.filter (· ∈ U) by ext; simp, Finset.card_filter,
      Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun c _ ↦ by simp only [colU, Finset.card_filter]
  let F : Finset (Fin 3 × Fin 3) := Bf.filter fun u ↦ ∃ v, G.ZeroForces B u v
  have hF_prop : ∀ p ∈ F, rowU p.1 ≤ 2 ∧ colU p.2 ≤ 2 ∧ rowU p.1 + colU p.2 + 1 = U.card := by
    rintro ⟨r, c⟩ hpF; obtain ⟨hpB, v, hzf⟩ := Finset.mem_filter.mp hpF
    have hnotU : (r, c) ∉ U := fun h ↦ (Finset.mem_sdiff.mp h).2 hpB
    have hrow_le : rowU r ≤ 2 := (Finset.card_le_card
      (s := Finset.univ.filter fun c' : Fin 3 ↦ (r, c') ∈ U) (t := Finset.univ.erase c)
      fun c' hc' ↦ Finset.mem_erase.mpr ⟨fun hcc ↦ by
        rw [← hcc] at hnotU; exact hnotU (Finset.mem_filter.mp hc').2, Finset.mem_univ _⟩).trans_eq
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
    have hcol_le : colU c ≤ 2 := (Finset.card_le_card
      (s := Finset.univ.filter fun r' : Fin 3 ↦ (r', c) ∈ U) (t := Finset.univ.erase r)
      fun r' hr' ↦ Finset.mem_erase.mpr ⟨fun hrr ↦ by
        rw [← hrr] at hnotU; exact hnotU (Finset.mem_filter.mp hr').2, Finset.mem_univ _⟩).trans_eq
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
    have hnbh1 : U.filter (fun w ↦ G.Adj (r, c) w) = {v} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvB ↦
        hzf.2.1 (by simpa [Bf] using hvB)⟩, hzf.2.2.1⟩,
       fun w hw ↦ hzf.2.2.2 w (Finset.mem_filter.mp hw).2 fun hwB ↦
         (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2 (by simpa [Bf] using hwB)⟩
    have hnon_adj : U.filter (fun w ↦ ¬ G.Adj (r, c) w) =
        (U.filter fun w ↦ w.1 = r) ∪ (U.filter fun w ↦ w.2 = c) := by
      ext ⟨r', c'⟩; simp only [Finset.mem_filter, Finset.mem_union, G, SimpleGraph.tensorProd_adj,
        SimpleGraph.top_adj, cycleGraph_three_adj_iff]; tauto
    have hdisj : Disjoint (U.filter fun w ↦ w.1 = r) (U.filter fun w ↦ w.2 = c) :=
      Finset.disjoint_left.mpr fun ⟨r', c'⟩ h1 h2 ↦ hnotU ((Finset.mem_filter.mp h1).2 ▸
        (Finset.mem_filter.mp h2).2 ▸ (Finset.mem_filter.mp h1).1)
    have hrc : (U.filter fun w ↦ w.1 = r).card = rowU r := Finset.card_bij (fun p _ ↦ p.2)
      (fun _ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp h).2 ▸ (Finset.mem_filter.mp h).1⟩)
      (fun a ha b hb h ↦ Prod.ext ((Finset.mem_filter.mp ha).2.trans
        (Finset.mem_filter.mp hb).2.symm) h)
      (fun c' hc' ↦ ⟨(r, c'), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc').2, rfl⟩, rfl⟩)
    have hcc : (U.filter fun w ↦ w.2 = c).card = colU c := Finset.card_bij (fun p _ ↦ p.1)
      (fun _ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp h).2 ▸ (Finset.mem_filter.mp h).1⟩)
      (fun a ha b hb h ↦ Prod.ext h ((Finset.mem_filter.mp ha).2.trans
        (Finset.mem_filter.mp hb).2.symm))
      (fun r' hr' ↦ ⟨(r', c), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr').2, rfl⟩, rfl⟩)
    have hUcard := (Finset.card_filter_add_card_filter_not (fun w ↦ G.Adj (r, c) w) (s := U)).symm
    rw [hnbh1, Finset.card_singleton, hnon_adj, Finset.card_union_of_disjoint hdisj, hrc, hcc]
      at hUcard
    exact ⟨hrow_le, hcol_le, by dsimp; omega⟩
  have hrow_uniq : ∀ p q : Fin 3 × Fin 3, p ∈ Bf → q ∈ Bf → rowU p.1 = 2 → p.1 = q.1 → p = q := by
    intro ⟨r, c₁⟩ ⟨r₂, c₂⟩ hp hq hr2 hr; dsimp at hr hr2; subst hr; by_contra hne
    have hle := (Finset.card_le_card (s := Finset.univ.filter fun c : Fin 3 ↦ (r, c) ∈ U)
      (t := Finset.univ \ {c₁, c₂}) fun c hc ↦ by
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨Finset.mem_univ _, ?_⟩; rintro (rfl | rfl) <;>
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).2).2 (by first | exact hp | exact hq)
      ).trans_eq (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair (fun h ↦ hne (Prod.ext rfl h))])
    change rowU r ≤ 1 at hle; omega
  have hcol_uniq : ∀ p q : Fin 3 × Fin 3, p ∈ Bf → q ∈ Bf → colU p.2 = 2 → p.2 = q.2 → p = q := by
    intro ⟨r₁, c⟩ ⟨r₂, c₂⟩ hp hq hc2 hc; dsimp at hc hc2; subst hc; by_contra hne
    have hle := (Finset.card_le_card (s := Finset.univ.filter fun r : Fin 3 ↦ (r, c) ∈ U)
      (t := Finset.univ \ {r₁, r₂}) fun r hr ↦ by
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨Finset.mem_univ _, ?_⟩; rintro (rfl | rfl) <;>
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).2).2 (by first | exact hp | exact hq)
      ).trans_eq (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair (fun h ↦ hne (Prod.ext h rfl))])
    change colU c ≤ 1 at hle; omega
  have hno_three : ∀ (proj : Fin 3 × Fin 3 → Fin 3) (cnt : Fin 3 → ℕ),
      (∑ x : Fin 3, cnt x) = U.card →
      (∀ p q, p ∈ Bf → q ∈ Bf → cnt (proj p) = 2 → proj p = proj q → p = q) →
      (∀ p ∈ F, cnt (proj p) + 2 + 1 ≥ U.card) →
      ∀ a b c : Fin 3 × Fin 3, a ∈ F → b ∈ F → c ∈ F → a ≠ b → a ≠ c → b ≠ c →
        cnt (proj a) = 2 → cnt (proj b) = 2 → False := by
    intro proj cnt hsum huniq hbound a b c ha hb hc hab hac hbc hca hcb
    have h1 : proj a ≠ proj b :=
      fun h ↦ hab (huniq a b (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hca h)
    have h2 : proj a ≠ proj c :=
      fun h ↦ hac (huniq a c (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hc).1 hca h)
    have h3 : proj b ≠ proj c :=
      fun h ↦ hbc (huniq b c (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1 hcb h)
    have huniv : ({proj a, proj b, proj c} : Finset (Fin 3)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3, Fintype.card_fin])
    have hsum3 : cnt (proj a) + cnt (proj b) + cnt (proj c) = U.card := by
      rw [add_assoc, ← Finset.sum_pair h3, ← Finset.sum_insert (by simp [h1, h2]), huniv, hsum]
    have hbc_bnd := hbound c hc; omega
  have hF_card : F.card ≤ 2 := by
    by_contra hF3
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < F.card)
    have hnoR := hno_three Prod.fst rowU hsum_row hrow_uniq
      (fun p hp ↦ by have hpF := hF_prop p hp; omega)
    have hnoC := hno_three Prod.snd colU hsum_col hcol_uniq
      (fun p hp ↦ by have hpF := hF_prop p hp; omega)
    have hda : rowU a.1 = 2 ∨ colU a.2 = 2 := by have hp := hF_prop a ha; omega
    have hdb : rowU b.1 = 2 ∨ colU b.2 = 2 := by have hp := hF_prop b hb; omega
    have hdc : rowU c.1 = 2 ∨ colU c.2 = 2 := by have hp := hF_prop c hc; omega
    rcases hda with hra | hca <;> rcases hdb with hrb | hcb <;> rcases hdc with hrc | hcc <;>
      first | exact hnoR a b c ha hb hc hab hac hbc hra hrb |
        exact hnoR a c b ha hc hb hac hab hbc.symm hra hrc |
        exact hnoC b c a hb hc ha hbc hab.symm hac.symm hcb hcc |
        exact hnoR b c a hb hc ha hbc hab.symm hac.symm hrb hrc |
        exact hnoC a c b ha hc hb hac hab hbc.symm hca hcc |
        exact hnoC a b c ha hb hc hab hac hbc hca hcb
  have hcl := hB (F : Set (Fin 3 × Fin 3)) (Set.toFinite _)
    (by rw [Set.ncard_coe_finset]; exact hF_card)
  have hfix : leakyForcingStep G (F : Set (Fin 3 × Fin 3)) B = B := by
    refine Set.Subset.antisymm (fun v hv ↦ ?_) (subset_leakyForcingStep G _ B)
    rcases (mem_leakyForcingStep G _ B v).mp hv with hvB | ⟨u, huF, hzf⟩
    · exact hvB
    · exact absurd (Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨by simpa [Bf] using hzf.1, v, hzf⟩)) huF
  have hsub := leakyForcingClosure_le_of_leakyForcingStep_eq Set.Subset.rfl hfix
  rw [hcl] at hsub; obtain ⟨w, hwU⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  exact (Finset.mem_sdiff.mp hwU).2 (by simpa [Bf] using hsub (Set.mem_univ w))

/-- For $K_3 \times C_3$, $Z_{(0)}(K_3 \times C_3) = 5 < 6 = Z_{(2)}(K_3 \times C_3)$, so
$K_3 \times C_3$ is not $2$-resilient. -/
theorem not_isLeakyResilient_two_complete_three_tensor_cycle_three :
    let G := (⊤ : SimpleGraph (Fin 3)).tensorProd (SimpleGraph.cycleGraph 3)
    G.zeroForcingNumber = 5 ∧ leakyForcingNumber G 2 = 6 ∧ ¬ IsLeakyResilient G 2 := by
  let G := (⊤ : SimpleGraph (Fin 3)).tensorProd (SimpleGraph.cycleGraph 3)
  have h0 : G.zeroForcingNumber = 5 :=
    zeroForcingNumber_complete_tensor_cycle_odd (by omega) le_rfl (by decide)
  have hlow6 := le_leakyForcingNumber_two_complete_three_tensor_cycle_three
  let U : List (Fin 3 × Fin 3) := [(0, 0), (0, 1), (1, 0)]
  let B : Set (Fin 3 × Fin 3) := {p | p ∉ U}
  have hB2 : IsLeakyForcingSet G 2 B :=
    isLeakyForcingSet_two_of_list_powerset (prodList 3 3) (by decide) kc3AdjBool
      kc3AdjBool_eq_true U (by decide)
  have hBcard : B.ncard = 6 := by
    have hcomp : Bᶜ = (U.toFinset : Set (Fin 3 × Fin 3)) := by ext p; simp [B]
    have hsum := Set.ncard_add_ncard_compl B
    rw [hcomp, Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_prod] at hsum
    have hU3 : U.toFinset.card = 3 := by decide
    simp at hsum; omega
  have h2 : leakyForcingNumber G 2 = 6 :=
    le_antisymm ((leakyForcingNumber_le_of_isLeakyForcingSet hB2).trans_eq hBcard) hlow6
  refine ⟨h0, h2, ?_⟩; rw [isLeakyResilient_iff, h0, h2]; omega

/-- Canonical $2$-leaky forcing set of size `4n - 4` on $K_n \times C_4$ (`3 ≤ n`): columns `0` and
`3` are completely colored, and columns `1` and `2` omit rows `n - 2` and `n - 1`. -/
def cycleFourTwoLeakySet (n : ℕ) : Set (Fin n × Fin 4) :=
  {p | p.2.val = 0 ∨ p.2.val = 3 ∨ p.1.val < n - 2}

lemma cycleFourTwoLeakySet_def (n : ℕ) : cycleFourTwoLeakySet n =
    {p | p.2.val = 0 ∨ p.2.val = 3 ∨ p.1.val < n - 2} := by rfl

@[simp, grind =]
lemma mem_cycleFourTwoLeakySet_iff {n : ℕ} (p : Fin n × Fin 4) : p ∈ cycleFourTwoLeakySet n ↔
    p.2.val = 0 ∨ p.2.val = 3 ∨ p.1.val < n - 2 := by rfl

/-- Cardinality of `cycleFourTwoLeakySet n` is `4 * n - 4` for `3 ≤ n`. -/
theorem ncard_cycleFourTwoLeakySet {n : ℕ} (hn : 3 ≤ n) :
    (cycleFourTwoLeakySet n).ncard = 4 * n - 4 := by
  classical
  rw [ncard_set_eq_sum_col, Fin.sum_univ_four]
  have hfull : ∀ c : Fin 4, c = 0 ∨ c = 3 →
      ({i : Fin n | (i, c) ∈ cycleFourTwoLeakySet n}).ncard = n := fun c hc ↦ by
    have huniv : {i : Fin n | (i, c) ∈ cycleFourTwoLeakySet n} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun i ↦ by rcases hc with rfl | rfl <;> simp
    rw [huniv]; simp
  have hint : ∀ c : Fin 4, c = 1 ∨ c = 2 →
      ({i : Fin n | (i, c) ∈ cycleFourTwoLeakySet n}).ncard = n - 2 := fun c hc ↦ by
    let S := {i : Fin n | (i, c) ∈ cycleFourTwoLeakySet n}
    have hSc : Sᶜ = ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n)) := by
      ext i; rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      simp only [mem_cycleFourTwoLeakySet_iff]; have hi := i.isLt
      rcases hc with rfl | rfl <;> simp only [Fin.val_one, Fin.val_two, Fin.ext_iff] <;> omega
    have hsum := Set.ncard_add_ncard_compl S
    rw [hSc, Set.ncard_pair (fun h ↦ by have hval := congrArg Fin.val h; dsimp at hval; omega),
      Nat.card_fin] at hsum
    dsimp [S] at hsum; omega
  rw [hfull 0 (Or.inl rfl), hfull 3 (Or.inr rfl), hint 1 (Or.inl rfl), hint 2 (Or.inr rfl)]; omega

/-- `cycleFourTwoLeakySet n` is a $2$-leaky forcing set of $K_n \times C_4$ for all `3 ≤ n`. -/
theorem isLeakyForcingSet_two_cycleFourTwoLeakySet {n : ℕ} (hn : 3 ≤ n) :
    IsLeakyForcingSet ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph 4)) 2
      (cycleFourTwoLeakySet n) := by
  classical
  let G := (⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph 4)
  refine isLeakyForcingSet_iff_ncard.mpr fun L hL ↦ ?_
  set C := leakyForcingClosure G L (cycleFourTwoLeakySet n)
  have hBC : cycleFourTwoLeakySet n ⊆ C := subset_leakyForcingClosure G L _
  have hfix : leakyForcingStep G L C = C := leakyForcingStep_leakyForcingClosure G L _
  have hcol0 : ∀ i : Fin n, (i, (0 : Fin 4)) ∈ C := fun i ↦ hBC (by simp)
  have hcol3 : ∀ i : Fin n, (i, (3 : Fin 4)) ∈ C := fun i ↦ hBC (by simp)
  have hprop : ∀ (a b c : Fin 4), (SimpleGraph.cycleGraph 4).Adj b c →
      (∀ d : Fin 4, (SimpleGraph.cycleGraph 4).Adj b d → d = a ∨ d = c) →
      (∀ i : Fin n, (i, a) ∈ C) → (∀ i : Fin n, (i, b) ∈ C) →
      {p ∈ L | p.2 = b}.ncard ≤ 1 → ∀ i : Fin n, (i, c) ∈ C := by
    intro a b c hbc hnb haC hbC hLb
    have hlt : ∀ i : Fin n, i.val < n - 2 → (i, c) ∈ C := fun i hi ↦ hBC (Or.inr (Or.inr hi))
    have heq_fix : ∀ {u v : Fin n × Fin 4}, u ∉ L → G.ZeroForces C u v → v ∈ C := fun huL hzf ↦ by
      rw [← hfix]; exact (mem_leakyForcingStep G L C _).mpr (Or.inr ⟨_, huL, hzf⟩)
    let r₁ : Fin n := ⟨n - 2, by omega⟩; let r₂ : Fin n := ⟨n - 1, by omega⟩
    have hrne : r₁ ≠ r₂ := fun h ↦ by have hval := congrArg Fin.val h; dsimp [r₁, r₂] at hval; omega
    have hstep : ∀ x y : Fin n, x ≠ y → (x, b) ∉ L → (y, c) ∉ C →
        (∀ j : Fin n, j ≠ x → j ≠ y → j.val < n - 2) → (y, c) ∈ C := fun x y hxy hxL hyC hall ↦
      heq_fix hxL ⟨hbC x, hyC, ⟨hxy, hbc⟩, fun ⟨j, d⟩ ⟨hj, hd⟩ hjdC ↦ by
        rcases hnb d hd with rfl | rfl
        · exact absurd (haC j) hjdC
        · by_contra hne; exact hjdC (hlt j (hall j hj.symm fun e ↦ hne (Prod.ext e rfl)))⟩
    have hone : (r₁, c) ∈ C ∨ (r₂, c) ∈ C := by
      by_cases h1 : (r₁, c) ∈ C; · exact Or.inl h1
      by_cases h2 : (r₂, c) ∈ C; · exact Or.inr h2
      have hnotL : (r₁, b) ∉ L ∨ (r₂, b) ∉ L := by
        by_contra hboth; push Not at hboth
        have hle2 := (Set.ncard_le_ncard (Set.insert_subset ⟨hboth.1, rfl⟩
          (Set.singleton_subset_iff.mpr ⟨hboth.2, rfl⟩) :
          ({(r₁, b), (r₂, b)} : Set (Fin n × Fin 4)) ⊆ {p ∈ L | p.2 = b})
          (Set.toFinite _)).trans hLb
        rw [Set.ncard_pair (fun h ↦ hrne (Prod.mk.inj h).1)] at hle2; omega
      rcases hnotL with hr1L | hr2L
      · exact Or.inr (hstep r₁ r₂ hrne hr1L h2 fun j hj1 hj2 ↦ by
          have hjlt := j.isLt; have hjn2 : j.val ≠ n - 2 := fun h ↦ hj1 (Fin.ext h)
          have hjn1 : j.val ≠ n - 1 := fun h ↦ hj2 (Fin.ext h); omega)
      · exact Or.inl (hstep r₂ r₁ hrne.symm hr2L h1 fun j hj2 hj1 ↦ by
          have hjlt := j.isLt; have hjn1 : j.val ≠ n - 1 := fun h ↦ hj2 (Fin.ext h)
          have hjn2 : j.val ≠ n - 2 := fun h ↦ hj1 (Fin.ext h); omega)
    have hforce_rem : ∀ w : Fin n, (∀ j : Fin n, j ≠ w → (j, c) ∈ C) → (w, c) ∈ C := fun w hw ↦ by
      by_contra hwC
      have hex_notL : ∃ u : Fin n, u ≠ w ∧ (u, b) ∉ L := by
        by_contra hall; push Not at hall
        have hsub : (fun u : Fin n ↦ (u, b)) '' ({w}ᶜ : Set (Fin n)) ⊆ {p ∈ L | p.2 = b} := by
          rintro _ ⟨u, huw, rfl⟩; exact ⟨hall u huw, rfl⟩
        have hcard_dom : ((fun u : Fin n ↦ (u, b)) '' ({w}ᶜ : Set (Fin n))).ncard = n - 1 := by
          rw [Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
            Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
        have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hLb; omega
      obtain ⟨u, huw, huL⟩ := hex_notL
      refine hwC (heq_fix huL ⟨hbC u, hwC, ⟨huw, hbc⟩, fun ⟨j, d⟩ ⟨hj, hd⟩ hjdC ↦ ?_⟩)
      rcases hnb d hd with rfl | rfl
      · exact absurd (haC j) hjdC
      · by_contra hne; exact hjdC (hw j (fun h ↦ hne (Prod.ext h rfl)))
    intro i; rcases (by omega : i.val < n - 2 ∨ i.val = n - 2 ∨ i.val = n - 1) with hlti | h1 | h2
    · exact hlt i hlti
    · exact (Fin.ext h1 : i = r₁).symm ▸ hone.elim id fun h2 ↦ hforce_rem r₁ fun j hj ↦
        if hjlt : j.val < n - 2 then hlt j hjlt else (Fin.ext (by
          have hjlt' := j.isLt; have hjn2 : j.val ≠ n - 2 := fun h ↦ hj (Fin.ext h)
          dsimp [r₂]; omega) : j = r₂).symm ▸ h2
    · exact (Fin.ext h2 : i = r₂).symm ▸ hone.elim (fun h1 ↦ hforce_rem r₂ fun j hj ↦
        if hjlt : j.val < n - 2 then hlt j hjlt else (Fin.ext (by
          have hjlt' := j.isLt; have hjn1 : j.val ≠ n - 1 := fun h ↦ hj (Fin.ext h)
          dsimp [r₁]; omega) : j = r₁).symm ▸ h1) id
  have hL_split : ∀ b₁ b₂ : Fin 4, b₁ ≠ b₂ →
      {p ∈ L | p.2 = b₁}.ncard ≤ 1 ∨ {p ∈ L | p.2 = b₂}.ncard ≤ 1 := fun b₁ b₂ hb ↦ by
    by_contra hboth; push Not at hboth
    have hdisj : Disjoint {p ∈ L | p.2 = b₁} {p ∈ L | p.2 = b₂} :=
      Set.disjoint_left.mpr fun p h1 h2 ↦ hb (h1.2.symm.trans h2.2)
    have hle := (Set.ncard_le_ncard (Set.union_subset (fun p (h : p ∈ {p ∈ L | p.2 = b₁}) ↦ h.1)
      (fun p (h : p ∈ {p ∈ L | p.2 = b₂}) ↦ h.1)) (Set.toFinite L)).trans hL
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)] at hle; omega
  have hcol12 : (∀ i : Fin n, (i, (1 : Fin 4)) ∈ C) ∧ (∀ i : Fin n, (i, (2 : Fin 4)) ∈ C) := by
    by_cases hL0 : {p ∈ L | p.2 = (0 : Fin 4)}.ncard ≤ 1
    · have hcol1 := hprop 3 0 1 (by decide)
        (fun d hd ↦ by fin_cases d <;> revert hd <;> decide) hcol3 hcol0 hL0
      rcases hL_split 3 1 (by decide) with hL3 | hL1
      · exact ⟨hcol1, hprop 0 3 2 (by decide)
          (fun d hd ↦ by fin_cases d <;> revert hd <;> decide) hcol0 hcol3 hL3⟩
      · exact ⟨hcol1, hprop 0 1 2 (by decide)
          (fun d hd ↦ by fin_cases d <;> revert hd <;> decide) hcol0 hcol1 hL1⟩
    · have hL3 := (hL_split 0 3 (by decide)).resolve_left hL0
      have hL2 := (hL_split 0 2 (by decide)).resolve_left hL0
      have hcol2 := hprop 0 3 2 (by decide)
        (fun d hd ↦ by fin_cases d <;> revert hd <;> decide) hcol0 hcol3 hL3
      exact ⟨hprop 3 2 1 (by decide)
        (fun d hd ↦ by fin_cases d <;> revert hd <;> decide) hcol3 hcol2 hL2, hcol2⟩
  refine Set.eq_univ_iff_forall.mpr fun ⟨i, c⟩ ↦ ?_
  fin_cases c <;> [exact hcol0 i; exact hcol12.1 i; exact hcol12.2 i; exact hcol3 i]

/-- For every `3 ≤ n`, $K_n \times C_4$ is $2$-resilient with $Z_{(2)} = Z_{(0)} = 4n - 4$. -/
theorem isLeakyResilient_two_complete_tensor_cycle_four {n : ℕ} (hn : 3 ≤ n) :
    let G := (⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph 4)
    IsLeakyResilient G 2 ∧ leakyForcingNumber G 2 = 4 * n - 4 ∧
      G.zeroForcingNumber = 4 * n - 4 := by
  have hlow := le_zeroForcingNumber_top_tensorProd_cycleGraph_even (n := n) (t := 4)
    (by omega) le_rfl ⟨2, rfl⟩
  have hlow' : 4 * n - 4 ≤
      ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph 4)).zeroForcingNumber := by
    have heq : (n - 2) * 4 + 4 = 4 * n - 4 := by omega
    exact heq ▸ hlow
  exact isLeakyResilient_and_eq_of_isLeakyForcingSet
    (isLeakyForcingSet_two_cycleFourTwoLeakySet hn) (ncard_cycleFourTwoLeakySet hn).le hlow'

/-- Concrete even-cycle positive witness: $K_3 \times C_4$ is $2$-resilient with
$Z_{(2)}(K_3 \times C_4) = Z_{(0)}(K_3 \times C_4) = 8$. -/
theorem isLeakyResilient_two_complete_three_tensor_cycle_four :
    let G := (⊤ : SimpleGraph (Fin 3)).tensorProd (SimpleGraph.cycleGraph 4)
    IsLeakyResilient G 2 ∧ leakyForcingNumber G 2 = 8 ∧ G.zeroForcingNumber = 8 :=
  isLeakyResilient_two_complete_tensor_cycle_four le_rfl

/-- Size-$8$ $2$-leaky forcing set on $K_4 \times C_3$, omitting
`{(0, 0), (1, 0), (2, 1), (3, 1)}`. -/
def cycleThreeFourTwoLeakySet : Set (Fin 4 × Fin 3) :=
  {p | p ∉ ({(0, 0), (1, 0), (2, 1), (3, 1)} : Set (Fin 4 × Fin 3))}

lemma cycleThreeFourTwoLeakySet_def : cycleThreeFourTwoLeakySet =
    {p | p ∉ ({(0, 0), (1, 0), (2, 1), (3, 1)} : Set (Fin 4 × Fin 3))} := by rfl

@[simp, grind =]
lemma mem_cycleThreeFourTwoLeakySet_iff (p : Fin 4 × Fin 3) : p ∈ cycleThreeFourTwoLeakySet ↔
    p ∉ ({(0, 0), (1, 0), (2, 1), (3, 1)} : Set (Fin 4 × Fin 3)) := by rfl

private def cycleThreeFourHoleList : List (Fin 4 × Fin 3) := [(0, 0), (1, 0), (2, 1), (3, 1)]

private lemma cycleThreeFourTwoLeakySet_eq :
    cycleThreeFourTwoLeakySet = {p : Fin 4 × Fin 3 | p ∉ cycleThreeFourHoleList} := by
  ext p; simp [cycleThreeFourHoleList]

/-- Cardinality of `cycleThreeFourTwoLeakySet` is `8`. -/
theorem ncard_cycleThreeFourTwoLeakySet : cycleThreeFourTwoLeakySet.ncard = 8 := by
  have hcomp : cycleThreeFourTwoLeakySetᶜ =
      (cycleThreeFourHoleList.toFinset : Set (Fin 4 × Fin 3)) := by
    ext p; simp [cycleThreeFourTwoLeakySet_eq]
  have hsum := Set.ncard_add_ncard_compl cycleThreeFourTwoLeakySet
  rw [hcomp, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hsum
  simp only [Fintype.card_prod, Fintype.card_fin] at hsum
  have h4 : cycleThreeFourHoleList.toFinset.card = 4 := by decide
  omega

/-- `cycleThreeFourTwoLeakySet` is a $2$-leaky forcing set of $K_4 \times C_3$. -/
theorem isLeakyForcingSet_two_cycleThreeFourTwoLeakySet :
    IsLeakyForcingSet ((⊤ : SimpleGraph (Fin 4)).tensorProd (SimpleGraph.cycleGraph 3)) 2
      cycleThreeFourTwoLeakySet := by
  rw [cycleThreeFourTwoLeakySet_eq]
  exact isLeakyForcingSet_two_of_list_powerset (prodList 4 3) (by decide) kc3AdjBool
    kc3AdjBool_eq_true cycleThreeFourHoleList (by decide)

/-- Concrete odd-cycle positive witness: $K_4 \times C_3$ is $2$-resilient with
$Z_{(2)}(K_4 \times C_3) = Z_{(0)}(K_4 \times C_3) = 8$. -/
theorem isLeakyResilient_two_complete_four_tensor_cycle_three :
    let G := (⊤ : SimpleGraph (Fin 4)).tensorProd (SimpleGraph.cycleGraph 3)
    IsLeakyResilient G 2 ∧ leakyForcingNumber G 2 = 8 ∧ G.zeroForcingNumber = 8 :=
  isLeakyResilient_and_eq_of_isLeakyForcingSet
    isLeakyForcingSet_two_cycleThreeFourTwoLeakySet ncard_cycleThreeFourTwoLeakySet.le
    (le_zeroForcingNumber_top_tensorProd_cycleGraph_odd (n := 4) (t := 3) (by omega)
      le_rfl)

/-- Negative odd-cycle witness for $2$-resilience with `3 ≤ n` and `3 ≤ t`: there exist
`3 ≤ n`, `3 ≤ t`, `Odd t` such that $K_n \times C_t$ is not $2$-resilient (`n = 3, t = 3`). -/
theorem exists_not_isLeakyResilient_two_complete_tensor_cycle_odd :
    ∃ n t : ℕ, 3 ≤ n ∧ 3 ≤ t ∧ Odd t ∧
      ¬ IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph t)) 2 :=
  ⟨3, 3, le_rfl, le_rfl, by decide, not_isLeakyResilient_two_complete_three_tensor_cycle_three.2.2⟩

/-- Positive odd-cycle witness for $2$-resilience with `3 ≤ n` and `3 ≤ t`: there exist
`3 ≤ n`, `3 ≤ t`, `Odd t` such that $K_n \times C_t$ is $2$-resilient (`n = 4, t = 3`). -/
theorem exists_isLeakyResilient_two_complete_tensor_cycle_odd :
    ∃ n t : ℕ, 3 ≤ n ∧ 3 ≤ t ∧ Odd t ∧
      IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph t)) 2 :=
  ⟨4, 3, by omega, le_rfl, by decide, isLeakyResilient_two_complete_four_tensor_cycle_three.1⟩

/-- Positive even-cycle witness for $2$-resilience with `3 ≤ n` and `4 ≤ t`: there exist
`3 ≤ n`, `4 ≤ t`, `Even t` such that $K_n \times C_t$ is $2$-resilient (in fact for every `n ≥ 3`
at `t = 4`). -/
theorem exists_isLeakyResilient_two_complete_tensor_cycle_even :
    ∃ n t : ℕ, 3 ≤ n ∧ 4 ≤ t ∧ Even t ∧
      IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph t)) 2 :=
  ⟨3, 4, le_rfl, le_rfl, ⟨2, rfl⟩, isLeakyResilient_two_complete_three_tensor_cycle_four.1⟩

end CycleCompleteTwoResilience

end Papers.arxiv_2411_03178
