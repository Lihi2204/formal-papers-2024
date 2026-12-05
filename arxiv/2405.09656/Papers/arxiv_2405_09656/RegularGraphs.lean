module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Gabrielle Tauscheck,
   "Distance Critical Graphs", arXiv:2405.09656, https://arxiv.org/abs/2405.09656, DOI:
   https://doi.org/10.1007/s00373-025-02943-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2405_09656.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Regular Distance Critical Graphs and Maximum Regularity Degree

This module formalizes Lemma `\label{lem:regular}` (`main.tex`, lines 419–435) of Joshua Cooper
and Gabrielle Tauscheck, *Distance Critical Graphs* (`arXiv:2405.09656`), under standard Lean
axioms.

## Main declarations

* `IsDistanceCritical.le_regularBound_of_isRegularOfDegree`,
  `exists_isDistanceCritical_isRegularOfDegree_regularBound`,
  `isGreatest_isRegularOfDegree_isDistanceCritical`: Lemma `\label{lem:regular}`, the maximum $d$
  for which a $d$-regular distance critical graph on $n \ge 5$ vertices exists is
  $\lfloor (n - 1) / 4 \rfloor + \lfloor n / 4 \rfloor$.
* `edist_cycleGraph`: Exact extended graph distance formula on `cycleGraph (m + 2)`.
* `dihGenSet`, `dihCayleyGraph`, `ncard_neighborSet_dihCayleyGraph`,
  `isRegularOfDegree_dihCayleyGraph`, `isDistanceCritical_dihCayleyGraph`: Uniform
  $(2m + 3)$-regular distance critical dihedral Cayley graphs `SimpleGraph.mulCayley (dihGenSet m)`
  on `DihedralGroup (2 * m + 4)` of order $4m + 8$.
* `antipodalCyclePowerTwelve`, `isRegularOfDegree_antipodalCyclePowerTwelve`,
  `not_isDistanceCritical_antipodalCyclePowerTwelve`: Counterexample showing that for $n = 12$,
  adjoining antipodal chords to $C_{12}^2$ leaves no vertex with a determining pair.

## Source correspondence

* `main.tex` (`\label{sec:extremal}`, lines 419–435):
  - Graph power definition (line 419) & Lemma `\label{lem:regular}` (lines 421–435):
    `IsDistanceCritical.le_regularBound_of_isRegularOfDegree`,
    `exists_isDistanceCritical_isRegularOfDegree_regularBound`,
    `isGreatest_isRegularOfDegree_isDistanceCritical`.

## Formalization Notes

* In the proof of Lemma `\label{lem:regular}` (`main.tex`, line 433), the $4 \mid n$ case adds
  antipodal edges $\{i, i + n / 2\}$ to $C_n^{(n - 4) / 4}$ and states that $\{i + (n - 4) / 4,
  i - (n - 4) / 4\}$ remains a determining pair for $i$. For $n = 12$, vertices $2$ and $10$ have
  three common neighbors $\{0, 4, 8\}$, and in fact no vertex of `antipodalCyclePowerTwelve`
  admits any determining pair (`not_isDistanceCritical_antipodalCyclePowerTwelve`). Lemma
  `\label{lem:regular}` itself holds as stated for all $n \ge 5$, established for $4 \mid n$ via
  `dihCayleyGraph`. See `README.md#formalization-notes`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2405_09656

/-! ### Lemma `\label{lem:regular}`: Maximum Degree of Regular Distance Critical Graphs -/

section RegularUpperBound

variable {V : Type*}

/-- **Lemma (`\label{lem:regular}`, upper bound)**: Every $d$-regular distance critical graph on
$n \ge 5$ vertices satisfies $d \le \lfloor (n - 1) / 4 \rfloor + \lfloor n / 4 \rfloor$. -/
theorem IsDistanceCritical.le_regularBound_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hn : 5 ≤ Fintype.card V) (hdc : IsDistanceCritical G)
    (hreg : G.IsRegularOfDegree d) :
    d ≤ (Fintype.card V - 1) / 4 + Fintype.card V / 4 := by
  classical
  have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hnonempty
  obtain ⟨x, y, hxy⟩ :=
    (hasDeterminingPair_def G v).mp (isDistanceCritical_iff_forall_hasDeterminingPair.mp hdc v)
  let Nx : Finset V := G.neighborFinset x
  let Ny : Finset V := G.neighborFinset y
  have hNx_card : Nx.card = d := (G.card_neighborFinset_eq_degree x).trans (hreg x)
  have hNy_card : Ny.card = d := (G.card_neighborFinset_eq_degree y).trans (hreg y)
  have hinter_sub : Nx ∩ Ny ⊆ {v} := by
    intro w hw
    rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
    exact Finset.mem_singleton.mpr (hxy.eq_of_adj hw.1.symm hw.2.symm)
  have hunion_sub : Nx ∪ Ny ⊆ Finset.univ \ {x, y} := by
    intro w hw
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨Finset.mem_univ w, ?_⟩
    rintro (rfl | rfl)
    · rcases Finset.mem_union.mp hw with hwx | hwy
      · exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp hwx)
      · exact hxy.not_adj ((G.mem_neighborFinset y w).mp hwy).symm
    · rcases Finset.mem_union.mp hw with hwx | hwy
      · exact hxy.not_adj ((G.mem_neighborFinset x w).mp hwx)
      · exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp hwy)
  have hinter_le : (Nx ∩ Ny).card ≤ 1 :=
    (Finset.card_le_card hinter_sub).trans (by simp)
  have hunion_le : (Nx ∪ Ny).card ≤ Fintype.card V - 2 := by
    have hxy_sub : ({x, y} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hxy_card : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy.ne
    calc
      (Nx ∪ Ny).card ≤ (Finset.univ \ {x, y}).card := Finset.card_le_card hunion_sub
      _ = Fintype.card V - 2 := by
        rw [Finset.card_sdiff_of_subset hxy_sub, Finset.card_univ, hxy_card]
  have h2d : 2 * d ≤ Fintype.card V - 1 := by
    have hcard := Finset.card_union_add_card_inter Nx Ny
    rw [hNx_card, hNy_card] at hcard
    omega
  by_cases hmod : Fintype.card V % 4 = 3
  · by_cases hd_even : d % 2 = 0
    · omega
    · have hhand : Fintype.card V * d = 2 * G.edgeFinset.card := by
        have hsum := G.sum_degrees_eq_twice_card_edges
        simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
        exact hsum
      have hmod2 : (Fintype.card V * d) % 2 = (2 * G.edgeFinset.card) % 2 :=
        congrArg (· % 2) hhand
      rw [Nat.mul_mod] at hmod2
      have hodd_n : Fintype.card V % 2 = 1 := by omega
      have hodd_d : d % 2 = 1 := by omega
      rw [hodd_n, hodd_d] at hmod2
      omega
  · omega

end RegularUpperBound

section CyclePowerAndCounterexample

private def cycDist {m : ℕ} (u v : Fin (m + 2)) : ℕ :=
  min (u - v).val (v - u).val

private lemma fin_val_sub {n : ℕ} [NeZero n] (x y : Fin n) :
    (x - y).val = if y.val ≤ x.val then x.val - y.val else x.val + n - y.val := by
  have h := congrArg Fin.val (sub_add_cancel x y)
  rw [Fin.val_add] at h
  have hd := (x - y).isLt
  have hx := x.isLt
  have hy := y.isLt
  by_cases hlt : (x - y).val + y.val < n
  · rw [Nat.mod_eq_of_lt hlt] at h
    split_ifs <;> omega
  · have hmod : ((x - y).val + y.val) % n = (x - y).val + y.val - n := by
      have heq : (x - y).val + y.val = n + ((x - y).val + y.val - n) := by omega
      have h1 : ((x - y).val + y.val) % n = (n + ((x - y).val + y.val - n)) % n :=
        congrArg (· % n) heq
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at h
    split_ifs <;> omega

private lemma cycDist_self {m : ℕ} (u : Fin (m + 2)) : cycDist u u = 0 := by
  simp only [cycDist, sub_self]
  rfl

private lemma cycDist_step_le {m : ℕ} (z : Fin (m + 2)) :
    min (z + 1).val (-(z + 1)).val ≤ min z.val (-z).val + 1 := by
  have hz := z.isLt
  have h1val : (1 : Fin (m + 2)).val = 1 := by
    change 1 % (m + 2) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h0val : (0 : Fin (m + 2)).val = 0 := rfl
  by_cases hz0 : z.val = 0
  · have hzeq : z = 0 := Fin.ext hz0
    subst hzeq
    rw [zero_add, neg_zero, h0val, min_self, Nat.zero_add]
    exact (Nat.min_le_left _ _).trans (by omega)
  · by_cases htop : z.val = m + 1
    · have hz1 : z + 1 = 0 := by
        ext
        rw [Fin.val_add, htop, h1val, h0val, Nat.mod_self]
      rw [hz1, neg_zero, h0val, min_self]
      omega
    · have hz1_val : (z + 1).val = z.val + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
      have hneg_z : (-z).val = m + 2 - z.val := by
        change (0 - z).val = _
        rw [fin_val_sub, h0val]
        split_ifs <;> omega
      have hneg_z1 : (-(z + 1)).val = m + 2 - (z.val + 1) := by
        change (0 - (z + 1)).val = _
        rw [fin_val_sub, h0val, hz1_val]
        split_ifs <;> omega
      rw [hz1_val, hneg_z1, hneg_z]
      omega

private lemma cycDist_le_walk_length {m : ℕ} :
    ∀ {u v : Fin (m + 2)} (p : (cycleGraph (m + 2)).Walk u v), cycDist u v ≤ p.length
  | u, _, .nil => by simp [cycDist_self]
  | u, v, @Walk.cons _ _ _ w _ hadj q => by
    have ih := cycDist_le_walk_length q
    rw [cycleGraph_adj] at hadj
    rcases hadj with h1 | h1
    · have heq : u - v = (w - v) + 1 := by rw [← h1]; abel
      have heq' : v - u = -((w - v) + 1) := by rw [← heq]; abel
      have hstep := cycDist_step_le (w - v)
      have hvw : v - w = -(w - v) := by abel
      have hcw : cycDist w v = min (w - v).val (-(w - v)).val := by
        unfold cycDist
        rw [hvw]
      unfold cycDist
      rw [heq, heq', Walk.length_cons]
      omega
    · have heq : v - u = (v - w) + 1 := by rw [← h1]; abel
      have heq' : u - v = -((v - w) + 1) := by rw [← heq]; abel
      have hstep := cycDist_step_le (v - w)
      have hwv : w - v = -(v - w) := by abel
      have hcw : cycDist w v = min (v - w).val (-(v - w)).val := by
        unfold cycDist
        rw [hwv, min_comm]
      unfold cycDist
      rw [heq, heq', min_comm, Walk.length_cons]
      omega

private lemma edist_cycleGraph_add_le {m : ℕ} (x : Fin (m + 2)) :
    ∀ (t : ℕ) (ht : t < m + 2), (cycleGraph (m + 2)).edist x (x + ⟨t, ht⟩) ≤ t
  | 0, ht => by
    have h0 : (⟨0, ht⟩ : Fin (m + 2)) = 0 := rfl
    simp [h0]
  | t + 1, ht => by
    have ht' : t < m + 2 := by omega
    have ih := edist_cycleGraph_add_le x t ht'
    have hstep_eq : (⟨t + 1, ht⟩ : Fin (m + 2)) = ⟨t, ht'⟩ + 1 := by
      ext
      have h1val : (1 : Fin (m + 2)).val = 1 := by
        change 1 % (m + 2) = 1
        exact Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_add, h1val, Nat.mod_eq_of_lt ht]
    have hadj : (cycleGraph (m + 2)).Adj (x + ⟨t, ht'⟩) (x + ⟨t + 1, ht⟩) := by
      rw [cycleGraph_adj, hstep_eq]
      right
      abel
    calc
      (cycleGraph (m + 2)).edist x (x + ⟨t + 1, ht⟩)
          ≤ (cycleGraph (m + 2)).edist x (x + ⟨t, ht'⟩) +
              (cycleGraph (m + 2)).edist (x + ⟨t, ht'⟩) (x + ⟨t + 1, ht⟩) :=
            SimpleGraph.edist_triangle
      _ ≤ (t : ℕ∞) + 1 := add_le_add ih (edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj))
      _ = ((t + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- Exact distance formula in `cycleGraph (m + 2)`: the graph distance between $u$ and $v$ is
$\min((u - v) \bmod (m + 2),\, (v - u) \bmod (m + 2))$. -/
theorem edist_cycleGraph {m : ℕ} (u v : Fin (m + 2)) :
    (cycleGraph (m + 2)).edist u v = min (u - v).val (v - u).val := by
  apply le_antisymm
  · rcases le_total (u - v).val (v - u).val with h | h
    · rw [min_eq_left h]
      have h1 := edist_cycleGraph_add_le v (u - v).val (u - v).isLt
      simp only [Fin.eta, add_sub_cancel] at h1
      rwa [edist_comm]
    · rw [min_eq_right h]
      have h1 := edist_cycleGraph_add_le u (v - u).val (v - u).isLt
      simpa only [Fin.eta, add_sub_cancel] using h1
  · by_cases htop : (cycleGraph (m + 2)).edist u v = ⊤
    · rw [htop]
      exact le_top
    · obtain ⟨p, hp⟩ := (edist_ne_top_iff_reachable.mp htop).exists_walk_length_eq_edist
      rw [← hp]
      exact Nat.cast_le.mpr (cycDist_le_walk_length p)

private lemma graphPower_cycleGraph_adj {m k : ℕ} {u v : Fin (m + 2)} :
    ((cycleGraph (m + 2)).graphPower k).Adj u v ↔ u ≠ v ∧ min (u - v).val (v - u).val ≤ k := by
  rw [graphPower_adj, edist_cycleGraph, Nat.cast_le]

private lemma isRegularOfDegree_graphPower_cycleGraph {m k : ℕ} (hk : 2 * k < m + 2) :
    ((cycleGraph (m + 2)).graphPower k).IsRegularOfDegree (2 * k) := by
  intro v
  rw [← ncard_neighborSet]
  let f : Fin k ⊕ Fin k → Fin (m + 2)
    | .inl j => v + ⟨j.val + 1, by omega⟩
    | .inr j => v - ⟨j.val + 1, by omega⟩
  have hcross_ne : ∀ j₁ j₂ : Fin k, f (.inl j₁) ≠ f (.inr j₂) := by
    intro j₁ j₂ hab
    have hsum0 : (⟨j₁.val + 1, by omega⟩ : Fin (m + 2)) + ⟨j₂.val + 1, by omega⟩ = 0 := by
      have hsub : (v + ⟨j₁.val + 1, by omega⟩) - (v - ⟨j₂.val + 1, by omega⟩) = 0 :=
        sub_eq_zero.mpr hab
      calc
        (⟨j₁.val + 1, by omega⟩ : Fin (m + 2)) + ⟨j₂.val + 1, by omega⟩
            = (v + ⟨j₁.val + 1, by omega⟩) - (v - ⟨j₂.val + 1, by omega⟩) := by abel
        _ = 0 := hsub
    have hv := congrArg Fin.val hsum0
    change (j₁.val + 1 + (j₂.val + 1)) % (m + 2) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hf_inj : Function.Injective f := by
    intro a b hab
    cases a with
    | inl j₁ =>
      cases b with
      | inl j₂ =>
        have h' : (⟨j₁.val + 1, by omega⟩ : Fin (m + 2)) = ⟨j₂.val + 1, by omega⟩ :=
          add_left_cancel hab
        have hv : j₁.val + 1 = j₂.val + 1 := congrArg Fin.val h'
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr j₂ => exact absurd hab (hcross_ne j₁ j₂)
    | inr j₁ =>
      cases b with
      | inl j₂ => exact absurd hab.symm (hcross_ne j₂ j₁)
      | inr j₂ =>
        dsimp only [f] at hab
        have h' : (⟨j₁.val + 1, by omega⟩ : Fin (m + 2)) = ⟨j₂.val + 1, by omega⟩ := by
          have := congrArg (fun z ↦ v - z) hab
          simpa only [sub_sub_self] using this
        have hv : j₁.val + 1 = j₂.val + 1 := congrArg Fin.val h'
        exact congrArg Sum.inr (Fin.ext (by omega))
  have hset : ((cycleGraph (m + 2)).graphPower k).neighborSet v = Set.range f := by
    ext u
    rw [mem_neighborSet, graphPower_cycleGraph_adj, Set.mem_range]
    constructor
    · rintro ⟨hvu, hmin⟩
      obtain ⟨d₁, hd₁⟩ : ∃ d₁ : ℕ, (u - v).val = d₁ := ⟨(u - v).val, rfl⟩
      obtain ⟨d₂, hd₂⟩ : ∃ d₂ : ℕ, (v - u).val = d₂ := ⟨(v - u).val, rfl⟩
      have hd₁_pos : 0 < d₁ :=
        hd₁ ▸ Nat.pos_of_ne_zero fun h0 ↦ hvu (sub_eq_zero.mp (Fin.ext h0)).symm
      have hd₂_pos : 0 < d₂ :=
        hd₂ ▸ Nat.pos_of_ne_zero fun h0 ↦ hvu (sub_eq_zero.mp (Fin.ext h0))
      rw [hd₂, hd₁] at hmin
      rcases min_le_iff.mp hmin with h2 | h1
      · refine ⟨.inr ⟨d₂ - 1, by omega⟩, ?_⟩
        dsimp only [f]
        have h_eta : (⟨d₂ - 1 + 1, by omega⟩ : Fin (m + 2)) = v - u :=
          Fin.ext (by change d₂ - 1 + 1 = (v - u).val; omega)
        rw [h_eta, sub_sub_cancel]
      · refine ⟨.inl ⟨d₁ - 1, by omega⟩, ?_⟩
        dsimp only [f]
        have h_eta : (⟨d₁ - 1 + 1, by omega⟩ : Fin (m + 2)) = u - v :=
          Fin.ext (by change d₁ - 1 + 1 = (u - v).val; omega)
        rw [h_eta, add_sub_cancel]
    · rintro ⟨j | j, rfl⟩
      · dsimp only [f]
        have hsub : v + (⟨j.val + 1, by omega⟩ : Fin (m + 2)) - v = ⟨j.val + 1, by omega⟩ := by
          abel
        refine ⟨fun h ↦ ?_, ?_⟩
        · have h0 : (⟨j.val + 1, by omega⟩ : Fin (m + 2)) = 0 := by
            rw [← hsub, ← h, sub_self]
          have hv : j.val + 1 = 0 := congrArg Fin.val h0
          omega
        · rw [hsub]
          have hj := j.isLt
          exact (Nat.min_le_right _ _).trans (show j.val + 1 ≤ k by omega)
      · dsimp only [f]
        have hsub : v - (v - (⟨j.val + 1, by omega⟩ : Fin (m + 2))) = ⟨j.val + 1, by omega⟩ := by
          abel
        refine ⟨fun h ↦ ?_, ?_⟩
        · have h0 : (⟨j.val + 1, by omega⟩ : Fin (m + 2)) = 0 := by
            rw [← hsub, ← h, sub_self]
          have hv : j.val + 1 = 0 := congrArg Fin.val h0
          omega
        · rw [hsub]
          have hj := j.isLt
          exact (Nat.min_le_left _ _).trans (show j.val + 1 ≤ k by omega)
  rw [hset, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_fin]
  omega

private lemma isDistanceCritical_graphPower_cycleGraph {m k : ℕ} (hk1 : 1 ≤ k)
    (hk4 : 4 * k < m + 2) :
    IsDistanceCritical ((cycleGraph (m + 2)).graphPower k) := by
  let κ : Fin (m + 2) := ⟨k, by omega⟩
  have hκ_val : κ.val = k := rfl
  let κ₂ : Fin (m + 2) := ⟨2 * k, by omega⟩
  have hκ₂_val : κ₂.val = 2 * k := rfl
  have hκ₂_eq : κ + κ = κ₂ := by
    ext
    rw [Fin.val_add, hκ_val, hκ₂_val, Nat.mod_eq_of_lt (by omega)]
    omega
  refine isDistanceCritical_of_forall_hasDeterminingPair fun i ↦ ?_
  rw [hasDeterminingPair_def]
  refine ⟨i - κ, i + κ, ?_⟩
  rw [isDeterminingPair_def]
  have hba : (i + κ) - (i - κ) = κ₂ := by rw [← hκ₂_eq]; abel
  have hab_diff : (i - κ) - (i + κ) = 0 - κ₂ := by rw [← hκ₂_eq]; abel
  have h0_val : (0 : Fin (m + 2)).val = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, fun w hwa hwb ↦ ?_⟩
  · intro heq
    have h0 : κ₂ = 0 := by rw [← hba, heq, sub_self]
    have hv : 2 * k = 0 := congrArg Fin.val h0
    omega
  · rw [graphPower_cycleGraph_adj]
    rintro ⟨_, hmin⟩
    rw [hab_diff, hba, fin_val_sub, h0_val, hκ₂_val] at hmin
    split_ifs at hmin <;> omega
  · rw [graphPower_cycleGraph_adj]
    have h1 : i - (i - κ) = κ := by abel
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h0 : κ = 0 := by rw [← h1, ← h, sub_self]
      have hv : k = 0 := congrArg Fin.val h0
      omega
    · rw [h1, hκ_val]; omega
  · rw [graphPower_cycleGraph_adj]
    have h1 : (i + κ) - i = κ := by abel
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h0 : κ = 0 := by rw [← h1, ← h, sub_self]
      have hv : k = 0 := congrArg Fin.val h0
      omega
    · rw [h1, hκ_val]; omega
  · rw [graphPower_cycleGraph_adj] at hwa hwb
    obtain ⟨t, ht_def⟩ : ∃ t : Fin (m + 2), w - (i - κ) = t := ⟨w - (i - κ), rfl⟩
    have ht_lt : t.val < m + 2 := t.isLt
    have hwa2 : (i - κ) - w = 0 - t := by rw [← ht_def]; abel
    have hwb1 : w - (i + κ) = t - κ₂ := by rw [← ht_def, ← hκ₂_eq]; abel
    have hwb2 : (i + κ) - w = κ₂ - t := by rw [← ht_def, ← hκ₂_eq]; abel
    have ha_le := hwa.2
    have hb_le := hwb.2
    rw [ht_def, hwa2, fin_val_sub (0 : Fin (m + 2)) t, h0_val] at ha_le
    rw [hwb1, hwb2, fin_val_sub t κ₂, fin_val_sub κ₂ t, hκ₂_val] at hb_le
    have ht_eq_k : t.val = k := by
      split_ifs at ha_le hb_le <;> omega
    have ht_eq : t = κ := Fin.ext ht_eq_k
    calc
      w = (i - κ) + (w - (i - κ)) := by abel
      _ = (i - κ) + κ := by rw [ht_def, ht_eq]
      _ = i := sub_add_cancel i κ

/-- The $5$-regular graph on $12$ vertices obtained by adjoining antipodal chords $\{u, u + 6\}$
to `(cycleGraph 12).graphPower 2`. -/
def antipodalCyclePowerTwelve : SimpleGraph (Fin 12) :=
  (cycleGraph 12).graphPower 2 ⊔ SimpleGraph.fromRel (fun u v : Fin 12 ↦ u - v = 6)

/-- Definitional unfolding of `antipodalCyclePowerTwelve`. -/
theorem antipodalCyclePowerTwelve_def :
    antipodalCyclePowerTwelve =
      (cycleGraph 12).graphPower 2 ⊔ SimpleGraph.fromRel (fun u v : Fin 12 ↦ u - v = 6) := by
  rfl

/-- Explicit adjacency characterization in `antipodalCyclePowerTwelve`. -/
@[simp]
theorem antipodalCyclePowerTwelve_adj (u v : Fin 12) :
    antipodalCyclePowerTwelve.Adj u v ↔
      (u ≠ v ∧ min (u - v).val (v - u).val ≤ 2) ∨ (u ≠ v ∧ (u - v = 6 ∨ v - u = 6)) := by
  rw [antipodalCyclePowerTwelve_def, sup_adj, graphPower_cycleGraph_adj, fromRel_adj]

/-- Computable adjacency relation on `antipodalCyclePowerTwelve`. -/
instance instDecidableRelAntipodalCyclePowerTwelve :
    DecidableRel antipodalCyclePowerTwelve.Adj :=
  fun u v ↦ decidable_of_iff _ (antipodalCyclePowerTwelve_adj u v).symm

/-- `antipodalCyclePowerTwelve` is $5$-regular (`(12 - 2) / 2 = 5`). -/
theorem isRegularOfDegree_antipodalCyclePowerTwelve :
    antipodalCyclePowerTwelve.IsRegularOfDegree 5 := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  revert v
  decide

/-- Counterexample for $n = 12$ in Lemma `\label{lem:regular}`: `antipodalCyclePowerTwelve` is
*not* distance critical (no vertex admits a determining pair). -/
theorem not_isDistanceCritical_antipodalCyclePowerTwelve :
    ¬IsDistanceCritical antipodalCyclePowerTwelve := by
  rw [isDistanceCritical_iff_forall_hasDeterminingPair]
  simp only [hasDeterminingPair_def, isDeterminingPair_def]
  decide

end CyclePowerAndCounterexample

section DihedralConstruction

private lemma neZero_two_mul_add_four (m : ℕ) : NeZero (2 * m + 4) := ⟨by omega⟩

private def inDihGen {m : ℕ} : DihedralGroup (2 * m + 4) → Prop
  | .r x => x.val ≠ 0 ∧ x.val % 2 = 0
  | .sr j => j.val = 0 ∨ (j.val % 2 = 1 ∧ j.val ≤ 2 * m + 1)

/-- Inverse-closed Cayley generating subset of size $2m + 3$ in `DihedralGroup (2 * m + 4)`. -/
def dihGenSet (m : ℕ) : Set (DihedralGroup (2 * m + 4)) :=
  {s | match s with
    | .r x => x.val ≠ 0 ∧ x.val % 2 = 0
    | .sr j => j.val = 0 ∨ (j.val % 2 = 1 ∧ j.val ≤ 2 * m + 1)}

/-- Membership characterization for `dihGenSet`. -/
@[simp]
theorem mem_dihGenSet_iff {m : ℕ} {s : DihedralGroup (2 * m + 4)} :
    s ∈ dihGenSet m ↔
      match s with
      | .r x => x.val ≠ 0 ∧ x.val % 2 = 0
      | .sr j => j.val = 0 ∨ (j.val % 2 = 1 ∧ j.val ≤ 2 * m + 1) := by
  rfl

/-- Decidable membership in `dihGenSet m`. -/
instance instDecidablePredMemDihGenSet (m : ℕ) : DecidablePred (· ∈ dihGenSet m) := fun s ↦
  match s with
  | .r x =>
    decidable_of_iff (x.val ≠ 0 ∧ x.val % 2 = 0) (mem_dihGenSet_iff (m := m) (s := .r x)).symm
  | .sr j =>
    decidable_of_iff (j.val = 0 ∨ (j.val % 2 = 1 ∧ j.val ≤ 2 * m + 1))
      (mem_dihGenSet_iff (m := m) (s := .sr j)).symm

private lemma mem_dihGenSet_iff_inDihGen {m : ℕ} {s : DihedralGroup (2 * m + 4)} :
    s ∈ dihGenSet m ↔ inDihGen s := by
  cases s <;> rfl

private lemma not_inDihGen_one {m : ℕ} : ¬inDihGen (1 : DihedralGroup (2 * m + 4)) := by
  rw [DihedralGroup.one_def]
  simp [inDihGen]

private lemma inDihGen_inv {m : ℕ} {s : DihedralGroup (2 * m + 4)} (hs : inDihGen s) :
    inDihGen s⁻¹ := by
  have : NeZero (2 * m + 4) := neZero_two_mul_add_four m
  cases s with
  | r x =>
    rw [DihedralGroup.inv_r]
    simp only [inDihGen] at hs ⊢
    have hx0 : x ≠ 0 := (ZMod.val_ne_zero x).mp hs.1
    have : NeZero x := ⟨hx0⟩
    have hx_lt := x.val_lt
    rw [ZMod.val_neg_of_ne_zero x]
    omega
  | sr j =>
    rw [DihedralGroup.inv_sr]
    exact hs

/-- Dihedral Cayley graph `SimpleGraph.mulCayley (dihGenSet m)` on `DihedralGroup (2 * m + 4)`,
having degree $2m + 3$ on $4m + 8$ vertices ($k = m + 2 \ge 2$). -/
def dihCayleyGraph (m : ℕ) : SimpleGraph (DihedralGroup (2 * m + 4)) :=
  SimpleGraph.mulCayley (dihGenSet m)

/-- Definitional unfolding of `dihCayleyGraph`. -/
theorem dihCayleyGraph_def (m : ℕ) :
    dihCayleyGraph m = SimpleGraph.mulCayley (dihGenSet m) := by
  rfl

/-- Adjacency characterization in `dihCayleyGraph m`. -/
@[simp]
theorem dihCayleyGraph_adj {m : ℕ} (u v : DihedralGroup (2 * m + 4)) :
    (dihCayleyGraph m).Adj u v ↔ u⁻¹ * v ∈ dihGenSet m := by
  rw [dihCayleyGraph_def, SimpleGraph.mulCayley_adj]
  simp only [mem_dihGenSet_iff_inDihGen]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, h | h⟩
    · exact h
    · have hinv : (v⁻¹ * u)⁻¹ = u⁻¹ * v := by simp
      exact hinv ▸ inDihGen_inv h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    rw [inv_mul_cancel] at h
    exact not_inDihGen_one h

/-- Computable adjacency relation on `dihCayleyGraph m`. -/
instance instDecidableRelDihCayleyGraph (m : ℕ) : DecidableRel (dihCayleyGraph m).Adj :=
  fun u v ↦ decidable_of_iff (u⁻¹ * v ∈ dihGenSet m) (dihCayleyGraph_adj u v).symm

private lemma dihCayleyGraph_adj_inDihGen {m : ℕ} (u v : DihedralGroup (2 * m + 4)) :
    (dihCayleyGraph m).Adj u v ↔ inDihGen (u⁻¹ * v) :=
  (dihCayleyGraph_adj u v).trans mem_dihGenSet_iff_inDihGen

private def dihLeftMulIso {m : ℕ} (u : DihedralGroup (2 * m + 4)) :
    dihCayleyGraph m ≃g dihCayleyGraph m where
  toFun w := u * w
  invFun w := u⁻¹ * w
  left_inv w := inv_mul_cancel_left u w
  right_inv w := mul_inv_cancel_left u w
  map_rel_iff' := by
    intro a b
    simp [dihCayleyGraph_def]

private lemma card_inDihGen (m : ℕ) [NeZero (2 * m + 4)] [DecidablePred (@inDihGen m)] :
    (Finset.univ.filter (@inDihGen m)).card = 2 * m + 3 := by
  let fE : Fin (m + 1) → DihedralGroup (2 * m + 4) := fun i ↦
    DihedralGroup.r ((2 * (i.val + 1) : ℕ) : ZMod (2 * m + 4))
  let fO : Fin (m + 1) → DihedralGroup (2 * m + 4) := fun i ↦
    DihedralGroup.sr ((2 * i.val + 1 : ℕ) : ZMod (2 * m + 4))
  let E : Finset (DihedralGroup (2 * m + 4)) := Finset.univ.image fE
  let O : Finset (DihedralGroup (2 * m + 4)) := Finset.univ.image fO
  have hfE_inj : Function.Injective fE := fun a b h ↦ by
    have h1 := DihedralGroup.r.inj h
    have hv := congrArg (ZMod.val (n := 2 * m + 4)) h1
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at hv
    exact Fin.ext (by omega)
  have hfO_inj : Function.Injective fO := fun a b h ↦ by
    have h1 := DihedralGroup.sr.inj h
    have hv := congrArg (ZMod.val (n := 2 * m + 4)) h1
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at hv
    exact Fin.ext (by omega)
  have h0_not_O : DihedralGroup.sr (0 : ZMod (2 * m + 4)) ∉ O := fun hmem ↦ by
    rcases Finset.mem_image.mp hmem with ⟨i, _, heq⟩
    have h1 := DihedralGroup.sr.inj heq
    have hv := congrArg (ZMod.val (n := 2 * m + 4)) h1
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hdisj : Disjoint E (insert (DihedralGroup.sr (0 : ZMod (2 * m + 4))) O) := by
    rw [Finset.disjoint_left]
    intro x hxE hxR
    rcases Finset.mem_image.mp hxE with ⟨i, _, rfl⟩
    rcases Finset.mem_insert.mp hxR with heq | hxO
    · exact absurd heq (by intro h; cases h)
    · rcases Finset.mem_image.mp hxO with ⟨j, _, heq⟩
      exact absurd heq (by intro h; cases h)
  have hfilter_eq : Finset.univ.filter (@inDihGen m) =
      E ∪ insert (DihedralGroup.sr (0 : ZMod (2 * m + 4))) O := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
      E, O, Finset.mem_image]
    cases g with
    | r x =>
      refine ⟨fun ⟨hne, heven⟩ ↦ ?_, ?_⟩
      · have hx := x.val_lt
        refine Or.inl ⟨⟨x.val / 2 - 1, by omega⟩, ?_⟩
        dsimp only [fE]
        congr 1
        rw [show 2 * ((⟨x.val / 2 - 1, by omega⟩ : Fin (m + 1)).val + 1) = x.val by dsimp; omega,
          ZMod.natCast_zmod_val]
      · rintro (⟨i, hi_eq⟩ | h0_eq | ⟨i, hi_eq⟩)
        · have hv := congrArg (ZMod.val (n := 2 * m + 4)) (DihedralGroup.r.inj hi_eq).symm
          have hi := i.isLt
          rw [ZMod.val_cast_of_lt (by omega)] at hv
          simp only [inDihGen]
          omega
        · exact absurd h0_eq (by intro h; cases h)
        · exact absurd hi_eq (by intro h; cases h)
    | sr j =>
      refine ⟨?_, ?_⟩
      · rintro (h0 | ⟨hodd, hle⟩)
        · exact Or.inr (Or.inl (congrArg DihedralGroup.sr ((ZMod.val_eq_zero j).mp h0)))
        · refine Or.inr (Or.inr ⟨⟨j.val / 2, by omega⟩, ?_⟩)
          dsimp only [fO]
          congr 1
          rw [show 2 * (⟨j.val / 2, by omega⟩ : Fin (m + 1)).val + 1 = j.val by dsimp; omega,
            ZMod.natCast_zmod_val]
      · rintro (⟨i, hi_eq⟩ | h0_eq | ⟨i, hi_eq⟩)
        · exact absurd hi_eq (by intro h; cases h)
        · have h1 := DihedralGroup.sr.inj h0_eq
          subst h1
          exact Or.inl (ZMod.val_zero)
        · have hv := congrArg (ZMod.val (n := 2 * m + 4)) (DihedralGroup.sr.inj hi_eq).symm
          have hi := i.isLt
          rw [ZMod.val_cast_of_lt (by omega)] at hv
          exact Or.inr ⟨by omega, by omega⟩
  rw [hfilter_eq, Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem h0_not_O,
    Finset.card_image_of_injective _ hfE_inj, Finset.card_image_of_injective _ hfO_inj,
    Finset.card_fin]
  omega

/-- For every $m$, the neighbor set of any vertex in `dihCayleyGraph m` has cardinality $2m + 3$. -/
theorem ncard_neighborSet_dihCayleyGraph (m : ℕ) (u : DihedralGroup (2 * m + 4)) :
    ((dihCayleyGraph m).neighborSet u).ncard = 2 * m + 3 := by
  classical
  have : NeZero (2 * m + 4) := neZero_two_mul_add_four m
  have hdeg0 : (dihCayleyGraph m).degree (1 : DihedralGroup (2 * m + 4)) = 2 * m + 3 := by
    rw [← card_neighborFinset_eq_degree]
    have hnf : (dihCayleyGraph m).neighborFinset (1 : DihedralGroup (2 * m + 4)) =
        Finset.univ.filter (@inDihGen m) := by
      ext y
      simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        dihCayleyGraph_adj_inDihGen, inv_one, one_mul]
    rw [hnf, card_inDihGen m]
  have hiso := (dihLeftMulIso u).degree_eq (1 : DihedralGroup (2 * m + 4))
  have happ : (dihLeftMulIso u) (1 : DihedralGroup (2 * m + 4)) = u := mul_one u
  rw [happ] at hiso
  rw [(dihCayleyGraph m).ncard_neighborSet, hiso, hdeg0]

/-- For every $m$, `dihCayleyGraph m` is $(2m + 3)$-regular. -/
theorem isRegularOfDegree_dihCayleyGraph (m : ℕ) :
    (dihCayleyGraph m).IsRegularOfDegree (2 * m + 3) := fun u ↦ by
  rw [← (dihCayleyGraph m).ncard_neighborSet]
  exact ncard_neighborSet_dihCayleyGraph m u

private lemma zmod_even_succ_parity {m : ℕ} (z : ZMod (2 * m + 4)) :
    (z + 1).val % 2 ≠ z.val % 2 := by
  have : NeZero (2 * m + 4) := neZero_two_mul_add_four m
  have hz := z.val_lt
  have h1 : (1 : ZMod (2 * m + 4)).val = 1 :=
    ZMod.val_cast_of_lt (a := 1) (n := 2 * m + 4) (by omega)
  by_cases htop : z.val = 2 * m + 3
  · have hz1 : (z + 1).val = 0 := by
      rw [ZMod.val_add, htop, h1, show 2 * m + 3 + 1 = 2 * m + 4 by omega, Nat.mod_self]
    omega
  · have hz1 : (z + 1).val = z.val + 1 := by
      rw [ZMod.val_add, h1, Nat.mod_eq_of_lt (by omega)]
    omega

/-- For every $m$, `dihCayleyGraph m` is distance critical. -/
theorem isDistanceCritical_dihCayleyGraph (m : ℕ) :
    IsDistanceCritical (dihCayleyGraph m) := by
  have : NeZero (2 * m + 4) := neZero_two_mul_add_four m
  have h1_val : (1 : ZMod (2 * m + 4)).val = 1 :=
    ZMod.val_cast_of_lt (a := 1) (n := 2 * m + 4) (by omega)
  have hdp0 : IsDeterminingPair (dihCayleyGraph m)
      (1 : DihedralGroup (2 * m + 4))
      (DihedralGroup.sr 0) (DihedralGroup.sr 1) := by
    rw [isDeterminingPair_def]
    refine ⟨?_, ?_, ?_, ?_, fun w hwa hwb ↦ ?_⟩
    · intro h
      have h1 := DihedralGroup.sr.inj h
      have hv := congrArg (ZMod.val (n := 2 * m + 4)) h1
      rw [ZMod.val_zero, h1_val] at hv
      omega
    · rw [dihCayleyGraph_adj_inDihGen, DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, sub_zero]
      simp only [inDihGen]
      rw [h1_val]
      omega
    · rw [dihCayleyGraph_adj_inDihGen, inv_one, one_mul]
      simp [inDihGen]
    · rw [dihCayleyGraph_adj_inDihGen, inv_one, one_mul]
      simp only [inDihGen]
      rw [h1_val]
      omega
    · have hwa' : (dihCayleyGraph m).Adj (DihedralGroup.sr 0) w := hwa.symm
      have hwb' : (dihCayleyGraph m).Adj (DihedralGroup.sr 1) w := hwb.symm
      rw [dihCayleyGraph_adj_inDihGen, DihedralGroup.inv_sr] at hwa' hwb'
      cases w with
      | r x =>
        simp only [DihedralGroup.sr_mul_r, zero_add, inDihGen] at hwa' hwb'
        have hpar := zmod_even_succ_parity x
        have hx_lt := x.val_lt
        rcases hwa' with hx0 | ⟨hx_odd, _⟩
        · have hx_z : x = 0 := (ZMod.val_eq_zero x).mp hx0
          rw [hx_z, DihedralGroup.r_zero]
        · rcases hwb' with h1x_0 | ⟨h1x_odd, _⟩
          · have h1x_0' : (x + 1).val = 0 := by rwa [add_comm x 1]
            have htop : x.val = 2 * m + 3 := by
              by_contra hne
              have hx1_val : (x + 1).val = x.val + 1 := by
                rw [ZMod.val_add, h1_val, Nat.mod_eq_of_lt (by omega)]
              omega
            omega
          · have h1x_odd' : (x + 1).val % 2 = 1 := by rwa [add_comm x 1]
            omega
      | sr k =>
        simp only [DihedralGroup.sr_mul_sr, sub_zero, inDihGen] at hwa' hwb'
        have hstep : k = (k - 1) + 1 := by abel
        have hpar := zmod_even_succ_parity (k - 1)
        rw [← hstep] at hpar
        exact absurd (hwa'.2.trans hwb'.2.symm) hpar
  refine isDistanceCritical_of_forall_hasDeterminingPair fun u ↦ ?_
  rw [hasDeterminingPair_def]
  refine ⟨u * DihedralGroup.sr 0, u * DihedralGroup.sr 1, ?_⟩
  have hu_eq : (dihLeftMulIso u) (1 : DihedralGroup (2 * m + 4)) = u := mul_one u
  have hiso := (Iso.isDeterminingPair_iff (dihLeftMulIso u)).mpr hdp0
  rw [hu_eq] at hiso
  exact hiso

private def finFourAddEightEquiv (m : ℕ) :
    Fin (4 * m + 8) ≃ DihedralGroup (2 * m + 4) :=
  (finCongr (show 4 * m + 8 = (2 * m + 4) + (2 * m + 4) by omega)).trans
    (((finSumFinEquiv (m := 2 * m + 4) (n := 2 * m + 4)).symm).trans
      (DihedralGroup.equivSum (n := 2 * m + 4)).symm)

private def comapIso {V W : Type*} (H : SimpleGraph W) (e : V ≃ W) : H.comap e ≃g H where
  toEquiv := e
  map_rel_iff' := Iff.rfl

end DihedralConstruction


section RegularExistence

attribute [local instance] Classical.propDecidable

/-- **Lemma (`\label{lem:regular}`, tightness)**: For every $n \ge 5$, there exists a distance
critical graph on $n$ vertices that is regular of degree
$\lfloor (n - 1) / 4 \rfloor + \lfloor n / 4 \rfloor$. -/
theorem exists_isDistanceCritical_isRegularOfDegree_regularBound {n : ℕ} (hn : 5 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      IsDistanceCritical G ∧ G.IsRegularOfDegree ((n - 1) / 4 + n / 4) := by
  by_cases hdiv : n % 4 = 0
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 4 * m + 8 := ⟨n / 4 - 2, by omega⟩
    let e := finFourAddEightEquiv m
    let G : SimpleGraph (Fin (4 * m + 8)) := (dihCayleyGraph m).comap e
    have hdc : IsDistanceCritical G :=
      (Iso.isDistanceCritical_iff (comapIso (dihCayleyGraph m) e)).mp
        (isDistanceCritical_dihCayleyGraph m)
    refine ⟨G, hdc, ?_⟩
    have hbound : (4 * m + 8 - 1) / 4 + (4 * m + 8) / 4 = 2 * m + 3 := by omega
    rw [hbound]
    intro v
    rw [← G.ncard_neighborSet]
    have hns : G.neighborSet v = e.symm '' ((dihCayleyGraph m).neighborSet (e v)) := by
      ext u
      simp only [G, mem_neighborSet, comap_adj, Set.mem_image]
      exact ⟨fun h ↦ ⟨e u, h, e.symm_apply_apply u⟩,
        fun ⟨w, hw, hw_eq⟩ ↦ by rwa [← hw_eq, e.apply_symm_apply]⟩
    rw [hns, Set.ncard_image_of_injective _ e.symm.injective,
      ncard_neighborSet_dihCayleyGraph m (e v)]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    let k : ℕ := (m + 2) / 4
    have hk_def : k = (m + 2) / 4 := rfl
    have hk1 : 1 ≤ k := by omega
    have hk4 : 4 * k < m + 2 := by omega
    have hk2 : 2 * k < m + 2 := by omega
    have hbound : (m + 2 - 1) / 4 + (m + 2) / 4 = 2 * k := by omega
    refine ⟨(cycleGraph (m + 2)).graphPower k,
      isDistanceCritical_graphPower_cycleGraph hk1 hk4, ?_⟩
    intro v
    rw [hbound, ← ((cycleGraph (m + 2)).graphPower k).ncard_neighborSet]
    have hreg := isRegularOfDegree_graphPower_cycleGraph hk2 v
    rwa [← ((cycleGraph (m + 2)).graphPower k).ncard_neighborSet] at hreg

/-- **Lemma**: For every $n \ge 5$, the greatest integer $d$ for which
there exists a $d$-regular distance critical graph on $n$ vertices is
$\lfloor (n - 1) / 4 \rfloor + \lfloor n / 4 \rfloor$. -/
theorem isGreatest_isRegularOfDegree_isDistanceCritical {n : ℕ} (hn : 5 ≤ n) :
    IsGreatest {d : ℕ | ∃ G : SimpleGraph (Fin n), IsDistanceCritical G ∧ G.IsRegularOfDegree d}
      ((n - 1) / 4 + n / 4) := by
  refine ⟨exists_isDistanceCritical_isRegularOfDegree_regularBound hn, ?_⟩
  rintro d ⟨G, hdc, hreg⟩
  simpa [Fintype.card_fin] using
    hdc.le_regularBound_of_isRegularOfDegree (by simpa using hn) hreg

end RegularExistence

end Papers.arxiv_2405_09656
