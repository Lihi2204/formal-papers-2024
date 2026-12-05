module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Wagner, Daniel J. Egger, Frauke
   Liers, "Optimized Noise Suppression for Quantum Circuits", arXiv:2401.06423v2,
   https://arxiv.org/abs/2401.06423v2, DOI: https://doi.org/10.1287/ijoc.2024.0551. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod
public import Papers.arxiv_2401_06423.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polyhedral Linearizations and Noise-Aware Objective for the Token Allocation Problem

Formalization of the polyhedral reformulations and crosstalk-aware routing objective for the
Token Allocation Problem (TAP) from Friedrich Wagner, Daniel J. Egger, and Frauke Liers,
*Optimized Noise Suppression for Quantum Circuits* (`arXiv:2401.06423v2`):

1. **TAP linearization equivalences** (`sec:polyhedral`, lines 397–435 & 588–592):
   - `tapFeasible_iff_mccormick`: equivalence between the quadratic TAP model `IsTAPFeasible`
     and its standard McCormick linearization `IsTAPMcCormickFeasible`.
   - `tapFeasible_iff_tight`: equivalence between `IsTAPFeasible` and the tightened degree-marginal
     TAP formulation `IsTAPTightFeasible`.
2. **Bipartite graph and polytope for a single TAP gate** (`sec:polyhedral`, lines 463–473):
   - `tapBipartiteGraph` and `tapBipartiteGraph_isBipartiteSplit` constructing the bipartite graph
     on `V ⊕ V` associated to a single two-qubit gate on a symmetric coupling graph `H`.
   - `TAPGatePoint`, `tapGateBinarySet`, and `tapGateSpaceEquivBQP` identifying the single-gate
     TAP feasible set and polytope with `bqpBinarySet (tapBipartiteGraph H)` and
     `bqpPolytope (tapBipartiteGraph H)`.
3. **Noise-aware routing objective properties** (`sec:mitigation`, lines 596–639):
   - `crosstalkCost_nonneg`, `crosstalkCost_eq_zero_of_err_le_one`, `combinedObjective_zero`,
     `combinedObjective_one`, `noiseCost_nonneg`, `crosstalkPenalty_cx_cx_lower_bound`, and
     `crosstalkPenalty_cx_cx_lower_bound_of_tapFeasible`.

## Source correspondence

- `content_v2.tex` (`sec:polyhedral`, lines 397–435): `tapFeasible_iff_mccormick`.
- `content_v2.tex` (`sec:polyhedral`, lines 463–473): `tapBipartiteGraph`,
  `tapBipartiteGraph_isBipartiteSplit`, `TAPGatePoint`, `tapGateBinarySet`,
  `tapGateSpaceEquivBQP`, `tapGateSpaceEquivBQP_image_bqpBinarySet`,
  `tapGateSpaceEquivBQP_image_bqpPolytope`.
- `content_v2.tex` (`sec:polyhedral`, lines 588–592): `tapFeasible_iff_tight`.
- `content_v2.tex` (`sec:mitigation`, lines 596–639): `crosstalkCost_nonneg`,
  `crosstalkCost_eq_zero_of_err_le_one`, `combinedObjective_zero`, `combinedObjective_one`,
  `noiseCost_nonneg`, `crosstalkPenalty_cx_cx_lower_bound`,
  `crosstalkPenalty_cx_cx_lower_bound_of_tapFeasible`.
-/

public section

namespace Papers.arxiv_2401_06423

open scoped BigOperators

section TAPLinearizations

private lemma binary_mul_iff_mccormick {a b c : ℝ}
    (ha : a ∈ ({0, 1} : Set ℝ)) (hb : b ∈ ({0, 1} : Set ℝ)) (hc : c ∈ ({0, 1} : Set ℝ)) :
    c = a * b ↔ c ≤ a ∧ c ≤ b ∧ a + b - 1 ≤ c := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num

/-- Equivalence between the quadratic binary TAP model `IsTAPFeasible` and its standard
McCormick linearization `IsTAPMcCormickFeasible` (`content_v2.tex`, lines 397–435). -/
theorem tapFeasible_iff_mccormick {Q V : Type*} [Fintype Q] [Fintype V] {N : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Fin N → CircuitLayer Q)
    (v : TAPVars Q V N) :
    IsTAPFeasible H L v ↔ IsTAPMcCormickFeasible H L v := by
  rw [isTAPFeasible_iff, isTAPMcCormickFeasible_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨h1, h2, h3, h4, h5, fun t g i j hg hij => ?_, h7, h8, h9, h10⟩
    exact (binary_mul_iff_mccormick (h8 t g.1 i) (h8 t g.2 j) (h10 t g i j)).mp
      (h6 t g i j hg hij)
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨h1, h2, h3, h4, h5, fun t g i j hg hij => ?_, h7, h8, h9, h10⟩
    exact (binary_mul_iff_mccormick (h8 t g.1 i) (h8 t g.2 j) (h10 t g i j)).mpr
      (h6 t g i j hg hij)

private lemma binary_nonneg {x : ℝ} (hx : x ∈ ({0, 1} : Set ℝ)) : 0 ≤ x := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> norm_num

private lemma binary_le_one {x : ℝ} (hx : x ∈ ({0, 1} : Set ℝ)) : x ≤ 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> norm_num

private lemma binary_eq_zero_of_sum_eq_one_of_eq_one {ι : Type*} [Fintype ι]
    {f : ι → ℝ} (hf : ∀ i, f i ∈ ({0, 1} : Set ℝ)) (hsum : ∑ i : ι, f i = 1)
    {i₀ i : ι} (hi₀ : f i₀ = 1) (hne : i ≠ i₀) : f i = 0 := by
  classical
  have hle : f i₀ + f i ≤ ∑ k : ι, f k := by
    have hpair : ∑ k ∈ ({i₀, i} : Finset ι), f k ≤ ∑ k : ι, f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => binary_nonneg (hf k)
    rwa [Finset.sum_pair hne.symm] at hpair
  have h0 := binary_nonneg (hf i)
  linarith

/-- Equivalence between `IsTAPFeasible` and the tightened degree-marginal TAP formulation
`IsTAPTightFeasible` (`content_v2.tex`, lines 588–592 and Lemma 2). -/
theorem tapFeasible_iff_tight {Q V : Type*} [Fintype Q] [Fintype V] {N : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Fin N → CircuitLayer Q)
    (v : TAPVars Q V N) :
    IsTAPFeasible H L v ↔ IsTAPTightFeasible H L v := by
  classical
  rw [isTAPFeasible_iff, isTAPTightFeasible_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨hflowout, hflowin, hbij1, hbij2, hgates, hzdef, hsubg, hbinw, hbinx, hbinz⟩
    refine ⟨hflowout, hflowin, hbij1, hbij2, ?_, ?_, hsubg, hbinw, hbinx, hbinz⟩
    · intro t g i hg
      have hw := hbinw t g.1 i
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with hw0 | hw1
      · rw [hw0]
        apply Finset.sum_eq_zero
        intro j _
        split_ifs with hij
        · rw [hzdef t g i j hg hij, hw0, zero_mul]
        · rfl
      · rw [hw1]
        have htot := hgates t g hg
        have hsingle : ∀ i' ∈ (Finset.univ : Finset V), i' ≠ i →
            (∑ j : V, if H.Adj i' j then v.z t g i' j else 0) = 0 := by
          intro i' _ hi'
          have hwi' : v.w t g.1 i' = 0 :=
            binary_eq_zero_of_sum_eq_one_of_eq_one (hbinw t g.1) (hbij1 t g.1) hw1 hi'
          apply Finset.sum_eq_zero
          intro j _
          split_ifs with hij
          · rw [hzdef t g i' j hg hij, hwi', zero_mul]
          · rfl
        rw [Finset.sum_eq_single i hsingle (fun hmem => absurd (Finset.mem_univ i) hmem)] at htot
        exact htot
    · intro t g j hg
      have hw := hbinw t g.2 j
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with hw0 | hw1
      · rw [hw0]
        apply Finset.sum_eq_zero
        intro i _
        split_ifs with hij
        · rw [hzdef t g i j hg hij, hw0, mul_zero]
        · rfl
      · rw [hw1]
        have htot := hgates t g hg
        rw [Finset.sum_comm] at htot
        have hsingle : ∀ j' ∈ (Finset.univ : Finset V), j' ≠ j →
            (∑ i : V, if H.Adj i j' then v.z t g i j' else 0) = 0 := by
          intro j' _ hj'
          have hwj' : v.w t g.2 j' = 0 :=
            binary_eq_zero_of_sum_eq_one_of_eq_one (hbinw t g.2) (hbij1 t g.2) hw1 hj'
          apply Finset.sum_eq_zero
          intro i _
          split_ifs with hij
          · rw [hzdef t g i j' hg hij, hwj', mul_zero]
          · rfl
        rw [Finset.sum_eq_single j hsingle (fun hmem => absurd (Finset.mem_univ j) hmem)] at htot
        exact htot
  · rcases h with ⟨hflowout, hflowin, hbij1, hbij2, heqx, heqy, hsubg, hbinw, hbinx, hbinz⟩
    refine ⟨hflowout, hflowin, hbij1, hbij2, ?_, ?_, hsubg, hbinw, hbinx, hbinz⟩
    · intro t g hg
      calc
        ∑ i : V, ∑ j : V, (if H.Adj i j then v.z t g i j else 0)
            = ∑ i : V, v.w t g.1 i := Finset.sum_congr rfl fun i _ => heqx t g i hg
        _ = 1 := hbij1 t g.1
    · intro t g i j hg hij
      have hz_nonneg : ∀ i' j', 0 ≤ (if H.Adj i' j' then v.z t g i' j' else 0) := by
        intro i' j'
        split_ifs
        · exact binary_nonneg (hbinz t g i' j')
        · exact le_rfl
      have hwi := hbinw t g.1 i
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwi
      rcases hwi with hwi0 | hwi1
      · have hsum0 : ∑ j' : V, (if H.Adj i j' then v.z t g i j' else 0) = 0 := by
          rw [heqx t g i hg, hwi0]
        have hterm0 : (if H.Adj i j then v.z t g i j else 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hz_nonneg i j').mp
            hsum0 j (Finset.mem_univ j)
        rw [ite_eq_left_iff.mpr (fun h => absurd hij h)] at hterm0
        rw [hterm0, hwi0, zero_mul]
      · have hwj := hbinw t g.2 j
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwj
        rcases hwj with hwj0 | hwj1
        · have hsum0 : ∑ i' : V, (if H.Adj i' j then v.z t g i' j else 0) = 0 := by
            rw [heqy t g j hg, hwj0]
          have hterm0 : (if H.Adj i j then v.z t g i j else 0) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => hz_nonneg i' j).mp
              hsum0 i (Finset.mem_univ i)
          rw [ite_eq_left_iff.mpr (fun h => absurd hij h)] at hterm0
          rw [hterm0, hwj0, mul_zero]
        · rw [hwi1, hwj1, one_mul]
          have hsum1 : ∑ j' : V, (if H.Adj i j' then v.z t g i j' else 0) = 1 := by
            rw [heqx t g i hg, hwi1]
          have hzbin := hbinz t g i j
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzbin
          rcases hzbin with hz0 | hz1
          · exfalso
            have hrest :
                ∑ j' ∈ Finset.univ.erase j, (if H.Adj i j' then v.z t g i j' else 0) = 1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
                ite_eq_left_iff.mpr (fun h => absurd hij h), hz0, zero_add] at hsum1
              exact hsum1
            have hex : ∃ j' ∈ Finset.univ.erase j,
                (if H.Adj i j' then v.z t g i j' else 0) ≠ 0 := by
              by_contra hall
              push Not at hall
              have : ∑ j' ∈ Finset.univ.erase j, (if H.Adj i j' then v.z t g i j' else 0) = 0 :=
                Finset.sum_eq_zero hall
              linarith
            rcases hex with ⟨j', hj'mem, hj'ne⟩
            have hj'ne_j : j' ≠ j := (Finset.mem_erase.mp hj'mem).1
            have hij' : H.Adj i j' := by
              by_contra hnot
              exact hj'ne (ite_eq_right_iff.mpr fun h => absurd h hnot)
            rw [ite_eq_left_iff.mpr (fun h => absurd hij' h)] at hj'ne
            have hzj' : v.z t g i j' = 1 := by
              have hb := hbinz t g i j'
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
              exact hb.resolve_left hj'ne
            have hle_wj' : (1 : ℝ) ≤ v.w t g.2 j' := by
              calc
                (1 : ℝ) = if H.Adj i j' then v.z t g i j' else 0 := by
                  rw [ite_eq_left_iff.mpr (fun h => absurd hij' h), hzj']
                _ ≤ ∑ i' : V, (if H.Adj i' j' then v.z t g i' j' else 0) :=
                  Finset.single_le_sum (fun i' _ => hz_nonneg i' j') (Finset.mem_univ i)
                _ = v.w t g.2 j' := heqy t g j' hg
            have hwj'1 : v.w t g.2 j' = 1 := le_antisymm (binary_le_one (hbinw t g.2 j')) hle_wj'
            have hwj'_zero : v.w t g.2 j' = 0 :=
              binary_eq_zero_of_sum_eq_one_of_eq_one (hbinw t g.2) (hbij1 t g.2) hwj1 hj'ne_j
            linarith
          · exact hz1

end TAPLinearizations

section TAPBipartiteGate

/-- The bipartite simple graph on `V ⊕ V` associated to a single two-qubit gate on a symmetric
coupling graph `H` (`content_v2.tex`, lines 463–473). -/
def tapBipartiteGraph {V : Type*} (H : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj u v :=
    ∃ i j, H.Adj i j ∧ ((u = Sum.inl i ∧ v = Sum.inr j) ∨ (u = Sum.inr j ∧ v = Sum.inl i))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨i, j, hij, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨i, j, hij, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨i, j, hij, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨i, j, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp [h1] at h2⟩

theorem tapBipartiteGraph_adj_iff {V : Type*} (H : SimpleGraph V) (u v : V ⊕ V) :
    (tapBipartiteGraph H).Adj u v ↔
      ∃ i j, H.Adj i j ∧ ((u = Sum.inl i ∧ v = Sum.inr j) ∨ (u = Sum.inr j ∧ v = Sum.inl i)) :=
  Iff.rfl

@[simp]
theorem tapBipartiteGraph_adj_inl_inr {V : Type*} (H : SimpleGraph V) (i j : V) :
    (tapBipartiteGraph H).Adj (Sum.inl i) (Sum.inr j) ↔ H.Adj i j := by
  refine ⟨fun h => ?_, fun hij => ⟨i, j, hij, Or.inl ⟨rfl, rfl⟩⟩⟩
  rcases h with ⟨i', j', hij', ⟨h1, h2⟩ | ⟨h1, _⟩⟩
  · injection h1 with hi
    injection h2 with hj
    subst hi; subst hj; exact hij'
  · nomatch h1

@[simp]
theorem tapBipartiteGraph_adj_inr_inl {V : Type*} (H : SimpleGraph V) (i j : V) :
    (tapBipartiteGraph H).Adj (Sum.inr j) (Sum.inl i) ↔ H.Adj i j := by
  rw [SimpleGraph.adj_comm, tapBipartiteGraph_adj_inl_inr]

@[simp]
theorem tapBipartiteGraph_adj_inl_inl {V : Type*} (H : SimpleGraph V) (i j : V) :
    ¬ (tapBipartiteGraph H).Adj (Sum.inl i) (Sum.inl j) := by
  rintro ⟨_, _, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩
  · nomatch h2
  · nomatch h1

@[simp]
theorem tapBipartiteGraph_adj_inr_inr {V : Type*} (H : SimpleGraph V) (i j : V) :
    ¬ (tapBipartiteGraph H).Adj (Sum.inr i) (Sum.inr j) := by
  rintro ⟨_, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
  · nomatch h1
  · nomatch h2

/-- The single-gate TAP graph `tapBipartiteGraph H` is bipartitely split on `V ⊕ V`
(`content_v2.tex`, line 468). -/
theorem tapBipartiteGraph_isBipartiteSplit {V : Type*} (H : SimpleGraph V) :
    IsBipartiteSplit (tapBipartiteGraph H) := by
  rw [isBipartiteSplit_iff]
  intro u v huv
  rcases huv with ⟨i, j, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp

private lemma tapBipartiteGraph_edge_exists {V : Type*} {H : SimpleGraph V}
    (e : (tapBipartiteGraph H).edgeSet) :
    ∃ a : {a : V × V // H.Adj a.1 a.2}, e.1 = s(Sum.inl a.1.1, Sum.inr a.1.2) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at hs
    rcases hs with ⟨i, j, hij, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨⟨(i, j), hij⟩, rfl⟩
    · exact ⟨⟨(i, j), hij⟩, Sym2.eq_swap⟩

private lemma tapBipartiteGraph_edge_unique {V : Type*} {H : SimpleGraph V}
    {a₁ a₂ : {a : V × V // H.Adj a.1 a.2}}
    (h : s(Sum.inl a₁.1.1, Sum.inr a₁.1.2) = s(Sum.inl a₂.1.1, Sum.inr a₂.1.2)) :
    a₁ = a₂ := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · injection h1 with hi
    injection h2 with hj
    exact Subtype.ext (Prod.ext hi hj)
  · nomatch h1

/-- Canonical bijection between directed arcs `{a : V × V // H.Adj a.1 a.2}` of `H` and
undirected edges `(tapBipartiteGraph H).edgeSet`. -/
noncomputable def tapArcEquivEdge {V : Type*} (H : SimpleGraph V) :
    {a : V × V // H.Adj a.1 a.2} ≃ (tapBipartiteGraph H).edgeSet where
  toFun a :=
    ⟨s(Sum.inl a.1.1, Sum.inr a.1.2),
      (SimpleGraph.mem_edgeSet (tapBipartiteGraph H)).mpr
        ((tapBipartiteGraph_adj_inl_inr H a.1.1 a.1.2).mpr a.2)⟩
  invFun e := Classical.choose (tapBipartiteGraph_edge_exists e)
  left_inv a := by
    apply tapBipartiteGraph_edge_unique
    exact (Classical.choose_spec (tapBipartiteGraph_edge_exists _)).symm
  right_inv e := Subtype.ext (Classical.choose_spec (tapBipartiteGraph_edge_exists e)).symm

/-- Ambient Euclidean space `ℝ^{|V| + |V| + |A_H|}` for the single-gate TAP polytope `P^t_{p, q}`
(`content_v2.tex`, line 457). -/
abbrev TAPGatePoint {V : Type*} (H : SimpleGraph V) : Type _ :=
  (V → ℝ) × (V → ℝ) × ({a : V × V // H.Adj a.1 a.2} → ℝ)

/-- The single-gate binary feasible set `S^t_{p, q}` of the TAP model (`content_v2.tex`,
line 457). -/
def tapGateBinarySet {V : Type*} [Fintype V] (H : SimpleGraph V)
    [Fintype {a : V × V // H.Adj a.1 a.2}] : Set (TAPGatePoint H) :=
  {x | (∀ i, x.1 i ∈ ({0, 1} : Set ℝ)) ∧
       (∀ j, x.2.1 j ∈ ({0, 1} : Set ℝ)) ∧
       (∀ a, x.2.2 a ∈ ({0, 1} : Set ℝ)) ∧
       (∀ (i j : V) (hij : H.Adj i j), x.2.2 ⟨(i, j), hij⟩ = x.1 i * x.2.1 j) ∧
       (∑ i : V, x.1 i = 1) ∧
       (∑ j : V, x.2.1 j = 1) ∧
       (∑ a : {a : V × V // H.Adj a.1 a.2}, x.2.2 a = 1)}

theorem mem_tapGateBinarySet_iff {V : Type*} [Fintype V] (H : SimpleGraph V)
    [Fintype {a : V × V // H.Adj a.1 a.2}] (x : TAPGatePoint H) :
    x ∈ tapGateBinarySet H ↔
      (∀ i, x.1 i ∈ ({0, 1} : Set ℝ)) ∧
      (∀ j, x.2.1 j ∈ ({0, 1} : Set ℝ)) ∧
      (∀ a, x.2.2 a ∈ ({0, 1} : Set ℝ)) ∧
      (∀ (i j : V) (hij : H.Adj i j), x.2.2 ⟨(i, j), hij⟩ = x.1 i * x.2.1 j) ∧
      (∑ i : V, x.1 i = 1) ∧
      (∑ j : V, x.2.1 j = 1) ∧
      (∑ a : {a : V × V // H.Adj a.1 a.2}, x.2.2 a = 1) :=
  Iff.rfl

/-- Canonical linear equivalence `BQPPoint (tapBipartiteGraph H) ≃ₗ[ℝ] TAPGatePoint H`
identifying the bipartite BQP ambient space with the single-gate TAP ambient space
(`content_v2.tex`, lines 463–473). -/
noncomputable def tapGateSpaceEquivBQP {V : Type*} (H : SimpleGraph V) :
    BQPPoint (tapBipartiteGraph H) ≃ₗ[ℝ] TAPGatePoint H :=
  (LinearEquiv.refl ℝ (V → ℝ)).prodCongr
    ((LinearEquiv.refl ℝ (V → ℝ)).prodCongr
      (LinearEquiv.piCongrLeft ℝ (fun _ => ℝ) (tapArcEquivEdge H)).symm)

@[simp]
theorem tapGateSpaceEquivBQP_apply {V : Type*} (H : SimpleGraph V)
    (p : BQPPoint (tapBipartiteGraph H)) :
    tapGateSpaceEquivBQP H p = (p.1, p.2.1, fun a => p.2.2 (tapArcEquivEdge H a)) := by
  ext a
  · rfl
  · rfl
  · simp [tapGateSpaceEquivBQP, LinearEquiv.piCongrLeft]

@[simp]
theorem tapGateSpaceEquivBQP_symm_apply {V : Type*} (H : SimpleGraph V)
    (x : TAPGatePoint H) :
    (tapGateSpaceEquivBQP H).symm x =
      (x.1, x.2.1, fun e => x.2.2 ((tapArcEquivEdge H).symm e)) := by
  ext e
  · rfl
  · rfl
  · simp [tapGateSpaceEquivBQP, LinearEquiv.piCongrLeft]

/-- Membership equivalence between `bqpBinarySet (tapBipartiteGraph H)` and `tapGateBinarySet H`
under `tapGateSpaceEquivBQP H`. -/
theorem mem_bqpBinarySet_iff_tapGateSpaceEquivBQP_mem {V : Type*} [Fintype V]
    (H : SimpleGraph V) [Fintype (tapBipartiteGraph H).edgeSet]
    [Fintype {a : V × V // H.Adj a.1 a.2}] (p : BQPPoint (tapBipartiteGraph H)) :
    p ∈ bqpBinarySet (tapBipartiteGraph H) ↔ tapGateSpaceEquivBQP H p ∈ tapGateBinarySet H := by
  rw [tapGateSpaceEquivBQP_apply, mem_tapGateBinarySet_iff, mem_bqpBinarySet_iff,
    isBinaryBQP_iff, satisfiesQuadZ_iff, satisfiesChoiceX_iff, satisfiesChoiceY_iff,
    satisfiesChoiceZ_iff]
  refine ⟨fun ⟨⟨hx, hy, hz⟩, hquad, hcx, hcy, hcz⟩ => ?_,
    fun ⟨hx, hy, hz, hquad, hcx, hcy, hcz⟩ => ?_⟩
  · refine ⟨hx, hy, fun a => hz (tapArcEquivEdge H a), fun i j hij => ?_, hcx, hcy, ?_⟩
    · exact hquad i j ((tapBipartiteGraph_adj_inl_inr H i j).mpr hij)
    · rw [Equiv.sum_comp (tapArcEquivEdge H) (fun e => p.2.2 e)]
      exact hcz
  · refine ⟨⟨hx, hy, fun e => ?_⟩, fun i j hadj => ?_, hcx, hcy, ?_⟩
    · simpa using hz ((tapArcEquivEdge H).symm e)
    · exact hquad i j ((tapBipartiteGraph_adj_inl_inr H i j).mp hadj)
    · rw [← Equiv.sum_comp (tapArcEquivEdge H) (fun e => p.2.2 e)]
      exact hcz

/-- `tapGateSpaceEquivBQP H` maps `bqpBinarySet (tapBipartiteGraph H)` onto `tapGateBinarySet H`. -/
theorem tapGateSpaceEquivBQP_image_bqpBinarySet {V : Type*} [Fintype V]
    (H : SimpleGraph V) [Fintype (tapBipartiteGraph H).edgeSet]
    [Fintype {a : V × V // H.Adj a.1 a.2}] :
    (tapGateSpaceEquivBQP H) '' bqpBinarySet (tapBipartiteGraph H) = tapGateBinarySet H := by
  ext x
  simp only [Set.mem_image]
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact (mem_bqpBinarySet_iff_tapGateSpaceEquivBQP_mem H p).mp hp
  · refine ⟨(tapGateSpaceEquivBQP H).symm x, ?_, LinearEquiv.apply_symm_apply _ x⟩
    rw [mem_bqpBinarySet_iff_tapGateSpaceEquivBQP_mem, LinearEquiv.apply_symm_apply]
    exact hx

/-- `tapGateSpaceEquivBQP H` maps the Boolean quadric polytope `bqpPolytope (tapBipartiteGraph H)`
onto the single-gate TAP polytope `convexHull ℝ (tapGateBinarySet H)` (`content_v2.tex`,
lines 463–473). -/
theorem tapGateSpaceEquivBQP_image_bqpPolytope {V : Type*} [Fintype V]
    (H : SimpleGraph V) [Fintype (tapBipartiteGraph H).edgeSet]
    [Fintype {a : V × V // H.Adj a.1 a.2}] :
    (tapGateSpaceEquivBQP H) '' bqpPolytope (tapBipartiteGraph H) =
      convexHull ℝ (tapGateBinarySet H) := by
  rw [bqpPolytope_def]
  change (tapGateSpaceEquivBQP H).toLinearMap ''
      convexHull ℝ (bqpBinarySet (tapBipartiteGraph H)) =
    convexHull ℝ (tapGateBinarySet H)
  rw [LinearMap.image_convexHull]
  exact congrArg (convexHull ℝ) (tapGateSpaceEquivBQP_image_bqpBinarySet H)

end TAPBipartiteGate

section NoiseObjective

/-- Nonnegativity of the CX-SQ crosstalk penalty `E_{(i,j), k} = max(0, (r^k_{(i,j)} - 1) E_k)`. -/
theorem crosstalkCost_nonneg {V : Type*} (errQubit : V → ℝ) (errRatio : V → V → V → ℝ)
    (i j k : V) :
    0 ≤ crosstalkCost errQubit errRatio i j k := by
  rw [crosstalkCost_def]
  exact le_max_left (0 : ℝ) _

/-- When `0 ≤ E_k` and `r^k_{(i,j)} ≤ 1`, the CX-SQ crosstalk penalty vanishes
(`content_v2.tex`, line 614). -/
theorem crosstalkCost_eq_zero_of_err_le_one {V : Type*} {errQubit : V → ℝ}
    {errRatio : V → V → V → ℝ} {i j k : V} (hk : 0 ≤ errQubit k) (hr : errRatio i j k ≤ 1) :
    crosstalkCost errQubit errRatio i j k = 0 := by
  rw [crosstalkCost_def]
  exact max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hk)

/-- When `r^k_{(i,j)} = 1` (no crosstalk), `E_{(i,j), k} = 0` (`content_v2.tex`, line 614). -/
theorem crosstalkCost_eq_zero_of_err_eq_one {V : Type*} (errQubit : V → ℝ)
    {errRatio : V → V → V → ℝ} {i j k : V} (hr : errRatio i j k = 1) :
    crosstalkCost errQubit errRatio i j k = 0 := by
  rw [crosstalkCost_def, hr]
  simp

/-- At weight `λ = 0`, `combinedObjective` reduces to `swapCost` (`content_v2.tex`, line 601). -/
theorem combinedObjective_zero {Q V : Type*} [Fintype Q] [Fintype V] [DecidableEq V] {N : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Fin N → CircuitLayer Q)
    (errQubit : V → ℝ) (errCX : V → V → ℝ) (errRatio : V → V → V → ℝ)
    (v : TAPVars Q V N) :
    combinedObjective H L errQubit errCX errRatio 0 v = swapCost H v := by
  rw [combinedObjective_def]
  simp

/-- At weight `λ = 1`, `combinedObjective` reduces to `noiseCost` (`content_v2.tex`, line 601). -/
theorem combinedObjective_one {Q V : Type*} [Fintype Q] [Fintype V] [DecidableEq V] {N : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Fin N → CircuitLayer Q)
    (errQubit : V → ℝ) (errCX : V → V → ℝ) (errRatio : V → V → V → ℝ)
    (v : TAPVars Q V N) :
    combinedObjective H L errQubit errCX errRatio 1 v =
      noiseCost H L errQubit errCX errRatio v := by
  rw [combinedObjective_def]
  simp

/-- Nonnegativity of `noiseCost` when single-qubit errors, CX errors, and decision variables are
nonnegative. -/
theorem noiseCost_nonneg {Q V : Type*} [Fintype Q] [Fintype V] [DecidableEq V] {N : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Fin N → CircuitLayer Q)
    {errQubit : V → ℝ} {errCX : V → V → ℝ} (errRatio : V → V → V → ℝ)
    {v : TAPVars Q V N} (hq : ∀ i, 0 ≤ errQubit i) (hcx : ∀ i j, 0 ≤ errCX i j)
    (hw : ∀ t q i, 0 ≤ v.w t q i) (hz : ∀ t g i j, 0 ≤ v.z t g i j) :
    0 ≤ noiseCost H L errQubit errCX errRatio v := by
  rw [noiseCost_def]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hq i)
      (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun q _ => hw t q i)
  · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact mul_nonneg (hcx i j)
        (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun g _ => hz t g i j)
    · exact le_rfl
  · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact Finset.sum_nonneg fun k _ => mul_nonneg (crosstalkCost_nonneg errQubit errRatio i j k)
        (Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun t _ =>
          Finset.sum_nonneg fun g _ => mul_nonneg (hw t q k) (hz t g i j))
    · exact le_rfl

private theorem crosstalkTerm_single_lower_bound {Q V : Type*} [Fintype Q] [Fintype V]
    [DecidableEq V] {N : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj]
    (L : Fin N → CircuitLayer Q) (errQubit : V → ℝ) (errRatio : V → V → V → ℝ)
    (v : TAPVars Q V N) {i j u₀ : V} {q₀ : Q} {t : Fin N} {g₀ : Q × Q}
    (hij : H.Adj i j) (hu₀ : u₀ ∈ arcNeighborhood H i j) (hg₀ : g₀ ∈ L t)
    (hw_nonneg : ∀ (t' : Fin N) (q' : Q) (u : V), 0 ≤ v.w t' q' u)
    (hz_nonneg : ∀ (t' : Fin N) (g' : Q × Q) (a b : V), 0 ≤ v.z t' g' a b)
    (hw₀ : v.w t q₀ u₀ = 1) (hz₀ : v.z t g₀ i j = 1) :
    crosstalkCost errQubit errRatio i j u₀ ≤
      (if H.Adj i j then
        ∑ u ∈ arcNeighborhood H i j,
          crosstalkCost errQubit errRatio i j u *
            ∑ q : Q, ∑ t' : Fin N, ∑ g ∈ L t', v.w t' q u * v.z t' g i j
      else 0) := by
  rw [ite_eq_left_iff.mpr (fun h => absurd hij h)]
  have h1 :
      (1 : ℝ) ≤ ∑ g ∈ L t, v.w t q₀ u₀ * v.z t g i j := by
    calc
      (1 : ℝ) = v.w t q₀ u₀ * v.z t g₀ i j := by rw [hw₀, hz₀, mul_one]
      _ ≤ ∑ g ∈ L t, v.w t q₀ u₀ * v.z t g i j :=
        Finset.single_le_sum (f := fun g => v.w t q₀ u₀ * v.z t g i j)
          (fun g _ => mul_nonneg (hw_nonneg t q₀ u₀) (hz_nonneg t g i j)) hg₀
  have h2 :
      (1 : ℝ) ≤ ∑ t' : Fin N, ∑ g ∈ L t', v.w t' q₀ u₀ * v.z t' g i j :=
    le_trans h1
      (Finset.single_le_sum (f := fun t' => ∑ g ∈ L t', v.w t' q₀ u₀ * v.z t' g i j)
        (fun t' _ =>
          Finset.sum_nonneg fun g _ => mul_nonneg (hw_nonneg t' q₀ u₀) (hz_nonneg t' g i j))
        (Finset.mem_univ t))
  have htriple :
      (1 : ℝ) ≤ ∑ q : Q, ∑ t' : Fin N, ∑ g ∈ L t', v.w t' q u₀ * v.z t' g i j :=
    le_trans h2
      (Finset.single_le_sum
        (f := fun q => ∑ t' : Fin N, ∑ g ∈ L t', v.w t' q u₀ * v.z t' g i j)
        (fun q _ => Finset.sum_nonneg fun t' _ =>
          Finset.sum_nonneg fun g _ => mul_nonneg (hw_nonneg t' q u₀) (hz_nonneg t' g i j))
        (Finset.mem_univ q₀))
  calc
    crosstalkCost errQubit errRatio i j u₀
        = crosstalkCost errQubit errRatio i j u₀ * 1 := (mul_one _).symm
    _ ≤ crosstalkCost errQubit errRatio i j u₀ *
          ∑ q : Q, ∑ t' : Fin N, ∑ g ∈ L t', v.w t' q u₀ * v.z t' g i j :=
        mul_le_mul_of_nonneg_left htriple (crosstalkCost_nonneg errQubit errRatio i j u₀)
    _ ≤ ∑ u ∈ arcNeighborhood H i j,
          crosstalkCost errQubit errRatio i j u *
            ∑ q : Q, ∑ t' : Fin N, ∑ g ∈ L t', v.w t' q u * v.z t' g i j :=
        Finset.single_le_sum
          (f := fun u => crosstalkCost errQubit errRatio i j u *
            ∑ q : Q, ∑ t' : Fin N, ∑ g ∈ L t', v.w t' q u * v.z t' g i j)
          (fun u _ => mul_nonneg (crosstalkCost_nonneg errQubit errRatio i j u)
            (Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun t' _ =>
              Finset.sum_nonneg fun g _ => mul_nonneg (hw_nonneg t' q u) (hz_nonneg t' g i j)))
          hu₀

/-- Implicit CX-CX crosstalk penalty lower bound (`content_v2.tex`, lines 634–636): when two
gates `g₁, g₂ ∈ L t` are simultaneously executed along neighboring arcs `(i, j)` and `(k, l)`
with `k ∈ N(j)`, the CX-SQ crosstalk penalty term contributes at least
`E_{(i,j), k} + E_{(k,l), j}`. -/
theorem crosstalkPenalty_cx_cx_lower_bound {Q V : Type*} [Fintype Q] [Fintype V] [DecidableEq V]
    {N : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj] (L : Fin N → CircuitLayer Q)
    (errQubit : V → ℝ) (errRatio : V → V → V → ℝ) (v : TAPVars Q V N)
    {t : Fin N} {g₁ g₂ : Q × Q} {i j k l : V}
    (hij : H.Adj i j) (hkl : H.Adj k l) (hjk : H.Adj j k)
    (hki : k ≠ i) (hjl : j ≠ l) (hne : (i, j) ≠ (k, l))
    (hg₁ : g₁ ∈ L t) (hg₂ : g₂ ∈ L t)
    (hw_nonneg : ∀ (t' : Fin N) (q' : Q) (u : V), 0 ≤ v.w t' q' u)
    (hz_nonneg : ∀ (t' : Fin N) (g' : Q × Q) (a b : V), 0 ≤ v.z t' g' a b)
    (hz₁ : v.z t g₁ i j = 1) (hz₂ : v.z t g₂ k l = 1)
    (hw₂ : v.w t g₂.1 k = 1) (hw₁ : v.w t g₁.2 j = 1) :
    crosstalkCost errQubit errRatio i j k + crosstalkCost errQubit errRatio k l j ≤
      ∑ a : V, ∑ b : V,
        (if H.Adj a b then
          ∑ u ∈ arcNeighborhood H a b,
            crosstalkCost errQubit errRatio a b u *
              ∑ q : Q, ∑ t' : Fin N, ∑ g ∈ L t', v.w t' q u * v.z t' g a b
        else 0) := by
  have hk_mem : k ∈ arcNeighborhood H i j :=
    (mem_arcNeighborhood_iff H).mpr (Or.inr ⟨hjk, hki⟩)
  have hj_mem : j ∈ arcNeighborhood H k l :=
    (mem_arcNeighborhood_iff H).mpr (Or.inl ⟨H.symm.symm j k hjk, hjl⟩)
  have hb1 := crosstalkTerm_single_lower_bound H L errQubit errRatio v hij hk_mem hg₁
    hw_nonneg hz_nonneg hw₂ hz₁
  have hb2 := crosstalkTerm_single_lower_bound H L errQubit errRatio v hkl hj_mem hg₂
    hw_nonneg hz_nonneg hw₁ hz₂
  let term : V × V → ℝ := fun p =>
    if H.Adj p.1 p.2 then
      ∑ u ∈ arcNeighborhood H p.1 p.2,
        crosstalkCost errQubit errRatio p.1 p.2 u *
          ∑ q : Q, ∑ t' : Fin N, ∑ g ∈ L t', v.w t' q u * v.z t' g p.1 p.2
    else 0
  have hterm_nonneg : ∀ p : V × V, 0 ≤ term p := by
    intro p
    dsimp [term]
    split_ifs
    · exact Finset.sum_nonneg fun u _ =>
        mul_nonneg (crosstalkCost_nonneg errQubit errRatio p.1 p.2 u)
          (Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun t' _ =>
            Finset.sum_nonneg fun g _ => mul_nonneg (hw_nonneg t' q u) (hz_nonneg t' g p.1 p.2))
    · exact le_rfl
  have hpair : term (i, j) + term (k, l) ≤ ∑ p : V × V, term p := by
    have hsub : ∑ p ∈ ({(i, j), (k, l)} : Finset (V × V)), term p ≤ ∑ p : V × V, term p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hterm_nonneg p
    rwa [Finset.sum_pair hne] at hsub
  have hprod : ∑ p : V × V, term p = ∑ a : V, ∑ b : V, term (a, b) :=
    Fintype.sum_prod_type term
  rw [hprod] at hpair
  exact le_trans (add_le_add hb1 hb2) hpair

/-- Deduction of the implicit CX-CX crosstalk penalty lower bound directly from TAP feasibility
`IsTAPFeasible H L v` (`content_v2.tex`, line 636: `z^t_{(p,q),(i,j)} = z^t_{(r,s),(k,l)} = 1`
implies `w^t_{r,k} = w^t_{q,j} = 1`). -/
theorem crosstalkPenalty_cx_cx_lower_bound_of_tapFeasible {Q V : Type*} [Fintype Q] [Fintype V]
    [DecidableEq V] {N : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj] (L : Fin N → CircuitLayer Q)
    (errQubit : V → ℝ) (errRatio : V → V → V → ℝ) {v : TAPVars Q V N}
    (hfeas : IsTAPFeasible H L v) {t : Fin N} {g₁ g₂ : Q × Q} {i j k l : V}
    (hij : H.Adj i j) (hkl : H.Adj k l) (hjk : H.Adj j k)
    (hki : k ≠ i) (hjl : j ≠ l) (hne : (i, j) ≠ (k, l))
    (hg₁ : g₁ ∈ L t) (hg₂ : g₂ ∈ L t)
    (hz₁ : v.z t g₁ i j = 1) (hz₂ : v.z t g₂ k l = 1) :
    crosstalkCost errQubit errRatio i j k + crosstalkCost errQubit errRatio k l j ≤
      ∑ a : V, ∑ b : V,
        (if H.Adj a b then
          ∑ u ∈ arcNeighborhood H a b,
            crosstalkCost errQubit errRatio a b u *
              ∑ q : Q, ∑ t' : Fin N, ∑ g ∈ L t', v.w t' q u * v.z t' g a b
        else 0) := by
  rw [isTAPFeasible_iff] at hfeas
  have hzdef := hfeas.2.2.2.2.2.1
  have hbinw := hfeas.2.2.2.2.2.2.2.1
  have hbinz := hfeas.2.2.2.2.2.2.2.2.2
  have hw₁ : v.w t g₁.2 j = 1 := by
    have hprod := hzdef t g₁ i j hg₁ hij
    rw [hz₁] at hprod
    have h1 := hbinw t g₁.1 i
    have h2 := hbinw t g₁.2 j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] at hprod ⊢
  have hw₂ : v.w t g₂.1 k = 1 := by
    have hprod := hzdef t g₂ k l hg₂ hkl
    rw [hz₂] at hprod
    have h1 := hbinw t g₂.1 k
    have h2 := hbinw t g₂.2 l
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] at hprod ⊢
  exact crosstalkPenalty_cx_cx_lower_bound H L errQubit errRatio v hij hkl hjk hki hjl hne
    hg₁ hg₂ (fun t' q' u => binary_nonneg (hbinw t' q' u))
    (fun t' g' a b => binary_nonneg (hbinz t' g' a b)) hz₁ hz₂ hw₂ hw₁

end NoiseObjective

end Papers.arxiv_2401_06423
