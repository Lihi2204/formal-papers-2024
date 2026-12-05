module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Buzdalov, Pavel Martynov, Sergey
   Pankratov, Vitaly Aksenov, Stefan Schmid, "In the Search of Optimal Tree Networks: Hardness
   and Heuristics", arXiv:2403.03724, https://arxiv.org/abs/2403.03724. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2403_03724.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_03724.NP

/-!
# NP-Completeness of Optimal Linear Arrangement (`arXiv:2403.03724`)

The NP-hardness proof of OBT in Section 3 of `arXiv:2403.03724` reduces from the Simple Optimal
Linear Arrangement Problem (`OLA`, Problem 2, `main.tex:340-350`), citing Garey, Johnson, and
Stockmeyer (1976). To make the NP-completeness proof of `OBT` completely self-contained and
unconditional under standard Lean axioms, this module proves `OLA_npComplete` by a polynomial-time
many-one reduction from `Cslib.Complexity.SimpleMaxCut` (`SimpleMaxCut_npComplete`):

- Given `(G, k)` on `n` vertices and `m` edges with `2 ≤ n` and `1 ≤ k ≤ m`, form the graph `H` on
  `N = n + p` vertices (`p = n * k`) by adding `p` isolated vertices to `G`, and output its
  complement graph `Hᶜ` with target linear arrangement bound `N * (N^2 - 1) / 6 - (p + 1) * k`.
- Complement identity (`olaCost_add_compl`): `olaCost H φ + olaCost Hᶜ φ = N * (N^2 - 1) / 6`.
- Cut-sum identity (`olaCost_eq_sum_prefixCuts`): `olaCost H φ` equals the sum of the `N - 1`
  prefix cut sizes of `φ`.
- Consequently, `Hᶜ` has an arrangement of cost `≤ N * (N^2 - 1) / 6 - (p + 1) * k` iff `G` has a
  cut of size `≥ k`.

All declarations live in `namespace Papers.arxiv_2403_03724` and rely only on standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2403_03724

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Complete-Graph Cost, Complement Identity, and Prefix-Cut Decomposition -/

/-- Six times the complete-graph linear arrangement cost on `Fin N` equals `N * (N * N - 1)`. -/
theorem six_mul_sum_complete_dist (N : ℕ) :
    6 * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), (i.val - j.val)) = N * (N * N - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    have hcast :
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i.castSucc), (i.castSucc.val - j.val)) =
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), (i.val - j.val)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      symm
      refine Finset.sum_nbij Fin.castSucc
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj)
        (fun a _ b _ h => Fin.castSucc_inj.mp h)
        (fun j hj => by
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
          have hjlt : j.val < N := lt_trans hj i.isLt
          exact ⟨⟨j.val, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have hlast :
        2 * (∑ j ∈ Finset.univ.filter (· < Fin.last N), ((Fin.last N).val - j.val)) =
        N * (N + 1) := by
      have hfilt :
          (∑ j ∈ Finset.univ.filter (· < Fin.last N), ((Fin.last N).val - j.val)) =
          ∑ j : Fin N, (N - j.val) := by
        symm
        refine Finset.sum_nbij Fin.castSucc
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun a _ b _ h => Fin.castSucc_inj.mp h)
          (fun j hj => by
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
            exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hfilt]
      have hrev : (∑ j : Fin N, (N - j.val)) = ∑ j : Fin N, (j.val + 1) := by
        let revE : Fin N ≃ Fin N :=
          { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
        refine Fintype.sum_equiv revE _ _ fun j => ?_
        simp only [revE, Equiv.coe_fn_mk, Fin.val_rev]
        have := j.isLt
        omega
      rw [hrev, Fin.sum_univ_eq_sum_range (fun k => k + 1) N]
      clear hrev hfilt hcast ih
      induction N with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, mul_add, ihk]
        ring
    rw [hcast, ih]
    have hmul : 6 * (∑ j ∈ Finset.univ.filter (· < Fin.last N), ((Fin.last N).val - j.val)) =
        3 * (N * (N + 1)) := by omega
    rw [hmul]
    cases N with
    | zero => simp
    | succ m =>
      have h1 : (m + 1) * (m + 1) - 1 = m * m + 2 * m := by
        have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
        omega
      have h2 : (m + 1 + 1) * (m + 1 + 1) - 1 = m * m + 4 * m + 3 := by
        have : (m + 1 + 1) * (m + 1 + 1) = m * m + 4 * m + 3 + 1 := by ring
        omega
      rw [h1, h2]
      ring

/-- The complete-graph linear arrangement cost on `Fin N` equals `N * (N * N - 1) / 6`. -/
theorem sum_complete_dist_eq (N : ℕ) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), (i.val - j.val)) = N * (N * N - 1) / 6 := by
  have h := six_mul_sum_complete_dist N
  omega

/-- **Complement identity for OLA**: for any graph `H` on `Fin N` and any bijection `φ`,
`olaCost H φ + olaCost Hᶜ φ = N * (N * N - 1) / 6`. -/
theorem olaCost_add_compl {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (φ : Fin N ≃ Fin (Fintype.card (Fin N))) :
    olaCost H φ + olaCost Hᶜ φ = N * (N * N - 1) / 6 := by
  have hH := two_mul_olaCost H φ
  have hHc := two_mul_olaCost Hᶜ φ
  have hsum :
      2 * (olaCost H φ + olaCost Hᶜ φ) =
      ∑ u : Fin N, ∑ v : Fin N, Nat.dist (φ u).val (φ v).val := by
    rw [mul_add, hH, hHc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u = v
    · subst huv
      simp [Nat.dist_self]
    · by_cases hadj : H.Adj u v
      · have hnot : ¬Hᶜ.Adj u v := by simp [SimpleGraph.compl_adj, hadj]
        simp [hadj, hnot]
      · have hcomp : Hᶜ.Adj u v := by simp [SimpleGraph.compl_adj, huv, hadj]
        simp [hadj, hcomp]
  let φ0 : Fin N ≃ Fin N := φ.trans (finCongr (Fintype.card_fin N))
  have hreindex :
      (∑ u : Fin N, ∑ v : Fin N, Nat.dist (φ u).val (φ v).val) =
      ∑ i : Fin N, ∑ j : Fin N, Nat.dist i.val j.val := by
    refine Fintype.sum_equiv φ0 _ _ fun u => ?_
    exact Fintype.sum_equiv φ0 _ _ fun v => rfl
  have hdouble :
      (∑ i : Fin N, ∑ j : Fin N, Nat.dist i.val j.val) =
      2 * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), (i.val - j.val)) := by
    have hsplit : ∀ i : Fin N,
        (∑ j : Fin N, Nat.dist i.val j.val) =
        (∑ j ∈ Finset.univ.filter (· < i), (i.val - j.val)) +
        (∑ j ∈ Finset.univ.filter (i < ·), (j.val - i.val)) := by
      intro i
      have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2
        exact lt_asymm h1 h2
      have h1 : (∑ j ∈ Finset.univ.filter (· < i), (i.val - j.val)) =
          ∑ j ∈ Finset.univ.filter (· < i), Nat.dist i.val j.val :=
        Finset.sum_congr rfl fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt hj)]
      have h2 : (∑ j ∈ Finset.univ.filter (i < ·), (j.val - i.val)) =
          ∑ j ∈ Finset.univ.filter (i < ·), Nat.dist i.val j.val :=
        Finset.sum_congr rfl fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Nat.dist_eq_sub_of_le (le_of_lt hj)]
      rw [h1, h2, ← Finset.sum_union hdisj]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
      have hij : j = i := le_antisymm (not_lt.mp hj.2) (not_lt.mp hj.1)
      subst hij
      simp [Nat.dist_self]
    have hswap :
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), (j.val - i.val)) =
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), (i.val - j.val)) := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, hswap, two_mul]
  rw [hreindex, hdouble, sum_complete_dist_eq] at hsum
  omega

/-- **Prefix-cut decomposition of OLA**: the linear arrangement cost of `φ` on `H` equals the sum
over `t ∈ {0, ..., N - 2}` of the cut sizes `|E_H({x | φ(x) ≤ t}, {x | φ(x) > t})|`. -/
theorem olaCost_eq_sum_prefixCuts {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (φ : Fin N ≃ Fin (Fintype.card (Fin N))) :
    olaCost H φ =
      ∑ t ∈ Finset.range (N - 1),
        (H.interedges (Finset.univ.filter fun x => (φ x).val ≤ t)
          (Finset.univ.filter fun x => (φ x).val ≤ t)ᶜ).card := by
  have h1 := two_mul_olaCost H φ
  have hcut_eq : ∀ t ∈ Finset.range (N - 1),
      (H.interedges (Finset.univ.filter fun x => (φ x).val ≤ t)
        (Finset.univ.filter fun x => (φ x).val ≤ t)ᶜ).card =
      ∑ u : Fin N, ∑ v : Fin N,
        if H.Adj u v ∧ (φ u).val ≤ t ∧ t < (φ v).val then 1 else 0 := by
    intro t _
    rw [← Fintype.sum_prod_type', ← Finset.card_filter]
    congr 1
    ext ⟨u, v⟩
    simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl, Finset.mem_filter,
      Finset.mem_univ, true_and, not_le]
    tauto
  have hswap :
      (∑ t ∈ Finset.range (N - 1),
        (H.interedges (Finset.univ.filter fun x => (φ x).val ≤ t)
          (Finset.univ.filter fun x => (φ x).val ≤ t)ᶜ).card) =
      ∑ u : Fin N, ∑ v : Fin N,
        if H.Adj u v then (if (φ u).val < (φ v).val then (φ v).val - (φ u).val else 0) else 0 := by
    rw [Finset.sum_congr rfl hcut_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : H.Adj u v
    · rw [ite_eq_left hadj]
      have hcount :
          (∑ t ∈ Finset.range (N - 1),
            if H.Adj u v ∧ (φ u).val ≤ t ∧ t < (φ v).val then 1 else 0) =
          ((Finset.range (N - 1)).filter fun t => (φ u).val ≤ t ∧ t < (φ v).val).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [hadj]
      rw [hcount]
      by_cases hlt : (φ u).val < (φ v).val
      · rw [ite_eq_left hlt]
        have hIco :
            ((Finset.range (N - 1)).filter fun t => (φ u).val ≤ t ∧ t < (φ v).val) =
            Finset.Ico (φ u).val (φ v).val := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          have hvlt : (φ v).val < N := lt_of_lt_of_eq (φ v).isLt (Fintype.card_fin N)
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨by omega, h⟩
        rw [hIco, Nat.card_Ico]
      · rw [ite_eq_right hlt]
        have hemp :
            ((Finset.range (N - 1)).filter fun t => (φ u).val ≤ t ∧ t < (φ v).val) = ∅ := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
          omega
        rw [hemp, Finset.card_empty]
    · rw [ite_eq_right hadj]
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [hadj]
  have hdouble :
      2 * (∑ u : Fin N, ∑ v : Fin N,
        if H.Adj u v then (if (φ u).val < (φ v).val then (φ v).val - (φ u).val else 0) else 0) =
      ∑ u : Fin N, ∑ v : Fin N, if H.Adj u v then Nat.dist (φ u).val (φ v).val else 0 := by
    rw [two_mul]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : H.Adj u v
    · rw [ite_eq_left hadj, ite_eq_left hadj.symm, ite_eq_left hadj]
      rcases lt_trichotomy (φ u).val (φ v).val with hlt | heq | hgt
      · rw [ite_eq_left hlt, ite_eq_right (not_lt.mpr (le_of_lt hlt)), add_zero,
          Nat.dist_eq_sub_of_le (le_of_lt hlt)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, heq, Nat.dist_self]
      · rw [ite_eq_right (not_lt.mpr (le_of_lt hgt)), ite_eq_left hgt, zero_add,
          Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt hgt)]
    · have hnot : ¬H.Adj v u := fun h => hadj h.symm
      rw [ite_eq_right hadj, ite_eq_right hnot, ite_eq_right hadj, add_zero]
  rw [hswap]
  omega

/-! ### Reduction from SimpleMaxCut to OLA -/

/-- No cut of `G.induced` can have more crossing edges than `G.edges.length`. -/
theorem card_interedges_le_length_edges (G : Graph) (S : Finset {v // v ∈ G.vertices}) :
    (G.induced.interedges S Sᶜ).card ≤ G.edges.length := by
  classical
  have hex : ∀ p ∈ G.induced.interedges S Sᶜ,
      ∃ i : Fin G.edges.length,
        G.edges[i] = (p.1.val, p.2.val) ∨ G.edges[i] = (p.2.val, p.1.val) := by
    intro p hp
    simp only [SimpleGraph.mem_interedges_iff, Graph.induced_adj, Graph.toSimpleGraph_adj] at hp
    rcases hp.2.2.2 with h1 | h2
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp h1
      exact ⟨⟨i, hi⟩, Or.inl hget⟩
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp h2
      exact ⟨⟨i, hi⟩, Or.inr hget⟩
  choose f hf using hex
  have hinj : ∀ p₁ (hp₁ : p₁ ∈ G.induced.interedges S Sᶜ) p₂ (hp₂ : p₂ ∈ G.induced.interedges S Sᶜ),
      f p₁ hp₁ = f p₂ hp₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := hf p₁ hp₁
    have h2 := hf p₂ hp₂
    rw [heq] at h1
    have h1S : p₁.1 ∈ S ∧ p₁.2 ∉ S := by
      simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl] at hp₁
      exact ⟨hp₁.1, hp₁.2.1⟩
    have h2S : p₂.1 ∈ S ∧ p₂.2 ∉ S := by
      simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl] at hp₂
      exact ⟨hp₂.1, hp₂.2.1⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have hpair := h1.symm.trans h2
      rw [Prod.mk.injEq] at hpair
      exact Prod.ext (Subtype.ext hpair.1) (Subtype.ext hpair.2)
    · have hpair := h1.symm.trans h2
      rw [Prod.mk.injEq] at hpair
      have : p₁.1 = p₂.2 := Subtype.ext hpair.1
      exact absurd (this ▸ h1S.1) h2S.2
    · have hpair := h1.symm.trans h2
      rw [Prod.mk.injEq] at hpair
      have : p₁.2 = p₂.1 := Subtype.ext hpair.1
      exact absurd (this.symm ▸ h2S.1) h1S.2
    · have hpair := h1.symm.trans h2
      rw [Prod.mk.injEq] at hpair
      exact Prod.ext (Subtype.ext hpair.2) (Subtype.ext hpair.1)
  by_cases hemp : G.induced.interedges S Sᶜ = ∅
  · rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hpos : 0 < G.edges.length := lt_of_le_of_lt (Nat.zero_le _) (f p₀ hp₀).isLt
    calc (G.induced.interedges S Sᶜ).card
        ≤ Fintype.card (Fin G.edges.length) := by
          exact Finset.card_le_card_of_injOn
            (fun p => if hp : p ∈ G.induced.interedges S Sᶜ then f p hp else ⟨0, hpos⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun p₁ hp₁ p₂ hp₂ heq => by
              simp only [Finset.mem_coe] at hp₁ hp₂
              simp only [dite_eq_left hp₁, dite_eq_left hp₂] at heq
              exact hinj p₁ hp₁ p₂ hp₂ heq)
      _ = G.edges.length := Fintype.card_fin _

/-- The complement-graph edges on `{0, ..., N - 1}` for the `SimpleMaxCut → OLA` reduction:
vertices `0, ..., n - 1` correspond to `V = G.distinctVertices`, vertices `n, ..., N - 1` are
isolated in `H`, and `Hᶜ` connects every distinct pair `j < i < N` not joined by an edge of `G`. -/
private def padComplementEdges (G : Graph) (V : List ℕ) (n N : ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun i =>
    ((List.range i).filter fun j =>
      !(decide (i < n) && decide (j < n) && G.adjBool (V.getD i 0) (V.getD j 0))).map fun j =>
      (i, j)

/-- **Polynomial-time reduction from `SimpleMaxCut` to `OLA`**:
- `k = 0`: returns the empty graph with bound `0` (always in `OLA`).
- `k > m` or `n < 2`: returns `K_2` with bound `0` (never in `OLA`).
- Otherwise (`2 ≤ n`, `1 ≤ k ≤ m`): forms `Hᶜ` on `N = n + n * k` vertices with bound
  `N * (N * N - 1) / 6 - (n * k + 1) * k`. -/
def simpleMaxCutToOLA (x : SimpleMaxCutInstance) : OLAInstance :=
  let V := x.graph.distinctVertices
  let n := V.length
  let m := x.graph.edges.length
  let k' := min m x.bound
  if decide (x.bound = 0) then ⟨⟨[], []⟩, 0⟩
  else if decide (m < x.bound) || decide (n < 2) then ⟨⟨[0, 1], [(0, 1)]⟩, 0⟩
  else
    let p := n * k'
    let N := n + p
    ⟨⟨List.range N, padComplementEdges x.graph V n N⟩,
      N * (N * N - 1) / 6 - (p + 1) * k'⟩

/-- The trivial empty instance is in `OLA`. -/
private theorem empty_mem_OLA : (⟨⟨[], []⟩, 0⟩ : OLAInstance) ∈ OLA := by
  refine ⟨Fintype.equivFin _, ?_⟩
  have hemp : (Graph.induced ⟨[], []⟩).edgeFinset = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ u _ => exact absurd u.property List.not_mem_nil
  have hzero : olaCost (Graph.induced ⟨[], []⟩) (Fintype.equivFin _) = 0 :=
    olaCost_eq_zero_of_edgeFinset_empty _ hemp
  exact hzero.le

/-- `K_2` with bound `0` is not in `OLA`. -/
private theorem k2_zero_not_mem_OLA : (⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ : OLAInstance) ∉ OLA := by
  let G : Graph := ⟨[0, 1], [(0, 1)]⟩
  rintro ⟨φ, hφ⟩
  change olaCost G.induced φ ≤ 0 at hφ
  have h2 := two_mul_olaCost G.induced φ
  let v0 : {v // v ∈ G.vertices} := ⟨0, by simp [G]⟩
  let v1 : {v // v ∈ G.vertices} := ⟨1, by simp [G]⟩
  have hadj : G.induced.Adj v0 v1 := by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    exact ⟨by decide, Or.inl (by simp [G, v0, v1])⟩
  have hne : φ v0 ≠ φ v1 := fun h => (by decide : v0 ≠ v1) (φ.injective h)
  have hdist : 1 ≤ Nat.dist (φ v0).val (φ v1).val := by
    have hval : (φ v0).val ≠ (φ v1).val := fun h => hne (Fin.ext h)
    unfold Nat.dist
    omega
  have hle :
      (if G.induced.Adj v0 v1 then Nat.dist (φ v0).val (φ v1).val else 0) ≤
      ∑ u : {v // v ∈ G.vertices}, ∑ v : {v // v ∈ G.vertices},
        if G.induced.Adj u v then Nat.dist (φ u).val (φ v).val else 0 := by
    calc (if G.induced.Adj v0 v1 then Nat.dist (φ v0).val (φ v1).val else 0)
        ≤ ∑ v : {v // v ∈ G.vertices},
            if G.induced.Adj v0 v then Nat.dist (φ v0).val (φ v).val else 0 :=
          Finset.single_le_sum
            (f := fun v : {v // v ∈ G.vertices} =>
              if G.induced.Adj v0 v then Nat.dist (φ v0).val (φ v).val else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ v1)
      _ ≤ _ := Finset.single_le_sum
          (f := fun u : {v // v ∈ G.vertices} =>
            ∑ v : {v // v ∈ G.vertices},
              if G.induced.Adj u v then Nat.dist (φ u).val (φ v).val else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v0)
  rw [ite_eq_left hadj] at hle
  omega

/-- Key arithmetic lower bound ensuring `(p + 1) * k ≤ N * (N * N - 1) / 6` for `n ≥ 2, k ≥ 1`. -/
private theorem pad_bound_le_complete {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (n * k + 1) * k ≤ (n + n * k) * ((n + n * k) * (n + n * k) - 1) / 6 := by
  have hN : 4 ≤ n + n * k := by nlinarith
  have hsq : 1 ≤ (n + n * k) * (n + n * k) := by nlinarith
  suffices h6 : 6 * ((n * k + 1) * k) ≤ (n + n * k) * ((n + n * k) * (n + n * k) - 1) by omega
  have hmul : (n + n * k) * ((n + n * k) * (n + n * k) - 1) + (n + n * k) =
      (n + n * k) * (n + n * k) * (n + n * k) := by
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
    · ring
    · exact Nat.le_mul_of_pos_right _ hsq
  have hcub : 6 * ((n * k + 1) * k) + (n + n * k) ≤ (n + n * k) * (n + n * k) * (n + n * k) := by
    have hnn : 4 * n ≤ n * n * n := by nlinarith
    have h1 : (n + n * k) * (n + n * k) * (n + n * k) =
        n * n * n * (k * k * k + 3 * k * k + 3 * k + 1) := by ring
    rw [h1]
    have h2 : 4 * n * (k * k * k + 3 * k * k + 3 * k + 1) ≤
        n * n * n * (k * k * k + 3 * k * k + 3 * k + 1) :=
      Nat.mul_le_mul_right _ hnn
    nlinarith
  omega

/-- **Correctness of `simpleMaxCutToOLA`**: `simpleMaxCutToOLA x ∈ OLA ↔ x ∈ SimpleMaxCut`. -/
theorem simpleMaxCutToOLA_mem_iff (x : SimpleMaxCutInstance) :
    simpleMaxCutToOLA x ∈ OLA ↔ x ∈ SimpleMaxCut := by
  set V := x.graph.distinctVertices
  set n := V.length
  set m := x.graph.edges.length
  by_cases hk0 : x.bound = 0
  · simp only [simpleMaxCutToOLA, hk0, decide_true, ↓reduceIte]
    exact ⟨fun _ => ⟨∅, by rw [hk0]; exact Nat.zero_le _⟩, fun _ => empty_mem_OLA⟩
  by_cases hno : m < x.bound ∨ n < 2
  · have hcond : (decide (x.graph.edges.length < x.bound) ||
        decide (x.graph.distinctVertices.length < 2)) = true := by
      rcases hno with h | h <;> simp [h, m, n, V]
    simp only [simpleMaxCutToOLA, hk0, decide_false, Bool.false_eq_true, ↓reduceIte, hcond]
    refine ⟨fun h => absurd h k2_zero_not_mem_OLA, fun ⟨S, hS⟩ => ?_⟩
    rcases hno with hkm | hn2
    · have hle := card_interedges_le_length_edges x.graph S
      omega
    · have hcard : Fintype.card {v // v ∈ x.graph.vertices} = n := by
        rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
      have hsub : Subsingleton {v // v ∈ x.graph.vertices} :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hemp : x.graph.induced.interedges S Sᶜ = ∅ := by
        ext ⟨u, v⟩
        simp only [SimpleGraph.mem_interedges_iff, Finset.notMem_empty, iff_false]
        intro h
        rw [Subsingleton.elim u v] at h
        exact x.graph.induced.loopless.irrefl v h.2.2
      rw [hemp, Finset.card_empty] at hS
      omega
  · push Not at hno
    have hk_pos : 1 ≤ x.bound := by omega
    have hkm : x.bound ≤ m := hno.1
    have hn2 : 2 ≤ n := hno.2
    have hcond : (decide (m < x.bound) || decide (n < 2)) = false := by
      simp [not_lt.mpr hkm, not_lt.mpr hn2]
    have hmin : min m x.bound = x.bound := min_eq_right hkm
    let k := x.bound
    let p := n * k
    let N := n + p
    let Gfin : SimpleGraph (Fin n) := x.graph.induced.comap x.graph.vertexEquiv
    have hdecGfin : DecidableRel Gfin.Adj := fun i j =>
      inferInstanceAs
        (Decidable (x.graph.induced.Adj (x.graph.vertexEquiv i) (x.graph.vertexEquiv j)))
    let H : SimpleGraph (Fin N) :=
      { Adj := fun i j => ∃ (hi : i.val < n) (hj : j.val < n), Gfin.Adj ⟨i.val, hi⟩ ⟨j.val, hj⟩
        symm := ⟨fun _ _ ⟨hi, hj, hadj⟩ => ⟨hj, hi, hadj.symm⟩⟩
        loopless := ⟨fun i ⟨hi, _, hadj⟩ => Gfin.loopless.irrefl ⟨i.val, hi⟩ hadj⟩ }
    have hdecH : DecidableRel H.Adj := fun i j =>
      if hi : i.val < n then
        if hj : j.val < n then
          decidable_of_iff (Gfin.Adj ⟨i.val, hi⟩ ⟨j.val, hj⟩)
            ⟨fun h => ⟨hi, hj, h⟩, fun ⟨_, _, h⟩ => h⟩
        else isFalse fun ⟨_, hj', _⟩ => hj hj'
      else isFalse fun ⟨hi', _, _⟩ => hi hi'
    let outG : Graph := ⟨List.range N, padComplementEdges x.graph V n N⟩
    have hout_eq : simpleMaxCutToOLA x = ⟨outG, N * (N * N - 1) / 6 - (p + 1) * k⟩ := by
      simp only [simpleMaxCutToOLA, hk0, decide_false, Bool.false_eq_true, ↓reduceIte, hcond,
        hmin, k, p, N, outG, V, n, m]
    rw [hout_eq]
    -- Show `outG.induced ≃g Hᶜ`.
    let eV : Fin N ≃ {v // v ∈ outG.vertices} :=
      { toFun := fun i => ⟨i.val, List.mem_range.mpr i.isLt⟩
        invFun := fun v => ⟨v.val, List.mem_range.mp v.property⟩
        left_inv := fun i => Fin.ext rfl
        right_inv := fun v => Subtype.ext rfl }
    have hpad_adj : ∀ i j : Fin N, outG.induced.Adj (eV i) (eV j) ↔ Hᶜ.Adj i j := by
      intro i j
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj, SimpleGraph.compl_adj]
      have hne_iff : (eV i : ℕ) ≠ (eV j : ℕ) ↔ i ≠ j := by
        simp [eV, Fin.ext_iff]
      have hmem_pad : ∀ a b : Fin N, (a.val, b.val) ∈ padComplementEdges x.graph V n N ↔
          b.val < a.val ∧ ¬H.Adj a b := by
        intro a b
        simp only [padComplementEdges, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range, Prod.mk.injEq, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not, Graph.adjBool_eq_false_iff]
        constructor
        · rintro ⟨a', _, b', ⟨hb'lt, hnot⟩, rfl, rfl⟩
          refine ⟨hb'lt, fun ⟨ha, hb, hadj⟩ => ?_⟩
          rcases hnot with (ha' | hb') | hadj'
          · exact ha' ha
          · exact hb' hb
          · apply hadj'
            have h1 : (x.graph.vertexEquiv ⟨a.val, ha⟩ : ℕ) = V.getD a.val 0 :=
              x.graph.vertexEquiv_apply ⟨a.val, ha⟩
            have h2 : (x.graph.vertexEquiv ⟨b.val, hb⟩ : ℕ) = V.getD b.val 0 :=
              x.graph.vertexEquiv_apply ⟨b.val, hb⟩
            rw [← h1, ← h2]
            exact hadj
        · rintro ⟨hba, hnot⟩
          refine ⟨a.val, a.isLt, b.val, ⟨hba, ?_⟩, rfl, rfl⟩
          by_cases ha : a.val < n
          · by_cases hb : b.val < n
            · right
              intro hadj
              apply hnot
              refine ⟨ha, hb, ?_⟩
              have h1 : (x.graph.vertexEquiv ⟨a.val, ha⟩ : ℕ) = V.getD a.val 0 :=
                x.graph.vertexEquiv_apply ⟨a.val, ha⟩
              have h2 : (x.graph.vertexEquiv ⟨b.val, hb⟩ : ℕ) = V.getD b.val 0 :=
                x.graph.vertexEquiv_apply ⟨b.val, hb⟩
              change x.graph.toSimpleGraph.Adj (x.graph.vertexEquiv ⟨a.val, ha⟩ : ℕ)
                (x.graph.vertexEquiv ⟨b.val, hb⟩ : ℕ)
              rw [h1, h2]
              exact hadj
            · left; exact Or.inr hb
          · left; exact Or.inl ha
      rw [hne_iff]
      refine and_congr_right fun hne => ?_
      change (i.val, j.val) ∈ padComplementEdges x.graph V n N ∨
        (j.val, i.val) ∈ padComplementEdges x.graph V n N ↔ ¬H.Adj i j
      rw [hmem_pad i j, hmem_pad j i]
      have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩)
        · exact h
        · exact fun hadj => h hadj.symm
      · intro h
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · exact Or.inr ⟨hlt, fun hadj => h hadj.symm⟩
        · exact Or.inl ⟨hgt, h⟩
    let isoHc : Hᶜ ≃g outG.induced :=
      { toEquiv := eV
        map_rel_iff' := fun {i j} => hpad_adj i j }
    -- Translate OLA membership to `∃ φ : Fin N ≃ Fin (Fintype.card (Fin N)), olaCost Hᶜ φ ≤ bound`.
    have hola_iff :
        (⟨outG, N * (N * N - 1) / 6 - (p + 1) * k⟩ : OLAInstance) ∈ OLA ↔
        ∃ φ : Fin N ≃ Fin (Fintype.card (Fin N)),
          olaCost Hᶜ φ ≤ N * (N * N - 1) / 6 - (p + 1) * k := by
      constructor
      · rintro ⟨ψ, hψ⟩
        refine ⟨(isoHc.symm.toEquiv.symm.trans ψ).trans
          (finCongr (Fintype.card_congr isoHc.symm.toEquiv)), ?_⟩
        rw [olaCost_iso isoHc.symm ψ]
        exact hψ
      · rintro ⟨φ, hφ⟩
        refine ⟨(isoHc.toEquiv.symm.trans φ).trans
          (finCongr (Fintype.card_congr isoHc.toEquiv)), ?_⟩
        rw [olaCost_iso isoHc φ]
        exact hφ
    -- Translate `SimpleMaxCut` membership to `Gfin` on `Fin n`.
    have hcut_iff : x ∈ SimpleMaxCut ↔
        ∃ S : Finset (Fin n), k ≤ (Gfin.interedges S Sᶜ).card := by
      let isoG : Gfin ≃g x.graph.induced :=
        { toEquiv := x.graph.vertexEquiv
          map_rel_iff' := Iff.rfl }
      constructor
      · rintro ⟨T, hT⟩
        refine ⟨T.map isoG.toEquiv.symm.toEmbedding, ?_⟩
        have hcard_eq : (Gfin.interedges (T.map isoG.toEquiv.symm.toEmbedding)
            (T.map isoG.toEquiv.symm.toEmbedding)ᶜ).card =
            (x.graph.induced.interedges T Tᶜ).card := by
          refine Finset.card_bij (fun p _ => (isoG p.1, isoG p.2)) ?_ ?_ ?_
          · intro p hp
            simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl, Finset.mem_map,
              Equiv.toEmbedding_apply] at hp ⊢
            obtain ⟨u, hu, hu_eq⟩ := hp.1
            have hp1 : isoG p.1 = u := by
              change isoG.toEquiv p.1 = u
              rw [← hu_eq]; exact isoG.toEquiv.apply_symm_apply u
            refine ⟨hp1 ▸ hu, fun hmem => hp.2.1 ⟨isoG p.2, hmem, ?_⟩, hp.2.2⟩
            exact isoG.toEquiv.symm_apply_apply p.2
          · intro a _ b _ heq
            rw [Prod.mk.injEq] at heq
            exact Prod.ext (isoG.injective heq.1) (isoG.injective heq.2)
          · intro q hq
            simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl] at hq
            refine ⟨(isoG.symm q.1, isoG.symm q.2), ?_, by simp⟩
            simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl, Finset.mem_map,
              Equiv.toEmbedding_apply]
            refine ⟨⟨q.1, hq.1, rfl⟩, fun ⟨v, hv, hv_eq⟩ => ?_, ?_⟩
            · exact hq.2.1 ((isoG.symm.injective hv_eq) ▸ hv)
            · change x.graph.induced.Adj (isoG (isoG.symm q.1)) (isoG (isoG.symm q.2))
              simpa using hq.2.2
        rw [hcard_eq]
        exact hT
      · rintro ⟨S, hS⟩
        refine ⟨S.map isoG.toEquiv.toEmbedding, ?_⟩
        have hcard_eq : (x.graph.induced.interedges (S.map isoG.toEquiv.toEmbedding)
            (S.map isoG.toEquiv.toEmbedding)ᶜ).card =
            (Gfin.interedges S Sᶜ).card := by
          symm
          refine Finset.card_bij (fun p _ => (isoG p.1, isoG p.2)) ?_ ?_ ?_
          · intro p hp
            simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl, Finset.mem_map,
              Equiv.toEmbedding_apply] at hp ⊢
            exact ⟨⟨p.1, hp.1, rfl⟩, fun ⟨v, hv, hv_eq⟩ => hp.2.1 ((isoG.injective hv_eq) ▸ hv),
              hp.2.2⟩
          · intro a _ b _ heq
            rw [Prod.mk.injEq] at heq
            exact Prod.ext (isoG.injective heq.1) (isoG.injective heq.2)
          · intro q hq
            simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl, Finset.mem_map,
              Equiv.toEmbedding_apply] at hq
            obtain ⟨u, hu, hu_eq⟩ := hq.1
            refine ⟨(u, isoG.symm q.2), ?_, Prod.ext hu_eq (by simp)⟩
            simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl]
            refine ⟨hu, fun hmem => hq.2.1 ⟨isoG.symm q.2, hmem, by simp⟩, ?_⟩
            change x.graph.induced.Adj (isoG u) (isoG (isoG.symm q.2))
            have h1 : isoG u = q.1 := hu_eq
            rw [h1, isoG.apply_symm_apply]
            exact hq.2.2
        rw [hcard_eq]
        exact hS
    rw [hola_iff, hcut_iff]
    have hpad_le : (p + 1) * k ≤ N * (N * N - 1) / 6 := pad_bound_le_complete hn2 hk_pos
    constructor
    · -- Backward: `OLA ⇒ SimpleMaxCut`.
      rintro ⟨φ, hφ⟩
      have hH_ge : (p + 1) * k ≤ olaCost H φ := by
        have hcomp := olaCost_add_compl H φ
        omega
      by_contra hno_cut
      push Not at hno_cut
      have hcut_le : ∀ t ∈ Finset.range (N - 1),
          (H.interedges (Finset.univ.filter fun u => (φ u).val ≤ t)
            (Finset.univ.filter fun u => (φ u).val ≤ t)ᶜ).card ≤ k - 1 := by
        intro t _
        let S : Finset (Fin n) := Finset.univ.filter fun u => (φ ⟨u.val, by omega⟩).val ≤ t
        have hS_lt : (Gfin.interedges S Sᶜ).card < k := hno_cut S
        have hcard_le :
            (H.interedges (Finset.univ.filter fun u => (φ u).val ≤ t)
              (Finset.univ.filter fun u => (φ u).val ≤ t)ᶜ).card ≤
            (Gfin.interedges S Sᶜ).card := by
          refine Finset.card_le_card_of_injOn
            (fun q => if hq : q.1.val < n ∧ q.2.val < n then
              (⟨q.1.val, hq.1⟩, ⟨q.2.val, hq.2⟩) else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
          · intro q hq
            simp only [Finset.mem_coe, SimpleGraph.mem_interedges_iff, Finset.mem_compl,
              Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            obtain ⟨h1, h2, hq1, hq2, hadj⟩ := hq
            have hq12 : q.1.val < n ∧ q.2.val < n := ⟨hq1, hq2⟩
            simp only [dite_eq_left hq12, S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨h1, h2, hadj⟩
          · intro q₁ hq₁ q₂ hq₂ heq
            simp only [Finset.mem_coe, SimpleGraph.mem_interedges_iff] at hq₁ hq₂
            obtain ⟨h1a, h1b, _⟩ := hq₁.2.2
            obtain ⟨h2a, h2b, _⟩ := hq₂.2.2
            have h1ab : q₁.1.val < n ∧ q₁.2.val < n := ⟨h1a, h1b⟩
            have h2ab : q₂.1.val < n ∧ q₂.2.val < n := ⟨h2a, h2b⟩
            simp only [dite_eq_left h1ab, dite_eq_left h2ab, Prod.mk.injEq, Fin.ext_iff] at heq
            exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
        omega
      have hH_le : olaCost H φ ≤ (N - 1) * (k - 1) := by
        rw [olaCost_eq_sum_prefixCuts H φ]
        calc ∑ t ∈ Finset.range (N - 1),
              (H.interedges (Finset.univ.filter fun u => (φ u).val ≤ t)
                (Finset.univ.filter fun u => (φ u).val ≤ t)ᶜ).card
            ≤ ∑ _t ∈ Finset.range (N - 1), (k - 1) := Finset.sum_le_sum hcut_le
          _ = (N - 1) * (k - 1) := by simp
      have hcontra : (p + 1) * k ≤ (N - 1) * (k - 1) := le_trans hH_ge hH_le
      have hN_ge : 1 ≤ N := by omega
      -- Expand `(N - 1) * (k - 1) = (n + n * k - 1) * (k - 1) < (n * k + 1) * k`.
      have h1 : (N - 1) * (k - 1) + (N - 1) = (N - 1) * k := by
        rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
        exact Nat.le_mul_of_pos_right _ hk_pos
      have h2 : (N - 1) * k + k = N * k := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
        exact Nat.le_mul_of_pos_left _ hN_ge
      have h3 : N * k = p * k + p := by
        dsimp only [N, p]; ring
      have hN_eq : N = n + p := rfl
      have hN1 : N - 1 + 1 = N := by omega
      have hpk : (p + 1) * k = p * k + k := by ring
      omega
    · -- Forward: `SimpleMaxCut ⇒ OLA`.
      rintro ⟨S, hS⟩
      -- Place `S` in `[0, s)`, isolated `[n, N)` in `[s, s + p)`, and `Sᶜ` in `[s + p, N)`.
      let s := S.card
      have hs_le : s ≤ n := by
        simpa using Finset.card_le_univ S
      have hSc_card : Sᶜ.card = n - s := by
        rw [Finset.card_compl, Fintype.card_fin]
      let eS : S ≃ Fin s := Fintype.equivFinOfCardEq (by simp [s])
      let eSc : ↥(Sᶜ) ≃ Fin (n - s) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc_card])
      let φFun : Fin N → Fin N := fun u =>
        if hu : u.val < n then
          if hmem : (⟨u.val, hu⟩ : Fin n) ∈ S then
            ⟨(eS ⟨⟨u.val, hu⟩, hmem⟩).val, by have := (eS ⟨⟨u.val, hu⟩, hmem⟩).isLt; omega⟩
          else
            ⟨s + p + (eSc ⟨⟨u.val, hu⟩, Finset.mem_compl.mpr hmem⟩).val, by
              have := (eSc ⟨⟨u.val, hu⟩, Finset.mem_compl.mpr hmem⟩).isLt; omega⟩
        else
          ⟨s + (u.val - n), by omega⟩
      have hφ_inj : Function.Injective φFun := by
        intro u v heq
        have hval := congrArg Fin.val heq
        by_cases hu : u.val < n <;> by_cases hv : v.val < n
        · by_cases hmu : (⟨u.val, hu⟩ : Fin n) ∈ S <;>
            by_cases hmv : (⟨v.val, hv⟩ : Fin n) ∈ S
          · simp only [φFun, dite_eq_left hu, dite_eq_left hv, dite_eq_left hmu,
              dite_eq_left hmv] at hval
            have he := eS.injective (Fin.ext hval)
            exact Fin.ext (congrArg (fun z : S => z.val.val) he)
          · simp only [φFun, dite_eq_left hu, dite_eq_left hv, dite_eq_left hmu,
              dite_eq_right hmv] at hval
            have := (eS ⟨⟨u.val, hu⟩, hmu⟩).isLt
            omega
          · simp only [φFun, dite_eq_left hu, dite_eq_left hv, dite_eq_right hmu,
              dite_eq_left hmv] at hval
            have := (eS ⟨⟨v.val, hv⟩, hmv⟩).isLt
            omega
          · simp only [φFun, dite_eq_left hu, dite_eq_left hv, dite_eq_right hmu,
              dite_eq_right hmv] at hval
            have he := eSc.injective (Fin.ext (by omega :
              (eSc ⟨⟨u.val, hu⟩, Finset.mem_compl.mpr hmu⟩).val =
              (eSc ⟨⟨v.val, hv⟩, Finset.mem_compl.mpr hmv⟩).val))
            exact Fin.ext (congrArg (fun z : ↥(Sᶜ) => z.val.val) he)
        · by_cases hmu : (⟨u.val, hu⟩ : Fin n) ∈ S
          · simp only [φFun, dite_eq_left hu, dite_eq_right hv, dite_eq_left hmu] at hval
            have := (eS ⟨⟨u.val, hu⟩, hmu⟩).isLt
            omega
          · simp only [φFun, dite_eq_left hu, dite_eq_right hv, dite_eq_right hmu] at hval
            omega
        · by_cases hmv : (⟨v.val, hv⟩ : Fin n) ∈ S
          · simp only [φFun, dite_eq_right hu, dite_eq_left hv, dite_eq_left hmv] at hval
            have := (eS ⟨⟨v.val, hv⟩, hmv⟩).isLt
            omega
          · simp only [φFun, dite_eq_right hu, dite_eq_left hv, dite_eq_right hmv] at hval
            omega
        · simp only [φFun, dite_eq_right hu, dite_eq_right hv] at hval
          exact Fin.ext (by omega)
      let φ0 : Fin N ≃ Fin N := Equiv.ofBijective φFun
        ((Finite.injective_iff_bijective).mp hφ_inj)
      let φ : Fin N ≃ Fin (Fintype.card (Fin N)) := φ0.trans (finCongr (Fintype.card_fin N).symm)
      refine ⟨φ, ?_⟩
      have hcomp := olaCost_add_compl H φ
      suffices hH_ge : (p + 1) * k ≤ olaCost H φ by omega
      have hφ_S : ∀ u : Fin n, u ∈ S → (φ ⟨u.val, by omega⟩).val < s := by
        intro u hu
        simp only [φ, φ0, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Equiv.ofBijective_apply,
          φFun, dite_eq_left u.isLt, dite_eq_left hu]
        exact (eS ⟨u, hu⟩).isLt
      have hφ_Sc : ∀ v : Fin n, v ∉ S → s + p ≤ (φ ⟨v.val, by omega⟩).val := by
        intro v hv
        simp only [φ, φ0, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Equiv.ofBijective_apply,
          φFun, dite_eq_left v.isLt, dite_eq_right hv]
        omega
      -- Every cut edge contributes at least `p + 1` in both directions `(u, v)` and `(v, u)`.
      have h2 := two_mul_olaCost H φ
      have hcut_lb :
          2 * ((Gfin.interedges S Sᶜ).card * (p + 1)) ≤
          ∑ u : Fin N, ∑ v : Fin N, if H.Adj u v then Nat.dist (φ u).val (φ v).val else 0 := by
        let f1 : Fin n × Fin n → Fin N × Fin N :=
          fun q => (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩)
        let f2 : Fin n × Fin n → Fin N × Fin N :=
          fun q => (⟨q.2.val, by omega⟩, ⟨q.1.val, by omega⟩)
        let A1 : Finset (Fin N × Fin N) := (Gfin.interedges S Sᶜ).image f1
        let A2 : Finset (Fin N × Fin N) := (Gfin.interedges S Sᶜ).image f2
        have hdisj : Disjoint A1 A2 := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp hz1
          obtain ⟨q2, hq2, hfeq⟩ := Finset.mem_image.mp hz2
          simp only [f1, f2, Prod.mk.injEq, Fin.ext_iff] at hfeq
          rw [SimpleGraph.mem_interedges_iff] at hq1 hq2
          have hq1_1 : q1.1 ∈ S := hq1.1
          have hq2_2 : q2.2 ∉ S := Finset.mem_compl.mp hq2.2.1
          have : q1.1 = q2.2 := Fin.ext hfeq.1.symm
          exact hq2_2 (this ▸ hq1_1)
        have hcard1 : A1.card = (Gfin.interedges S Sᶜ).card :=
          Finset.card_image_of_injective _ fun a b h => by
            simp only [f1, Prod.mk.injEq, Fin.ext_iff] at h
            exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
        have hcard2 : A2.card = (Gfin.interedges S Sᶜ).card :=
          Finset.card_image_of_injective _ fun a b h => by
            simp only [f2, Prod.mk.injEq, Fin.ext_iff] at h
            exact Prod.ext (Fin.ext h.2) (Fin.ext h.1)
        have hterm1 : ∀ z ∈ A1, p + 1 ≤
            if H.Adj z.1 z.2 then Nat.dist (φ z.1).val (φ z.2).val else 0 := by
          intro z hz
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
          simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl] at hq
          have hadj : H.Adj (f1 q).1 (f1 q).2 := ⟨q.1.isLt, q.2.isLt, hq.2.2⟩
          rw [ite_eq_left hadj]
          have h1 := hφ_S q.1 hq.1
          have h2 := hφ_Sc q.2 hq.2.1
          dsimp only [f1]
          unfold Nat.dist
          omega
        have hterm2 : ∀ z ∈ A2, p + 1 ≤
            if H.Adj z.1 z.2 then Nat.dist (φ z.1).val (φ z.2).val else 0 := by
          intro z hz
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
          simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl] at hq
          have hadj : H.Adj (f2 q).1 (f2 q).2 := ⟨q.2.isLt, q.1.isLt, hq.2.2.symm⟩
          rw [ite_eq_left hadj]
          have h1 := hφ_S q.1 hq.1
          have h2 := hφ_Sc q.2 hq.2.1
          dsimp only [f2]
          unfold Nat.dist
          omega
        calc 2 * ((Gfin.interedges S Sᶜ).card * (p + 1))
            = (A1 ∪ A2).card * (p + 1) := by
              rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2]; ring
          _ = ∑ _z ∈ A1 ∪ A2, (p + 1) := by simp
          _ ≤ ∑ z ∈ A1 ∪ A2, if H.Adj z.1 z.2 then Nat.dist (φ z.1).val (φ z.2).val else 0 :=
              Finset.sum_le_sum fun z hz => by
                rcases Finset.mem_union.mp hz with h | h
                · exact hterm1 z h
                · exact hterm2 z h
          _ ≤ ∑ z : Fin N × Fin N, if H.Adj z.1 z.2 then Nat.dist (φ z.1).val (φ z.2).val else 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = ∑ u : Fin N, ∑ v : Fin N,
                if H.Adj u v then Nat.dist (φ u).val (φ v).val else 0 :=
              Fintype.sum_prod_type _
      have hmul_le : (p + 1) * k ≤ (Gfin.interedges S Sᶜ).card * (p + 1) := by
        rw [mul_comm]
        exact Nat.mul_le_mul_right (p + 1) hS
      omega

/-- Helper: `N ↦ N * (N * N - 1) / 6` is computable in polynomial time on binary `encNat`. -/
private theorem computableInPolyTime_completeCost :
    ComputableInPolyTime (fun N : ℕ => N * (N * N - 1) / 6) encNat encNat := by
  have hid : ComputableInPolyTime (fun N : ℕ => N) encNat encNat := by fun_prop
  have hsq : ComputableInPolyTime (fun N : ℕ => N * N) encNat encNat :=
    binary_mul.comp (hid.prod hid)
  have hnum : ComputableInPolyTime (fun N : ℕ => N * (N * N - 1)) encNat encNat :=
    binary_mul.comp (hid.prod (binary_sub' hsq (const 1)))
  exact binary_div' hnum (const 6)

/-- Helper: `padComplementEdges` on `(x, N)` is computable in polynomial time. -/
private theorem computableInPolyTime_padComplementEdges
    {fN : SimpleMaxCutInstance → ℕ}
    (hfN : ComputableInPolyTime fN encSimpleMaxCut encUnary) :
    ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        padComplementEdges x.graph x.graph.distinctVertices x.graph.distinctVertices.length (fN x))
      encSimpleMaxCut (encList (encPair encNat encNat)) := by
  let enc0 := encSimpleMaxCut
  let enc1 := encPair enc0 encUnary
  let enc2 := encPair enc1 encUnary
  have hG : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph) enc0 encGraph := by
    fun_prop
  have hV : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices)
      enc0 (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices.length)
      enc0 encUnary := (length_list encNat).comp hV
  unfold padComplementEdges
  refine flatMapWithInput (range.comp hfN) ?_
  have hfilt : ComputableInPolyTime
      (fun r : SimpleMaxCutInstance × ℕ =>
        (List.range r.2).filter fun j =>
          !(decide (r.2 < r.1.graph.distinctVertices.length) &&
            decide (j < r.1.graph.distinctVertices.length) &&
            r.1.graph.adjBool (r.1.graph.distinctVertices.getD r.2 0)
              (r.1.graph.distinctVertices.getD j 0)))
      enc1 (encList encUnary) := by
    refine filterWithInput (range.comp (snd enc0 encUnary)) ?_
    have hx2 : ComputableInPolyTime (fun s : (SimpleMaxCutInstance × ℕ) × ℕ => s.1.1) enc2 enc0 :=
      (fst enc0 encUnary).comp (fst enc1 encUnary)
    have hi2 : ComputableInPolyTime (fun s : (SimpleMaxCutInstance × ℕ) × ℕ => s.1.2)
        enc2 encUnary := (snd enc0 encUnary).comp (fst enc1 encUnary)
    have hj2 : ComputableInPolyTime (fun s : (SimpleMaxCutInstance × ℕ) × ℕ => s.2)
        enc2 encUnary := snd enc1 encUnary
    have hn2 := hn.comp hx2
    have hV2 := hV.comp hx2
    have hG2 := hG.comp hx2
    have hVi : ComputableInPolyTime
        (fun s : (SimpleMaxCutInstance × ℕ) × ℕ => s.1.1.graph.distinctVertices.getD s.1.2 0)
        enc2 encNat := (listGetD 0).comp (hV2.prod hi2)
    have hVj : ComputableInPolyTime
        (fun s : (SimpleMaxCutInstance × ℕ) × ℕ => s.1.1.graph.distinctVertices.getD s.2 0)
        enc2 encNat := (listGetD 0).comp (hV2.prod hj2)
    have hadj := Graph.computableInPolyTime_adjBool_comp hG2 hVi hVj
    exact bool_not.comp
      (bool_and' (bool_and' (unary_lt.comp (hi2.prod hn2)) (unary_lt.comp (hj2.prod hn2))) hadj)
  refine mapWithInput hfilt ?_
  have hi : ComputableInPolyTime (fun s : (SimpleMaxCutInstance × ℕ) × ℕ => s.1.2) enc2 encNat :=
    unary_to_binary.comp ((snd enc0 encUnary).comp (fst enc1 encUnary))
  have hj : ComputableInPolyTime (fun s : (SimpleMaxCutInstance × ℕ) × ℕ => s.2) enc2 encNat :=
    unary_to_binary.comp (snd enc1 encUnary)
  exact hi.prod hj

/-- `simpleMaxCutToOLA` is computable in polynomial time. -/
theorem computableInPolyTime_simpleMaxCutToOLA :
    ComputableInPolyTime simpleMaxCutToOLA encSimpleMaxCut encOLA := by
  have hV : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices)
      encSimpleMaxCut (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := (length_list encNat).comp hV
  have hm : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.edges.length)
      encSimpleMaxCut encUnary :=
    (length_list (encPair encNat encNat)).comp (by fun_prop)
  have hb : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.bound)
      encSimpleMaxCut encNat := by fun_prop
  have hk' : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance => min x.graph.edges.length x.bound)
      encSimpleMaxCut encUnary :=
    binary_min_unary' hm hb
  have hp : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        x.graph.distinctVertices.length * min x.graph.edges.length x.bound)
      encSimpleMaxCut encUnary :=
    unary_mul.comp (hn.prod hk')
  have hN : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        x.graph.distinctVertices.length +
          x.graph.distinctVertices.length * min x.graph.edges.length x.bound)
      encSimpleMaxCut encUnary :=
    unary_add.comp (hn.prod hp)
  have hverts : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        List.range (x.graph.distinctVertices.length +
          x.graph.distinctVertices.length * min x.graph.edges.length x.bound))
      encSimpleMaxCut (encList encNat) := by
    simpa only [List.map_id', Function.comp_def] using
      mapWithInput (f := fun _ i => i) (range.comp hN) (unary_to_binary.comp (snd _ _))
  have hedges := computableInPolyTime_padComplementEdges hN
  have hdiv : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let N := x.graph.distinctVertices.length +
          x.graph.distinctVertices.length * min x.graph.edges.length x.bound
        N * (N * N - 1) / 6)
      encSimpleMaxCut encNat :=
    computableInPolyTime_completeCost.comp (unary_to_binary.comp hN)
  have hsub : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        (x.graph.distinctVertices.length * min x.graph.edges.length x.bound + 1) *
          min x.graph.edges.length x.bound)
      encSimpleMaxCut encNat :=
    binary_mul.comp ((binary_add' (unary_to_binary.comp hp) (const 1)).prod
      (unary_to_binary.comp hk'))
  have hbound : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let p := x.graph.distinctVertices.length * min x.graph.edges.length x.bound
        let N := x.graph.distinctVertices.length + p
        N * (N * N - 1) / 6 - (p + 1) * min x.graph.edges.length x.bound)
      encSimpleMaxCut encNat :=
    binary_sub' hdiv hsub
  have hmain : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let V := x.graph.distinctVertices
        let n := V.length
        let k' := min x.graph.edges.length x.bound
        let p := n * k'
        let N := n + p
        (⟨⟨List.range N, padComplementEdges x.graph V n N⟩,
          N * (N * N - 1) / 6 - (p + 1) * k'⟩ : OLAInstance))
      encSimpleMaxCut encOLA :=
    encOLA_mk_polyTime (encGraph_mk_polyTime hverts hedges) hbound
  have hc1 : ComputableInPolyTime (fun x : SimpleMaxCutInstance => decide (x.bound = 0))
      encSimpleMaxCut encBool := decide_eq' hb (const 0)
  have hc2 : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        decide (x.graph.edges.length < x.bound) || decide (x.graph.distinctVertices.length < 2))
      encSimpleMaxCut encBool :=
    bool_or' (binary_lt' (unary_to_binary.comp hm) hb) (unary_lt.comp (hn.prod (const 2)))
  unfold simpleMaxCutToOLA
  exact ComputableInPolyTime.ite hc1 (const (⟨⟨[], []⟩, 0⟩ : OLAInstance))
    (ComputableInPolyTime.ite hc2 (const (⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ : OLAInstance)) hmain)

/-- `SimpleMaxCut` reduces to `OLA` in polynomial time. -/
theorem polyTimeReducible_SimpleMaxCut_OLA :
    PolyTimeReducible encSimpleMaxCut encOLA SimpleMaxCut OLA :=
  ⟨simpleMaxCutToOLA, computableInPolyTime_simpleMaxCutToOLA,
    fun x => (simpleMaxCutToOLA_mem_iff x).symm⟩

/-- **OLA is NP-hard** (Garey–Johnson–Stockmeyer 1976, via `SimpleMaxCut`). -/
theorem OLA_npHard : NPHard encOLA OLA :=
  SimpleMaxCut_npHard.trans polyTimeReducible_SimpleMaxCut_OLA

/-- **OLA is NP-complete** (Problem 2, `main.tex:338-350`). -/
theorem OLA_npComplete : NPComplete encOLA OLA :=
  ⟨OLA_mem_NP, OLA_npHard⟩

end Papers.arxiv_2403_03724
