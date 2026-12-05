module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Alexis de Colnet, Friedrich
   Slivovsky, Stefan Szeider, "Hardness of Random Reordered Encodings of Parity for Resolution
   and CDCL", arXiv:2402.00542, https://arxiv.org/abs/2402.00542. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2402_00542.ParityFormulas
public import Papers.arxiv_2402_00542.TseitinTreewidth
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Graph Model and Resolution Lower Bounds for Reordered Parity (`rPar`)

This module formalizes Section *The Graph Model and Lower Bounds — Lower Bounds for Reordered
Parity* (lines 557–706 of `arXiv:2402.00542`), completely unconditionally under standard Lean
axioms:

* **Graph models `G_σ` and `G^*_σ`**: `graphG` and `graphGStar`.
* **Lemma `\label{lemma:tw_after_contraction}` (lines 648–666)**:
  `graphGStar_treewidth_le_graphG` (`tw(G^*_σ) ≤ tw(G_σ)`), the sharp upper bound
  `graphG_treewidth_le_two_mul_add_one` (`tw(G_σ) ≤ 2 * tw(G^*_σ) + 1`), and
  `lemma_tw_after_contraction_literal_counterexample` documenting the off-by-one discrepancy in the
  paper's literal bound `tw(G_σ) ≤ 2 * tw(G^*_σ)` at `n = 1`.
* **Four-edge contraction lemma (lines 670–675)**:
  `graphG_treewidth_le_rParEnds_add_four` (`tw(G_σ) ≤ tw(rParEnds n hn σ) + 4`).
* **Lemma `\label{lemma:expander_whp}` (lines 679–698)**:
  `lemma_expander_whp_bound` (explicit exponential tail `≤ 4 * exp (-n / 10)` for `n ≥ 1024`) and
  `lemma_expander_whp` (`Pr_σ[tw(G_σ) < α n] → 0`).
* **Theorem 1 / `\label{theorem:hard_formulas}` (lines 234–240, 704–706)**:
  `theorem_hard_formulas` (w.h.p. over uniform `σ ∈ S_n`, every resolution refutation of
  `rPar n σ` has length at least `2 ^ (α * n)`).
-/

public section

namespace Papers.arxiv_2402_00542

open Cslib Cslib.Logic.PL Finset Filter Topology

/-! ### Helper for Surjective Graph Quotients -/

/-- For any surjective map `f : V → W` between finite types, the sum of fiber excesses
`∑ w, (#(f⁻¹ {w}) - 1)` equals `Fintype.card V - Fintype.card W`. -/
theorem sum_fiber_sub_one_of_surjective {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (f : V → W) (hsurj : Function.Surjective f) :
    ∑ w : W, (#(Finset.univ.filter fun v : V => f v = w) - 1) =
      Fintype.card V - Fintype.card W := by
  have hpos : ∀ w : W, 1 ≤ #(Finset.univ.filter fun v : V => f v = w) := fun w => by
    obtain ⟨v, hv⟩ := hsurj w
    exact Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
  have hsum : ∑ w : W, #(Finset.univ.filter fun v : V => f v = w) = Fintype.card V := by
    simpa only [Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
        (t := (Finset.univ : Finset W)) (f := f) fun _ _ => Finset.mem_univ _).symm
  have hadd : (∑ w : W, (#(Finset.univ.filter fun v : V => f v = w) - 1)) + Fintype.card W =
      Fintype.card V := by
    calc (∑ w : W, (#(Finset.univ.filter fun v : V => f v = w) - 1)) + Fintype.card W
        = ∑ w : W, ((#(Finset.univ.filter fun v : V => f v = w) - 1) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ = ∑ w : W, #(Finset.univ.filter fun v : V => f v = w) :=
          Finset.sum_congr rfl fun w _ => Nat.sub_add_cancel (hpos w)
      _ = Fintype.card V := hsum
  omega

/-! ### Graph Models `G_σ` and `G^*_σ` -/

section GraphModels

/-- Path adjacency on `Fin n`: `i` and `j` are consecutive indices. -/
def pathAdj {n : ℕ} (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- Characterization of `pathAdj`. -/
theorem pathAdj_iff {n : ℕ} {i j : Fin n} :
    pathAdj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by rfl

/-- `pathAdj` is symmetric. -/
theorem pathAdj_symm {n : ℕ} {i j : Fin n} (h : pathAdj i j) : pathAdj j i := h.symm

/-- `pathAdj` is irreflexive. -/
theorem pathAdj_irrefl {n : ℕ} (i : Fin n) : ¬ pathAdj i i := by
  intro h; rcases pathAdj_iff.1 h with h | h <;> omega

/-- Graph `G_σ` (Section *Lower Bounds for Reordered Parity*, lines 558–624): two `n`-vertex paths
`Sum.inl 0 — … — Sum.inl (n - 1)` and `Sum.inr 0 — … — Sum.inr (n - 1)` joined by the perfect
matching `(Sum.inl i, Sum.inr (σ.symm i))` (equivalently `(Sum.inl (σ j), Sum.inr j)`). -/
def graphG (n : ℕ) (σ : Equiv.Perm (Fin n)) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => pathAdj i j
    | Sum.inr i, Sum.inr j => pathAdj i j
    | Sum.inl i, Sum.inr j => σ j = i
    | Sum.inr j, Sum.inl i => σ j = i
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp only [pathAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun u h => by
    cases u <;> simp only [pathAdj] at h <;> omega⟩

/-- Adjacency characterization of `graphG` on left-path vertices. -/
theorem graphG_adj_inl_inl {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j : Fin n} :
    (graphG n σ).Adj (Sum.inl i) (Sum.inl j) ↔ pathAdj i j := by rfl

/-- Adjacency characterization of `graphG` on right-path vertices. -/
theorem graphG_adj_inr_inr {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j : Fin n} :
    (graphG n σ).Adj (Sum.inr i) (Sum.inr j) ↔ pathAdj i j := by rfl

/-- Adjacency characterization of `graphG` across the matching (left to right). -/
theorem graphG_adj_inl_inr {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j : Fin n} :
    (graphG n σ).Adj (Sum.inl i) (Sum.inr j) ↔ σ j = i := by rfl

/-- Adjacency characterization of `graphG` across the matching (right to left). -/
theorem graphG_adj_inr_inl {n : ℕ} {σ : Equiv.Perm (Fin n)} {j i : Fin n} :
    (graphG n σ).Adj (Sum.inr j) (Sum.inl i) ↔ σ j = i := by rfl

/-- Contracted graph `G^*_σ` (Section *Lower Bounds for Reordered Parity*, lines 625–643):
superposition of the identity path `0 — 1 — … — (n - 1)` and the permuted path
`σ 0 — σ 1 — … — σ (n - 1)` on vertex set `Fin n`. -/
def graphGStar (n : ℕ) (σ : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := pathAdj u v ∨ pathAdj (σ.symm u) (σ.symm v)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
  loopless := ⟨fun u h => by
    rcases h with (h | h) | (h | h) <;> omega⟩

/-- Adjacency characterization of `graphGStar`. -/
theorem graphGStar_adj_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {u v : Fin n} :
    (graphGStar n σ).Adj u v ↔ pathAdj u v ∨ pathAdj (σ.symm u) (σ.symm v) := Iff.rfl

/-- **Lemma (`\label{lemma:tw_after_contraction}`, lower bound, lines 648–650)**:
`G^*_σ` is a minor of `G_σ` (obtained by contracting each matching edge `(σ j, j')`), hence
`tw(G^*_σ) ≤ tw(G_σ)`. -/
theorem graphGStar_treewidth_le_graphG (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (graphGStar n σ).treewidth ≤ (graphG n σ).treewidth := by
  classical
  refine treewidth_le_of_minorModel
    { branch := fun i => {Sum.inl i, Sum.inr (σ.symm i)}
      nonempty := fun i => ⟨Sum.inl i, by simp⟩
      disjoint := fun i j hij => by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
        · exact hij (Sum.inl.inj h)
        · exact absurd h (by simp)
        · exact absurd h (by simp)
        · exact hij (σ.symm.injective (Sum.inr.inj h))
      preconnected := fun i => by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hadj : (graphG n σ).Adj (Sum.inl i) (Sum.inr (σ.symm i)) := by
          simp [graphG]
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact .refl _
        · exact SimpleGraph.Adj.reachable (G := (graphG n σ).induce _) hadj
        · exact SimpleGraph.Adj.reachable (G := (graphG n σ).induce _) hadj.symm
        · exact .refl _
      adj_witness := fun u v huv => by
        rcases huv with h1 | h2
        · exact ⟨Sum.inl u, by simp, Sum.inl v, by simp, h1⟩
        · exact ⟨Sum.inr (σ.symm u), by simp, Sum.inr (σ.symm v), by simp, h2⟩ }

/-- **Lemma (`\label{lemma:tw_after_contraction}`, repaired upper bound, lines 648–666)**:
duplicating every vertex in a tree decomposition of `G^*_σ` multiplies bag sizes by `2`, yielding
`tw(G_σ) ≤ 2 * tw(G^*_σ) + 1`. -/
theorem graphG_treewidth_le_two_mul_add_one (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (graphG n σ).treewidth ≤ 2 * (graphGStar n σ).treewidth + 1 := by
  let f : Fin n ⊕ Fin n → Fin n := Sum.elim id σ
  refine treewidth_le_two_mul_add_one_of_two_to_one (G := graphG n σ) (H := graphGStar n σ) f ?_ ?_
  · intro u v huv
    cases u with
    | inl i =>
      cases v with
      | inl j => exact Or.inr (Or.inl huv)
      | inr j => exact Or.inl (Eq.symm huv)
    | inr i =>
      cases v with
      | inl j => exact Or.inl huv
      | inr j =>
        refine Or.inr (Or.inr ?_)
        simpa [f, graphG] using huv
  · intro w
    have hsub : (Finset.univ.filter fun v : Fin n ⊕ Fin n => f v = w) ⊆
        {Sum.inl w, Sum.inr (σ.symm w)} := by
      intro v hv
      have hfw : f v = w := (Finset.mem_filter.1 hv).2
      cases v with
      | inl i =>
        have hi : i = w := hfw
        simp [hi]
      | inr j =>
        have hj : j = σ.symm w := σ.eq_symm_apply.2 hfw
        simp [hj]
    exact (Finset.card_le_card hsub).trans (by
      simp)

/-- **Discrepancy witness for Lemma `\label{lemma:tw_after_contraction}` (lines 648–666)**:
the paper literally claims `tw(G_σ) ≤ 2 * tw(G^*_σ)` (`(1/2) tw(G_σ) ≤ tw(G^*_σ)`), omitting the
`+ 1` from subtracting `1` in the definition of treewidth. At `n = 1` and `σ = 1`, `G_σ` is a
single edge (`tw = 1`) while `G^*_σ` is a single isolated vertex (`tw = 0`), violating
`tw(G_σ) ≤ 2 * tw(G^*_σ)`. -/
theorem lemma_tw_after_contraction_literal_counterexample :
    (graphG 1 1).treewidth = 1 ∧ (graphGStar 1 1).treewidth = 0 := by
  have hstar_bot : graphGStar 1 1 = ⊥ := by
    ext u v
    fin_cases u; fin_cases v
    simp [graphGStar, pathAdj]
  have hstar_tw : (graphGStar 1 1).treewidth = 0 :=
    SimpleGraph.treewidth_eq_zero_iff.2 hstar_bot
  have hG_ne_bot : graphG 1 1 ≠ ⊥ := by
    intro h
    have hadj : (graphG 1 1).Adj (Sum.inl 0) (Sum.inr 0) := by simp [graphG]
    rw [h] at hadj
    exact hadj
  have hG_pos : 1 ≤ (graphG 1 1).treewidth := by
    have hne : (graphG 1 1).treewidth ≠ 0 :=
      mt SimpleGraph.treewidth_eq_zero_iff.1 hG_ne_bot
    omega
  have hG_le : (graphG 1 1).treewidth ≤ 1 := by
    have := graphG_treewidth_le_two_mul_add_one 1 1
    omega
  exact ⟨by omega, hstar_tw⟩

/-- **Four-edge contraction lemma (lines 670–675)**: contracting the four terminal edges
`(0, 1)`, `(n - 2, n - 1)` on each path of `G_σ` yields the Tseitin graph of `\rPar(n, \sigma)`,
so `tw(G_σ) ≤ tw(rParEnds n hn σ) + 4`. -/
theorem graphG_treewidth_le_rParEnds_add_four (n : ℕ) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (graphG n σ).treewidth ≤ (Multigraph.toSimpleGraph (rParEnds n hn σ)).treewidth + 4 := by
  let f : Fin n ⊕ Fin n → RParVertex n :=
    Sum.map (gateOfPos n hn) (gateOfPos n hn)
  have hgate_step : ∀ {i j : Fin n}, pathAdj i j →
      gateOfPos n hn i = gateOfPos n hn j ∨
        (gateOfPos n hn i).val + 1 = (gateOfPos n hn j).val ∨
        (gateOfPos n hn j).val + 1 = (gateOfPos n hn i).val := by
    intro i j hij
    have hi : i.val < n := i.isLt
    have hj : j.val < n := j.isLt
    simp only [Fin.ext_iff, gateOfPos_val]
    rcases hij with h | h <;> omega
  have hmap : ∀ ⦃u v : Fin n ⊕ Fin n⦄, (graphG n σ).Adj u v →
      f u = f v ∨ (Multigraph.toSimpleGraph (rParEnds n hn σ)).Adj (f u) (f v) := by
    intro u v huv
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        rcases hgate_step huv with heq | h1 | h2
        · exact Or.inl (by simp [f, heq])
        · right
          refine Multigraph.toSimpleGraph_adj.2 ⟨fun h => by
            have := congrArg Fin.val (Sum.inl.inj h); omega,
            .leftTseitin ⟨(gateOfPos n hn i).val, by
              have := (gateOfPos n hn j).isLt; omega⟩, ?_⟩
          rw [(rParEnds_eq n hn σ).2.1]
          simp only [f, Sum.map_inl]
          have hfst : (⟨(gateOfPos n hn i).val, by have := (gateOfPos n hn i).isLt; omega⟩ :
              Fin (n - 2)) = gateOfPos n hn i := Fin.ext rfl
          have hsnd : (⟨(gateOfPos n hn i).val + 1, by have := (gateOfPos n hn j).isLt; omega⟩ :
              Fin (n - 2)) = gateOfPos n hn j := Fin.ext h1
          rw [hfst, hsnd]
        · right
          refine Multigraph.toSimpleGraph_adj.2 ⟨fun h => by
            have := congrArg Fin.val (Sum.inl.inj h); omega,
            .leftTseitin ⟨(gateOfPos n hn j).val, by
              have := (gateOfPos n hn i).isLt; omega⟩, ?_⟩
          rw [Sym2.eq_swap, (rParEnds_eq n hn σ).2.1]
          simp only [f, Sum.map_inl]
          have hfst : (⟨(gateOfPos n hn j).val, by have := (gateOfPos n hn j).isLt; omega⟩ :
              Fin (n - 2)) = gateOfPos n hn j := Fin.ext rfl
          have hsnd : (⟨(gateOfPos n hn j).val + 1, by have := (gateOfPos n hn i).isLt; omega⟩ :
              Fin (n - 2)) = gateOfPos n hn i := Fin.ext h2
          rw [hfst, hsnd]
      | inr j =>
        right
        have hj : σ.symm i = j := σ.symm_apply_eq.2 (Eq.symm huv)
        refine Multigraph.toSimpleGraph_adj.2 ⟨by simp [f], .input i, ?_⟩
        rw [(rParEnds_eq n hn σ).1]
        simp [f, hj]
    | inr i =>
      cases v with
      | inl j =>
        right
        have hi : σ.symm j = i := σ.symm_apply_eq.2 (Eq.symm huv)
        refine Multigraph.toSimpleGraph_adj.2 ⟨by simp [f], .input j, ?_⟩
        rw [Sym2.eq_swap, (rParEnds_eq n hn σ).1]
        simp [f, hi]
      | inr j =>
        rcases hgate_step huv with heq | h1 | h2
        · exact Or.inl (by simp [f, heq])
        · right
          refine Multigraph.toSimpleGraph_adj.2 ⟨fun h => by
            have := congrArg Fin.val (Sum.inr.inj h); omega,
            .rightTseitin ⟨(gateOfPos n hn i).val, by
              have := (gateOfPos n hn j).isLt; omega⟩, ?_⟩
          rw [(rParEnds_eq n hn σ).2.2]
          simp only [f, Sum.map_inr]
          have hfst : (⟨(gateOfPos n hn i).val, by have := (gateOfPos n hn i).isLt; omega⟩ :
              Fin (n - 2)) = gateOfPos n hn i := Fin.ext rfl
          have hsnd : (⟨(gateOfPos n hn i).val + 1, by have := (gateOfPos n hn j).isLt; omega⟩ :
              Fin (n - 2)) = gateOfPos n hn j := Fin.ext h1
          rw [hfst, hsnd]
        · right
          refine Multigraph.toSimpleGraph_adj.2 ⟨fun h => by
            have := congrArg Fin.val (Sum.inr.inj h); omega,
            .rightTseitin ⟨(gateOfPos n hn j).val, by
              have := (gateOfPos n hn i).isLt; omega⟩, ?_⟩
          rw [Sym2.eq_swap, (rParEnds_eq n hn σ).2.2]
          simp only [f, Sum.map_inr]
          have hfst : (⟨(gateOfPos n hn j).val, by have := (gateOfPos n hn j).isLt; omega⟩ :
              Fin (n - 2)) = gateOfPos n hn j := Fin.ext rfl
          have hsnd : (⟨(gateOfPos n hn j).val + 1, by have := (gateOfPos n hn i).isLt; omega⟩ :
              Fin (n - 2)) = gateOfPos n hn i := Fin.ext h2
          rw [hfst, hsnd]
  have hgate_surj : Function.Surjective (gateOfPos n hn) := fun g =>
    ⟨⟨g.val + 1, by have := g.isLt; omega⟩, Fin.ext (by
      have := g.isLt; rw [gateOfPos_val]; dsimp; omega)⟩
  have hsurj : Function.Surjective f := Sum.map_surjective.2 ⟨hgate_surj, hgate_surj⟩
  refine treewidth_le_of_quotient_excess f hmap ?_
  rw [sum_fiber_sub_one_of_surjective f hsurj]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

end GraphModels

/-! ### Uniform Permutation Probability and Combinatorial Bounds -/

section PermProbability

/-- Uniform probability of an event `P` over the symmetric group `Equiv.Perm (Fin n)`. -/
noncomputable def probPerm (n : ℕ) (P : Equiv.Perm (Fin n) → Prop) : ℝ := by
  classical
  exact (#(Finset.univ.filter P) : ℝ) / (Nat.factorial n : ℝ)

/-- Unfolding lemma for `probPerm` with any `DecidablePred`. -/
theorem probPerm_eq (n : ℕ) (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] :
    probPerm n P = (#(Finset.univ.filter P) : ℝ) / (Nat.factorial n : ℝ) := by
  classical
  unfold probPerm
  congr 3
  ext σ
  simp

/-- `probPerm` is nonnegative. -/
theorem probPerm_nonneg (n : ℕ) (P : Equiv.Perm (Fin n) → Prop) : 0 ≤ probPerm n P := by
  classical
  unfold probPerm
  positivity

/-- `probPerm` is at most `1`. -/
theorem probPerm_le_one (n : ℕ) (P : Equiv.Perm (Fin n) → Prop) : probPerm n P ≤ 1 := by
  classical
  unfold probPerm
  have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_one hfac]
  have hcard : #(Finset.univ.filter P) ≤ Fintype.card (Equiv.Perm (Fin n)) :=
    Finset.card_le_univ _
  rw [Fintype.card_perm, Fintype.card_fin] at hcard
  exact_mod_cast hcard

/-- Monotonicity of `probPerm` under pointwise implication. -/
theorem probPerm_mono {n : ℕ} {P Q : Equiv.Perm (Fin n) → Prop} (h : ∀ σ, P σ → Q σ) :
    probPerm n P ≤ probPerm n Q := by
  classical
  unfold probPerm
  gcongr
  exact h _

/-- Complement law for `probPerm`: `Pr[¬ P] = 1 - Pr[P]`. -/
theorem probPerm_not (n : ℕ) (P : Equiv.Perm (Fin n) → Prop) :
    probPerm n (fun σ => ¬ P σ) = 1 - probPerm n P := by
  classical
  unfold probPerm
  rw [eq_sub_iff_add_eq, ← add_div]
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [div_eq_iff hfac, one_mul]
  norm_cast
  rw [add_comm]
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (p := P)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  convert h1 using 2
  congr 1; ext σ; simp

/-- Elementary binomial lower bound: `2 ^ k ≤ n.choose k` whenever `2 * k ≤ n`. -/
theorem two_pow_le_choose_of_two_mul_le {n k : ℕ} (h : 2 * k ≤ n) : 2 ^ k ≤ n.choose k := by
  have hdesc : ∀ k n : ℕ, 2 * k ≤ n → k.factorial * 2 ^ k ≤ n.descFactorial k := by
    intro k
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro n hn
      cases n with
      | zero => omega
      | succ m =>
        have ihm := ih m (by omega)
        have hstep : (m + 1).descFactorial (k + 1) = (m + 1) * m.descFactorial k := by
          rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
            Finset.prod_range_succ']
          simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, mul_comm]
        rw [hstep, Nat.factorial_succ, pow_succ]
        calc (k + 1) * k.factorial * (2 ^ k * 2)
            = (2 * (k + 1)) * (k.factorial * 2 ^ k) := by ring
          _ ≤ (m + 1) * m.descFactorial k := Nat.mul_le_mul (by omega) ihm
  have hmul : k.factorial * 2 ^ k ≤ k.factorial * n.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact hdesc k n h
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos k)

/-- Exact count of permutations mapping a `k`-element set `T` onto a `k`-element set `S`:
`#{σ ∈ S_n | ∀ j, σ j ∈ S ↔ j ∈ T} = k! * (n - k)!`. -/
theorem card_perm_mapsTo_iff {n : ℕ} (S T : Finset (Fin n)) (hcard : #S = #T) :
    #{σ : Equiv.Perm (Fin n) | ∀ j, σ j ∈ S ↔ j ∈ T} =
      (#S).factorial * (n - #S).factorial := by
  classical
  let e : {σ : Equiv.Perm (Fin n) // ∀ j, σ j ∈ S ↔ j ∈ T} ≃
      (T ≃ S) × (↥(Tᶜ : Finset (Fin n)) ≃ ↥(Sᶜ : Finset (Fin n))) :=
    { toFun := fun ⟨σ, hσ⟩ =>
        ( { toFun := fun x => ⟨σ x.1, (hσ x.1).2 x.2⟩
            invFun := fun y => ⟨σ.symm y.1, (hσ (σ.symm y.1)).1 (by simp)⟩
            left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
            right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) },
          { toFun := fun x => ⟨σ x.1, Finset.mem_compl.2 fun h =>
              (Finset.mem_compl.1 x.2) ((hσ x.1).1 h)⟩
            invFun := fun y => ⟨σ.symm y.1, Finset.mem_compl.2 fun h =>
              (Finset.mem_compl.1 y.2) (by simpa using (hσ (σ.symm y.1)).2 h)⟩
            left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
            right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) } )
      invFun := fun ⟨e₁, e₂⟩ =>
        ⟨ { toFun := fun j =>
              if hj : j ∈ T then (e₁ ⟨j, hj⟩).1 else (e₂ ⟨j, Finset.mem_compl.2 hj⟩).1
            invFun := fun i =>
              if hi : i ∈ S then (e₁.symm ⟨i, hi⟩).1 else (e₂.symm ⟨i, Finset.mem_compl.2 hi⟩).1
            left_inv := fun j => by
              by_cases hj : j ∈ T
              · simp only [hj, ↓reduceDIte, (e₁ ⟨j, hj⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
              · have hnot : (e₂ ⟨j, Finset.mem_compl.2 hj⟩).1 ∉ S :=
                  Finset.mem_compl.1 (e₂ ⟨j, Finset.mem_compl.2 hj⟩).2
                simp only [hj, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
            right_inv := fun i => by
              by_cases hi : i ∈ S
              · simp only [hi, ↓reduceDIte, (e₁.symm ⟨i, hi⟩).2, Subtype.coe_eta,
                  Equiv.apply_symm_apply]
              · have hnot : (e₂.symm ⟨i, Finset.mem_compl.2 hi⟩).1 ∉ T :=
                  Finset.mem_compl.1 (e₂.symm ⟨i, Finset.mem_compl.2 hi⟩).2
                simp only [hi, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] },
          fun j => by
            by_cases hj : j ∈ T
            · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, iff_true]
              exact (e₁ ⟨j, hj⟩).2
            · simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte, iff_false]
              exact Finset.mem_compl.1 (e₂ ⟨j, Finset.mem_compl.2 hj⟩).2 ⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        ext j
        by_cases hj : j ∈ T <;> simp
      right_inv := fun ⟨e₁, e₂⟩ => by
        ext x
        · simp
        · have hx : x.1 ∉ T := Finset.mem_compl.1 x.2
          simp [hx] }
  have h1 : #{σ : Equiv.Perm (Fin n) | ∀ j, σ j ∈ S ↔ j ∈ T} =
      Fintype.card {σ : Equiv.Perm (Fin n) // ∀ j, σ j ∈ S ↔ j ∈ T} :=
    (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr e, Fintype.card_prod]
  have hcard1 : Fintype.card (T ≃ S) = (#S).factorial := by
    have eT : ↥T ≃ Fin #S :=
      (Fintype.equivFinOfCardEq (by simp [hcard.symm]))
    have eS : ↥S ≃ Fin #S :=
      (Fintype.equivFinOfCardEq (by simp))
    rw [Fintype.card_congr (Equiv.equivCongr eT eS), Fintype.card_perm, Fintype.card_fin]
  have hcard2 : Fintype.card (↥(Tᶜ : Finset (Fin n)) ≃ ↥(Sᶜ : Finset (Fin n))) =
      (n - #S).factorial := by
    have hTc : #(Tᶜ : Finset (Fin n)) = n - #S := by
      rw [Finset.card_compl, Fintype.card_fin, hcard]
    have hSc : #(Sᶜ : Finset (Fin n)) = n - #S := by
      rw [Finset.card_compl, Fintype.card_fin]
    have eTc : ↥(Tᶜ : Finset (Fin n)) ≃ Fin (n - #S) :=
      Fintype.equivFinOfCardEq (by simp [hcard])
    have eSc : ↥(Sᶜ : Finset (Fin n)) ≃ Fin (n - #S) :=
      Fintype.equivFinOfCardEq (by simp)
    rw [Fintype.card_congr (Equiv.equivCongr eTc eSc), Fintype.card_perm, Fintype.card_fin]
  rw [hcard1, hcard2]

/-- The set of path boundary edges `i ∈ Fin (n - 1)` where membership in `S ⊆ Fin n` changes
between `i` and `i + 1`. -/
def pathBdry (n : ℕ) (S : Finset (Fin n)) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun i : Fin (n - 1) =>
    decide (⟨i.val, by omega⟩ ∈ S) ≠ decide (⟨i.val + 1, by omega⟩ ∈ S)

/-- If every consecutive-path neighbor of `S` lies in `S ∪ X`, then `S` has at most `2 * #X`
path boundary transitions. -/
theorem card_pathBdry_le_two_mul {n : ℕ} {S X : Finset (Fin n)}
    (hclosed : ∀ u ∈ S, ∀ v : Fin n, pathAdj u v → v ∈ S ∨ v ∈ X) :
    #(pathBdry n S) ≤ 2 * #X := by
  classical
  let L : Finset (Fin (n - 1)) :=
    (X.filter fun x : Fin n => 0 < x.val).attach.image fun x =>
      ⟨x.1.val - 1, by
        have hlt := x.1.isLt
        have hpos : 0 < x.1.val := (Finset.mem_filter.1 x.2).2
        omega⟩
  let R : Finset (Fin (n - 1)) :=
    (X.filter fun x : Fin n => x.val < n - 1).attach.image fun x =>
      ⟨x.1.val, by
        have hlt : x.1.val < n - 1 := (Finset.mem_filter.1 x.2).2
        exact hlt⟩
  have hsub : pathBdry n S ⊆ L ∪ R := by
    intro i hi
    have hdiff := (Finset.mem_filter.1 hi).2
    by_cases h0 : (⟨i.val, by omega⟩ : Fin n) ∈ S
    · have h1 : (⟨i.val + 1, by omega⟩ : Fin n) ∉ S := by
        intro h1; exact hdiff (by simp [h0, h1])
      have hx : (⟨i.val + 1, by omega⟩ : Fin n) ∈ X :=
        (hclosed _ h0 ⟨i.val + 1, by omega⟩ (Or.inl rfl)).resolve_left h1
      refine Finset.mem_union_left _ (Finset.mem_image.2
        ⟨⟨⟨i.val + 1, by have := i.isLt; omega⟩,
          Finset.mem_filter.2 ⟨hx, Nat.succ_pos i.val⟩⟩, Finset.mem_attach _ _,
          Fin.ext (by simp)⟩)
    · have h1 : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S := by
        by_contra h1; exact hdiff (by simp [h0, h1])
      have hx : (⟨i.val, by omega⟩ : Fin n) ∈ X :=
        (hclosed _ h1 ⟨i.val, by omega⟩ (Or.inr rfl)).resolve_left h0
      refine Finset.mem_union_right _ (Finset.mem_image.2
        ⟨⟨⟨i.val, by omega⟩, Finset.mem_filter.2 ⟨hx, i.isLt⟩⟩, Finset.mem_attach _ _,
          Fin.ext rfl⟩)
  have hL : #L ≤ #X :=
    (Finset.card_image_le).trans (by
      rw [Finset.card_attach]; exact Finset.card_filter_le _ _)
  have hR : #R ≤ #X :=
    (Finset.card_image_le).trans (by
      rw [Finset.card_attach]; exact Finset.card_filter_le _ _)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le L R).trans (by omega))

/-- For `n > 0`, a subset `S ⊆ Fin n` is uniquely determined by whether `0 ∈ S` and its
path boundary `pathBdry n S`. -/
theorem pathBdry_pair_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective fun S : Finset (Fin n) => (decide (⟨0, hn⟩ ∈ S), pathBdry n S) := by
  intro S₁ S₂ h
  have h0 : decide (⟨0, hn⟩ ∈ S₁) = decide (⟨0, hn⟩ ∈ S₂) := congrArg Prod.fst h
  have hb : pathBdry n S₁ = pathBdry n S₂ := congrArg Prod.snd h
  have hstep : ∀ k : ℕ, (hk : k < n) →
      (⟨k, hk⟩ ∈ S₁ ↔ ⟨k, hk⟩ ∈ S₂) := by
    intro k
    induction k with
    | zero => intro _; simpa [decide_eq_decide] using h0
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hmem : (⟨k, by omega⟩ : Fin (n - 1)) ∈ pathBdry n S₁ ↔
          (⟨k, by omega⟩ : Fin (n - 1)) ∈ pathBdry n S₂ := by rw [hb]
      simp only [pathBdry, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      by_cases h1 : (⟨k + 1, hk⟩ : Fin n) ∈ S₁ <;>
        by_cases h2 : (⟨k + 1, hk⟩ : Fin n) ∈ S₂ <;>
        by_cases hp : (⟨k, by omega⟩ : Fin n) ∈ S₁
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · have hp2 : (⟨k, by omega⟩ : Fin n) ∈ S₂ := hprev.1 hp
        simp [h1, h2, hp, hp2] at hmem
      · have hp2 : (⟨k, by omega⟩ : Fin n) ∉ S₂ := mt hprev.2 hp
        simp [h1, h2, hp, hp2] at hmem
      · have hp2 : (⟨k, by omega⟩ : Fin n) ∈ S₂ := hprev.1 hp
        simp [h1, h2, hp, hp2] at hmem
      · have hp2 : (⟨k, by omega⟩ : Fin n) ∉ S₂ := mt hprev.2 hp
        simp [h1, h2, hp, hp2] at hmem
      · exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
      · exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
  ext x
  exact hstep x.val x.isLt

/-- Weighted counting bound on subsets `S ⊆ Fin n` with at most `R` path boundary transitions:
`#{S | #(pathBdry n S) ≤ R} * 63 ^ (n - 1 - R) ≤ 2 * 64 ^ (n - 1)`. -/
theorem card_filter_pathBdry_le {n : ℕ} (hn : 0 < n) (R : ℕ) :
    #{S : Finset (Fin n) | #(pathBdry n S) ≤ R} * 63 ^ (n - 1 - R) ≤ 2 * 64 ^ (n - 1) := by
  classical
  let f : Finset (Fin n) → Bool × Finset (Fin (n - 1)) :=
    fun S => (decide (⟨0, hn⟩ ∈ S), pathBdry n S)
  let B : Finset (Finset (Fin (n - 1))) :=
    (Finset.univ : Finset (Fin (n - 1))).powerset.filter fun T => #T ≤ R
  have hsub : (Finset.univ.filter fun S : Finset (Fin n) => #(pathBdry n S) ≤ R).image f ⊆
      (Finset.univ : Finset Bool) ×ˢ B := by
    intro p hp
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hp
    refine Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.subset_univ _), (Finset.mem_filter.1 hS).2⟩⟩
  have hcard_le : #{S : Finset (Fin n) | #(pathBdry n S) ≤ R} ≤ 2 * #B := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (pathBdry_pair_injective hn), Finset.card_product,
      Finset.card_univ, Fintype.card_bool] at h1
    exact h1
  have hsmall := Finset.card_filter_card_le_mul_pow_le
    (Finset.univ : Finset (Fin (n - 1))) R 63 (by omega)
  simp only [Finset.card_univ, Fintype.card_fin] at hsmall
  calc #{S : Finset (Fin n) | #(pathBdry n S) ≤ R} * 63 ^ (n - 1 - R)
      ≤ (2 * #B) * 63 ^ (n - 1 - R) := Nat.mul_le_mul_right _ hcard_le
    _ = 2 * (#B * 63 ^ (n - 1 - R)) := by ring
    _ ≤ 2 * 64 ^ (n - 1) := Nat.mul_le_mul_left 2 hsmall

/-- **Quantitative exponential tail for `tw(G^*_σ)`**: for every `n ≥ 1024`,
`Pr_σ[tw(G^*_σ) < n / 1024] ≤ 4 * exp (-n / 10)`. -/
theorem lemma_expander_whp_bound {n : ℕ} (hn : 1024 ≤ n) :
    probPerm n (fun σ => ((graphGStar n σ).treewidth : ℝ) < (1 / 1024 : ℝ) * n) ≤
      4 * Real.exp (-(n : ℝ) / 10) := by
  classical
  have hn_pos : 0 < n := by omega
  have hnonempty : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let R : ℕ := 2 * (n / 512)
  let Gset : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S : Finset (Fin n) =>
      n ≤ 4 * #S ∧ 2 * #S ≤ n ∧ #(pathBdry n S) ≤ R
  let Bad : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => ((graphGStar n σ).treewidth : ℝ) < (1 / 1024 : ℝ) * n
  -- Every low-treewidth permutation maps some balanced low-boundary set `T` onto another `S`.
  have hcover : Bad ⊆ (Gset ×ˢ Gset).biUnion fun p =>
      if #p.1 = #p.2 then Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        ∀ j, σ j ∈ p.1 ↔ j ∈ p.2
      else ∅ := by
    intro σ hσ
    have htwR : ((graphGStar n σ).treewidth : ℝ) < (1 / 1024 : ℝ) * n :=
      (Finset.mem_filter.1 hσ).2
    have htw_lt : 1024 * (graphGStar n σ).treewidth < n := by
      have : (1024 * (graphGStar n σ).treewidth : ℝ) < n := by linarith
      exact_mod_cast this
    have htw_le : (graphGStar n σ).treewidth + 1 ≤ n / 512 := by omega
    have hsmall : 4 * ((graphGStar n σ).treewidth + 1) ≤ 3 * Fintype.card (Fin n) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨X, S, hX, _, hS1, hS2, hScl⟩ := exists_balanced_cut_of_treewidth (graphGStar n σ) hsmall
    rw [Fintype.card_fin] at hS1 hS2
    let T : Finset (Fin n) := S.map σ.symm.toEmbedding
    let Y : Finset (Fin n) := X.map σ.symm.toEmbedding
    have hST_card : #S = #T := (Finset.card_map _).symm
    have hS_bdry : #(pathBdry n S) ≤ R := by
      have h1 := card_pathBdry_le_two_mul (S := S) (X := X) fun u hu v huv =>
        hScl u hu v (Or.inl huv)
      omega
    have hT_bdry : #(pathBdry n T) ≤ R := by
      have h1 := card_pathBdry_le_two_mul (S := T) (X := Y) fun u hu v huv => by
        obtain ⟨u', hu'S, rfl⟩ := Finset.mem_map.1 hu
        have hadj : (graphGStar n σ).Adj u' (σ v) := Or.inr (by simpa using huv)
        rcases hScl u' hu'S (σ v) hadj with hvS | hvX
        · exact Or.inl (Finset.mem_map.2 ⟨σ v, hvS, by simp⟩)
        · exact Or.inr (Finset.mem_map.2 ⟨σ v, hvX, by simp⟩)
      have hY : #Y = #X := Finset.card_map _
      omega
    have hT1 : n ≤ 4 * #T := by omega
    have hT2 : 2 * #T ≤ n := by omega
    refine Finset.mem_biUnion.2 ⟨(S, T), Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hS1, hS2, hS_bdry⟩,
       Finset.mem_filter.2 ⟨Finset.mem_univ _, hT1, hT2, hT_bdry⟩⟩, ?_⟩
    dsimp only
    simp only [hST_card, ↓reduceIte]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => ?_⟩
    simp only [T, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun h => ⟨σ j, h, σ.symm_apply_apply j⟩, fun ⟨x, hx, hxj⟩ => by
      have : σ j = x := by rw [← hxj, σ.apply_symm_apply]
      rwa [this]⟩
  -- Union bound over `(S, T) ∈ Gset ×ˢ Gset`.
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hbad_le : (#Bad : ℝ) / (Nat.factorial n : ℝ) ≤
      (#Gset : ℝ) ^ 2 / (2 : ℝ) ^ ((n : ℝ) / 4) := by
    have h1 : (#Bad : ℝ) ≤ ∑ p ∈ Gset ×ˢ Gset,
        ((if #p.1 = #p.2 then #{σ : Equiv.Perm (Fin n) | ∀ j, σ j ∈ p.1 ↔ j ∈ p.2} else 0 : ℕ) :
          ℝ) := by
      have hnat := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      have hnat' : #Bad ≤ ∑ p ∈ Gset ×ˢ Gset,
          (if #p.1 = #p.2 then #{σ : Equiv.Perm (Fin n) | ∀ j, σ j ∈ p.1 ↔ j ∈ p.2} else 0) := by
        refine hnat.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
        split_ifs <;> simp
      exact_mod_cast hnat'
    have hterm : ∀ p ∈ Gset ×ˢ Gset,
        ((if #p.1 = #p.2 then #{σ : Equiv.Perm (Fin n) | ∀ j, σ j ∈ p.1 ↔ j ∈ p.2} else 0 : ℕ) :
          ℝ) / (Nat.factorial n : ℝ) ≤ 1 / (2 : ℝ) ^ ((n : ℝ) / 4) := by
      intro p hp
      split_ifs with heq
      · rw [card_perm_mapsTo_iff p.1 p.2 heq]
        have hp1 := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
        have hk_le : #p.1 ≤ n := by omega
        have hch : n.choose (#p.1) * (#p.1).factorial * (n - #p.1).factorial = n.factorial :=
          Nat.choose_mul_factorial_mul_factorial hk_le
        have hch_pos : (0 : ℝ) < (n.choose (#p.1) : ℝ) := by
          exact_mod_cast Nat.choose_pos hk_le
        have hdiv : (((#p.1).factorial * (n - #p.1).factorial : ℕ) : ℝ) / (n.factorial : ℝ) =
            1 / (n.choose (#p.1) : ℝ) := by
          have hchR : (n.choose (#p.1) : ℝ) *
              (((#p.1).factorial * (n - #p.1).factorial : ℕ) : ℝ) = (n.factorial : ℝ) := by
            push_cast
            have : (n.choose (#p.1) * (#p.1).factorial * (n - #p.1).factorial : ℝ) =
                (n.factorial : ℝ) := by exact_mod_cast hch
            linarith
          rw [← hchR]
          have hprod_ne : (((#p.1).factorial * (n - #p.1).factorial : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
          field_simp [hch_pos.ne', hprod_ne]
        rw [hdiv]
        have h2pow : (2 : ℝ) ^ ((n : ℝ) / 4) ≤ (n.choose (#p.1) : ℝ) := by
          have hpowN : (2 : ℝ) ^ (#p.1 : ℕ) ≤ (n.choose (#p.1) : ℝ) := by
            exact_mod_cast two_pow_le_choose_of_two_mul_le hp1.2.1
          have hkr : (n : ℝ) / 4 ≤ (#p.1 : ℝ) := by
            have : (n : ℝ) ≤ 4 * (#p.1 : ℝ) := by exact_mod_cast hp1.1
            linarith
          calc (2 : ℝ) ^ ((n : ℝ) / 4)
              ≤ (2 : ℝ) ^ (#p.1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hkr
            _ = (2 : ℝ) ^ (#p.1 : ℕ) := Real.rpow_natCast 2 (#p.1)
            _ ≤ (n.choose (#p.1) : ℝ) := hpowN
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 4) := by positivity
        exact one_div_le_one_div_of_le h2pos h2pow
      · simp only [Nat.cast_zero, zero_div]
        positivity
    calc (#Bad : ℝ) / (Nat.factorial n : ℝ)
        ≤ (∑ p ∈ Gset ×ˢ Gset,
            ((if #p.1 = #p.2 then #{σ : Equiv.Perm (Fin n) | ∀ j, σ j ∈ p.1 ↔ j ∈ p.2}
              else 0 : ℕ) : ℝ)) / (Nat.factorial n : ℝ) := by gcongr
      _ = ∑ p ∈ Gset ×ˢ Gset,
            ((if #p.1 = #p.2 then #{σ : Equiv.Perm (Fin n) | ∀ j, σ j ∈ p.1 ↔ j ∈ p.2}
              else 0 : ℕ) : ℝ) / (Nat.factorial n : ℝ) := Finset.sum_div _ _ _
      _ ≤ ∑ _p ∈ Gset ×ˢ Gset, (1 / (2 : ℝ) ^ ((n : ℝ) / 4)) := Finset.sum_le_sum hterm
      _ = (#Gset : ℝ) ^ 2 / (2 : ℝ) ^ ((n : ℝ) / 4) := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
        push_cast
        ring
  -- Bound `#Gset` via `card_filter_pathBdry_le` (`z = 63`).
  have hGset_le : (#Gset : ℝ) ≤ 2 * ((64 : ℝ) / 63) ^ n * (2 : ℝ) ^ (6 * R) := by
    have hsubG : Gset ⊆ Finset.univ.filter fun S : Finset (Fin n) => #(pathBdry n S) ≤ R :=
      fun S hS => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hS).2.2.2⟩
    have hnat := (Nat.mul_le_mul_right _ (Finset.card_le_card hsubG)).trans
      (card_filter_pathBdry_le hn_pos R)
    have hreal : (#Gset : ℝ) * (63 : ℝ) ^ (n - 1 - R) ≤ 2 * (64 : ℝ) ^ (n - 1) := by
      exact_mod_cast hnat
    have hRle : R ≤ n - 1 := by omega
    have h63pos : (0 : ℝ) < (63 : ℝ) ^ (n - 1 - R) := by positivity
    have hdiv : (#Gset : ℝ) ≤ 2 * (64 : ℝ) ^ (n - 1) / (63 : ℝ) ^ (n - 1 - R) :=
      (le_div_iff₀ h63pos).2 hreal
    have hsplit : (63 : ℝ) ^ (n - 1) = (63 : ℝ) ^ (n - 1 - R) * (63 : ℝ) ^ R := by
      rw [← pow_add, Nat.sub_add_cancel hRle]
    have h63R : (63 : ℝ) ^ R ≤ (2 : ℝ) ^ (6 * R) := by
      calc (63 : ℝ) ^ R ≤ (64 : ℝ) ^ R := pow_le_pow_left₀ (by norm_num) (by norm_num) R
        _ = ((2 : ℝ) ^ 6) ^ R := by norm_num
        _ = (2 : ℝ) ^ (6 * R) := (pow_mul 2 6 R).symm
    have hratio : ((64 : ℝ) / 63) ^ (n - 1) ≤ ((64 : ℝ) / 63) ^ n :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc (#Gset : ℝ)
        ≤ 2 * (64 : ℝ) ^ (n - 1) / (63 : ℝ) ^ (n - 1 - R) := hdiv
      _ = 2 * ((64 : ℝ) / 63) ^ (n - 1) * (63 : ℝ) ^ R := by
        rw [div_pow, hsplit]
        have h1 : (63 : ℝ) ^ (n - 1 - R) ≠ 0 := by positivity
        have h2 : (63 : ℝ) ^ R ≠ 0 := by positivity
        field_simp [h1, h2]
      _ ≤ 2 * ((64 : ℝ) / 63) ^ n * (2 : ℝ) ^ (6 * R) := by gcongr
  -- Combine into `4 * exp (-n / 10)`.
  change (#Bad : ℝ) / (Nat.factorial n : ℝ) ≤ 4 * Real.exp (-(n : ℝ) / 10)
  refine hbad_le.trans ?_
  have hsq : (#Gset : ℝ) ^ 2 ≤ 4 * ((64 : ℝ) / 63) ^ (2 * n) * (2 : ℝ) ^ (12 * R) := by
    calc (#Gset : ℝ) ^ 2
        ≤ (2 * ((64 : ℝ) / 63) ^ n * (2 : ℝ) ^ (6 * R)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hGset_le 2
      _ = 4 * (((64 : ℝ) / 63) ^ n) ^ 2 * ((2 : ℝ) ^ (6 * R)) ^ 2 := by ring
      _ = 4 * ((64 : ℝ) / 63) ^ (2 * n) * (2 : ℝ) ^ (12 * R) := by
        rw [← pow_mul, ← pow_mul, mul_comm n 2, show 6 * R * 2 = 12 * R by ring]
  have hexp1 : ((64 : ℝ) / 63) ^ (2 * n) ≤ Real.exp (2 * (n : ℝ) / 63) := by
    have h1 : (64 : ℝ) / 63 ≤ Real.exp (1 / 63) := by
      have := Real.add_one_le_exp (1 / 63 : ℝ)
      linarith
    calc ((64 : ℝ) / 63) ^ (2 * n)
        ≤ (Real.exp (1 / 63)) ^ (2 * n) := pow_le_pow_left₀ (by norm_num) h1 (2 * n)
      _ = Real.exp ((2 * n : ℕ) * (1 / 63 : ℝ)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (2 * (n : ℝ) / 63) := by push_cast; ring_nf
  have hexp2 : (2 : ℝ) ^ (12 * R) ≤ Real.exp (12 * (n : ℝ) / 256 * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
    have hRn : (R : ℝ) ≤ (n : ℝ) / 256 := by
      have : 256 * R ≤ n := by omega
      have hR' : (256 * R : ℝ) ≤ n := by exact_mod_cast this
      linarith
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have : (12 * R : ℕ) * Real.log 2 ≤ 12 * (n : ℝ) / 256 * Real.log 2 := by
      push_cast
      nlinarith
    linarith
  have h2pow_eq : (2 : ℝ) ^ ((n : ℝ) / 4) = Real.exp ((n : ℝ) / 4 * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 4) := by positivity
  calc (#Gset : ℝ) ^ 2 / (2 : ℝ) ^ ((n : ℝ) / 4)
      ≤ (4 * ((64 : ℝ) / 63) ^ (2 * n) * (2 : ℝ) ^ (12 * R)) / (2 : ℝ) ^ ((n : ℝ) / 4) := by
        gcongr
    _ ≤ (4 * Real.exp (2 * (n : ℝ) / 63) * Real.exp (12 * (n : ℝ) / 256 * Real.log 2)) /
          Real.exp ((n : ℝ) / 4 * Real.log 2) := by
        rw [← h2pow_eq]
        gcongr
    _ = 4 * Real.exp (2 * (n : ℝ) / 63 + 12 * (n : ℝ) / 256 * Real.log 2 -
          (n : ℝ) / 4 * Real.log 2) := by
        rw [mul_assoc, ← Real.exp_add, mul_div_assoc, ← Real.exp_sub]
    _ ≤ 4 * Real.exp (-(n : ℝ) / 10) := by
        gcongr
        have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith

/-- **Lemma (`\label{lemma:expander_whp}`, lines 679–698)**:
There is a constant `α > 0` such that `Pr_σ[tw(G_σ) < α n] → 0` as `n → ∞` when `σ` is chosen
uniformly at random in `Equiv.Perm (Fin n)`. -/
theorem lemma_expander_whp :
    ∃ α > (0 : ℝ),
      Tendsto (fun n => probPerm n (fun σ => ((graphG n σ).treewidth : ℝ) < α * n))
        atTop (𝓝 0) := by
  refine ⟨1 / 1024, by norm_num, ?_⟩
  have htend : Tendsto (fun n : ℕ => 4 * Real.exp (-(n : ℝ) / 10)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => -(n : ℝ) / 10) atTop atBot := by
      have hdiv : Tendsto (fun x : ℝ => x / 10) atTop atTop :=
        Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 10)
      have hneg : Tendsto (fun x : ℝ => -(x / 10)) atTop atBot :=
        Filter.tendsto_neg_atTop_atBot.comp hdiv
      simpa only [Function.comp_def, neg_div] using hneg.comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul 4
  refine squeeze_zero' (Eventually.of_forall fun n => probPerm_nonneg n _) ?_ htend
  filter_upwards [eventually_ge_atTop 1024] with n hn
  refine (probPerm_mono fun σ hσ => ?_).trans (lemma_expander_whp_bound hn)
  have hle : ((graphGStar n σ).treewidth : ℝ) ≤ ((graphG n σ).treewidth : ℝ) := by
    exact_mod_cast graphGStar_treewidth_le_graphG n σ
  linarith

/-- **Theorem 1 / `\label{theorem:hard_formulas}` (lines 234–240, 704–706)**:
There is a constant `α > 0` such that, with probability tending to `1` as `n → ∞` over uniform
`σ ∈ Equiv.Perm (Fin n)`, every resolution refutation of `\rPar(n, \sigma)` has length at least
`2 ^ (α * n)`. -/
theorem theorem_hard_formulas :
    ∃ α > (0 : ℝ),
      Tendsto (fun n => probPerm n (fun σ =>
          ∀ s : ℕ, (rPar n σ).RefutableInSize s → (2 : ℝ) ^ (α * n) ≤ s))
        atTop (𝓝 1) := by
  obtain ⟨α₀, hα₀, N₀, hlin⟩ := linear_tw_resolution_lower_bound 3 (by omega)
    (c := (1 / 4096 : ℝ)) (by norm_num)
  refine ⟨α₀, hα₀, ?_⟩
  -- It suffices to show the complement probability tends to `0`.
  have hcomp : Tendsto (fun n => probPerm n (fun σ =>
      ¬ ∀ s : ℕ, (rPar n σ).RefutableInSize s → (2 : ℝ) ^ (α₀ * n) ≤ s))
      atTop (𝓝 0) := by
    have htend : Tendsto (fun n : ℕ => 4 * Real.exp (-(n : ℝ) / 10)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => -(n : ℝ) / 10) atTop atBot := by
        have hdiv : Tendsto (fun x : ℝ => x / 10) atTop atTop :=
          Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 10)
        have hneg : Tendsto (fun x : ℝ => -(x / 10)) atTop atBot :=
          Filter.tendsto_neg_atTop_atBot.comp hdiv
        simpa only [Function.comp_def, neg_div] using hneg.comp tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul 4
    refine squeeze_zero' (Eventually.of_forall fun n => probPerm_nonneg n _) ?_ htend
    filter_upwards [eventually_ge_atTop (max 1024 (max 8192 (N₀ + 4)))] with n hn
    have hn1024 : 1024 ≤ n := le_trans (le_max_left _ _) hn
    have hn8192 : 8192 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnN0 : N₀ + 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn3 : 3 ≤ n := by omega
    refine (probPerm_mono fun σ hfail => ?_).trans (lemma_expander_whp_bound hn1024)
    by_contra htw_ge
    push Not at htw_ge
    apply hfail
    intro s hs
    have htseitin := (rPar_refutableInSize_iff_tseitin n hn3 σ s).1 hs
    have hVcard : Fintype.card (RParVertex n) = 2 * (n - 2) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    have htw_G : (1 / 1024 : ℝ) * n ≤ ((graphG n σ).treewidth : ℝ) :=
      htw_ge.trans (by exact_mod_cast graphGStar_treewidth_le_graphG n σ)
    have htw_rpar : ((graphG n σ).treewidth : ℝ) ≤
        ((Multigraph.toSimpleGraph (rParEnds n hn3 σ)).treewidth : ℝ) + 4 := by
      exact_mod_cast graphG_treewidth_le_rParEnds_add_four n hn3 σ
    have htw_lin : (1 / 4096 : ℝ) * (Fintype.card (RParVertex n) : ℝ) ≤
        ((Multigraph.toSimpleGraph (rParEnds n hn3 σ)).treewidth : ℝ) := by
      rw [hVcard]
      have hnR : (8192 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8192
      have hcast : ((2 * (n - 2) : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have : 2 * (n - 2) ≤ 2 * n := by omega
        exact_mod_cast this
      linarith
    have hN0_V : N₀ ≤ Fintype.card (RParVertex n) := by rw [hVcard]; omega
    have hlb := hlin (RParVertex n) (RParVar n) (rParEnds n hn3 σ) (rParCharge n hn3 σ)
      hN0_V (rParEnds_connected n hn3 σ) (rParEnds_loopless n hn3 σ)
      (fun v => (rParEnds_degree_eq_three n hn3 σ v).le) htw_lin s htseitin
    have hV_ge_n : (n : ℝ) ≤ (Fintype.card (RParVertex n) : ℝ) := by
      rw [hVcard]
      have : n ≤ 2 * (n - 2) := by omega
      exact_mod_cast this
    have hexp_le : (2 : ℝ) ^ (α₀ * n) ≤ (2 : ℝ) ^ (α₀ * (Fintype.card (RParVertex n) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    exact hexp_le.trans hlb
  have h1 : Tendsto (fun n => 1 - probPerm n (fun σ =>
      ¬ ∀ s : ℕ, (rPar n σ).RefutableInSize s → (2 : ℝ) ^ (α₀ * n) ≤ s))
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hcomp
  rw [sub_zero] at h1
  refine h1.congr fun n => ?_
  rw [probPerm_not]
  ring

end PermProbability

end Papers.arxiv_2402_00542
