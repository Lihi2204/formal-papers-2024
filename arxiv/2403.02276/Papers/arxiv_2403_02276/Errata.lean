module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pat Devlin, Leo Douhovnikoff, "Diametric
   problem for permutations with the Ulam metric (optimal anticodes)", arXiv:2403.02276,
   https://arxiv.org/abs/2403.02276, DOI: https://doi.org/10.1016/j.jcta.2024.106002. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02276.Basic

/-!
# Source-Errata Counterexamples for Ulam Deletion Anticodes

This module provides compiling counterexamples under standard Lean axioms for the two mathematical
errata in `main.tex` (complementing the `Fin 3` cylinder-diameter
witness `delDiam_delCylinder_univ_fin3` in `Papers.arxiv_2403_02276.Basic` and the graph-edge
witness `SimpleGraph.orderDisagreementGraph_cycle3_one_adj` in
`PaperLib.Combinatorics.Words.DeletionDistance`).

## Main declarations

- **Full-alphabet cylinder diameter failure**:
  - `delDiam_delCylinder_univ_ne`: for all `1 ≤ n` and `α : Equiv.Perm (Fin n)`,
    `delDiam (delCylinder α Finset.univ) = n - 1 ≠ (Finset.univ : Finset (Fin n)).card`.
  - `delDiam_delCylinder_univ_fin2`, `delDiam_delCylinder_univ_fin1`: concrete `[Nontrivial]`
    (`Fin 2`) and base (`Fin 1`) witnesses complementing `delDiam_delCylinder_univ_fin3` in
    `Papers.arxiv_2403_02276.Basic`.
- **Order-disagreement / inversion-graph $\sigma$ vs $\sigma^{-1}$ failures**:
  - `inversionGraph_symmDiff_adj_iff`: equivalence between adjacency in
    `SimpleGraph.inversionGraph σ ∆ SimpleGraph.inversionGraph γ` and the literal condition
    `((σ x : ℤ) - σ y) * ((γ x : ℤ) - γ y) < 0` from `main.tex:168`.
  - `ulamGraphs_literal_fin3_counterexample`: `[Nontrivial]` `Fin 3` witness
    `(σ = c[0, 1, 2], γ = 1)` showing that literal vertex covers fail `σ.del C = γ.del C`
    (`C = {2}`) and `σ.del C = γ.del C` fails literal vertex covers (`C = {0}`).
  - `ulamGraphs_literal_vertexCoverNum_fin4_counterexample`: `[Nontrivial]` `Fin 4` witness
    `(σ = c[1, 2, 3], γ = c[0, 1])` showing that even the vertex cover number fails:
    `σ.delDist γ = 1`, whereas
    `(SimpleGraph.inversionGraph σ ∆ SimpleGraph.inversionGraph γ).vertexCoverNum = 2 ≠ 1`.

## Source correspondence

Corresponds to the source counterexamples for `main.tex`:
- `\label{example:best}` (`main.tex:83-85`) ↔ `delDiam_delCylinder_univ_ne`,
  `delDiam_delCylinder_univ_fin2`, `delDiam_delCylinder_univ_fin1` (alongside
  `delDiam_delCylinder_univ_fin3` in `Papers.arxiv_2403_02276.Basic`).
- `\label{lemma:ulam-graphs}` & $I_\sigma \oplus I_\tau$ (`main.tex:167-171`) ↔
  `inversionGraph_symmDiff_adj_iff`, `ulamGraphs_literal_fin3_counterexample`,
  `ulamGraphs_literal_vertexCoverNum_fin4_counterexample`.

## Formalization Notes

1. `\label{example:best}` (`main.tex:83-85`) asserts without `|A| < n` that the deletion cylinder
   $\{\gamma \in \mathfrak{S}_n : \gamma - A = \alpha - A\}$ has diameter $|A|`; at $A = [n]$ for
   any $n \ge 1$, the cylinder is all of $\mathfrak{S}_n$ with diameter $n - 1 \ne n$.
2. `\label{lemma:ulam-graphs}` and surrounding prose (`main.tex:167-171`) define edges of
   $G(\sigma, \gamma)$ via $(\sigma(x) - \sigma(y))(\gamma(x) - \gamma(y)) < 0$ and write
   $G(\sigma, \tau) = I_\sigma \oplus I_\tau$. Since one-line notation $\sigma(1)\cdots\sigma(n)$
   (`main.tex:67`) places symbol $x$ at position $\sigma^{-1}(x)$, the genuine order-disagreement
   condition is $(\sigma^{-1}(x) - \sigma^{-1}(y))(\gamma^{-1}(x) - \gamma^{-1}(y)) < 0$, i.e.,
   $I_{\sigma^{-1}} \oplus I_{\gamma^{-1}}$. Literal $I_\sigma \oplus I_\tau$ fails both
   directions of $\sigma - C = \gamma - C \iff C$ covers $G(\sigma, \gamma)$ on `Fin 3` and
   even fails $d_U(\sigma, \gamma) = \tau(G(\sigma, \gamma))$ on `Fin 4` (`1 ≠ 2`).
-/

@[expose] public section

namespace Papers.arxiv_2403_02276

open Equiv.Perm

section CylinderDiameterErrata

/-- For every `1 ≤ n` and `α : Equiv.Perm (Fin n)`, the full-alphabet deletion cylinder
`delCylinder α Finset.univ` has deletion diameter `n - 1`, which is strictly less than
`(Finset.univ : Finset (Fin n)).card = n`. -/
theorem delDiam_delCylinder_univ_ne {n : ℕ} (hn : 1 ≤ n) (α : Equiv.Perm (Fin n)) :
    delDiam (delCylinder α Finset.univ) = n - 1 ∧
      delDiam (delCylinder α Finset.univ) ≠ (Finset.univ : Finset (Fin n)).card := by
  have hdiam : delDiam (delCylinder α Finset.univ) = n - 1 := by
    rw [delDiam_delCylinder]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  refine ⟨hdiam, ?_⟩
  rw [hdiam, Finset.card_univ, Fintype.card_fin]
  omega

/-- Concrete `[Nontrivial]` counterexample on `Equiv.Perm (Fin 2)` for full-alphabet cylinder
diameter, complementing `delDiam_delCylinder_univ_fin3`: for `A = Finset.univ`,
`A.card = 2`, whereas `delDiam (delCylinder 1 Finset.univ) = 1 ≠ 2`. -/
theorem delDiam_delCylinder_univ_fin2 :
    Nontrivial (Equiv.Perm (Fin 2)) ∧
      (Finset.univ : Finset (Fin 2)).card = 2 ∧
      delDiam (delCylinder (1 : Equiv.Perm (Fin 2)) Finset.univ) = 1 ∧
      delDiam (delCylinder (1 : Equiv.Perm (Fin 2)) Finset.univ) ≠
        (Finset.univ : Finset (Fin 2)).card := by
  have h := delDiam_delCylinder_univ_ne (by omega : 1 ≤ 2) (1 : Equiv.Perm (Fin 2))
  exact ⟨inferInstance, by simp, h.1, h.2⟩

/-- Minimal base counterexample on `Equiv.Perm (Fin 1)` for full-alphabet cylinder diameter: for
`A = Finset.univ`, `A.card = 1`, whereas `delDiam (delCylinder 1 Finset.univ) = 0 ≠ 1`. -/
theorem delDiam_delCylinder_univ_fin1 :
    (Finset.univ : Finset (Fin 1)).card = 1 ∧
      delDiam (delCylinder (1 : Equiv.Perm (Fin 1)) Finset.univ) = 0 ∧
      delDiam (delCylinder (1 : Equiv.Perm (Fin 1)) Finset.univ) ≠
        (Finset.univ : Finset (Fin 1)).card := by
  have h := delDiam_delCylinder_univ_ne (le_refl 1) (1 : Equiv.Perm (Fin 1))
  exact ⟨by simp, h.1, h.2⟩

end CylinderDiameterErrata

section UlamGraphsErrata

open scoped symmDiff

/-- Adjacency in `SimpleGraph.inversionGraph σ ∆ SimpleGraph.inversionGraph γ` is equivalent to the
sign-disagreement condition `((σ x).val - (σ y).val) * ((γ x).val - (γ y).val) < 0` on forward
images, which equals `SimpleGraph.orderDisagreementGraph σ.symm γ.symm` rather than
`SimpleGraph.orderDisagreementGraph σ γ`. -/
theorem inversionGraph_symmDiff_adj_iff {n : ℕ} (σ γ : Equiv.Perm (Fin n)) (x y : Fin n) :
    (SimpleGraph.inversionGraph σ ∆ SimpleGraph.inversionGraph γ).Adj x y ↔
      (((σ x).val : ℤ) - ((σ y).val : ℤ)) * (((γ x).val : ℤ) - ((γ y).val : ℤ)) < 0 := by
  have h := congrArg (fun G : SimpleGraph (Fin n) ↦ G.Adj x y)
    (SimpleGraph.orderDisagreementGraph_eq_symmDiff_inversionGraph σ.symm γ.symm)
  simp only [SimpleGraph.orderDisagreementGraph_adj, Equiv.symm_symm] at h
  rw [← h, mul_neg_iff]
  simp only [sub_pos, sub_neg, Int.ofNat_lt, ← Fin.lt_def]
  tauto

/-- Concrete `[Nontrivial]` counterexample on `Equiv.Perm (Fin 3)` distinguishing forward-image
inversion graphs from inverse-position order-disagreement graphs: for `σ = c[0, 1, 2]` (one-line
`[1, 2, 0]`) and `γ = 1` (`[0, 1, 2]`):
1. `{2}` is a vertex cover of `SimpleGraph.inversionGraph σ ∆ SimpleGraph.inversionGraph γ`,
   yet `σ.del {2} ≠ γ.del {2}` (`[1, 0] ≠ [0, 1]`).
2. `σ.del {0} = γ.del {0}` (`[1, 2] = [1, 2]`), yet `{0}` is not a vertex cover of
   `SimpleGraph.inversionGraph σ ∆ SimpleGraph.inversionGraph γ` (edge `{1, 2}` is uncovered).
3. `SimpleGraph.orderDisagreementGraph σ γ` and
   `SimpleGraph.inversionGraph σ ∆ SimpleGraph.inversionGraph γ` disagree at edge `(0, 1)`. -/
theorem ulamGraphs_literal_fin3_counterexample :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      ((SimpleGraph.inversionGraph (c[0, 1, 2] : Equiv.Perm (Fin 3)) ∆
          SimpleGraph.inversionGraph 1).IsVertexCover ({2} : Set (Fin 3)) ∧
        (c[0, 1, 2] : Equiv.Perm (Fin 3)).del {2} ≠ (1 : Equiv.Perm (Fin 3)).del {2}) ∧
      ((c[0, 1, 2] : Equiv.Perm (Fin 3)).del {0} = (1 : Equiv.Perm (Fin 3)).del {0} ∧
        ¬ (SimpleGraph.inversionGraph (c[0, 1, 2] : Equiv.Perm (Fin 3)) ∆
            SimpleGraph.inversionGraph 1).IsVertexCover ({0} : Set (Fin 3))) ∧
      ((SimpleGraph.orderDisagreementGraph (c[0, 1, 2] : Equiv.Perm (Fin 3)) 1).Adj 0 1 ∧
        ¬ (SimpleGraph.inversionGraph (c[0, 1, 2] : Equiv.Perm (Fin 3)) ∆
            SimpleGraph.inversionGraph 1).Adj 0 1) := by
  let σ : Equiv.Perm (Fin 3) := c[0, 1, 2]
  have hvc2 : (SimpleGraph.inversionGraph σ ∆ SimpleGraph.inversionGraph 1).IsVertexCover
      ({2} : Set (Fin 3)) := by
    intro u v huv
    rw [inversionGraph_symmDiff_adj_iff] at huv
    fin_cases u <;> fin_cases v <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd huv (by dsimp [σ]; decide)
  have hdel2 : σ.del ({2} : Finset (Fin 3)) ≠ (1 : Equiv.Perm (Fin 3)).del {2} := by decide
  have hdel0 : σ.del ({0} : Finset (Fin 3)) = (1 : Equiv.Perm (Fin 3)).del {0} := by decide
  have hvc0 : ¬ (SimpleGraph.inversionGraph σ ∆ SimpleGraph.inversionGraph 1).IsVertexCover
      ({0} : Set (Fin 3)) := by
    intro hvc
    have h12 : (SimpleGraph.inversionGraph σ ∆ SimpleGraph.inversionGraph 1).Adj 1 2 :=
      (inversionGraph_symmDiff_adj_iff σ 1 1 2).mpr (by decide)
    rcases hvc h12 with h | h <;> simp at h
  have hadj := SimpleGraph.orderDisagreementGraph_cycle3_one_adj
  exact ⟨inferInstance, ⟨hvc2, hdel2⟩, ⟨hdel0, hvc0⟩, ⟨hadj.2.1, hadj.2.2⟩⟩

/-- Concrete `[Nontrivial]` counterexample on `Equiv.Perm (Fin 4)` showing that Ulam deletion
distance need not equal the vertex cover number of the un-inverted symmetric difference
`SimpleGraph.inversionGraph σ ∆ SimpleGraph.inversionGraph γ`: for `σ = c[1, 2, 3]` (one-line
`[0, 2, 3, 1]`) and `γ = c[0, 1]` (one-line `[1, 0, 2, 3]`), `σ.delDist γ = 1` (deleting `{1}`
yields `[0, 2, 3]`), whereas `SimpleGraph.inversionGraph σ ∆ SimpleGraph.inversionGraph γ`
contains the vertex-disjoint matching `{(0, 1), (2, 3)}` and has vertex cover number `2 ≠ 1`. -/
theorem ulamGraphs_literal_vertexCoverNum_fin4_counterexample :
    Nontrivial (Equiv.Perm (Fin 4)) ∧
      (c[1, 2, 3] : Equiv.Perm (Fin 4)).delDist (c[0, 1] : Equiv.Perm (Fin 4)) = 1 ∧
      (SimpleGraph.inversionGraph (c[1, 2, 3] : Equiv.Perm (Fin 4)) ∆
        SimpleGraph.inversionGraph (c[0, 1] : Equiv.Perm (Fin 4))).vertexCoverNum = 2 ∧
      (((c[1, 2, 3] : Equiv.Perm (Fin 4)).delDist (c[0, 1] : Equiv.Perm (Fin 4)) : ℕ∞) ≠
        (SimpleGraph.inversionGraph (c[1, 2, 3] : Equiv.Perm (Fin 4)) ∆
          SimpleGraph.inversionGraph (c[0, 1] : Equiv.Perm (Fin 4))).vertexCoverNum) := by
  let σ : Equiv.Perm (Fin 4) := c[1, 2, 3]
  let γ : Equiv.Perm (Fin 4) := c[0, 1]
  let G : SimpleGraph (Fin 4) := SimpleGraph.inversionGraph σ ∆ SimpleGraph.inversionGraph γ
  have hdist : σ.delDist γ = 1 :=
    le_antisymm (delDist_le_iff.mpr ⟨{1}, le_rfl, by decide⟩)
      (one_le_delDist_of_ne (by decide))
  have hvc13 : G.IsVertexCover ({1, 3} : Set (Fin 4)) := by
    intro u v huv
    rw [show G.Adj u v ↔
        (((σ u).val : ℤ) - ((σ v).val : ℤ)) * (((γ u).val : ℤ) - ((γ v).val : ℤ)) < 0
      from inversionGraph_symmDiff_adj_iff σ γ u v] at huv
    by_cases hu : u ∈ ({1, 3} : Set (Fin 4))
    · exact Or.inl hu
    · by_cases hv : v ∈ ({1, 3} : Set (Fin 4))
      · exact Or.inr hv
      · exfalso
        fin_cases u <;> fin_cases v <;>
          first
          | exact hu (Or.inl rfl)
          | exact hu (Or.inr rfl)
          | exact hv (Or.inl rfl)
          | exact hv (Or.inr rfl)
          | exact absurd huv (by dsimp [σ, γ]; decide)
  have hle2 : G.vertexCoverNum ≤ 2 := by
    refine hvc13.vertexCoverNum_le.trans_eq ?_
    rw [Set.encard_pair (by decide : (1 : Fin 4) ≠ 3)]
  have hge2 : 2 ≤ G.vertexCoverNum := by
    obtain ⟨s, hs_card, hs_vc⟩ := G.vertexCoverNum_exists
    rw [← hs_card]
    have h01 : G.Adj 0 1 := (inversionGraph_symmDiff_adj_iff σ γ 0 1).mpr (by decide)
    have h23 : G.Adj 2 3 := (inversionGraph_symmDiff_adj_iff σ γ 2 3).mpr (by decide)
    have hpair : ∀ {a b : Fin 4}, a ≠ b → a ∈ s → b ∈ s → (2 : ℕ∞) ≤ s.encard := by
      intro a b hab ha hb
      have hsub : (({a, b} : Finset (Fin 4)) : Set (Fin 4)) ⊆ s := by
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      calc (2 : ℕ∞) = (({a, b} : Finset (Fin 4)).card : ℕ∞) := by
            rw [Finset.card_pair hab]; norm_num
        _ = (({a, b} : Finset (Fin 4)) : Set (Fin 4)).encard :=
            (Set.encard_coe_eq_coe_finsetCard _).symm
        _ ≤ s.encard := Set.encard_le_encard hsub
    rcases hs_vc h01 with h0 | h1 <;> rcases hs_vc h23 with h2 | h3
    · exact hpair (by decide) h0 h2
    · exact hpair (by decide) h0 h3
    · exact hpair (by decide) h1 h2
    · exact hpair (by decide) h1 h3
  have hτ2 : G.vertexCoverNum = 2 := le_antisymm hle2 hge2
  refine ⟨inferInstance, hdist, hτ2, ?_⟩
  rw [hdist, hτ2]
  simp

end UlamGraphsErrata

end Papers.arxiv_2403_02276
